module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Capaldo, Paul Mella, "Damping
   analysis of Floating Offshore Wind Turbine (FOWT): a new control strategy reducing the
   platform vibrations", arXiv:2211.10362 (v1), https://arxiv.org/abs/2211.10362. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.SecondOrderTransfer
public import PaperLib.Optimization.Control.TransferFunction
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linearized 4D State-Space Model of a Floating Offshore Wind Turbine (FOWT)

This module formalizes Section 1 (`sec:fowt_equations`, `sec:control_model`, and
`SS description`, `main.tex:224-430`) of Capaldo and Mella (`arXiv:2211.10362v1`):

- The linearized operating-point parameters (`FowtLinearization`) and multi-SISO pitch
  controller gains (`PitchController`).
- The open-loop state-space matrices $A_0, B_c, B_d$ (Eq. (3)), feedback gain matrix $K_0$,
  closed-loop matrix $A = A_0 + B_c K_0$ (Eq. (4) and explicit entry form), and combined input
  matrix $B = [B_c \mid B_d]$.
- Exact equivalence between the coupled linearized second-order ODEs Eqs. (1')-(2') and the
  4D state-space system $\dot{x} = A_0 x + B_c u_c + B_d u_d$, as well as the closed-loop
  equation $\dot{x} = A x + B u$.
- The complex Laplace-domain resolvent and transfer-function equations
  $\chi_A(s) \underline{X}(s) = N(s) \underline{U}(s)$ (Eq. (5)) and
  $\underline{X}(s) = G(s) \underline{U}(s)$, bridged to `Matrix.sisoDenomPoly`,
  `Matrix.sisoNumerPoly`, `Matrix.sisoTransferFun`, and `LaplaceTransform.complexLaplace`.

## Main declarations

- `Papers.«arxiv-2211.10362».FowtLinearization`, `Papers.«arxiv-2211.10362».PitchController`
- `Papers.«arxiv-2211.10362».openLoopMatrix`, `Papers.«arxiv-2211.10362».controlInputMatrix`,
  `Papers.«arxiv-2211.10362».disturbanceInputMatrix`, `Papers.«arxiv-2211.10362».gainMatrix`,
  `Papers.«arxiv-2211.10362».closedLoopMatrix`, `Papers.«arxiv-2211.10362».combinedInputMatrix`
- `Papers.«arxiv-2211.10362».closedLoopMatrix_eq_explicit`
- `Papers.«arxiv-2211.10362».openLoopODE_iff_coupledODEs`
- `Papers.«arxiv-2211.10362».closedLoopODE_iff_feedback`
- `Papers.«arxiv-2211.10362».fowtCharPoly`, `Papers.«arxiv-2211.10362».fowtNumerMatrix`,
  `Papers.«arxiv-2211.10362».fowtTransferMatrix`
- `Papers.«arxiv-2211.10362».fowtNumerMatrix_entry_eq_sisoNumerPoly`
- `Papers.«arxiv-2211.10362».fowtTransferMatrix_entry_eq_sisoTransferFun`
- `Papers.«arxiv-2211.10362».laplace_closedLoop_charPoly_eq`
- `Papers.«arxiv-2211.10362».laplace_closedLoop_transfer_eq`
- `Papers.«arxiv-2211.10362».table1BaselinePoint_isPhysical_and_aboveRated`
-/

public section

namespace Papers.arxiv_2211_10362

open scoped Polynomial
open Matrix Set MeasureTheory LaplaceTransform

/-- Linearized mechanical, hydrodynamic, and aerodynamic operating-point parameters of the
two-DOF floating offshore wind turbine model (`main.tex:224-300`). -/
@[ext]
structure FowtLinearization where
  /-- Gearbox ratio $N_g$. -/
  Ng : ℝ
  /-- Rotor inertia $J_r$. -/
  Jr : ℝ
  /-- Total system moment of inertia about the pitch axis $J_t$. -/
  Jt : ℝ
  /-- Natural platform pitch damping coefficient $D_t$. -/
  Dt : ℝ
  /-- Platform pitch restoring stiffness $K_t$. -/
  Kt : ℝ
  /-- Rotor hub height (tower length) $h_t$. -/
  ht : ℝ
  /-- Aerodynamic torque sensitivity to relative wind $\partial \tau_a / \partial v$. -/
  dTaV : ℝ
  /-- Aerodynamic thrust sensitivity to relative wind $\partial F_a / \partial v$. -/
  dFaV : ℝ
  /-- Aerodynamic torque sensitivity to rotor speed $\partial \tau_a / \partial \omega$. -/
  dTaOmg : ℝ
  /-- Aerodynamic thrust sensitivity to rotor speed $\partial F_a / \partial \omega$. -/
  dFaOmg : ℝ
  /-- Aerodynamic torque sensitivity to blade pitch $\partial \tau_a / \partial \beta$. -/
  dTaBeta : ℝ
  /-- Aerodynamic thrust sensitivity to blade pitch $\partial F_a / \partial \beta$. -/
  dFaBeta : ℝ
  /-- Wave overturning moment sensitivity to wave speed $\partial \tau_w / \partial w$. -/
  dTaW : ℝ

/-- Physical positivity conditions for the structural and drivetrain parameters:
$N_g, J_r, J_t, K_t, h_t > 0$ and $D_t \ge 0$. -/
def FowtLinearization.IsPhysical (p : FowtLinearization) : Prop :=
  0 < p.Ng ∧ 0 < p.Jr ∧ 0 < p.Jt ∧ 0 ≤ p.Dt ∧ 0 < p.Kt ∧ 0 < p.ht

/-- Unfolding lemma for `FowtLinearization.IsPhysical`. -/
@[simp]
lemma FowtLinearization.isPhysical_iff (p : FowtLinearization) :
    p.IsPhysical ↔ 0 < p.Ng ∧ 0 < p.Jr ∧ 0 < p.Jt ∧ 0 ≤ p.Dt ∧ 0 < p.Kt ∧ 0 < p.ht := by
  rfl

/-- Above-rated fine-pitch derivative sign assumptions (`main.tex:468`, Tables 1-3):
$\partial_v \tau_a, \partial_v F_a > 0$ and
$\partial_\omega \tau_a, \partial_\omega F_a, \partial_\beta \tau_a, \partial_\beta F_a < 0$. -/
def FowtLinearization.IsAboveRated (p : FowtLinearization) : Prop :=
  0 < p.dTaV ∧ 0 < p.dFaV ∧ p.dTaOmg < 0 ∧ p.dFaOmg < 0 ∧ p.dTaBeta < 0 ∧ p.dFaBeta < 0

/-- Unfolding lemma for `FowtLinearization.IsAboveRated`. -/
@[simp]
lemma FowtLinearization.isAboveRated_iff (p : FowtLinearization) :
    p.IsAboveRated ↔
      0 < p.dTaV ∧ 0 < p.dFaV ∧ p.dTaOmg < 0 ∧ p.dFaOmg < 0 ∧ p.dTaBeta < 0 ∧ p.dFaBeta < 0 := by
  rfl

/-- Multi-SISO pitch and torque feedback controller gains (`main.tex:312-382`). -/
@[ext]
structure PitchController where
  /-- Proportional rotor-speed gain $k_P$. -/
  kP : ℝ
  /-- Integral rotor-speed gain $k_I$. -/
  kI : ℝ
  /-- Blade-pitch platform pitch-velocity compensation gain $k_\beta$. -/
  kBeta : ℝ
  /-- Generator-torque platform pitch-velocity compensation gain $k_{\tau_g}$. -/
  kTaug : ℝ

/-- Reference PI controller without platform pitch-velocity compensation
($k_\beta = k_{\tau_g} = 0$, `main.tex:935, 940`). -/
def PitchController.reference (kP kI : ℝ) : PitchController :=
  ⟨kP, kI, 0, 0⟩

/-- Field projections for `PitchController.reference`. -/
@[simp] lemma PitchController.reference_kP (kP kI : ℝ) : (reference kP kI).kP = kP := by rfl
@[simp] lemma PitchController.reference_kI (kP kI : ℝ) : (reference kP kI).kI = kI := by rfl
@[simp] lemma PitchController.reference_kBeta (kP kI : ℝ) : (reference kP kI).kBeta = 0 := by rfl
@[simp] lemma PitchController.reference_kTaug (kP kI : ℝ) : (reference kP kI).kTaug = 0 := by rfl

/-- Open-loop state matrix $A_0 \in \mathbb{R}^{4 \times 4}$ (`main.tex:281-286`) for state
$x = (\theta, \dot{\theta}, \phi, \dot{\phi})^T$. -/
noncomputable def openLoopMatrix (p : FowtLinearization) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, 1, 0, 0],
    ![0, (p.Ng / p.Jr) * p.dTaOmg, 0, -p.ht * (p.Ng / p.Jr) * p.dTaV],
    ![0, 0, 0, 1],
    ![0, (p.ht / p.Jt) * p.dFaOmg, -(p.Kt / p.Jt), -(1 / p.Jt) * (p.Dt + p.ht ^ 2 * p.dFaV)]]

/-- Definitional equation for `openLoopMatrix`. -/
lemma openLoopMatrix_def (p : FowtLinearization) :
    openLoopMatrix p =
      ![![0, 1, 0, 0],
        ![0, (p.Ng / p.Jr) * p.dTaOmg, 0, -p.ht * (p.Ng / p.Jr) * p.dTaV],
        ![0, 0, 0, 1],
        ![0, (p.ht / p.Jt) * p.dFaOmg, -(p.Kt / p.Jt),
          -(1 / p.Jt) * (p.Dt + p.ht ^ 2 * p.dFaV)]] := by
  rfl

/-- Control input matrix $B_c \in \mathbb{R}^{4 \times 2}$ (`main.tex:288-293`) for
$u_c = (\beta, \tau_g)^T$. -/
noncomputable def controlInputMatrix (p : FowtLinearization) : Matrix (Fin 4) (Fin 2) ℝ :=
  ![![0, 0],
    ![(p.Ng / p.Jr) * p.dTaBeta, -(p.Ng ^ 2 / p.Jr)],
    ![0, 0],
    ![(p.ht / p.Jt) * p.dFaBeta, 0]]

/-- Definitional equation for `controlInputMatrix`. -/
lemma controlInputMatrix_def (p : FowtLinearization) :
    controlInputMatrix p =
      ![![0, 0],
        ![(p.Ng / p.Jr) * p.dTaBeta, -(p.Ng ^ 2 / p.Jr)],
        ![0, 0],
        ![(p.ht / p.Jt) * p.dFaBeta, 0]] := by
  rfl

/-- External disturbance input matrix $B_d \in \mathbb{R}^{4 \times 2}$ (`main.tex:294-299`) for
$u_d = (v, w)^T$. -/
noncomputable def disturbanceInputMatrix (p : FowtLinearization) : Matrix (Fin 4) (Fin 2) ℝ :=
  ![![0, 0],
    ![(p.Ng / p.Jr) * p.dTaV, 0],
    ![0, 0],
    ![(p.ht / p.Jt) * p.dFaV, (1 / p.Jt) * p.dTaW]]

/-- Definitional equation for `disturbanceInputMatrix`. -/
lemma disturbanceInputMatrix_def (p : FowtLinearization) :
    disturbanceInputMatrix p =
      ![![0, 0],
        ![(p.Ng / p.Jr) * p.dTaV, 0],
        ![0, 0],
        ![(p.ht / p.Jt) * p.dFaV, (1 / p.Jt) * p.dTaW]] := by
  rfl

/-- State feedback gain matrix $K_0 \in \mathbb{R}^{2 \times 4}$ (`main.tex:378-381`). -/
def gainMatrix (K : PitchController) : Matrix (Fin 2) (Fin 4) ℝ :=
  ![![K.kI, K.kP, 0, K.kBeta],
    ![0, 0, 0, K.kTaug]]

/-- Definitional equation for `gainMatrix`. -/
lemma gainMatrix_def (K : PitchController) :
    gainMatrix K = ![![K.kI, K.kP, 0, K.kBeta], ![0, 0, 0, K.kTaug]] := by
  rfl

/-- Closed-loop state matrix $A = A_0 + B_c K_0 \in \mathbb{R}^{4 \times 4}$ (`main.tex:392`). -/
noncomputable def closedLoopMatrix (p : FowtLinearization) (K : PitchController) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  openLoopMatrix p + controlInputMatrix p * gainMatrix K

/-- Definitional equation for `closedLoopMatrix`. -/
lemma closedLoopMatrix_def (p : FowtLinearization) (K : PitchController) :
    closedLoopMatrix p K = openLoopMatrix p + controlInputMatrix p * gainMatrix K := by
  rfl

/-- Combined input matrix $B = [B_c \mid B_d] \in \mathbb{R}^{4 \times 4}$ (`main.tex:407-417`) for
$u = (\beta_{ol}, \tau_{g,ol}, v, w)^T$. -/
noncomputable def combinedInputMatrix (p : FowtLinearization) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, 0, 0, 0],
    ![(p.Ng / p.Jr) * p.dTaBeta, -(p.Ng ^ 2 / p.Jr), (p.Ng / p.Jr) * p.dTaV, 0],
    ![0, 0, 0, 0],
    ![(p.ht / p.Jt) * p.dFaBeta, 0, (p.ht / p.Jt) * p.dFaV, (1 / p.Jt) * p.dTaW]]

/-- Definitional equation for `combinedInputMatrix`. -/
lemma combinedInputMatrix_def (p : FowtLinearization) :
    combinedInputMatrix p =
      ![![0, 0, 0, 0],
        ![(p.Ng / p.Jr) * p.dTaBeta, -(p.Ng ^ 2 / p.Jr), (p.Ng / p.Jr) * p.dTaV, 0],
        ![0, 0, 0, 0],
        ![(p.ht / p.Jt) * p.dFaBeta, 0, (p.ht / p.Jt) * p.dFaV, (1 / p.Jt) * p.dTaW]] := by
  rfl

/-- Explicit closed-loop state matrix `eq4Matrix` (`main.tex:392-398`):
$A = A_0 + B_c K_0$ agrees entry-by-entry with the displayed $4 \times 4$ matrix. -/
theorem closedLoopMatrix_eq_explicit (p : FowtLinearization) (K : PitchController) :
    closedLoopMatrix p K =
      ![![0, 1, 0, 0],
        ![K.kI * (p.Ng / p.Jr) * p.dTaBeta,
          (p.Ng / p.Jr) * (p.dTaOmg + K.kP * p.dTaBeta),
          0,
          (p.Ng / p.Jr) * (-p.ht * p.dTaV + K.kBeta * p.dTaBeta - K.kTaug * p.Ng)],
        ![0, 0, 0, 1],
        ![K.kI * (p.ht / p.Jt) * p.dFaBeta,
          (p.ht / p.Jt) * (p.dFaOmg + K.kP * p.dFaBeta),
          -(p.Kt / p.Jt),
          (1 / p.Jt) * (-p.Dt - p.ht ^ 2 * p.dFaV + K.kBeta * p.ht * p.dFaBeta)]] := by
  ext i j
  rw [closedLoopMatrix_def, Matrix.add_apply, Matrix.mul_apply, openLoopMatrix_def,
    controlInputMatrix_def, gainMatrix_def]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;> ring

/-- Entry evaluation lemmas for `closedLoopMatrix`. -/
@[simp]
lemma closedLoopMatrix_0_1 (p : FowtLinearization) (K : PitchController) :
    closedLoopMatrix p K 0 1 = 1 := by
  rw [closedLoopMatrix_eq_explicit]; rfl

@[simp]
lemma closedLoopMatrix_1_0 (p : FowtLinearization) (K : PitchController) :
    closedLoopMatrix p K 1 0 = K.kI * (p.Ng / p.Jr) * p.dTaBeta := by
  rw [closedLoopMatrix_eq_explicit]; rfl

@[simp]
lemma closedLoopMatrix_1_1 (p : FowtLinearization) (K : PitchController) :
    closedLoopMatrix p K 1 1 = (p.Ng / p.Jr) * (p.dTaOmg + K.kP * p.dTaBeta) := by
  rw [closedLoopMatrix_eq_explicit]; rfl

@[simp]
lemma closedLoopMatrix_1_3 (p : FowtLinearization) (K : PitchController) :
    closedLoopMatrix p K 1 3 =
      (p.Ng / p.Jr) * (-p.ht * p.dTaV + K.kBeta * p.dTaBeta - K.kTaug * p.Ng) := by
  rw [closedLoopMatrix_eq_explicit]; rfl

@[simp]
lemma closedLoopMatrix_2_3 (p : FowtLinearization) (K : PitchController) :
    closedLoopMatrix p K 2 3 = 1 := by
  rw [closedLoopMatrix_eq_explicit]; rfl

@[simp]
lemma closedLoopMatrix_3_0 (p : FowtLinearization) (K : PitchController) :
    closedLoopMatrix p K 3 0 = K.kI * (p.ht / p.Jt) * p.dFaBeta := by
  rw [closedLoopMatrix_eq_explicit]; rfl

@[simp]
lemma closedLoopMatrix_3_1 (p : FowtLinearization) (K : PitchController) :
    closedLoopMatrix p K 3 1 = (p.ht / p.Jt) * (p.dFaOmg + K.kP * p.dFaBeta) := by
  rw [closedLoopMatrix_eq_explicit]; rfl

@[simp]
lemma closedLoopMatrix_3_2 (p : FowtLinearization) (K : PitchController) :
    closedLoopMatrix p K 3 2 = -(p.Kt / p.Jt) := by
  rw [closedLoopMatrix_eq_explicit]; rfl

@[simp]
lemma closedLoopMatrix_3_3 (p : FowtLinearization) (K : PitchController) :
    closedLoopMatrix p K 3 3 =
      (1 / p.Jt) * (-p.Dt - p.ht ^ 2 * p.dFaV + K.kBeta * p.ht * p.dFaBeta) := by
  rw [closedLoopMatrix_eq_explicit]; rfl

/-- Exact equivalence between the 4D open-loop state-space equation
$\dot{x} = A_0 x + B_c u_c + B_d u_d$ (Eq. (3), `main.tex:276`) and the coupled linearized
second-order equations Eqs. (1') and (2') (`main.tex:262-273`) with $v_r = v - h_t \dot{\phi}$. -/
theorem openLoopODE_iff_coupledODEs (p : FowtLinearization) (hJt : p.Jt ≠ 0)
    (x x' : Fin 4 → ℝ) (u_c u_d : Fin 2 → ℝ) :
    x' = (openLoopMatrix p).mulVec x + (controlInputMatrix p).mulVec u_c +
        (disturbanceInputMatrix p).mulVec u_d ↔
      x' 0 = x 1 ∧
      x' 1 = (p.Ng / p.Jr) *
        (p.dTaOmg * x 1 + p.dTaV * (u_d 0 - p.ht * x 3) + p.dTaBeta * u_c 0 - p.Ng * u_c 1) ∧
      x' 2 = x 3 ∧
      p.Jt * x' 3 + p.Dt * x 3 + p.Kt * x 2 =
        p.ht * (p.dFaOmg * x 1 + p.dFaV * (u_d 0 - p.ht * x 3) + p.dFaBeta * u_c 0) +
          p.dTaW * u_d 1 := by
  rw [openLoopMatrix_def, controlInputMatrix_def, disturbanceInputMatrix_def]
  constructor
  · intro h
    have h0 : x' 0 = x 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] using congr_fun h 0
    have h1 : x' 1 = p.Ng / p.Jr * p.dTaOmg * x 1 + -p.ht * (p.Ng / p.Jr) * p.dTaV * x 3 +
        (p.Ng / p.Jr * p.dTaBeta * u_c 0 + -(p.Ng ^ 2 / p.Jr) * u_c 1) +
        p.Ng / p.Jr * p.dTaV * u_d 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] using congr_fun h 1
    have h2 : x' 2 = x 3 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] using congr_fun h 2
    have h3 : x' 3 = p.ht / p.Jt * p.dFaOmg * x 1 + -(p.Kt / p.Jt) * x 2 +
        -(1 / p.Jt) * (p.Dt + p.ht ^ 2 * p.dFaV) * x 3 + p.ht / p.Jt * p.dFaBeta * u_c 0 +
        (p.ht / p.Jt * p.dFaV * u_d 0 + 1 / p.Jt * p.dTaW * u_d 1) := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] using congr_fun h 3
    refine ⟨h0, by rw [h1]; ring, h2, ?_⟩
    rw [h3]
    field_simp [hJt]
    ring
  · rintro ⟨h0, h1, h2, h3⟩
    funext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, h0]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, h1]
      ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, h2]
    · suffices h3' : x' 3 = p.ht / p.Jt * p.dFaOmg * x 1 + -(p.Kt / p.Jt) * x 2 +
          -(1 / p.Jt) * (p.Dt + p.ht ^ 2 * p.dFaV) * x 3 + p.ht / p.Jt * p.dFaBeta * u_c 0 +
          (p.ht / p.Jt * p.dFaV * u_d 0 + 1 / p.Jt * p.dTaW * u_d 1) by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] using h3'
      apply mul_left_cancel₀ hJt
      have hsub : p.Jt * x' 3 =
          p.ht * (p.dFaOmg * x 1 + p.dFaV * (u_d 0 - p.ht * x 3) + p.dFaBeta * u_c 0) +
            p.dTaW * u_d 1 - p.Dt * x 3 - p.Kt * x 2 := by linarith
      rw [hsub]
      field_simp [hJt]
      ring

/-- Closed-loop state-space substitution (`main.tex:376-388`, Eq. (4)):
substituting $u_c = K_0 x + u_{c,ol}$ into Eq. (3) yields $\dot{x} = A x + B u$
with $u = (\beta_{ol}, \tau_{g,ol}, v, w)^T$. -/
theorem closedLoopODE_iff_feedback (p : FowtLinearization) (K : PitchController)
    (x u_col : Fin 4 → ℝ) (huc : Fin 2 → ℝ) (hud : Fin 2 → ℝ)
    (hu : ∀ i : Fin 4, u_col i = match i with
      | 0 => huc 0
      | 1 => huc 1
      | 2 => hud 0
      | 3 => hud 1) :
    (openLoopMatrix p).mulVec x +
        (controlInputMatrix p).mulVec ((gainMatrix K).mulVec x + huc) +
        (disturbanceInputMatrix p).mulVec hud =
      (closedLoopMatrix p K).mulVec x + (combinedInputMatrix p).mulVec u_col := by
  rw [closedLoopMatrix_def, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  funext i
  have hB : ((controlInputMatrix p).mulVec huc + (disturbanceInputMatrix p).mulVec hud) i =
      (combinedInputMatrix p).mulVec u_col i := by
    rw [controlInputMatrix_def, disturbanceInputMatrix_def, combinedInputMatrix_def]
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, hu 0, hu 1, hu 2, hu 3]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, hu 0, hu 1, hu 2, hu 3]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, hu 0, hu 1, hu 2, hu 3]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, hu 0, hu 1, hu 2, hu 3]
      ring
  simp only [Pi.add_apply] at hB ⊢
  linarith

/-- Characteristic polynomial $\chi_A(s) = \det(s I - A) \in \mathbb{R}[X]$ (`main.tex:422`),
defined via the canonical `Matrix.sisoDenomPoly` carrier. -/
noncomputable def fowtCharPoly (p : FowtLinearization) (K : PitchController) : ℝ[X] :=
  Matrix.sisoDenomPoly (closedLoopMatrix p K)

/-- Definitional equation for `fowtCharPoly`. -/
lemma fowtCharPoly_def (p : FowtLinearization) (K : PitchController) :
    fowtCharPoly p K = Matrix.sisoDenomPoly (closedLoopMatrix p K) := by
  rfl

/-- Evaluation of `fowtCharPoly` at $s \in \mathbb{R}$. -/
@[simp]
lemma fowtCharPoly_eval (p : FowtLinearization) (K : PitchController) (s : ℝ) :
    (fowtCharPoly p K).eval s =
      (s • (1 : Matrix (Fin 4) (Fin 4) ℝ) - closedLoopMatrix p K).det := by
  rw [fowtCharPoly_def, Matrix.sisoDenomPoly_eval]

/-- Evaluation of the complexified `fowtCharPoly` at $s \in \mathbb{C}$. -/
@[simp]
lemma fowtCharPoly_map_eval (p : FowtLinearization) (K : PitchController) (s : ℂ) :
    ((fowtCharPoly p K).map Complex.ofRealHom).eval s =
      (s • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (closedLoopMatrix p K).map Complex.ofRealHom).det := by
  rw [fowtCharPoly_def, ← Matrix.sisoDenomPoly_map, Matrix.sisoDenomPoly_eval]

/-- Numerator matrix $N(s) = \mathrm{adj}(s I - A) B \in \mathbb{C}^{4 \times 4}$
(`main.tex:422`, where $\mathrm{Com}(sI - A)^T = \mathrm{adj}(sI - A)$). -/
noncomputable def fowtNumerMatrix (p : FowtLinearization) (K : PitchController) (s : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (s • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (closedLoopMatrix p K).map Complex.ofRealHom).adjugate *
    (combinedInputMatrix p).map Complex.ofRealHom

/-- Definitional equation for `fowtNumerMatrix`. -/
lemma fowtNumerMatrix_def (p : FowtLinearization) (K : PitchController) (s : ℂ) :
    fowtNumerMatrix p K s =
      (s • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (closedLoopMatrix p K).map Complex.ofRealHom).adjugate *
        (combinedInputMatrix p).map Complex.ofRealHom := by
  rfl

/-- Transfer function matrix $G(s) = (s I - A)^{-1} B \in \mathbb{C}^{4 \times 4}$
(`main.tex:422`). -/
noncomputable def fowtTransferMatrix (p : FowtLinearization) (K : PitchController) (s : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (s • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (closedLoopMatrix p K).map Complex.ofRealHom)⁻¹ *
    (combinedInputMatrix p).map Complex.ofRealHom

/-- Definitional equation for `fowtTransferMatrix`. -/
lemma fowtTransferMatrix_def (p : FowtLinearization) (K : PitchController) (s : ℂ) :
    fowtTransferMatrix p K s =
      (s • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (closedLoopMatrix p K).map Complex.ofRealHom)⁻¹ *
        (combinedInputMatrix p).map Complex.ofRealHom := by
  rfl

/-- Each entry $(i, j)$ of `fowtNumerMatrix p K s` coincides with the evaluation of the canonical
SISO numerator polynomial `Matrix.sisoNumerPoly` for input column $j$ and output coordinate $i$. -/
theorem fowtNumerMatrix_entry_eq_sisoNumerPoly (p : FowtLinearization) (K : PitchController)
    (i j : Fin 4) (s : ℂ) :
    fowtNumerMatrix p K s i j =
      ((Matrix.sisoNumerPoly (closedLoopMatrix p K) (fun k ↦ combinedInputMatrix p k j)
        (Pi.single i 1)).map Complex.ofRealHom).eval s := by
  have hmap :
      (Matrix.sisoNumerPoly (closedLoopMatrix p K) (fun k ↦ combinedInputMatrix p k j)
          (Pi.single i 1)).map Complex.ofRealHom =
        Matrix.sisoNumerPoly ((closedLoopMatrix p K).map Complex.ofRealHom)
          (Complex.ofRealHom ∘ fun k ↦ combinedInputMatrix p k j)
          (Complex.ofRealHom ∘ Pi.single i (1 : ℝ)) := by
    rw [Matrix.sisoNumerPoly_map]
  rw [hmap, Matrix.sisoNumerPoly_eval, fowtNumerMatrix_def]
  have hsingle : (Complex.ofRealHom ∘ Pi.single i (1 : ℝ)) = Pi.single i (1 : ℂ) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  rw [hsingle, single_dotProduct, one_mul, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rfl

/-- Each entry $(i, j)$ of `fowtTransferMatrix p K s` coincides with the canonical SISO transfer
function `Matrix.sisoTransferFun` for input column $j$ and output coordinate $i$. -/
theorem fowtTransferMatrix_entry_eq_sisoTransferFun (p : FowtLinearization) (K : PitchController)
    (i j : Fin 4) (s : ℂ) :
    fowtTransferMatrix p K s i j =
      Matrix.sisoTransferFun ((closedLoopMatrix p K).map Complex.ofRealHom)
        (fun k ↦ (combinedInputMatrix p k j : ℂ)) (Pi.single i 1) s := by
  rw [fowtTransferMatrix_def, Matrix.sisoTransferFun_def, single_dotProduct, one_mul,
    Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rfl

/-- Rational representation $G(s) = \frac{1}{\chi_A(s)} N(s)$ (`main.tex:422`) whenever
$\chi_A(s) \ne 0$. -/
theorem fowtTransferMatrix_eq_inv_charPoly_smul_numerMatrix (p : FowtLinearization)
    (K : PitchController) {s : ℂ}
    (hs : ((fowtCharPoly p K).map Complex.ofRealHom).eval s ≠ 0) :
    fowtTransferMatrix p K s =
      (((fowtCharPoly p K).map Complex.ofRealHom).eval s)⁻¹ • fowtNumerMatrix p K s := by
  have hdet : (s • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
      (closedLoopMatrix p K).map Complex.ofRealHom).det ≠ 0 := by
    simpa [fowtCharPoly_map_eval] using hs
  rw [fowtTransferMatrix_def, fowtNumerMatrix_def, fowtCharPoly_map_eval]
  set M := s • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (closedLoopMatrix p K).map Complex.ofRealHom
  set B := (combinedInputMatrix p).map Complex.ofRealHom
  have hmul : M.det • (M⁻¹ * B) = M.adjugate * B := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, smul_smul,
      mul_inv_cancel₀ hdet, one_smul]
  rw [← hmul, smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-- Laplace-domain resolvent equation $(sI - A) \underline{X}(s) = B \underline{U}(s)$
(`main.tex:403-404`) for a zero-initial-condition trajectory solving $\dot{x} = Ax + Bu$. -/
theorem laplace_closedLoop_resolvent_eq (p : FowtLinearization) (K : PitchController)
    {x x' u : ℝ → Fin 4 → ℝ} {s : ℂ}
    (hcont : ∀ i, ContinuousOn (fun t ↦ (x t i : ℂ)) (Ici 0))
    (hderiv : ∀ i, ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun τ ↦ (x τ i : ℂ)) (x' t i : ℂ) t)
    (hzero : ∀ i, x 0 i = 0)
    (hx_int : ∀ i, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (x t i : ℂ)) (Ioi 0))
    (hx'_int : ∀ i, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (x' t i : ℂ)) (Ioi 0))
    (hu_int : ∀ j, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (u t j : ℂ)) (Ioi 0))
    (hode : ∀ t ∈ Ioi (0 : ℝ),
      x' t = (closedLoopMatrix p K).mulVec (x t) + (combinedInputMatrix p).mulVec (u t)) :
    (s • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (closedLoopMatrix p K).map Complex.ofRealHom).mulVec
        (fun i ↦ complexLaplace (fun t ↦ (x t i : ℂ)) s) =
      ((combinedInputMatrix p).map Complex.ofRealHom).mulVec
        (fun j ↦ complexLaplace (fun t ↦ (u t j : ℂ)) s) := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  funext i
  have hLderiv :
      complexLaplace (fun t ↦ (x' t i : ℂ)) s =
        s * complexLaplace (fun t ↦ (x t i : ℂ)) s := by
    have h := complexLaplace_deriv_eq (hcont i) (hderiv i) (hx_int i) (hx'_int i)
    rw [hzero i, Complex.ofReal_zero, sub_zero] at h
    exact h
  have hAx_term : ∀ j : Fin 4,
      IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-s * t) * ((closedLoopMatrix p K i j : ℂ) * (x t j : ℂ)))
        (Ioi 0) := fun j ↦ by
    have hEq :
        (fun t : ℝ ↦ Complex.exp (-s * t) * ((closedLoopMatrix p K i j : ℂ) * (x t j : ℂ))) =
        (fun t : ℝ ↦ (closedLoopMatrix p K i j : ℂ) * (Complex.exp (-s * t) * (x t j : ℂ))) := by
      funext t; ring
    rw [hEq]
    exact (hx_int j).const_mul _
  have hBu_term : ∀ j : Fin 4,
      IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-s * t) * ((combinedInputMatrix p i j : ℂ) * (u t j : ℂ)))
        (Ioi 0) := fun j ↦ by
    have hEq :
        (fun t : ℝ ↦ Complex.exp (-s * t) * ((combinedInputMatrix p i j : ℂ) * (u t j : ℂ))) =
        (fun t : ℝ ↦ (combinedInputMatrix p i j : ℂ) * (Complex.exp (-s * t) * (u t j : ℂ))) := by
      funext t; ring
    rw [hEq]
    exact (hu_int j).const_mul _
  have hsumA :
      complexLaplace
        (fun t ↦ ∑ j : Fin 4, (closedLoopMatrix p K i j : ℂ) * (x t j : ℂ)) s =
        ∑ j : Fin 4, (closedLoopMatrix p K i j : ℂ) *
          complexLaplace (fun t ↦ (x t j : ℂ)) s := by
    rw [complexLaplace_sum Finset.univ
      (fun j t ↦ (closedLoopMatrix p K i j : ℂ) * (x t j : ℂ)) (fun j _ ↦ hAx_term j)]
    refine Finset.sum_congr rfl fun j _ ↦ complexLaplace_const_mul _ _ _
  have hsumB :
      complexLaplace
        (fun t ↦ ∑ j : Fin 4, (combinedInputMatrix p i j : ℂ) * (u t j : ℂ)) s =
        ∑ j : Fin 4, (combinedInputMatrix p i j : ℂ) *
          complexLaplace (fun t ↦ (u t j : ℂ)) s := by
    rw [complexLaplace_sum Finset.univ
      (fun j t ↦ (combinedInputMatrix p i j : ℂ) * (u t j : ℂ)) (fun j _ ↦ hBu_term j)]
    refine Finset.sum_congr rfl fun j _ ↦ complexLaplace_const_mul _ _ _
  have hIntA :
      IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-s * t) *
          ∑ j : Fin 4, (closedLoopMatrix p K i j : ℂ) * (x t j : ℂ)) (Ioi 0) := by
    have hEq :
        (fun t : ℝ ↦ Complex.exp (-s * t) *
          ∑ j : Fin 4, (closedLoopMatrix p K i j : ℂ) * (x t j : ℂ)) =
        (fun t : ℝ ↦
          Complex.exp (-s * t) * ((closedLoopMatrix p K i 0 : ℂ) * (x t 0 : ℂ)) +
          Complex.exp (-s * t) * ((closedLoopMatrix p K i 1 : ℂ) * (x t 1 : ℂ)) +
          Complex.exp (-s * t) * ((closedLoopMatrix p K i 2 : ℂ) * (x t 2 : ℂ)) +
          Complex.exp (-s * t) * ((closedLoopMatrix p K i 3 : ℂ) * (x t 3 : ℂ))) := by
      funext t; simp only [Fin.sum_univ_four]; ring
    rw [hEq]
    exact (((hAx_term 0).add (hAx_term 1)).add (hAx_term 2)).add (hAx_term 3)
  have hIntB :
      IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-s * t) *
          ∑ j : Fin 4, (combinedInputMatrix p i j : ℂ) * (u t j : ℂ)) (Ioi 0) := by
    have hEq :
        (fun t : ℝ ↦ Complex.exp (-s * t) *
          ∑ j : Fin 4, (combinedInputMatrix p i j : ℂ) * (u t j : ℂ)) =
        (fun t : ℝ ↦
          Complex.exp (-s * t) * ((combinedInputMatrix p i 0 : ℂ) * (u t 0 : ℂ)) +
          Complex.exp (-s * t) * ((combinedInputMatrix p i 1 : ℂ) * (u t 1 : ℂ)) +
          Complex.exp (-s * t) * ((combinedInputMatrix p i 2 : ℂ) * (u t 2 : ℂ)) +
          Complex.exp (-s * t) * ((combinedInputMatrix p i 3 : ℂ) * (u t 3 : ℂ))) := by
      funext t; simp only [Fin.sum_univ_four]; ring
    rw [hEq]
    exact (((hBu_term 0).add (hBu_term 1)).add (hBu_term 2)).add (hBu_term 3)
  have hLode :
      complexLaplace (fun t ↦ (x' t i : ℂ)) s =
        (∑ j : Fin 4, (closedLoopMatrix p K i j : ℂ) *
            complexLaplace (fun t ↦ (x t j : ℂ)) s) +
          (∑ j : Fin 4, (combinedInputMatrix p i j : ℂ) *
            complexLaplace (fun t ↦ (u t j : ℂ)) s) := by
    have hcongr :
        complexLaplace (fun t ↦ (x' t i : ℂ)) s =
          complexLaplace
            ((fun t ↦ ∑ j : Fin 4, (closedLoopMatrix p K i j : ℂ) * (x t j : ℂ)) +
             (fun t ↦ ∑ j : Fin 4, (combinedInputMatrix p i j : ℂ) * (u t j : ℂ))) s := by
      refine complexLaplace_congr_Ioi fun t ht ↦ ?_
      have hti := congr_fun (hode t ht) i
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at hti ⊢
      push_cast [hti]
      rfl
    rw [hcongr, complexLaplace_add hIntA hIntB, hsumA, hsumB]
  rw [hLderiv] at hLode
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.map_apply]
  exact sub_eq_iff_eq_add'.mpr hLode

/-- Laplace-domain polynomial equation $\chi_A(s) \underline{X}(s) = N(s) \underline{U}(s)$
(Eq. (5), `main.tex:427`) derived directly from the closed-loop ODE. -/
theorem laplace_closedLoop_charPoly_eq (p : FowtLinearization) (K : PitchController)
    {x x' u : ℝ → Fin 4 → ℝ} {s : ℂ}
    (hcont : ∀ i, ContinuousOn (fun t ↦ (x t i : ℂ)) (Ici 0))
    (hderiv : ∀ i, ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun τ ↦ (x τ i : ℂ)) (x' t i : ℂ) t)
    (hzero : ∀ i, x 0 i = 0)
    (hx_int : ∀ i, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (x t i : ℂ)) (Ioi 0))
    (hx'_int : ∀ i, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (x' t i : ℂ)) (Ioi 0))
    (hu_int : ∀ j, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (u t j : ℂ)) (Ioi 0))
    (hode : ∀ t ∈ Ioi (0 : ℝ),
      x' t = (closedLoopMatrix p K).mulVec (x t) + (combinedInputMatrix p).mulVec (u t)) :
    ((fowtCharPoly p K).map Complex.ofRealHom).eval s •
        (fun i ↦ complexLaplace (fun t ↦ (x t i : ℂ)) s) =
      (fowtNumerMatrix p K s).mulVec
        (fun j ↦ complexLaplace (fun t ↦ (u t j : ℂ)) s) := by
  have hres := laplace_closedLoop_resolvent_eq p K hcont hderiv hzero hx_int hx'_int hu_int hode
  set M := s • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (closedLoopMatrix p K).map Complex.ofRealHom
  have hadj := congr_arg M.adjugate.mulVec hres
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec] at hadj
  simpa [fowtCharPoly_map_eval, fowtNumerMatrix_def, M] using hadj

/-- Laplace-domain transfer equation $\underline{X}(s) = G(s) \underline{U}(s)$
(`main.tex:404`) whenever $\chi_A(s) \ne 0$. -/
theorem laplace_closedLoop_transfer_eq (p : FowtLinearization) (K : PitchController)
    {x x' u : ℝ → Fin 4 → ℝ} {s : ℂ}
    (hs : ((fowtCharPoly p K).map Complex.ofRealHom).eval s ≠ 0)
    (hcont : ∀ i, ContinuousOn (fun t ↦ (x t i : ℂ)) (Ici 0))
    (hderiv : ∀ i, ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun τ ↦ (x τ i : ℂ)) (x' t i : ℂ) t)
    (hzero : ∀ i, x 0 i = 0)
    (hx_int : ∀ i, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (x t i : ℂ)) (Ioi 0))
    (hx'_int : ∀ i, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (x' t i : ℂ)) (Ioi 0))
    (hu_int : ∀ j, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (u t j : ℂ)) (Ioi 0))
    (hode : ∀ t ∈ Ioi (0 : ℝ),
      x' t = (closedLoopMatrix p K).mulVec (x t) + (combinedInputMatrix p).mulVec (u t)) :
    (fun i ↦ complexLaplace (fun t ↦ (x t i : ℂ)) s) =
      (fowtTransferMatrix p K s).mulVec
        (fun j ↦ complexLaplace (fun t ↦ (u t j : ℂ)) s) := by
  have hchar := laplace_closedLoop_charPoly_eq p K hcont hderiv hzero hx_int hx'_int hu_int hode
  rw [fowtTransferMatrix_eq_inv_charPoly_smul_numerMatrix p K hs, Matrix.smul_mulVec, ← hchar,
    smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- Concrete physical above-rated operating point using the Table 1 baseline column
(`main.tex:503-513`, `tab:nmpz1`, column 1) with IEA 15 MW / UMaine-scale positive structural
parameters ($N_g = 1$, $J_r = 3.1 \times 10^5$, $J_t = 3.0 \times 10^7$, $D_t = 10^5$,
$K_t = 1.45 \times 10^6$, $h_t = 150$, in consistent kN/m/s units). -/
def table1BaselinePoint : FowtLinearization where
  Ng := 1
  Jr := 310000
  Jt := 30000000
  Dt := 100000
  Kt := 1450000
  ht := 150
  dTaV := 2980.9
  dFaV := 354.8
  dTaOmg := -58597.1
  dFaOmg := -5658.0
  dTaBeta := -152347.8
  dFaBeta := -16052.2
  dTaW := 1000

/-- Definitional equation for `table1BaselinePoint`. -/
lemma table1BaselinePoint_def :
    table1BaselinePoint =
      ⟨1, 310000, 30000000, 100000, 1450000, 150,
        2980.9, 354.8, -58597.1, -5658.0, -152347.8, -16052.2, 1000⟩ := by
  rfl

/-- Non-vacuity witness: `table1BaselinePoint` jointly satisfies `IsPhysical` and
`IsAboveRated`. -/
theorem table1BaselinePoint_isPhysical_and_aboveRated :
    table1BaselinePoint.IsPhysical ∧ table1BaselinePoint.IsAboveRated := by
  simp only [FowtLinearization.isPhysical_iff, FowtLinearization.isAboveRated_iff,
    table1BaselinePoint]
  norm_num

end Papers.arxiv_2211_10362
