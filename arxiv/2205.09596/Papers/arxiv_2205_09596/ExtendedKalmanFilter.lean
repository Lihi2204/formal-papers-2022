module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongliang Jing, Yongzhao Li, Andrew W.
   Eckford, "An Extended Kalman Filter for Distance Estimation and Power Control in Mobile
   Molecular Communication", arXiv:2205.09596 (v1), https://arxiv.org/abs/2205.09596. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Extended Kalman Filter for 3D Mobile Molecular Communication Distance Prediction

Formalization of Section IV of Jing, Li, and Eckford (`arXiv:2205.09596v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- 3D receiver position state space `Fin 3 → ℝ`, longitudinal projection $\mathcal{F} = [1, 0, 0]$,
  and nonlinear Poiseuille-drift state transition function $f(L)$ (Eqs. 14–18).
- Exact Jacobian matrix $F(L) = Df(L)$ (Eq. 19), unit determinant $\det F(L) = 1$, invertibility,
  and exact Fréchet differentiability `HasFDerivAt` of $f$.
- EKF covariance predict, Kalman gain, and measurement-update recursions with $H = G = I_3$
  initialized at $\tilde{P}(0|0) = Q$ (Eqs. 21–23), preserving strict positive definiteness and
  invertibility of $\tilde{P}(k+1|k) + R$ at every step via `KalmanRecursion`.
- EKF state predict and update recursions under physical feedback (Eq. 16) and update-only mode
  (Eq. 27), predicted longitudinal distance $d_{px}^k$ (Eq. 26), and sample mean absolute error
  (Eq. 28).
- Exact per-slot multiplication (`156`) and addition (`123`) operation counts from Table I.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2205_09596

section NonlinearStateTransition

/-- Longitudinal coordinate projection $\mathcal{F} L = L_x$ onto the $x$-axis (Eq. 26). -/
def longitudinalProj (L : Fin 3 → ℝ) : ℝ := L 0
/-- Definitional unfolding of `longitudinalProj`. -/
lemma longitudinalProj_def (L : Fin 3 → ℝ) : longitudinalProj L = L 0 := rfl
/-- Evaluation of `longitudinalProj L` at coordinate `0`. -/
@[simp] lemma longitudinalProj_apply (L : Fin 3 → ℝ) : longitudinalProj L = L 0 := rfl
/-- Additivity of `longitudinalProj`. -/
lemma longitudinalProj_add (L₁ L₂ : Fin 3 → ℝ) :
    longitudinalProj (L₁ + L₂) = longitudinalProj L₁ + longitudinalProj L₂ := rfl
/-- Linearity of `longitudinalProj` under subtraction. -/
lemma longitudinalProj_sub (L₁ L₂ : Fin 3 → ℝ) :
    longitudinalProj (L₁ - L₂) = longitudinalProj L₁ - longitudinalProj L₂ := rfl

/-- Nonlinear 3D state transition function $f(L)$ of the mobile receiver in Hagen–Poiseuille
flow (Eq. 18, `\label{eqn:f}`). -/
noncomputable def ekfStateTransition (μ κ R_v T : ℝ) (L : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ if i = 0 then L 0 + (κ * T / (4 * μ)) * (R_v ^ 2 - (L 1) ^ 2 - (L 2) ^ 2) else L i
/-- Definitional unfolding of `ekfStateTransition`. -/
lemma ekfStateTransition_def (μ κ R_v T : ℝ) (L : Fin 3 → ℝ) :
    ekfStateTransition μ κ R_v T L = fun i ↦
      if i = 0 then L 0 + (κ * T / (4 * μ)) * (R_v ^ 2 - (L 1) ^ 2 - (L 2) ^ 2) else L i := rfl
/-- Longitudinal ($x$) coordinate of `ekfStateTransition`. -/
@[simp] lemma ekfStateTransition_zero (μ κ R_v T : ℝ) (L : Fin 3 → ℝ) :
    ekfStateTransition μ κ R_v T L 0 =
      L 0 + (κ * T / (4 * μ)) * (R_v ^ 2 - (L 1) ^ 2 - (L 2) ^ 2) := rfl
/-- First transverse ($y$) coordinate of `ekfStateTransition`. -/
@[simp] lemma ekfStateTransition_one (μ κ R_v T : ℝ) (L : Fin 3 → ℝ) :
    ekfStateTransition μ κ R_v T L 1 = L 1 := rfl
/-- Second transverse ($z$) coordinate of `ekfStateTransition`. -/
@[simp] lemma ekfStateTransition_two (μ κ R_v T : ℝ) (L : Fin 3 → ℝ) :
    ekfStateTransition μ κ R_v T L 2 = L 2 := rfl

/-- On the channel centerline ($Y = Z = 0$), `ekfStateTransition` advances $X$ by the peak
Poiseuille displacement $\frac{\kappa T}{4\mu} R_v^2$ and fixes the transverse coordinates. -/
theorem ekfStateTransition_centerline (μ κ R_v T X : ℝ) :
    ekfStateTransition μ κ R_v T ![X, 0, 0] = ![X + (κ * T / (4 * μ)) * R_v ^ 2, 0, 0] := by
  ext i
  fin_cases i <;> simp

/-- Discrete-time true receiver position trajectory $L_{rx}^k = f(L_{rx}^{k-1}) + w(k)$ driven by
process-noise sequence $w$ (Eq. 15, `\label{eqn:motion-model-4}`). -/
noncomputable def ekfTrueStateSeq (μ κ R_v T : ℝ) (L₀ : Fin 3 → ℝ) (w : ℕ → Fin 3 → ℝ) :
    ℕ → Fin 3 → ℝ
  | 0 => L₀
  | k + 1 => ekfStateTransition μ κ R_v T (ekfTrueStateSeq μ κ R_v T L₀ w k) + w (k + 1)
/-- Initial true receiver position at $k = 0$. -/
@[simp] lemma ekfTrueStateSeq_zero (μ κ R_v T : ℝ) (L₀ : Fin 3 → ℝ) (w : ℕ → Fin 3 → ℝ) :
    ekfTrueStateSeq μ κ R_v T L₀ w 0 = L₀ := rfl
/-- Recursive step $L_{rx}^{k+1} = f(L_{rx}^k) + w(k+1)$ of `ekfTrueStateSeq`. -/
@[simp] lemma ekfTrueStateSeq_succ (μ κ R_v T : ℝ) (L₀ : Fin 3 → ℝ) (w : ℕ → Fin 3 → ℝ)
    (k : ℕ) : ekfTrueStateSeq μ κ R_v T L₀ w (k + 1) =
      ekfStateTransition μ κ R_v T (ekfTrueStateSeq μ κ R_v T L₀ w k) + w (k + 1) := rfl

end NonlinearStateTransition

section JacobianAndFrechetDerivative

/-- Jacobian matrix $F(L) = Df(L) \in \mathbb{R}^{3 \times 3}$ of `ekfStateTransition` at state
$L = [X, Y, Z]^\top$ (Eq. 19). -/
noncomputable def ekfJacobian (μ κ T : ℝ) (L : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => -(κ * T / (2 * μ)) * L 1
    | 0, 2 => -(κ * T / (2 * μ)) * L 2
    | 1, 1 => 1
    | 2, 2 => 1
    | _, _ => 0
/-- Definitional unfolding of `ekfJacobian`. -/
lemma ekfJacobian_def (μ κ T : ℝ) (L : Fin 3 → ℝ) :
    ekfJacobian μ κ T L = Matrix.of fun
      | 0, 0 => 1
      | 0, 1 => -(κ * T / (2 * μ)) * L 1
      | 0, 2 => -(κ * T / (2 * μ)) * L 2
      | 1, 1 => 1
      | 2, 2 => 1
      | _, _ => 0 := rfl
/-- Entry `(0, 0)` of `ekfJacobian`. -/
@[simp] lemma ekfJacobian_zero_zero (μ κ T : ℝ) (L : Fin 3 → ℝ) :
    ekfJacobian μ κ T L 0 0 = 1 := rfl
/-- Entry `(0, 1)` of `ekfJacobian`. -/
@[simp] lemma ekfJacobian_zero_one (μ κ T : ℝ) (L : Fin 3 → ℝ) :
    ekfJacobian μ κ T L 0 1 = -(κ * T / (2 * μ)) * L 1 := rfl
/-- Entry `(0, 2)` of `ekfJacobian`. -/
@[simp] lemma ekfJacobian_zero_two (μ κ T : ℝ) (L : Fin 3 → ℝ) :
    ekfJacobian μ κ T L 0 2 = -(κ * T / (2 * μ)) * L 2 := rfl
/-- Entry `(1, 0)` of `ekfJacobian`. -/
@[simp] lemma ekfJacobian_one_zero (μ κ T : ℝ) (L : Fin 3 → ℝ) :
    ekfJacobian μ κ T L 1 0 = 0 := rfl
/-- Entry `(1, 1)` of `ekfJacobian`. -/
@[simp] lemma ekfJacobian_one_one (μ κ T : ℝ) (L : Fin 3 → ℝ) :
    ekfJacobian μ κ T L 1 1 = 1 := rfl
/-- Entry `(1, 2)` of `ekfJacobian`. -/
@[simp] lemma ekfJacobian_one_two (μ κ T : ℝ) (L : Fin 3 → ℝ) :
    ekfJacobian μ κ T L 1 2 = 0 := rfl
/-- Entry `(2, 0)` of `ekfJacobian`. -/
@[simp] lemma ekfJacobian_two_zero (μ κ T : ℝ) (L : Fin 3 → ℝ) :
    ekfJacobian μ κ T L 2 0 = 0 := rfl
/-- Entry `(2, 1)` of `ekfJacobian`. -/
@[simp] lemma ekfJacobian_two_one (μ κ T : ℝ) (L : Fin 3 → ℝ) :
    ekfJacobian μ κ T L 2 1 = 0 := rfl
/-- Entry `(2, 2)` of `ekfJacobian`. -/
@[simp] lemma ekfJacobian_two_two (μ κ T : ℝ) (L : Fin 3 → ℝ) :
    ekfJacobian μ κ T L 2 2 = 1 := rfl

/-- The EKF Jacobian `ekfJacobian μ κ T L` is upper unitriangular and therefore has determinant
identically equal to `1` for all parameters and states. -/
theorem ekfJacobian_det (μ κ T : ℝ) (L : Fin 3 → ℝ) :
    (ekfJacobian μ κ T L).det = 1 := by
  rw [Matrix.det_fin_three]
  simp

/-- The EKF Jacobian `ekfJacobian μ κ T L` is always nonsingular (`IsUnit`). -/
theorem isUnit_ekfJacobian (μ κ T : ℝ) (L : Fin 3 → ℝ) :
    IsUnit (ekfJacobian μ κ T L) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [ekfJacobian_det]; exact isUnit_one)

private lemma hasFDerivAt_ekfStateTransition_coord_zero (μ κ R_v T : ℝ) (L : Fin 3 → ℝ) :
    HasFDerivAt (fun x : Fin 3 → ℝ ↦ ekfStateTransition μ κ R_v T x 0)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3) ∘L
        (Matrix.toLin' (ekfJacobian μ κ T L)).toContinuousLinearMap) L := by
  have hx0 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 0)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)) L := hasFDerivAt_apply (0 : Fin 3) L
  have hx1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 1)
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)) L := hasFDerivAt_apply (1 : Fin 3) L
  have hx2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 2)
      (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) L := hasFDerivAt_apply (2 : Fin 3) L
  have hsq1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ (x 1) ^ 2)
      (L 1 • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) +
        L 1 • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)) L := by
    simpa only [sq] using hx1.fun_mul hx1
  have hsq2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ (x 2) ^ 2)
      (L 2 • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3) +
        L 2 • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) L := by
    simpa only [sq] using hx2.fun_mul hx2
  have hquad : HasFDerivAt
      (fun x : Fin 3 → ℝ ↦ x 0 + (κ * T / (4 * μ)) * (R_v ^ 2 - (x 1) ^ 2 - (x 2) ^ 2))
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3) +
        (κ * T / (4 * μ)) • ((0 - (L 1 • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) +
          L 1 • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3))) -
          (L 2 • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3) +
          L 2 • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)))) L :=
    hx0.add (((hasFDerivAt_const (R_v ^ 2) L).sub hsq1).sub hsq2 |>.const_mul (κ * T / (4 * μ)))
  simp only [ekfStateTransition_zero]
  convert hquad using 1
  ext v
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Exact Fréchet differentiability of the nonlinear 3D state transition function
`ekfStateTransition μ κ R_v T` with derivative given by `ekfJacobian μ κ T L` (Eq. 19). -/
theorem hasFDerivAt_ekfStateTransition (μ κ R_v T : ℝ) (L : Fin 3 → ℝ) :
    HasFDerivAt (ekfStateTransition μ κ R_v T)
      (Matrix.toLin' (ekfJacobian μ κ T L)).toContinuousLinearMap L := by
  have hpi : HasFDerivAt (fun x : Fin 3 → ℝ ↦ ekfStateTransition μ κ R_v T x)
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        ContinuousLinearMap.proj (R := ℝ) i ∘L
          (Matrix.toLin' (ekfJacobian μ κ T L)).toContinuousLinearMap) L := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hasFDerivAt_ekfStateTransition_coord_zero μ κ R_v T L
    · have hproj : ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) ∘L
          (Matrix.toLin' (ekfJacobian μ κ T L)).toContinuousLinearMap =
          ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) := by
        ext v
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simpa [hproj] using hasFDerivAt_apply (1 : Fin 3) L
    · have hproj : ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3) ∘L
          (Matrix.toLin' (ekfJacobian μ κ T L)).toContinuousLinearMap =
          ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3) := by
        ext v
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simpa [hproj] using hasFDerivAt_apply (2 : Fin 3) L
  convert hpi using 1
  ext v i
  simp

/-- `ekfStateTransition μ κ R_v T` is Fréchet differentiable everywhere on `Fin 3 → ℝ`. -/
theorem differentiableAt_ekfStateTransition (μ κ R_v T : ℝ) (L : Fin 3 → ℝ) :
    DifferentiableAt ℝ (ekfStateTransition μ κ R_v T) L :=
  (hasFDerivAt_ekfStateTransition μ κ R_v T L).differentiableAt

/-- The Fréchet derivative `fderiv` of `ekfStateTransition μ κ R_v T` at `L` equals the linear
map induced by `ekfJacobian μ κ T L` (Eq. 19). -/
theorem fderiv_ekfStateTransition (μ κ R_v T : ℝ) (L : Fin 3 → ℝ) :
    fderiv ℝ (ekfStateTransition μ κ R_v T) L =
      (Matrix.toLin' (ekfJacobian μ κ T L)).toContinuousLinearMap :=
  (hasFDerivAt_ekfStateTransition μ κ R_v T L).fderiv

end JacobianAndFrechetDerivative

section CovarianceRecursion

/-- EKF predicted covariance step $\tilde{P}(k|k-1) = F \tilde{P}(k-1|k-1) F^\top + Q$ with
$G = I_3$ (Eq. 21, `\label{equation 23}`). -/
def ekfPredictCov (F Q P : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ProbabilityTheory.kalmanTimeUpdateCov F 1 Q P
/-- Definitional unfolding of `ekfPredictCov`. -/
lemma ekfPredictCov_def (F Q P : Matrix (Fin 3) (Fin 3) ℝ) :
    ekfPredictCov F Q P = ProbabilityTheory.kalmanTimeUpdateCov F 1 Q P := rfl
/-- Standard matrix form $\tilde{P}(k|k-1) = F P F^\top + Q$ of `ekfPredictCov`. -/
theorem ekfPredictCov_eq (F Q P : Matrix (Fin 3) (Fin 3) ℝ) :
    ekfPredictCov F Q P = F * P * Fᵀ + Q := by
  simp [ekfPredictCov, ProbabilityTheory.kalmanTimeUpdateCov_def]

/-- EKF Kalman gain $K(k) = \tilde{P}(k|k-1)[\tilde{P}(k|k-1) + R]^{-1}$ with $H = I_3$
(Eq. 22, `\label{equation 22}`). -/
noncomputable def ekfKalmanGain (R Ppred : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ProbabilityTheory.kalmanFilterGain 1 R Ppred
/-- Definitional unfolding of `ekfKalmanGain`. -/
lemma ekfKalmanGain_def (R Ppred : Matrix (Fin 3) (Fin 3) ℝ) :
    ekfKalmanGain R Ppred = ProbabilityTheory.kalmanFilterGain 1 R Ppred := rfl
/-- Standard matrix form $K(k) = P_{\mathrm{pred}} (P_{\mathrm{pred}} + R)^{-1}$ of
`ekfKalmanGain`. -/
theorem ekfKalmanGain_eq (R Ppred : Matrix (Fin 3) (Fin 3) ℝ) :
    ekfKalmanGain R Ppred = Ppred * (Ppred + R)⁻¹ := by
  simp [ekfKalmanGain, ProbabilityTheory.kalmanFilterGain_def]

/-- EKF updated state covariance $\tilde{P}(k|k) = (I - K(k))\tilde{P}(k|k-1)$ with $H = I_3$
(Eq. 23, `\label{equation 24}`). -/
noncomputable def ekfUpdateCov (R Ppred : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ProbabilityTheory.kalmanMeasUpdateCov 1 R Ppred
/-- Definitional unfolding of `ekfUpdateCov`. -/
lemma ekfUpdateCov_def (R Ppred : Matrix (Fin 3) (Fin 3) ℝ) :
    ekfUpdateCov R Ppred = ProbabilityTheory.kalmanMeasUpdateCov 1 R Ppred := rfl
/-- Standard matrix form $\tilde{P}(k|k) = (I - K(k)) P_{\mathrm{pred}}$ of `ekfUpdateCov`. -/
theorem ekfUpdateCov_eq (R Ppred : Matrix (Fin 3) (Fin 3) ℝ) :
    ekfUpdateCov R Ppred = (1 - ekfKalmanGain R Ppred) * Ppred := by
  simp [ekfUpdateCov, ekfKalmanGain, ProbabilityTheory.kalmanMeasUpdateCov_def]

/-- Filtered EKF covariance sequence $\tilde{P}(k|k)$ initialized at $\tilde{P}(0|0) = Q$
(Section IV, Eqs. 21–23). -/
noncomputable def ekfFilteredCovSeq (F : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    (Q R : Matrix (Fin 3) (Fin 3) ℝ) : ℕ → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => Q
  | k + 1 => ekfUpdateCov R (ekfPredictCov (F k) Q (ekfFilteredCovSeq F Q R k))
/-- Initial filtered covariance $\tilde{P}(0|0) = Q$. -/
@[simp] lemma ekfFilteredCovSeq_zero (F : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    (Q R : Matrix (Fin 3) (Fin 3) ℝ) : ekfFilteredCovSeq F Q R 0 = Q := rfl
/-- Recursive step $\tilde{P}(k+1|k+1)$ of `ekfFilteredCovSeq`. -/
@[simp] lemma ekfFilteredCovSeq_succ (F : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    (Q R : Matrix (Fin 3) (Fin 3) ℝ) (k : ℕ) : ekfFilteredCovSeq F Q R (k + 1) =
      ekfUpdateCov R (ekfPredictCov (F k) Q (ekfFilteredCovSeq F Q R k)) := rfl

/-- One-step-ahead predicted EKF covariance sequence $\tilde{P}(k+1|k)$ (Eq. 21). -/
noncomputable def ekfPredictedCovSeq (F : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    (Q R : Matrix (Fin 3) (Fin 3) ℝ) (k : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ekfPredictCov (F k) Q (ekfFilteredCovSeq F Q R k)
/-- Evaluation of `ekfPredictedCovSeq`. -/
@[simp] lemma ekfPredictedCovSeq_apply (F : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    (Q R : Matrix (Fin 3) (Fin 3) ℝ) (k : ℕ) :
    ekfPredictedCovSeq F Q R k = ekfPredictCov (F k) Q (ekfFilteredCovSeq F Q R k) := rfl

/-- `ekfFilteredCovSeq` coincides with `ProbabilityTheory.filteredCov` with $P_0 = Q$,
$G_k = H_k = I_3$, $\Theta_k = Q$, and $R_k = R$. -/
theorem ekfFilteredCovSeq_eq_filteredCov (F : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    (Q R : Matrix (Fin 3) (Fin 3) ℝ) (k : ℕ) :
    ekfFilteredCovSeq F Q R k =
      ProbabilityTheory.filteredCov Q F (fun _ ↦ 1) (fun _ ↦ Q) (fun _ ↦ 1) (fun _ ↦ R) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [ekfFilteredCovSeq_succ, ProbabilityTheory.filteredCov_succ,
      ProbabilityTheory.predictedCov_apply, ekfUpdateCov, ekfPredictCov, ih]

/-- `ekfPredictedCovSeq` coincides with `ProbabilityTheory.predictedCov` with $P_0 = Q$,
$G_k = H_k = I_3$, $\Theta_k = Q$, and $R_k = R$. -/
theorem ekfPredictedCovSeq_eq_predictedCov (F : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    (Q R : Matrix (Fin 3) (Fin 3) ℝ) (k : ℕ) :
    ekfPredictedCovSeq F Q R k =
      ProbabilityTheory.predictedCov Q F (fun _ ↦ 1) (fun _ ↦ Q) (fun _ ↦ 1) (fun _ ↦ R) k := by
  simp [ekfPredictedCovSeq_apply, ekfPredictCov, ProbabilityTheory.predictedCov_apply,
    ekfFilteredCovSeq_eq_filteredCov]

/-- Forward Riccati step relation for `ekfPredictedCovSeq` via
`ProbabilityTheory.kalmanCovarianceStep`. -/
theorem ekfPredictedCovSeq_succ_eq_kalmanCovarianceStep
    (F : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (Q R : Matrix (Fin 3) (Fin 3) ℝ) (k : ℕ) :
    ekfPredictedCovSeq F Q R (k + 1) =
      ProbabilityTheory.kalmanCovarianceStep (F (k + 1)) 1 Q R (ekfPredictedCovSeq F Q R k) := by
  rw [ekfPredictedCovSeq_apply, ekfFilteredCovSeq_succ, ekfPredictCov, ekfUpdateCov,
    ekfPredictedCovSeq_apply, ekfPredictCov,
    ProbabilityTheory.kalmanCovarianceStep_eq_mul_measUpdateCov,
    ProbabilityTheory.kalmanTimeUpdateCov_def]
  simp

/-- Inductive positive-definiteness and innovation-invertibility theorem: if $Q \succ 0$ and
$R \succ 0$, then at every step $k \in \mathbb{N}$ the predicted covariance $\tilde{P}(k+1|k)$ is
positive definite, $\tilde{P}(k+1|k) + R$ is invertible (`IsUnit`), and the filtered covariance
$\tilde{P}(k|k)$ is positive definite. -/
theorem ekfCovSeq_posDef (F : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    {Q R : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (k : ℕ) :
    (ekfPredictedCovSeq F Q R k).PosDef ∧
      IsUnit (ekfPredictedCovSeq F Q R k + R) ∧
      (ekfFilteredCovSeq F Q R k).PosDef := by
  have hInnovUnit : ∀ {P : Matrix (Fin 3) (Fin 3) ℝ}, P.PosDef → IsUnit (P + R) := by
    intro P hP
    have hu := ProbabilityTheory.isUnit_kalmanInnovCov (1 : Matrix (Fin 3) (Fin 3) ℝ)
      hP.posSemidef hR
    simpa [ProbabilityTheory.kalmanInnovCov_def] using hu
  induction k with
  | zero =>
    have hFilt0 : (ekfFilteredCovSeq F Q R 0).PosDef := hQ
    have hPred0 : (ekfPredictedCovSeq F Q R 0).PosDef := by
      rw [ekfPredictedCovSeq_apply, ekfPredictCov_eq]
      exact hQ.posSemidef_add (by simpa using hFilt0.posSemidef.mul_mul_conjTranspose_same (F 0))
    exact ⟨hPred0, hInnovUnit hPred0, hFilt0⟩
  | succ k ih =>
    rcases ih with ⟨hPredk, _, _⟩
    have hFiltSucc : (ekfFilteredCovSeq F Q R (k + 1)).PosDef := by
      rw [ekfFilteredCovSeq_succ, ekfUpdateCov]
      exact ProbabilityTheory.posDef_kalmanMeasUpdateCov_of_posDef
        (1 : Matrix (Fin 3) (Fin 3) ℝ) hPredk hR
    have hPredSucc : (ekfPredictedCovSeq F Q R (k + 1)).PosDef := by
      rw [ekfPredictedCovSeq_apply, ekfPredictCov_eq]
      exact hQ.posSemidef_add
        (by simpa using hFiltSucc.posSemidef.mul_mul_conjTranspose_same (F (k + 1)))
    exact ⟨hPredSucc, hInnovUnit hPredSucc, hFiltSucc⟩

/-- Specialization of `ekfCovSeq_posDef` to the state-dependent EKF Jacobian sequence
$F(k) = Df(\hat{L}_{rx}^{k|k})$. -/
theorem ekfJacobianCovSeq_posDef (μ κ T : ℝ) (L_est : ℕ → Fin 3 → ℝ)
    {Q R : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (k : ℕ) :
    (ekfPredictedCovSeq (fun j ↦ ekfJacobian μ κ T (L_est j)) Q R k).PosDef ∧
      IsUnit (ekfPredictedCovSeq (fun j ↦ ekfJacobian μ κ T (L_est j)) Q R k + R) ∧
      (ekfFilteredCovSeq (fun j ↦ ekfJacobian μ κ T (L_est j)) Q R k).PosDef :=
  ekfCovSeq_posDef _ hQ hR k

end CovarianceRecursion

section StateEstimationAndErrorMetrics

/-- EKF state prediction step $\hat{L}_{rx}^{k|k-1} = f(\hat{L}_{rx}^{k-1|k-1})$ (Eq. 24,
`\label{eqn:L-predict}`). -/
noncomputable def ekfPredictState (μ κ R_v T : ℝ) (L_est : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ekfStateTransition μ κ R_v T L_est
/-- Definitional unfolding of `ekfPredictState`. -/
lemma ekfPredictState_def (μ κ R_v T : ℝ) (L_est : Fin 3 → ℝ) :
    ekfPredictState μ κ R_v T L_est = ekfStateTransition μ κ R_v T L_est := rfl
/-- Evaluation of `ekfPredictState`. -/
@[simp] lemma ekfPredictState_apply (μ κ R_v T : ℝ) (L_est : Fin 3 → ℝ) :
    ekfPredictState μ κ R_v T L_est = ekfStateTransition μ κ R_v T L_est := rfl

/-- EKF state update step $\hat{L}_{rx}^{k|k} = \hat{L}_{rx}^{k|k-1} + K(k)(z_k -
\hat{L}_{rx}^{k|k-1})$ (Eq. 25, `\label{equ 11}`). -/
def ekfUpdateState (K : Matrix (Fin 3) (Fin 3) ℝ) (L_pred z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  L_pred + K *ᵥ (z - L_pred)
/-- Definitional unfolding of `ekfUpdateState`. -/
lemma ekfUpdateState_def (K : Matrix (Fin 3) (Fin 3) ℝ) (L_pred z : Fin 3 → ℝ) :
    ekfUpdateState K L_pred z = L_pred + K *ᵥ (z - L_pred) := rfl
/-- Evaluation of `ekfUpdateState`. -/
@[simp] lemma ekfUpdateState_apply (K : Matrix (Fin 3) (Fin 3) ℝ) (L_pred z : Fin 3 → ℝ) :
    ekfUpdateState K L_pred z = L_pred + K *ᵥ (z - L_pred) := rfl

/-- Recursive EKF filtered state estimate sequence $\hat{L}_{rx}^{k|k}$ initialized at
$\hat{L}_{rx}^{0|0} = L_0$, driven by gain sequence $K$ and observation sequence $z$
(Eqs. 24–25). -/
noncomputable def ekfStateEstSeq (μ κ R_v T : ℝ) (L₀ : Fin 3 → ℝ)
    (K : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (z : ℕ → Fin 3 → ℝ) : ℕ → Fin 3 → ℝ
  | 0 => L₀
  | k + 1 =>
    ekfUpdateState (K (k + 1))
      (ekfPredictState μ κ R_v T (ekfStateEstSeq μ κ R_v T L₀ K z k)) (z (k + 1))
/-- Initial state estimate $\hat{L}_{rx}^{0|0} = L_0$. -/
@[simp] lemma ekfStateEstSeq_zero (μ κ R_v T : ℝ) (L₀ : Fin 3 → ℝ)
    (K : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (z : ℕ → Fin 3 → ℝ) :
    ekfStateEstSeq μ κ R_v T L₀ K z 0 = L₀ := rfl
/-- Recursive step $\hat{L}_{rx}^{k+1|k+1}$ of `ekfStateEstSeq`. -/
@[simp] lemma ekfStateEstSeq_succ (μ κ R_v T : ℝ) (L₀ : Fin 3 → ℝ)
    (K : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (z : ℕ → Fin 3 → ℝ) (k : ℕ) :
    ekfStateEstSeq μ κ R_v T L₀ K z (k + 1) = ekfUpdateState (K (k + 1))
      (ekfPredictState μ κ R_v T (ekfStateEstSeq μ κ R_v T L₀ K z k)) (z (k + 1)) := rfl

/-- Observation model with physical receiver feedback $\mathcal{Z}(k) = L_{rx}(k) + n_n(k)$
(Eq. 16, `\label{equ 9}`, with $H = I_3$). -/
def feedbackObservation (L_rx n : ℕ → Fin 3 → ℝ) (k : ℕ) : Fin 3 → ℝ :=
  L_rx k + n k
/-- Definitional unfolding of `feedbackObservation`. -/
lemma feedbackObservation_def (L_rx n : ℕ → Fin 3 → ℝ) (k : ℕ) :
    feedbackObservation L_rx n k = L_rx k + n k := rfl

/-- Observation model without physical feedback ("with update"), substituting the one-step
predicted state $\hat{L}_{rx}^{k+1|k}$ for $L_{rx}(k+1)$:
$\mathcal{Z}(k+1) = \hat{L}_{rx}^{k+1|k} + n_n(k+1)$ (Eq. 27, `\label{equ 9b}`, with $H = I_3$). -/
noncomputable def updateModeObservation (μ κ R_v T : ℝ) (L_est n : ℕ → Fin 3 → ℝ) (k : ℕ) :
    Fin 3 → ℝ :=
  ekfPredictState μ κ R_v T (L_est k) + n (k + 1)
/-- Definitional unfolding of `updateModeObservation`. -/
lemma updateModeObservation_def (μ κ R_v T : ℝ) (L_est n : ℕ → Fin 3 → ℝ) (k : ℕ) :
    updateModeObservation μ κ R_v T L_est n k =
      ekfPredictState μ κ R_v T (L_est k) + n (k + 1) := rfl

/-- In update mode (Eq. 27), the measurement innovation $\mathcal{Z}(k+1) - \hat{L}_{rx}^{k+1|k}$
reduces identically to the observation noise $n_n(k+1)$. -/
theorem updateModeObservation_innovation (μ κ R_v T : ℝ) (L_est n : ℕ → Fin 3 → ℝ) (k : ℕ) :
    updateModeObservation μ κ R_v T L_est n k - ekfPredictState μ κ R_v T (L_est k) =
      n (k + 1) :=
  add_sub_cancel_left _ _

/-- Any EKF state estimator driven by update-mode observations (Eq. 27) evolves via
$\hat{L}_{rx}^{k+1|k+1} = \hat{L}_{rx}^{k+1|k} + K(k+1) n_n(k+1)$. -/
theorem ekfStateEstSeq_updateMode_succ (μ κ R_v T : ℝ) (L₀ : Fin 3 → ℝ)
    (K : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (z n : ℕ → Fin 3 → ℝ) (k : ℕ)
    (hz : z (k + 1) =
      updateModeObservation μ κ R_v T (ekfStateEstSeq μ κ R_v T L₀ K z) n k) :
    ekfStateEstSeq μ κ R_v T L₀ K z (k + 1) =
      ekfPredictState μ κ R_v T (ekfStateEstSeq μ κ R_v T L₀ K z k) +
        K (k + 1) *ᵥ n (k + 1) := by
  rw [ekfStateEstSeq_succ, ekfUpdateState_apply, hz, updateModeObservation_innovation]

/-- Predicted longitudinal distance
$d_{px}^k = |\mathcal{F}\hat{L}_{rx}^{k|k} - \mathcal{F} L_{tx}^k|$ between transmitter and
receiver (Eq. 26, `\label{kalman_result}`). -/
def ekfPredictedDistance (L_est L_tx : Fin 3 → ℝ) : ℝ :=
  |longitudinalProj L_est - longitudinalProj L_tx|
/-- Definitional unfolding of `ekfPredictedDistance`. -/
lemma ekfPredictedDistance_def (L_est L_tx : Fin 3 → ℝ) :
    ekfPredictedDistance L_est L_tx = |longitudinalProj L_est - longitudinalProj L_tx| := rfl
/-- Evaluation of `ekfPredictedDistance`. -/
@[simp] lemma ekfPredictedDistance_apply (L_est L_tx : Fin 3 → ℝ) :
    ekfPredictedDistance L_est L_tx = |L_est 0 - L_tx 0| := rfl
/-- Nonnegativity of predicted longitudinal distance `ekfPredictedDistance`. -/
theorem ekfPredictedDistance_nonneg (L_est L_tx : Fin 3 → ℝ) :
    0 ≤ ekfPredictedDistance L_est L_tx := abs_nonneg _
/-- Symmetry of predicted longitudinal distance `ekfPredictedDistance`. -/
theorem ekfPredictedDistance_symm (L_est L_tx : Fin 3 → ℝ) :
    ekfPredictedDistance L_est L_tx = ekfPredictedDistance L_tx L_est := abs_sub_comm _ _

/-- Instantaneous distance prediction error $e_j = d_{px}^j - d_x^j$ at time slot $j$
(Section IV, line 506). -/
def distancePredictionError (d_px d_x : ℕ → ℝ) (j : ℕ) : ℝ := d_px j - d_x j

/-- Sample mean absolute error $e = \frac{1}{k}\sum_{j=1}^k |e_j|$ over $k$ time slots
(Eq. 28, `\label{equation 28}`). -/
noncomputable def meanAbsError (e : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, |e (j + 1)|
/-- Definitional unfolding of `meanAbsError`. -/
lemma meanAbsError_def (e : ℕ → ℝ) (k : ℕ) :
    meanAbsError e k = (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, |e (j + 1)| := rfl
/-- Evaluation of `meanAbsError`. -/
@[simp] lemma meanAbsError_apply (e : ℕ → ℝ) (k : ℕ) :
    meanAbsError e k = (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, |e (j + 1)| := rfl
/-- At horizon $k = 0$, `meanAbsError e 0 = 0`. -/
theorem meanAbsError_zero (e : ℕ → ℝ) : meanAbsError e 0 = 0 := by
  simp [meanAbsError_apply]
/-- Nonnegativity of `meanAbsError e k` for every sample horizon $k$ (including $0 < k$). -/
theorem meanAbsError_nonneg (e : ℕ → ℝ) (k : ℕ) : 0 ≤ meanAbsError e k := by
  rw [meanAbsError_apply]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg k))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

end StateEstimationAndErrorMetrics

section ComputationalComplexity

/-- Scalar multiplications in multiplying two $n \times n$ matrices ($n^3$). -/
def matMulMults (n : ℕ) : ℕ := n ^ 3
/-- Scalar additions in multiplying two $n \times n$ matrices ($n^2(n - 1)$). -/
def matMulAdds (n : ℕ) : ℕ := n ^ 2 * (n - 1)
/-- Scalar additions in adding/subtracting two $n \times n$ matrices ($n^2$). -/
def matAddAdds (n : ℕ) : ℕ := n ^ 2
/-- Scalar multiplications in multiplying an $n \times n$ matrix by an $n$-vector ($n^2$). -/
def matVecMults (n : ℕ) : ℕ := n ^ 2
/-- Scalar additions in multiplying an $n \times n$ matrix by an $n$-vector ($n(n - 1)$). -/
def matVecAdds (n : ℕ) : ℕ := n * (n - 1)
/-- Scalar additions in adding/subtracting two $n$-vectors ($n$). -/
def vecAddAdds (n : ℕ) : ℕ := n
/-- Scalar multiplications in inverting a $3 \times 3$ matrix via adjugate/determinant (`36`). -/
def matInv3Mults : ℕ := 36
/-- Scalar additions in inverting a $3 \times 3$ matrix via adjugate/determinant (`18`). -/
def matInv3Adds : ℕ := 18

/-- Multiplications in Eq. (21), $\tilde{P}(k|k-1) = F\tilde{P}(k-1|k-1)F^\top + Q$ (Table I). -/
def ekfPredictCovMults : ℕ := 2 * matMulMults 3
/-- Additions in Eq. (21), $\tilde{P}(k|k-1) = F\tilde{P}(k-1|k-1)F^\top + Q$ (Table I). -/
def ekfPredictCovAdds : ℕ := 2 * matMulAdds 3 + matAddAdds 3
/-- Multiplications in Eq. (22), $K(k) = \tilde{P}(k|k-1)[\tilde{P}(k|k-1) + R]^{-1}$ (Table I). -/
def ekfKalmanGainMults : ℕ := matInv3Mults + matMulMults 3
/-- Additions in Eq. (22), $K(k) = \tilde{P}(k|k-1)[\tilde{P}(k|k-1) + R]^{-1}$ (Table I). -/
def ekfKalmanGainAdds : ℕ := matInv3Adds + matMulAdds 3
/-- Multiplications in Eq. (23), $\tilde{P}(k|k) = (I - K(k))\tilde{P}(k|k-1)$ (Table I). -/
def ekfUpdateCovMults : ℕ := matMulMults 3
/-- Additions in Eq. (23), $\tilde{P}(k|k) = (I - K(k))\tilde{P}(k|k-1)$ (Table I). -/
def ekfUpdateCovAdds : ℕ := matAddAdds 3 + matMulAdds 3
/-- Multiplications in Eq. (24), $\hat{L}_{rx}^{k|k-1} = f(\hat{L}_{rx}^{k-1|k-1})$ (Table I). -/
def ekfPredictStateMults : ℕ := 3
/-- Additions in Eq. (24), $\hat{L}_{rx}^{k|k-1} = f(\hat{L}_{rx}^{k-1|k-1})$ (Table I). -/
def ekfPredictStateAdds : ℕ := 3
/-- Multiplications in Eq. (25), $\hat{L}_{rx}^{k|k} = \hat{L}_{rx}^{k|k-1} +
K(k)[\mathcal{Z}_n(k) - \hat{L}_{rx}^{k|k-1}]$ (Table I). -/
def ekfUpdateStateMults : ℕ := matVecMults 3
/-- Additions in Eq. (25), $\hat{L}_{rx}^{k|k} = \hat{L}_{rx}^{k|k-1} +
K(k)[\mathcal{Z}_n(k) - \hat{L}_{rx}^{k|k-1}]$ (Table I). -/
def ekfUpdateStateAdds : ℕ := vecAddAdds 3 + matVecAdds 3 + vecAddAdds 3

/-- Total scalar multiplications per 3D EKF iteration (Table I). -/
def ekfTotalMults : ℕ :=
  ekfPredictCovMults + ekfKalmanGainMults + ekfUpdateCovMults +
    ekfPredictStateMults + ekfUpdateStateMults
/-- Total scalar additions per 3D EKF iteration (Table I). -/
def ekfTotalAdds : ℕ :=
  ekfPredictCovAdds + ekfKalmanGainAdds + ekfUpdateCovAdds +
    ekfPredictStateAdds + ekfUpdateStateAdds

/-- Table I, Row 1: predicted covariance (Eq. 21) uses `54` multiplications and `45` additions. -/
theorem ekfPredictCov_complexity :
    ekfPredictCovMults = 54 ∧ ekfPredictCovAdds = 45 := ⟨rfl, rfl⟩
/-- Table I, Row 2: Kalman gain (Eq. 22) uses `63` multiplications and `36` additions. -/
theorem ekfKalmanGain_complexity :
    ekfKalmanGainMults = 63 ∧ ekfKalmanGainAdds = 36 := ⟨rfl, rfl⟩
/-- Table I, Row 3: updated covariance (Eq. 23) uses `27` multiplications and `27` additions. -/
theorem ekfUpdateCov_complexity :
    ekfUpdateCovMults = 27 ∧ ekfUpdateCovAdds = 27 := ⟨rfl, rfl⟩
/-- Table I, Row 4: predicted state (Eq. 24) uses `3` multiplications and `3` additions. -/
theorem ekfPredictState_complexity :
    ekfPredictStateMults = 3 ∧ ekfPredictStateAdds = 3 := ⟨rfl, rfl⟩
/-- Table I, Row 5: updated state (Eq. 25) uses `9` multiplications and `12` additions. -/
theorem ekfUpdateState_complexity :
    ekfUpdateStateMults = 9 ∧ ekfUpdateStateAdds = 12 := ⟨rfl, rfl⟩
/-- Table I, Total: one 3D EKF iteration uses `156` multiplications and `123` additions. -/
theorem ekfTotal_complexity :
    ekfTotalMults = 156 ∧ ekfTotalAdds = 123 := ⟨rfl, rfl⟩

end ComputationalComplexity

end Papers.arxiv_2205_09596

end
