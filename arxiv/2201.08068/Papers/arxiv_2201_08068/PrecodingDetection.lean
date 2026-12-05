module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Bobrov, Boris Chinyaev, Viktor
   Kuznetsov, Dmitrii Minenkov, Daniil Yudakov, "Power Allocation Algorithms for Massive MIMO
   Systems with Multi-Antenna Users", arXiv:2201.08068 (v4), https://arxiv.org/abs/2201.08068.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2201_08068.ChannelModel
import Mathlib.Tactic

/-!
# Linear Precoding, Detection Matrices, SINR Models, and Power Constraints

This module formalizes Sections 2.2–2.5 (precoding schemes, detection matrices, SINR, EESM,
spectral efficiency, and total/per-antenna power constraints) together with the geometric-mean
effective SINR definitions from Section 3.4 of Evgeny Bobrov, Boris Chinyaev, Viktor Kuznetsov,
Dmitrii Minenkov, and Daniil Yudakov, *"Power Allocation Algorithms for Massive MIMO Systems with
Multi-Antenna Users"* (`arXiv:2201.08068v4`), and constructs a non-degenerate 2-user,
4-transmit-antenna, 2-receive-antenna-per-user MIMO benchmark channel with $\bm C \ne \bm O$ and
$\det(\bm V \bm V^{\mathrm{H}}) \ne 0$.

## Main declarations

- `Papers.arxiv_2201_08068.mimoPowerMatrix`, `Papers.arxiv_2201_08068.mimoPrecoding`,
  `Papers.arxiv_2201_08068.mimoPrecodingMRT`, `Papers.arxiv_2201_08068.mimoRightPseudoinv`,
  `Papers.arxiv_2201_08068.mimoPrecodingZF`, `Papers.arxiv_2201_08068.mimoPrecodingRZF`,
  `Papers.arxiv_2201_08068.mimoPrecodingARZF`: diagonal power allocation and MRT, ZF, RZF, and
  ARZF linear precoding matrices (Equations (3)–(6)).
- `Papers.arxiv_2201_08068.mimoEffectiveChannel`, `Papers.arxiv_2201_08068.mimoDetectionMMSE`,
  `Papers.arxiv_2201_08068.mimoInterferenceCovariance`,
  `Papers.arxiv_2201_08068.mimoDetectionIRC`,
  `Papers.arxiv_2201_08068.mimoDetectionIRC_eq_total_covariance`,
  `Papers.arxiv_2201_08068.MimoUserSVD.detectionConjugate`,
  `Papers.arxiv_2201_08068.MimoChannelDecomposition.detectionConjugate`: MMSE, MMSE-IRC, and
  Conjugate Detection matrices (Equations (7)–(9)).
- `Papers.arxiv_2201_08068.mimoSymbolSINR`, `Papers.arxiv_2201_08068.mimoEffectiveSINRExp`,
  `Papers.arxiv_2201_08068.mimoEffectiveSINRGeom`,
  `Papers.arxiv_2201_08068.mimoSingleUserEffectiveSINR`,
  `Papers.arxiv_2201_08068.mimoSpectralEfficiency`,
  `Papers.arxiv_2201_08068.IsTotalPowerFeasible`,
  `Papers.arxiv_2201_08068.IsPerAntennaPowerFeasible`: quality measures and power constraints
  (Equations (10)–(14)).
- `Papers.arxiv_2201_08068.benchmarkChannelDecomposition`: non-degenerate 2-user, 4-antenna
  channel with distinct singular values $(2, 1)$, $\bm C \ne \bm O$, and invertible
  $\bm V \bm V^{\mathrm{H}}$.

## Source correspondence

- Equations (3)–(6) (`\label{eq:precoding_power}`, `\label{MRT}`, `\label{Zero-Forcing}`,
  `\label{RZF}`, `\label{ARZF}`, `interacttfssample.tex:216-233`):
  `mimoPowerMatrix`, `mimoPrecoding`, `mimoPrecodingMRT`, `mimoRightPseudoinv`,
  `mimoPrecodingZF`, `mimoBasePrecodingRZF`, `mimoPrecodingRZF`, `mimoBasePrecodingARZF`,
  `mimoPrecodingARZF`
- Equations (7)–(8) (`\label{def:MMSE}`, `\label{def:IRC}`, `\label{Conjugate Detection}`,
  `interacttfssample.tex:243-258`): `mimoEffectiveChannel`, `mimoDetectionMMSE`,
  `mimoInterferenceCovariance`, `mimoDetectionIRC`, `mimoDetectionIRC_eq_total_covariance`,
  `MimoUserSVD.conjugateBase`, `MimoUserSVD.detectionConjugate`,
  `MimoChannelDecomposition.detectionConjugate`
- Equations (9)–(13) & (20)–(21) (`\label{Symbol SINR}`, `\label{SINR_eff}`,
  `\label{Spectral Efficiency}`, `\label{power_antenna}`, `\label{First formulation}`,
  `\label{User SINR}`, `\label{SU SINR}`, `interacttfssample.tex:267-313, 504-532`):
  `mimoSymbolSINR`, `mimoEffectiveSINRExp`, `mimoEffectiveSINRGeom`,
  `mimoSingleUserEffectiveSINR`, `mimoSpectralEfficiency`, `mimoTotalPower`, `mimoAntennaPower`,
  `IsTotalPowerFeasible`, `IsPerAntennaPowerFeasible`
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2201_08068

/-! ### 1. Power Allocation Matrix and Linear Precoding (Section 2.2, Equations (3)–(6)) -/

/-- Diagonal power allocation matrix $\bm P = \mathrm{diag}(\sqrt{p_1}, \dots, \sqrt{p_L}) \in
\mathbb{C}^{L \times L}$. -/
noncomputable def mimoPowerMatrix {ιL : Type*} [DecidableEq ιL] (p : ιL → ℝ) :
    Matrix ιL ιL ℂ :=
  Matrix.diagonal (fun l ↦ (Real.sqrt (p l) : ℂ))

theorem mimoPowerMatrix_def {ιL : Type*} [DecidableEq ιL] (p : ιL → ℝ) :
    mimoPowerMatrix p = Matrix.diagonal (fun l ↦ (Real.sqrt (p l) : ℂ)) := by
  rfl

@[simp]
theorem mimoPowerMatrix_apply_same {ιL : Type*} [DecidableEq ιL] (p : ιL → ℝ) (l : ιL) :
    mimoPowerMatrix p l l = (Real.sqrt (p l) : ℂ) := by
  simp [mimoPowerMatrix]

theorem mimoPowerMatrix_apply_ne {ιL : Type*} [DecidableEq ιL] (p : ιL → ℝ)
    {l₁ l₂ : ιL} (h : l₁ ≠ l₂) :
    mimoPowerMatrix p l₁ l₂ = 0 := by
  simp [mimoPowerMatrix, h]

@[simp]
theorem mimoPowerMatrix_conjTranspose {ιL : Type*} [DecidableEq ιL] (p : ιL → ℝ) :
    (mimoPowerMatrix p)ᴴ = mimoPowerMatrix p := by
  ext l₁ l₂
  by_cases h : l₁ = l₂
  · subst h
    simp [mimoPowerMatrix]
  · have h' : l₂ ≠ l₁ := Ne.symm h
    simp [Matrix.conjTranspose_apply, mimoPowerMatrix_apply_ne, h, h']

/-- Explicit diagonal inverse $\bm P^{-1} = \mathrm{diag}(p_1^{-1/2}, \dots, p_L^{-1/2})$ of
`mimoPowerMatrix p`. -/
noncomputable def mimoPowerMatrixInv {ιL : Type*} [DecidableEq ιL] (p : ιL → ℝ) :
    Matrix ιL ιL ℂ :=
  Matrix.diagonal (fun l ↦ ((Real.sqrt (p l) : ℂ))⁻¹)

theorem mimoPowerMatrixInv_def {ιL : Type*} [DecidableEq ιL] (p : ιL → ℝ) :
    mimoPowerMatrixInv p = Matrix.diagonal (fun l ↦ ((Real.sqrt (p l) : ℂ))⁻¹) := by
  rfl

theorem mimoPowerMatrix_mul_mimoPowerMatrixInv {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    {p : ιL → ℝ} (hp : ∀ l, 0 < p l) :
    mimoPowerMatrix p * mimoPowerMatrixInv p = 1 := by
  rw [mimoPowerMatrix, mimoPowerMatrixInv, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext l
  have hne : (Real.sqrt (p l) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hp l)))
  exact mul_inv_cancel₀ hne

theorem mimoPowerMatrixInv_mul_mimoPowerMatrix {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    {p : ιL → ℝ} (hp : ∀ l, 0 < p l) :
    mimoPowerMatrixInv p * mimoPowerMatrix p = 1 := by
  rw [mimoPowerMatrix, mimoPowerMatrixInv, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext l
  have hne : (Real.sqrt (p l) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hp l)))
  exact inv_mul_cancel₀ hne

theorem mimoPowerMatrix_inv_eq {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    {p : ιL → ℝ} (hp : ∀ l, 0 < p l) :
    (mimoPowerMatrix p)⁻¹ = mimoPowerMatrixInv p :=
  Matrix.inv_eq_right_inv (mimoPowerMatrix_mul_mimoPowerMatrixInv hp)

theorem isUnit_det_mimoPowerMatrix {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    {p : ιL → ℝ} (hp : ∀ l, 0 < p l) :
    IsUnit (mimoPowerMatrix p).det := by
  rw [mimoPowerMatrix, Matrix.det_diagonal, isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun l _ ↦ ?_
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hp l)))

/-- Factored linear precoding matrix $\bm W = \bm W' \bm P \in \mathbb{C}^{T \times L}$
(Equation (3)). -/
def mimoPrecoding {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W' : Matrix (Fin T) ιL ℂ) (P : Matrix ιL ιL ℂ) : Matrix (Fin T) ιL ℂ :=
  W' * P

theorem mimoPrecoding_def {ιL : Type*} [Fintype ιL] {T : ℕ}
    (W' : Matrix (Fin T) ιL ℂ) (P : Matrix ιL ιL ℂ) :
    mimoPrecoding W' P = W' * P := by
  rfl

/-- Maximum Ratio Transmission (MRT) precoding matrix
$\bm W_{\mathrm{MRT}} = \widetilde{\bm V}^{\mathrm{H}} \bm P \in \mathbb{C}^{T \times L}$. -/
def mimoPrecodingMRT {ιL : Type*} [Fintype ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (P : Matrix ιL ιL ℂ) : Matrix (Fin T) ιL ℂ :=
  Vᴴ * P

theorem mimoPrecodingMRT_def {ιL : Type*} [Fintype ιL] {T : ℕ}
    (V : Matrix ιL (Fin T) ℂ) (P : Matrix ιL ιL ℂ) :
    mimoPrecodingMRT V P = Vᴴ * P := by
  rfl

section InversePrecoding

variable {ιL : Type*} [Fintype ιL] [DecidableEq ιL] {T : ℕ}

/-- Right Moore–Penrose pseudoinverse
$\widetilde{\bm V}^{\dagger} := \widetilde{\bm V}^{\mathrm{H}}
(\widetilde{\bm V} \widetilde{\bm V}^{\mathrm{H}})^{-1} \in \mathbb{C}^{T \times L}$. -/
noncomputable def mimoRightPseudoinv (V : Matrix ιL (Fin T) ℂ) : Matrix (Fin T) ιL ℂ :=
  Vᴴ * (V * Vᴴ)⁻¹

theorem mimoRightPseudoinv_def (V : Matrix ιL (Fin T) ℂ) :
    mimoRightPseudoinv V = Vᴴ * (V * Vᴴ)⁻¹ := by
  rfl

theorem mul_mimoRightPseudoinv {V : Matrix ιL (Fin T) ℂ} (hV : IsUnit (V * Vᴴ).det) :
    V * mimoRightPseudoinv V = 1 := by
  rw [mimoRightPseudoinv, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hV]

/-- Zero-Forcing (ZF) precoding matrix
$\bm W_{\mathrm{ZF}} = \widetilde{\bm V}^{\dagger} \bm P =
\widetilde{\bm V}^{\mathrm{H}} (\widetilde{\bm V} \widetilde{\bm V}^{\mathrm{H}})^{-1} \bm P
\in \mathbb{C}^{T \times L}$ (Equation (4)). -/
noncomputable def mimoPrecodingZF (V : Matrix ιL (Fin T) ℂ) (P : Matrix ιL ιL ℂ) :
    Matrix (Fin T) ιL ℂ :=
  mimoRightPseudoinv V * P

theorem mimoPrecodingZF_def (V : Matrix ιL (Fin T) ℂ) (P : Matrix ιL ιL ℂ) :
    mimoPrecodingZF V P = mimoRightPseudoinv V * P := by
  rfl

theorem mul_mimoPrecodingZF {V : Matrix ιL (Fin T) ℂ} (hV : IsUnit (V * Vᴴ).det)
    (P : Matrix ιL ιL ℂ) :
    V * mimoPrecodingZF V P = P := by
  rw [mimoPrecodingZF, ← Matrix.mul_assoc, mul_mimoRightPseudoinv hV, Matrix.one_mul]

/-- Unscaled Regularized Zero-Forcing (RZF) direction matrix
$\bm W'_{\mathrm{RZF}}(\lambda) = \widetilde{\bm V}^{\mathrm{H}}
(\widetilde{\bm V} \widetilde{\bm V}^{\mathrm{H}} + \lambda \bm I)^{-1} \in
\mathbb{C}^{T \times L}$. -/
noncomputable def mimoBasePrecodingRZF (V : Matrix ιL (Fin T) ℂ) (lam : ℂ) :
    Matrix (Fin T) ιL ℂ :=
  Vᴴ * (V * Vᴴ + lam • 1)⁻¹

theorem mimoBasePrecodingRZF_def (V : Matrix ιL (Fin T) ℂ) (lam : ℂ) :
    mimoBasePrecodingRZF V lam = Vᴴ * (V * Vᴴ + lam • 1)⁻¹ := by
  rfl

/-- Regularized Zero-Forcing (RZF) precoding matrix
$\bm W_{\mathrm{RZF}} = \widetilde{\bm V}^{\mathrm{H}}
(\widetilde{\bm V} \widetilde{\bm V}^{\mathrm{H}} + \lambda \bm I)^{-1} \bm P \in
\mathbb{C}^{T \times L}$ (Equation (5)). -/
noncomputable def mimoPrecodingRZF (V : Matrix ιL (Fin T) ℂ) (lam : ℂ)
    (P : Matrix ιL ιL ℂ) : Matrix (Fin T) ιL ℂ :=
  mimoBasePrecodingRZF V lam * P

theorem mimoPrecodingRZF_def (V : Matrix ιL (Fin T) ℂ) (lam : ℂ) (P : Matrix ιL ιL ℂ) :
    mimoPrecodingRZF V lam P = mimoBasePrecodingRZF V lam * P := by
  rfl

/-- Unscaled Adaptive Regularized Zero-Forcing (ARZF) direction matrix
$\bm W'_{\mathrm{ARZF}}(\lambda) = \widetilde{\bm V}^{\mathrm{H}}
(\widetilde{\bm V} \widetilde{\bm V}^{\mathrm{H}} + \lambda \bm S^{-2})^{-1} \in
\mathbb{C}^{T \times L}$. -/
noncomputable def mimoBasePrecodingARZF (V : Matrix ιL (Fin T) ℂ) (S : Matrix ιL ιL ℂ)
    (lam : ℂ) : Matrix (Fin T) ιL ℂ :=
  Vᴴ * (V * Vᴴ + lam • (S ^ 2)⁻¹)⁻¹

theorem mimoBasePrecodingARZF_def (V : Matrix ιL (Fin T) ℂ) (S : Matrix ιL ιL ℂ) (lam : ℂ) :
    mimoBasePrecodingARZF V S lam = Vᴴ * (V * Vᴴ + lam • (S ^ 2)⁻¹)⁻¹ := by
  rfl

/-- Adaptive Regularized Zero-Forcing (ARZF) precoding matrix
$\bm W_{\mathrm{ARZF}} = \widetilde{\bm V}^{\mathrm{H}}
(\widetilde{\bm V} \widetilde{\bm V}^{\mathrm{H}} + \lambda \bm S^{-2})^{-1} \bm P \in
\mathbb{C}^{T \times L}$ (Equation (6)). -/
noncomputable def mimoPrecodingARZF (V : Matrix ιL (Fin T) ℂ) (S : Matrix ιL ιL ℂ)
    (lam : ℂ) (P : Matrix ιL ιL ℂ) : Matrix (Fin T) ιL ℂ :=
  mimoBasePrecodingARZF V S lam * P

theorem mimoPrecodingARZF_def (V : Matrix ιL (Fin T) ℂ) (S : Matrix ιL ιL ℂ)
    (lam : ℂ) (P : Matrix ιL ιL ℂ) :
    mimoPrecodingARZF V S lam P = mimoBasePrecodingARZF V S lam * P := by
  rfl

end InversePrecoding

/-! ### 2. Detection Matrices (Section 2.3, Equations (7)–(8)) -/

/-- Effective channel matrix $\bm A_k = \bm H_k \bm W_k \in \mathbb{C}^{R_k \times L_k}$
for user $k$. -/
def mimoEffectiveChannel {R_k L_k T : ℕ}
    (H_k : Matrix (Fin R_k) (Fin T) ℂ) (W_k : Matrix (Fin T) (Fin L_k) ℂ) :
    Matrix (Fin R_k) (Fin L_k) ℂ :=
  H_k * W_k

theorem mimoEffectiveChannel_def {R_k L_k T : ℕ}
    (H_k : Matrix (Fin R_k) (Fin T) ℂ) (W_k : Matrix (Fin T) (Fin L_k) ℂ) :
    mimoEffectiveChannel H_k W_k = H_k * W_k := by
  rfl

/-- Minimum Mean Square Error (MMSE) detection matrix for user $k$:
$\bm G_k^{\mathrm{MMSE}}(\lambda) = (\bm A_k^{\mathrm{H}} \bm A_k + \lambda \bm I)^{-1}
\bm A_k^{\mathrm{H}} \in \mathbb{C}^{L_k \times R_k}$. -/
noncomputable def mimoDetectionMMSE {R_k L_k : ℕ}
    (A_k : Matrix (Fin R_k) (Fin L_k) ℂ) (lam : ℂ) :
    Matrix (Fin L_k) (Fin R_k) ℂ :=
  (A_kᴴ * A_k + lam • 1)⁻¹ * A_kᴴ

theorem mimoDetectionMMSE_def {R_k L_k : ℕ}
    (A_k : Matrix (Fin R_k) (Fin L_k) ℂ) (lam : ℂ) :
    mimoDetectionMMSE A_k lam = (A_kᴴ * A_k + lam • 1)⁻¹ * A_kᴴ := by
  rfl

/-- Inter-user interference covariance matrix at user $k$:
$\bm R_{uu}^k = \bm H_k (\bm W \bm W^{\mathrm{H}} - \bm W_k \bm W_k^{\mathrm{H}})
\bm H_k^{\mathrm{H}} \in \mathbb{C}^{R_k \times R_k}$. -/
def mimoInterferenceCovariance {R_k L_k T : ℕ} {ιL : Type*} [Fintype ιL]
    (H_k : Matrix (Fin R_k) (Fin T) ℂ) (W : Matrix (Fin T) ιL ℂ)
    (W_k : Matrix (Fin T) (Fin L_k) ℂ) :
    Matrix (Fin R_k) (Fin R_k) ℂ :=
  H_k * (W * Wᴴ - W_k * W_kᴴ) * H_kᴴ

theorem mimoInterferenceCovariance_def {R_k L_k T : ℕ} {ιL : Type*} [Fintype ιL]
    (H_k : Matrix (Fin R_k) (Fin T) ℂ) (W : Matrix (Fin T) ιL ℂ)
    (W_k : Matrix (Fin T) (Fin L_k) ℂ) :
    mimoInterferenceCovariance H_k W W_k = H_k * (W * Wᴴ - W_k * W_kᴴ) * H_kᴴ := by
  rfl

/-- MMSE-Interference-Rejection-Combiner (MMSE-IRC) detection matrix for user $k$:
$\bm G_k^{\mathrm{IRC}}(\lambda) = \bm A_k^{\mathrm{H}}
(\bm A_k \bm A_k^{\mathrm{H}} + \bm R_{uu}^k + \lambda \bm I_{R_k})^{-1} \in
\mathbb{C}^{L_k \times R_k}$. -/
noncomputable def mimoDetectionIRC {R_k L_k T : ℕ} {ιL : Type*} [Fintype ιL]
    (H_k : Matrix (Fin R_k) (Fin T) ℂ) (W : Matrix (Fin T) ιL ℂ)
    (W_k : Matrix (Fin T) (Fin L_k) ℂ) (lam : ℂ) :
    Matrix (Fin L_k) (Fin R_k) ℂ :=
  (mimoEffectiveChannel H_k W_k)ᴴ *
    (mimoEffectiveChannel H_k W_k * (mimoEffectiveChannel H_k W_k)ᴴ +
      mimoInterferenceCovariance H_k W W_k + lam • 1)⁻¹

theorem mimoDetectionIRC_def {R_k L_k T : ℕ} {ιL : Type*} [Fintype ιL]
    (H_k : Matrix (Fin R_k) (Fin T) ℂ) (W : Matrix (Fin T) ιL ℂ)
    (W_k : Matrix (Fin T) (Fin L_k) ℂ) (lam : ℂ) :
    mimoDetectionIRC H_k W W_k lam =
      (mimoEffectiveChannel H_k W_k)ᴴ *
        (mimoEffectiveChannel H_k W_k * (mimoEffectiveChannel H_k W_k)ᴴ +
          mimoInterferenceCovariance H_k W W_k + lam • 1)⁻¹ := by
  rfl

/-- Total receive covariance simplification for MMSE-IRC detection:
$\bm A_k \bm A_k^{\mathrm{H}} + \bm R_{uu}^k = (\bm H_k \bm W)(\bm H_k \bm W)^{\mathrm{H}}$, so
$\bm G_k^{\mathrm{IRC}}(\lambda) = (\bm H_k \bm W_k)^{\mathrm{H}}
((\bm H_k \bm W)(\bm H_k \bm W)^{\mathrm{H}} + \lambda \bm I)^{-1}$. -/
theorem mimoDetectionIRC_eq_total_covariance {R_k L_k T : ℕ} {ιL : Type*} [Fintype ιL]
    (H_k : Matrix (Fin R_k) (Fin T) ℂ) (W : Matrix (Fin T) ιL ℂ)
    (W_k : Matrix (Fin T) (Fin L_k) ℂ) (lam : ℂ) :
    mimoDetectionIRC H_k W W_k lam =
      (H_k * W_k)ᴴ * ((H_k * W) * (H_k * W)ᴴ + lam • 1)⁻¹ := by
  rw [mimoDetectionIRC, mimoEffectiveChannel, mimoInterferenceCovariance]
  congr 2
  have hCov :
      H_k * W_k * (H_k * W_k)ᴴ + H_k * (W * Wᴴ - W_k * W_kᴴ) * H_kᴴ =
        H_k * W * (H_k * W)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [hCov]

namespace MimoUserSVD

variable {R_k L_k T : ℕ} (u : MimoUserSVD R_k T) (hL : L_k ≤ R_k)

/-- Unscaled Conjugate Detection matrix $\widehat{\bm G}_k^C =
\widetilde{\bm S}_k^{-1} \widetilde{\bm U}_k \in \mathbb{C}^{L_k \times R_k}$ for user $k$. -/
noncomputable def conjugateBase : Matrix (Fin L_k) (Fin R_k) ℂ :=
  u.tildeSInv hL * u.tildeU hL

theorem conjugateBase_def :
    u.conjugateBase hL = u.tildeSInv hL * u.tildeU hL := by
  rfl

@[simp]
theorem conjugateBase_mul_H :
    u.conjugateBase hL * u.H = u.tildeV hL := by
  rw [conjugateBase, Matrix.mul_assoc, u.tildeU_mul_H hL, ← Matrix.mul_assoc,
    u.tildeSInv_mul_tildeS hL, Matrix.one_mul]

/-- Conjugate Detection (CD) matrix $\bm G_k^C = \bm P_k^{-1} \widetilde{\bm S}_k^{-1}
\widetilde{\bm U}_k = \bm P_k^{-1} \widehat{\bm G}_k^C \in \mathbb{C}^{L_k \times R_k}$
for user $k$ (Equation (8)). -/
noncomputable def detectionConjugate (P_k : Matrix (Fin L_k) (Fin L_k) ℂ) :
    Matrix (Fin L_k) (Fin R_k) ℂ :=
  P_k⁻¹ * u.conjugateBase hL

theorem detectionConjugate_def (P_k : Matrix (Fin L_k) (Fin L_k) ℂ) :
    u.detectionConjugate hL P_k = P_k⁻¹ * u.conjugateBase hL := by
  rfl

@[simp]
theorem detectionConjugate_mul_H (P_k : Matrix (Fin L_k) (Fin L_k) ℂ) :
    u.detectionConjugate hL P_k * u.H = P_k⁻¹ * u.tildeV hL := by
  rw [detectionConjugate, Matrix.mul_assoc, u.conjugateBase_mul_H hL]

end MimoUserSVD

namespace MimoChannelDecomposition

variable {K T : ℕ} {R L : Fin K → ℕ} (d : MimoChannelDecomposition K T R)
  (hL : ∀ k : Fin K, L k ≤ R k)

/-- Block-diagonal multi-user Conjugate Detection matrix
$\bm G^C = \mathrm{bdiag}(\bm G_1^C, \dots, \bm G_K^C) \in \mathbb{C}^{L \times R}$. -/
noncomputable def detectionConjugate
    (P : ∀ k : Fin K, Matrix (Fin (L k)) (Fin (L k)) ℂ) :
    Matrix (Σ k : Fin K, Fin (L k)) (Σ k : Fin K, Fin (R k)) ℂ :=
  Matrix.blockDiagonal' (fun k ↦ (d.user k).detectionConjugate (hL k) (P k))

theorem detectionConjugate_def
    (P : ∀ k : Fin K, Matrix (Fin (L k)) (Fin (L k)) ℂ) :
    d.detectionConjugate hL P =
      Matrix.blockDiagonal' (fun k ↦ (d.user k).detectionConjugate (hL k) (P k)) := by
  rfl

@[simp]
theorem detectionConjugate_mul_H
    (P : ∀ k : Fin K, Matrix (Fin (L k)) (Fin (L k)) ℂ) :
    d.detectionConjugate hL P * d.H =
      Matrix.blockDiagonal' (fun k ↦ (P k)⁻¹) * d.tildeV hL := by
  rw [detectionConjugate, H_def, blockDiagonal'_mul_mimoStackRows, tildeV_def,
    blockDiagonal'_mul_mimoStackRows]
  simp_rw [(d.user _).detectionConjugate_mul_H]

end MimoChannelDecomposition

/-! ### 3. Quality Measures and Power Constraints (Sections 2.4–2.5 & 3.4) -/

/-- Squared Euclidean norm $\|\bm v\|^2 = \sum_i |v_i|^2$ of a complex vector $\bm v$. -/
def mimoVecNormSq {n : Type*} [Fintype n] (v : n → ℂ) : ℝ :=
  ∑ i : n, Complex.normSq (v i)

theorem mimoVecNormSq_def {n : Type*} [Fintype n] (v : n → ℂ) :
    mimoVecNormSq v = ∑ i : n, Complex.normSq (v i) := by
  rfl

theorem mimoVecNormSq_nonneg {n : Type*} [Fintype n] (v : n → ℂ) :
    0 ≤ mimoVecNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

theorem MimoUserSVD.mimoVecNormSq_conjugateBase_row {R_k L_k T : ℕ}
    (u : MimoUserSVD R_k T) (hL : L_k ≤ R_k) (l : Fin L_k) :
    mimoVecNormSq (u.conjugateBase hL l) = 1 / (u.s (Fin.castLE hL l)) ^ 2 := by
  have hUnit : (u.tildeU hL * (u.tildeU hL)ᴴ) l l = 1 := by
    rw [u.tildeU_mul_conjTranspose hL, Matrix.one_apply_eq]
  have hRowNorm : ∑ r : Fin R_k, Complex.normSq (u.tildeU hL l r) = 1 := by
    have hRe := congrArg Complex.re hUnit
    simpa [Matrix.mul_apply, Complex.mul_conj] using hRe
  rw [mimoVecNormSq, MimoUserSVD.conjugateBase, MimoUserSVD.tildeSInv_def]
  simp_rw [Matrix.diagonal_mul]
  have hEach : ∀ r : Fin R_k,
      Complex.normSq ((((u.s (Fin.castLE hL l) : ℂ))⁻¹) * u.tildeU hL l r) =
        (1 / (u.s (Fin.castLE hL l)) ^ 2) * Complex.normSq (u.tildeU hL l r) := by
    intro r
    rw [Complex.normSq_mul, map_inv₀, Complex.normSq_ofReal]
    ring
  simp_rw [hEach, ← Finset.mul_sum, hRowNorm, mul_one]

theorem MimoUserSVD.mimoVecNormSq_detectionConjugate_row {R_k L_k T : ℕ}
    (u : MimoUserSVD R_k T) (hL : L_k ≤ R_k) {p_k : Fin L_k → ℝ}
    (hp : ∀ l, 0 < p_k l) (l : Fin L_k) :
    mimoVecNormSq (u.detectionConjugate hL (mimoPowerMatrix p_k) l) =
      1 / (p_k l * (u.s (Fin.castLE hL l)) ^ 2) := by
  rw [MimoUserSVD.detectionConjugate, mimoPowerMatrix_inv_eq hp, mimoPowerMatrixInv,
    mimoVecNormSq]
  have hEach : ∀ r : Fin R_k,
      Complex.normSq ((Matrix.diagonal (fun i ↦ ((Real.sqrt (p_k i) : ℂ))⁻¹) *
          u.conjugateBase hL) l r) =
        (p_k l)⁻¹ * Complex.normSq (u.conjugateBase hL l r) := by
    intro r
    rw [Matrix.diagonal_mul, Complex.normSq_mul, map_inv₀, Complex.normSq_ofReal,
      Real.mul_self_sqrt (le_of_lt (hp l))]
  simp_rw [hEach, ← Finset.mul_sum, ← mimoVecNormSq_def, u.mimoVecNormSq_conjugateBase_row hL]
  field_simp

/-- Squared Frobenius norm $\|\bm M\|^2 = \sum_{i,j} |M_{i,j}|^2$ of a complex matrix $\bm M$. -/
def mimoFrobNormSq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, Complex.normSq (M i j)

theorem mimoFrobNormSq_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    mimoFrobNormSq M = ∑ i : m, ∑ j : n, Complex.normSq (M i j) := by
  rfl

/-- Squared Euclidean norm $\|\bm w_l\|^2 = \sum_{t=1}^T |W_{t,l}|^2$ of column $l$ of $\bm W$. -/
def mimoColNormSq {T : ℕ} {ιL : Type*} (W : Matrix (Fin T) ιL ℂ) (l : ιL) : ℝ :=
  ∑ t : Fin T, Complex.normSq (W t l)

theorem mimoColNormSq_def {T : ℕ} {ιL : Type*} (W : Matrix (Fin T) ιL ℂ) (l : ιL) :
    mimoColNormSq W l = ∑ t : Fin T, Complex.normSq (W t l) := by
  rfl

theorem mimoColNormSq_nonneg {T : ℕ} {ιL : Type*} (W : Matrix (Fin T) ιL ℂ) (l : ιL) :
    0 ≤ mimoColNormSq W l :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- Squared Euclidean norm $\|\bm w^t\|^2 = \sum_{l=1}^L |W_{t,l}|^2$ of row $t$ of $\bm W$. -/
def mimoRowNormSq {T : ℕ} {ιL : Type*} [Fintype ιL] (W : Matrix (Fin T) ιL ℂ) (t : Fin T) : ℝ :=
  ∑ l : ιL, Complex.normSq (W t l)

theorem mimoRowNormSq_def {T : ℕ} {ιL : Type*} [Fintype ιL]
    (W : Matrix (Fin T) ιL ℂ) (t : Fin T) :
    mimoRowNormSq W t = ∑ l : ιL, Complex.normSq (W t l) := by
  rfl

/-- Complex scalar gain $\bm g_l \bm H_k \bm w_i = \sum_{r=1}^{R_k} g_{l,r} (\bm H_k \bm W)_{r,i}$
coupling layer $i$'s precoding column into layer $l$'s detection row through $\bm H_k$. -/
def mimoLayerCoupling {R_k T : ℕ} {ιL : Type*}
    (H_k : Matrix (Fin R_k) (Fin T) ℂ) (W : Matrix (Fin T) ιL ℂ)
    (g_l : Fin R_k → ℂ) (i : ιL) : ℂ :=
  ∑ r : Fin R_k, g_l r * (H_k * W) r i

theorem mimoLayerCoupling_def {R_k T : ℕ} {ιL : Type*}
    (H_k : Matrix (Fin R_k) (Fin T) ℂ) (W : Matrix (Fin T) ιL ℂ)
    (g_l : Fin R_k → ℂ) (i : ιL) :
    mimoLayerCoupling H_k W g_l i = ∑ r : Fin R_k, g_l r * (H_k * W) r i := by
  rfl

theorem mimoLayerCoupling_eq_mul_apply {R_k L_k T : ℕ} {ιL : Type*}
    (H_k : Matrix (Fin R_k) (Fin T) ℂ) (W : Matrix (Fin T) ιL ℂ)
    (G_k : Matrix (Fin L_k) (Fin R_k) ℂ) (l : Fin L_k) (i : ιL) :
    mimoLayerCoupling H_k W (G_k l) i = (G_k * H_k * W) l i := by
  rw [mimoLayerCoupling, Matrix.mul_assoc, Matrix.mul_apply]

theorem mimoLayerCoupling_blockDiagonal'_eq {K T : ℕ} {R L : Fin K → ℕ}
    (H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ)
    (G : ∀ k : Fin K, Matrix (Fin (L k)) (Fin (R k)) ℂ)
    (W : Matrix (Fin T) (Σ k : Fin K, Fin (L k)) ℂ)
    (k : Fin K) (l : Fin (L k)) (i : Σ k' : Fin K, Fin (L k')) :
    mimoLayerCoupling (H k) W (G k l) i =
      (Matrix.blockDiagonal' G * mimoStackRows H * W) ⟨k, l⟩ i := by
  rw [mimoLayerCoupling_eq_mul_apply, blockDiagonal'_mul_mimoStackRows]
  simp [Matrix.mul_apply]

/-- Per-layer Signal-to-Interference-and-Noise Ratio (Equation (9)). -/
noncomputable def mimoSymbolSINR {R_k T : ℕ} {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (W : Matrix (Fin T) ιL ℂ) (H_k : Matrix (Fin R_k) (Fin T) ℂ)
    (g_l : Fin R_k → ℂ) (sigmaSq : ℝ) (l : ιL) : ℝ :=
  Complex.normSq (mimoLayerCoupling H_k W g_l l) /
    ((∑ i ∈ Finset.univ.erase l, Complex.normSq (mimoLayerCoupling H_k W g_l i)) +
      sigmaSq * mimoVecNormSq g_l)

theorem mimoSymbolSINR_def {R_k T : ℕ} {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (W : Matrix (Fin T) ιL ℂ) (H_k : Matrix (Fin R_k) (Fin T) ℂ)
    (g_l : Fin R_k → ℂ) (sigmaSq : ℝ) (l : ιL) :
    mimoSymbolSINR W H_k g_l sigmaSq l =
      Complex.normSq (mimoLayerCoupling H_k W g_l l) /
        ((∑ i ∈ Finset.univ.erase l, Complex.normSq (mimoLayerCoupling H_k W g_l i)) +
          sigmaSq * mimoVecNormSq g_l) := by
  rfl

/-- Exponential Effective SINR Mapping (EESM, Equation (10)). -/
noncomputable def mimoEffectiveSINRExp {ιL : Type*}
    (beta : ℝ) (layers : Finset ιL) (sinr : ιL → ℝ) : ℝ :=
  -beta * Real.log ((1 / (layers.card : ℝ)) * ∑ l ∈ layers, Real.exp (-sinr l / beta))

theorem mimoEffectiveSINRExp_def {ιL : Type*}
    (beta : ℝ) (layers : Finset ιL) (sinr : ιL → ℝ) :
    mimoEffectiveSINRExp beta layers sinr =
      -beta * Real.log ((1 / (layers.card : ℝ)) * ∑ l ∈ layers, Real.exp (-sinr l / beta)) := by
  rfl

/-- Geometric-mean Effective SINR across user $k$'s layers $\mathcal{L}_k$ (Equation (20)). -/
noncomputable def mimoEffectiveSINRGeom {ιL : Type*}
    (layers : Finset ιL) (sinr : ιL → ℝ) : ℝ :=
  (∏ l ∈ layers, sinr l) ^ (1 / (layers.card : ℝ))

theorem mimoEffectiveSINRGeom_def {ιL : Type*}
    (layers : Finset ιL) (sinr : ιL → ℝ) :
    mimoEffectiveSINRGeom layers sinr = (∏ l ∈ layers, sinr l) ^ (1 / (layers.card : ℝ)) := by
  rfl

/-- Single-user geometric-mean Effective SINR under Conjugate Detection (Equation (21)). -/
noncomputable def mimoSingleUserEffectiveSINR {L_k : ℕ}
    (s p : Fin L_k → ℝ) (sigmaSq : ℝ) : ℝ :=
  (1 / sigmaSq) * (∏ l : Fin L_k, (s l ^ 2 * p l)) ^ (1 / (L_k : ℝ))

theorem mimoSingleUserEffectiveSINR_def {L_k : ℕ}
    (s p : Fin L_k → ℝ) (sigmaSq : ℝ) :
    mimoSingleUserEffectiveSINR s p sigmaSq =
      (1 / sigmaSq) * (∏ l : Fin L_k, (s l ^ 2 * p l)) ^ (1 / (L_k : ℝ)) := by
  rfl

/-- System sum Spectral Efficiency (Equation (11)). -/
noncomputable def mimoSpectralEfficiency {K : ℕ}
    (L : Fin K → ℕ) (sinrEff : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, (L k : ℝ) * Real.logb 2 (1 + sinrEff k)

theorem mimoSpectralEfficiency_def {K : ℕ}
    (L : Fin K → ℕ) (sinrEff : Fin K → ℝ) :
    mimoSpectralEfficiency L sinrEff =
      ∑ k : Fin K, (L k : ℝ) * Real.logb 2 (1 + sinrEff k) := by
  rfl

/-- Total transmit power $\|\bm W' \bm P\|^2 = \sum_{l=1}^L \|\bm w'_l\|^2 p_l$ (Equation (12a)). -/
def mimoTotalPower {T : ℕ} {ιL : Type*} [Fintype ιL]
    (W' : Matrix (Fin T) ιL ℂ) (p : ιL → ℝ) : ℝ :=
  ∑ l : ιL, mimoColNormSq W' l * p l

theorem mimoTotalPower_def {T : ℕ} {ιL : Type*} [Fintype ιL]
    (W' : Matrix (Fin T) ιL ℂ) (p : ιL → ℝ) :
    mimoTotalPower W' p = ∑ l : ιL, mimoColNormSq W' l * p l := by
  rfl

/-- Transmit power $\|\bm w'_t \bm p\|^2 = \sum_{l=1}^L |W'_{t,l}|^2 p_l$ at antenna $t$
(Equation (12b)). -/
def mimoAntennaPower {T : ℕ} {ιL : Type*} [Fintype ιL]
    (W' : Matrix (Fin T) ιL ℂ) (p : ιL → ℝ) (t : Fin T) : ℝ :=
  ∑ l : ιL, Complex.normSq (W' t l) * p l

theorem mimoAntennaPower_def {T : ℕ} {ιL : Type*} [Fintype ιL]
    (W' : Matrix (Fin T) ιL ℂ) (p : ιL → ℝ) (t : Fin T) :
    mimoAntennaPower W' p t = ∑ l : ιL, Complex.normSq (W' t l) * p l := by
  rfl

theorem sum_mimoAntennaPower_eq_mimoTotalPower {T : ℕ} {ιL : Type*} [Fintype ιL]
    (W' : Matrix (Fin T) ιL ℂ) (p : ιL → ℝ) :
    (∑ t : Fin T, mimoAntennaPower W' p t) = mimoTotalPower W' p := by
  simp only [mimoAntennaPower, mimoTotalPower, mimoColNormSq, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem mimoRowNormSq_mul_mimoPowerMatrix {T : ℕ} {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (W' : Matrix (Fin T) ιL ℂ) {p : ιL → ℝ} (hp : ∀ l, 0 ≤ p l) (t : Fin T) :
    mimoRowNormSq (W' * mimoPowerMatrix p) t = mimoAntennaPower W' p t := by
  rw [mimoRowNormSq, mimoAntennaPower]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mimoPowerMatrix, Matrix.mul_diagonal, Complex.normSq_mul, Complex.normSq_ofReal,
    Real.mul_self_sqrt (hp l)]

theorem mimoFrobNormSq_mul_mimoPowerMatrix {T : ℕ} {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (W' : Matrix (Fin T) ιL ℂ) {p : ιL → ℝ} (hp : ∀ l, 0 ≤ p l) :
    mimoFrobNormSq (W' * mimoPowerMatrix p) = mimoTotalPower W' p := by
  change (∑ t : Fin T, mimoRowNormSq (W' * mimoPowerMatrix p) t) = mimoTotalPower W' p
  simp_rw [mimoRowNormSq_mul_mimoPowerMatrix W' hp, sum_mimoAntennaPower_eq_mimoTotalPower]

/-- Total Power Constraint feasibility (TPC, Equation (12a)): positive layer powers $p_l > 0$
with $\|\bm W' \bm P\|^2 = \sum_{l=1}^L \|\bm w'_l\|^2 p_l \le P$. -/
def IsTotalPowerFeasible {T : ℕ} {ιL : Type*} [Fintype ιL]
    (W' : Matrix (Fin T) ιL ℂ) (p : ιL → ℝ) (P_tot : ℝ) : Prop :=
  (∀ l : ιL, 0 < p l) ∧ mimoTotalPower W' p ≤ P_tot

theorem isTotalPowerFeasible_def {T : ℕ} {ιL : Type*} [Fintype ιL]
    (W' : Matrix (Fin T) ιL ℂ) (p : ιL → ℝ) (P_tot : ℝ) :
    IsTotalPowerFeasible W' p P_tot = ((∀ l : ιL, 0 < p l) ∧ mimoTotalPower W' p ≤ P_tot) := by
  rfl

@[simp, grind =]
theorem isTotalPowerFeasible_iff {T : ℕ} {ιL : Type*} [Fintype ιL]
    (W' : Matrix (Fin T) ιL ℂ) (p : ιL → ℝ) (P_tot : ℝ) :
    IsTotalPowerFeasible W' p P_tot ↔ (∀ l : ιL, 0 < p l) ∧ mimoTotalPower W' p ≤ P_tot := by
  rfl

/-- Per-Antenna Power Constraint feasibility (PAPC, Equation (12b)): positive layer powers
$p_l > 0$ with $\|\bm w'_t \bm p\|^2 = \sum_{l=1}^L |W'_{t,l}|^2 p_l \le P / T$ for all $t$. -/
def IsPerAntennaPowerFeasible {T : ℕ} {ιL : Type*} [Fintype ιL]
    (W' : Matrix (Fin T) ιL ℂ) (p : ιL → ℝ) (P_tot : ℝ) : Prop :=
  (∀ l : ιL, 0 < p l) ∧ ∀ t : Fin T, mimoAntennaPower W' p t ≤ P_tot / (T : ℝ)

theorem isPerAntennaPowerFeasible_def {T : ℕ} {ιL : Type*} [Fintype ιL]
    (W' : Matrix (Fin T) ιL ℂ) (p : ιL → ℝ) (P_tot : ℝ) :
    IsPerAntennaPowerFeasible W' p P_tot =
      ((∀ l : ιL, 0 < p l) ∧ ∀ t : Fin T, mimoAntennaPower W' p t ≤ P_tot / (T : ℝ)) := by
  rfl

@[simp, grind =]
theorem isPerAntennaPowerFeasible_iff {T : ℕ} {ιL : Type*} [Fintype ιL]
    (W' : Matrix (Fin T) ιL ℂ) (p : ιL → ℝ) (P_tot : ℝ) :
    IsPerAntennaPowerFeasible W' p P_tot ↔
      (∀ l : ιL, 0 < p l) ∧ ∀ t : Fin T, mimoAntennaPower W' p t ≤ P_tot / (T : ℝ) := by
  rfl

theorem IsPerAntennaPowerFeasible.toTotalPowerFeasible
    {T : ℕ} {ιL : Type*} [Fintype ιL] {W' : Matrix (Fin T) ιL ℂ} {p : ιL → ℝ} {P_tot : ℝ}
    (hT : 0 < T) (hPAPC : IsPerAntennaPowerFeasible W' p P_tot) :
    IsTotalPowerFeasible W' p P_tot := by
  refine ⟨hPAPC.1, ?_⟩
  rw [← sum_mimoAntennaPower_eq_mimoTotalPower]
  have hSum : (∑ t : Fin T, mimoAntennaPower W' p t) ≤ ∑ _t : Fin T, P_tot / (T : ℝ) :=
    Finset.sum_le_sum fun t _ ↦ hPAPC.2 t
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hT)
  simpa [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hTne] using hSum

/-! ### 4. Non-Degenerate Multi-User Multi-Antenna Benchmark Channel -/

/-- Distinct positive singular values $(2, 1)$ in decreasing order for a 2-antenna user. -/
def benchmarkSingularValues (r : Fin 2) : ℝ :=
  2 - (r : ℝ)

theorem benchmarkSingularValues_pos (r : Fin 2) : 0 < benchmarkSingularValues r := by
  rw [benchmarkSingularValues]
  have hr : (r : ℝ) < 2 := by exact_mod_cast r.isLt
  linarith

theorem benchmarkSingularValues_antitone : Antitone benchmarkSingularValues := by
  intro r₁ r₂ hle
  rw [benchmarkSingularValues, benchmarkSingularValues]
  have hr : (r₁ : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast hle
  linarith

/-- Right singular vector matrix $\bm V_0 \in \mathbb{C}^{2 \times 4}$ for benchmark user $0$,
spanning transmit antennas $0$ and $1$. -/
def benchmarkV0 : Matrix (Fin 2) (Fin 4) ℂ :=
  Matrix.of fun r t ↦ if (r : ℕ) = (t : ℕ) then 1 else 0

/-- Right singular vector matrix $\bm V_1 \in \mathbb{C}^{2 \times 4}$ for benchmark user $1$,
with rows $(0, 3/5, 0, 4/5)$ and $(0, 0, 1, 0)$ partially overlapping user $0$ at antenna $1$
while keeping all four combined rows linearly independent. -/
noncomputable def benchmarkV1 : Matrix (Fin 2) (Fin 4) ℂ :=
  Matrix.of fun r t ↦
    if r = 0 then
      if t = 1 then (3 / 5 : ℂ) else if t = 3 then (4 / 5 : ℂ) else 0
    else
      if t = 2 then 1 else 0

@[simp]
theorem benchmarkV0_mul_conjTranspose : benchmarkV0 * benchmarkV0ᴴ = 1 := by
  ext r₁ r₂
  fin_cases r₁ <;> fin_cases r₂ <;>
    simp [benchmarkV0, Matrix.mul_apply, Fin.sum_univ_four]

@[simp]
theorem benchmarkV1_mul_conjTranspose : benchmarkV1 * benchmarkV1ᴴ = 1 := by
  ext r₁ r₂
  fin_cases r₁ <;> fin_cases r₂
  · simp [benchmarkV1, Matrix.mul_apply, Fin.sum_univ_four, map_ofNat]; norm_num
  · simp [benchmarkV1, Matrix.mul_apply]
  · simp [benchmarkV1, Matrix.mul_apply]
  · simp [benchmarkV1, Matrix.mul_apply]

/-- Benchmark user $0$ SVD on $R_0 = 2$ receive and $T = 4$ transmit antennas. -/
def benchmarkUser0 : MimoUserSVD 2 4 where
  U := 1
  s := benchmarkSingularValues
  V := benchmarkV0
  u_mul_conjTranspose := by simp
  conjTranspose_mul_u := by simp
  v_mul_conjTranspose := benchmarkV0_mul_conjTranspose
  s_pos := benchmarkSingularValues_pos
  s_antitone := benchmarkSingularValues_antitone

/-- Benchmark user $1$ SVD on $R_1 = 2$ receive and $T = 4$ transmit antennas. -/
noncomputable def benchmarkUser1 : MimoUserSVD 2 4 where
  U := 1
  s := benchmarkSingularValues
  V := benchmarkV1
  u_mul_conjTranspose := by simp
  conjTranspose_mul_u := by simp
  v_mul_conjTranspose := benchmarkV1_mul_conjTranspose
  s_pos := benchmarkSingularValues_pos
  s_antitone := benchmarkSingularValues_antitone

/-- Non-degenerate 2-user, 4-transmit-antenna, 2-receive-antenna-per-user MIMO channel
decomposition with distinct positive singular values $(2, 1)$, non-zero inter-user interference
correlation $\bm C \ne \bm O$, and invertible Gram matrix $\bm V \bm V^{\mathrm{H}}$. -/
noncomputable def benchmarkChannelDecomposition :
    MimoChannelDecomposition 2 4 (fun _ ↦ 2) where
  user k := if k = 0 then benchmarkUser0 else benchmarkUser1

theorem benchmarkSingularValues_def (r : Fin 2) :
    benchmarkSingularValues r = 2 - (r : ℝ) := by
  rfl

@[simp, grind =]
theorem benchmarkV0_apply (r : Fin 2) (t : Fin 4) :
    benchmarkV0 r t = if (r : ℕ) = (t : ℕ) then 1 else 0 := by
  rfl

@[simp, grind =]
theorem benchmarkV1_apply (r : Fin 2) (t : Fin 4) :
    benchmarkV1 r t = if r = 0 then
      (if t = 1 then (3 / 5 : ℂ) else if t = 3 then (4 / 5 : ℂ) else 0)
    else if t = 2 then 1 else 0 := by
  rfl

@[simp]
theorem benchmarkUser0_V : benchmarkUser0.V = benchmarkV0 := by rfl

@[simp]
theorem benchmarkUser0_s : benchmarkUser0.s = benchmarkSingularValues := by rfl

@[simp]
theorem benchmarkUser1_V : benchmarkUser1.V = benchmarkV1 := by rfl

@[simp]
theorem benchmarkUser1_s : benchmarkUser1.s = benchmarkSingularValues := by rfl

@[simp]
theorem benchmarkChannelDecomposition_user (k : Fin 2) :
    benchmarkChannelDecomposition.user k = if k = 0 then benchmarkUser0 else benchmarkUser1 := by
  rfl

theorem benchmarkChannelDecomposition_C_ne_zero :
    benchmarkChannelDecomposition.C ≠ 0 := by
  rw [benchmarkChannelDecomposition.interferenceCorrelation_ne_zero_iff]
  refine ⟨0, 1, by decide, ?_⟩
  intro hZero
  have hEntry :
      ((benchmarkChannelDecomposition.user 0).V *
        (benchmarkChannelDecomposition.user 1).Vᴴ) 1 0 = 0 := by
    rw [hZero]; rfl
  have hCalc :
      ((benchmarkChannelDecomposition.user 0).V *
        (benchmarkChannelDecomposition.user 1).Vᴴ) 1 0 = (3 / 5 : ℂ) := by
    simp [benchmarkChannelDecomposition, benchmarkUser0, benchmarkUser1,
      benchmarkV0, benchmarkV1, Matrix.mul_apply, Fin.sum_univ_four, map_ofNat]
  rw [hCalc] at hEntry
  norm_num at hEntry

theorem benchmarkChannelDecomposition_isUnit_det_V_mul_conjTranspose :
    IsUnit (benchmarkChannelDecomposition.V * benchmarkChannelDecomposition.Vᴴ).det := by
  let W_inv : Matrix (Fin 4) (Σ _k : Fin 2, Fin 2) ℂ :=
    Matrix.of fun t ⟨k, r⟩ ↦
      if k = 0 then
        if r = 0 then (if t = 0 then 1 else 0)
        else (if t = 1 then 1 else if t = 3 then -(3 / 4 : ℂ) else 0)
      else
        if r = 0 then (if t = 3 then (5 / 4 : ℂ) else 0)
        else (if t = 2 then 1 else 0)
  have hRight : benchmarkChannelDecomposition.V * W_inv = 1 := by
    ext ⟨k₁, r₁⟩ ⟨k₂, r₂⟩
    fin_cases k₁ <;> fin_cases r₁ <;> fin_cases k₂ <;> fin_cases r₂ <;>
      simp [W_inv, MimoChannelDecomposition.V_def, benchmarkChannelDecomposition, benchmarkUser0,
        benchmarkUser1, benchmarkV0, benchmarkV1, Matrix.mul_apply, Fin.sum_univ_four]
  have hLeft : W_inv * benchmarkChannelDecomposition.V = 1 := by
    ext t₁ t₂
    fin_cases t₁ <;> fin_cases t₂ <;>
      simp [W_inv, MimoChannelDecomposition.V_def, benchmarkChannelDecomposition, benchmarkUser0,
        benchmarkUser1, benchmarkV0, benchmarkV1, Matrix.mul_apply, Fintype.sum_sigma,
        Fin.sum_univ_two]
  have hFull :
      (benchmarkChannelDecomposition.V * benchmarkChannelDecomposition.Vᴴ) *
        (W_invᴴ * W_inv) = 1 := by
    calc
      (benchmarkChannelDecomposition.V * benchmarkChannelDecomposition.Vᴴ) * (W_invᴴ * W_inv)
          = benchmarkChannelDecomposition.V *
              (W_inv * benchmarkChannelDecomposition.V)ᴴ * W_inv := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by
            rw [hLeft, Matrix.conjTranspose_one, Matrix.mul_one, hRight]
  exact IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, hFull, Matrix.det_one])

end Papers.arxiv_2201_08068
