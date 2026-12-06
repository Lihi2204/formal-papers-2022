module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohammad Pirani, Mehdi Hosseinzadeh,
Joshua A. Taylor, and Bruno Sinopoli, "Optimal Active Fault Detection in Inverter-Based Grids",
arXiv:2209.06760 (v1), https://arxiv.org/abs/2209.06760. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.KalmanRecursion

/-!
# Shared Carriers and Definitions for Active Fault Detection (`arXiv:2209.06760v1`)

Core domain carriers, well-posedness predicates, and classification loss predicates shared across
`InverterControl`, `InverterModel`, `KalmanMoments`, `KalmanPosterior`, `BinaryDetection`,
`Bhattacharyya`, `PerturbationDesign`, and `OptimalPerturbation`.
-/

public section

open Matrix ProbabilityTheory Real Set

namespace Papers.arxiv_2209_06760

/-! ### 1. Inverter Circuit Parameters -/

/-- Physical circuit parameters and cascaded outer-voltage / inner-current PI controller gains of a
three-phase balanced inverter-based distributed generator with resistive load. -/
@[ext]
structure InverterCircuit where
  /-- Outer PCC voltage PI proportional gain $k_p^V$. -/
  kpV : ℝ
  /-- Outer PCC voltage PI integral gain $k_i^V$. -/
  kiV : ℝ
  /-- Inner converter-current PI proportional gain $k_p^I$. -/
  kpI : ℝ
  /-- Inner converter-current PI integral gain $k_i^I$. -/
  kiI : ℝ
  /-- Inverter DC-link voltage $V_{\mathrm{DC}}$. -/
  vDC : ℝ
  /-- Converter filter series resistance $R_1$. -/
  R1 : ℝ
  /-- Converter filter series inductance $L_1$. -/
  L1 : ℝ
  /-- Equivalent PCC resistive load $R$. -/
  R : ℝ

/-- Strictly positive physicality condition on all gains, DC-link voltage, filter impedance, and
load resistance of an `InverterCircuit`. -/
@[expose] def InverterCircuit.IsPhysical (p : InverterCircuit) : Prop :=
  0 < p.kpV ∧ 0 < p.kiV ∧ 0 < p.kpI ∧ 0 < p.kiI ∧ 0 < p.vDC ∧ 0 < p.R1 ∧ 0 < p.L1 ∧ 0 < p.R

lemma InverterCircuit.isPhysical_def (p : InverterCircuit) :
    p.IsPhysical = (0 < p.kpV ∧ 0 < p.kiV ∧ 0 < p.kpI ∧ 0 < p.kiI ∧
      0 < p.vDC ∧ 0 < p.R1 ∧ 0 < p.L1 ∧ 0 < p.R) := rfl

@[simp, grind =] lemma InverterCircuit.isPhysical_iff (p : InverterCircuit) :
    p.IsPhysical ↔ 0 < p.kpV ∧ 0 < p.kiV ∧ 0 < p.kpI ∧ 0 < p.kiI ∧
      0 < p.vDC ∧ 0 < p.R1 ∧ 0 < p.L1 ∧ 0 < p.R := Iff.rfl

/-- Concrete physical inverter and controller parameters from Section IV (`R = 10`, `R_1 = 1.5e-3`,
`L_1 = 0.3`, `V_DC = 150`, `kpV = 0.1`, `kiV = 8`, `kpI = 170`, `kiI = 100`). -/
@[expose] noncomputable def paperInverterCircuit : InverterCircuit :=
  ⟨1 / 10, 8, 170, 100, 150, 3 / 2000, 3 / 10, 10⟩

lemma paperInverterCircuit_def :
    paperInverterCircuit = ⟨1 / 10, 8, 170, 100, 150, 3 / 2000, 3 / 10, 10⟩ := rfl

@[simp, grind =] lemma paperInverterCircuit_kpV : paperInverterCircuit.kpV = 1 / 10 := rfl
@[simp, grind =] lemma paperInverterCircuit_kiV : paperInverterCircuit.kiV = 8 := rfl
@[simp, grind =] lemma paperInverterCircuit_kpI : paperInverterCircuit.kpI = 170 := rfl
@[simp, grind =] lemma paperInverterCircuit_kiI : paperInverterCircuit.kiI = 100 := rfl
@[simp, grind =] lemma paperInverterCircuit_vDC : paperInverterCircuit.vDC = 150 := rfl
@[simp, grind =] lemma paperInverterCircuit_R1 : paperInverterCircuit.R1 = 3 / 2000 := rfl
@[simp, grind =] lemma paperInverterCircuit_L1 : paperInverterCircuit.L1 = 3 / 10 := rfl
@[simp, grind =] lemma paperInverterCircuit_R : paperInverterCircuit.R = 10 := rfl

/-- The Section IV simulation parameters satisfy `InverterCircuit.IsPhysical`. -/
theorem isPhysical_paperInverterCircuit : paperInverterCircuit.IsPhysical := by
  simp only [InverterCircuit.isPhysical_iff, paperInverterCircuit_kpV, paperInverterCircuit_kiV,
    paperInverterCircuit_kpI, paperInverterCircuit_kiI, paperInverterCircuit_vDC,
    paperInverterCircuit_R1, paperInverterCircuit_L1, paperInverterCircuit_R]
  norm_num

/-! ### 2. Discrete-Time LTI State-Space Mode Carrier -/

/-- Discrete-time linear time-invariant state-space realization with initial and noise covariances
for a single mode $i \in \{h, f\}$. -/
@[ext]
structure DiscreteStateSpace (nx nu nz : Type*) where
  /-- State transition matrix $A_i \in \mathbb{R}^{n_x \times n_x}$. -/
  A : Matrix nx nx ℝ
  /-- Input matrix $B_i \in \mathbb{R}^{n_x \times n_u}$. -/
  B : Matrix nx nu ℝ
  /-- Output observation matrix $C_i \in \mathbb{R}^{n_z \times n_x}$. -/
  C : Matrix nz nx ℝ
  /-- Initial state mean $\bar{x}_{0|i} \in \mathbb{R}^{n_x}$. -/
  mean0 : nx → ℝ
  /-- Initial state covariance $\Sigma_0 \in \mathbb{R}^{n_x \times n_x}$. -/
  cov0 : Matrix nx nx ℝ
  /-- Process noise covariance $\Sigma_w \in \mathbb{R}^{n_x \times n_x}$. -/
  covW : Matrix nx nx ℝ
  /-- Measurement noise covariance $\Sigma_v \in \mathbb{R}^{n_z \times n_z}$. -/
  covV : Matrix nz nz ℝ

/-- Covariance well-posedness for a discrete-time LTI state-space mode: $\Sigma_0 \succeq 0$,
$\Sigma_w \succeq 0$, and $\Sigma_v \succ 0$. -/
@[expose] def DiscreteStateSpace.IsWellPosed {nx nu nz : Type*} (M : DiscreteStateSpace nx nu nz) :
    Prop :=
  M.cov0.PosSemidef ∧ M.covW.PosSemidef ∧ M.covV.PosDef

lemma DiscreteStateSpace.isWellPosed_def {nx nu nz : Type*} (M : DiscreteStateSpace nx nu nz) :
    M.IsWellPosed = (M.cov0.PosSemidef ∧ M.covW.PosSemidef ∧ M.covV.PosDef) := rfl

@[simp, grind =]
lemma DiscreteStateSpace.isWellPosed_iff {nx nu nz : Type*} {M : DiscreteStateSpace nx nu nz} :
    M.IsWellPosed ↔ M.cov0.PosSemidef ∧ M.covW.PosSemidef ∧ M.covV.PosDef := Iff.rfl

/-- Bridge from `DiscreteStateSpace.IsWellPosed` to stationary
`ProbabilityTheory.IsWellPosedStateSpaceCov`. -/
theorem DiscreteStateSpace.IsWellPosed.isWellPosedStateSpaceCov {nx nu nz : Type*}
    {M : DiscreteStateSpace nx nu nz} (hM : M.IsWellPosed) :
    IsWellPosedStateSpaceCov M.cov0 (fun _ ↦ M.covW) (fun _ ↦ M.covV) :=
  (isWellPosedStateSpaceCov_iff M.cov0 (fun _ ↦ M.covW) (fun _ ↦ M.covV)).mpr
    ⟨hM.1, fun _ ↦ hM.2.1, fun _ ↦ hM.2.2⟩

/-! ### 3. Mode Classification Losses and Perturbation Constraint Sets -/

/-- Zero-one mode classification loss: `0` when the estimated mode `κHat` matches the true mode `κ`
and `1` otherwise. -/
@[expose] def zeroOneModeLoss (κ κHat : Bool) : ℝ :=
  if κHat = κ then 0 else 1

lemma zeroOneModeLoss_def (κ κHat : Bool) :
    zeroOneModeLoss κ κHat = if κHat = κ then 0 else 1 := rfl

@[simp, grind =]
theorem zeroOneModeLoss_self (κ : Bool) : zeroOneModeLoss κ κ = 0 := by
  simp [zeroOneModeLoss_def]

@[simp, grind =]
theorem zeroOneModeLoss_of_ne {κ κHat : Bool} (h : κHat ≠ κ) :
    zeroOneModeLoss κ κHat = 1 := by
  simp [zeroOneModeLoss_def, h]

/-- Predicate on binary mode loss functions `loss : Bool → Bool → ℝ` requiring zero penalty on
correct mode identification and misclassification penalties in `[0, 1]`. -/
@[expose] def IsUnitBoundedModeLoss (loss : Bool → Bool → ℝ) : Prop :=
  (∀ b, loss b b = 0) ∧ ∀ b₁ b₂, 0 ≤ loss b₁ b₂ ∧ loss b₁ b₂ ≤ 1

lemma isUnitBoundedModeLoss_def (loss : Bool → Bool → ℝ) :
    IsUnitBoundedModeLoss loss =
      ((∀ b, loss b b = 0) ∧ ∀ b₁ b₂, 0 ≤ loss b₁ b₂ ∧ loss b₁ b₂ ≤ 1) := rfl

@[simp, grind =]
theorem isUnitBoundedModeLoss_iff {loss : Bool → Bool → ℝ} :
    IsUnitBoundedModeLoss loss ↔
      (∀ b, loss b b = 0) ∧ ∀ b₁ b₂, 0 ≤ loss b₁ b₂ ∧ loss b₁ b₂ ≤ 1 := Iff.rfl

/-- `zeroOneModeLoss` is a unit-bounded mode loss. -/
theorem isUnitBoundedModeLoss_zeroOneModeLoss : IsUnitBoundedModeLoss zeroOneModeLoss := by
  rw [isUnitBoundedModeLoss_iff]
  refine ⟨zeroOneModeLoss_self, fun b₁ b₂ ↦ ?_⟩
  by_cases h : b₂ = b₁
  · subst h; simp
  · simp [zeroOneModeLoss_of_ne h]

attribute [nolint defsWithUnderscore]
  InverterCircuit.kpV InverterCircuit.kiV InverterCircuit.kpI InverterCircuit.kiI
  InverterCircuit.vDC InverterCircuit.R1 InverterCircuit.L1 InverterCircuit.R
  InverterCircuit.IsPhysical paperInverterCircuit
  DiscreteStateSpace.A DiscreteStateSpace.B DiscreteStateSpace.C DiscreteStateSpace.mean0
  DiscreteStateSpace.cov0 DiscreteStateSpace.covW DiscreteStateSpace.covV
  DiscreteStateSpace.IsWellPosed zeroOneModeLoss IsUnitBoundedModeLoss

end Papers.arxiv_2209_06760
