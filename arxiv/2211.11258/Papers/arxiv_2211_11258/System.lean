module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Muhammad Umar B. Niazi, Philip E. Paré,
and Karl H. Johansson, "Feedback Design for Devising Optimal Epidemic Control Policies",
arXiv:2211.11258v2 (source file arXiv_-_01Apr23.tex, 2023-04-01; initial arXiv 2022-11-21),
https://arxiv.org/abs/2211.11258.
Original paper copyright (c) 2022-2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Generic Epidemic Dynamical Systems, Norms, Optimization Formulations, and Identifiability

This module formalizes the notations (Section 1), generic nonlinear epidemic system, Lipschitz
characterization, uncertain input-output data, and constrained optimal control formulation
(Section 2), optimization problem definitions (Section 3), and local identifiability and
observability definitions (Section 4) from Niazi, Paré, and Johansson,
*Feedback Design for Devising Optimal Epidemic Control Policies* (`arXiv:2211.11258v2`,
source file `arXiv_-_01Apr23.tex`).

## Main declarations

- **Matrix & signal norms**: `Papers.arxiv_2211_11258.symPart`,
  `Papers.arxiv_2211_11258.sigmaMax`, `Papers.arxiv_2211_11258.signalLInfNorm`,
  `Papers.arxiv_2211_11258.euclideanNorm_eq_sqrt_dotProduct`,
  `Papers.arxiv_2211_11258.sigmaMax_eq_l2_opNorm`,
  `Papers.arxiv_2211_11258.norm_toEuclideanLin_le_sigmaMax_mul`,
  `Papers.arxiv_2211_11258.norm_apply_le_signalLInfNorm_of_continuousWithinAt`,
  `Papers.arxiv_2211_11258.signalLInfNorm_le_of_forall_mem_Icc`.
- **Generic nonlinear epidemic system**: `Papers.arxiv_2211_11258.IsZeroOneMatrix`,
  `Papers.arxiv_2211_11258.IsSystemTrajectoryOn`,
  `Papers.arxiv_2211_11258.IsSystemCaratheodoryOn`,
  `Papers.arxiv_2211_11258.IsOutputLipschitzOn`,
  `Papers.arxiv_2211_11258.IsGlobalFirstArgLipschitz`,
  `Papers.arxiv_2211_11258.jacobianLipschitzConst`,
  `Papers.arxiv_2211_11258.isOutputLipschitzOn_of_sigmaMax_fderiv_le`,
  `Papers.arxiv_2211_11258.isOutputLipschitzOn_jacobianLipschitzConst`.
- **Input-output data, cost, & Section 3 problems**:
  `Papers.arxiv_2211_11258.IsInputOutputDataOn`,
  `Papers.arxiv_2211_11258.predictedCost`, `Papers.arxiv_2211_11258.TrajectoryConstraintsHold`,
  `Papers.arxiv_2211_11258.IsParamEstMinimizer`, `Papers.arxiv_2211_11258.IsStateEstMinimizer`,
  `Papers.arxiv_2211_11258.IsOptimalControl`.
- **Local identifiability & observability**: `Papers.arxiv_2211_11258.IsLocallyIdentifiable`,
  `Papers.arxiv_2211_11258.IsLocallyObservable`,
  `Papers.arxiv_2211_11258.isLocallyObservable_linear_of_isObservable`.

## Source correspondence

- Source file: `arXiv_-_01Apr23.tex` (`arXiv:2211.11258v2`).
- Section 1 Notations (`arXiv_-_01Apr23.tex:154-157`):
  `Papers.arxiv_2211_11258.euclideanNorm_eq_sqrt_dotProduct`,
  `Papers.arxiv_2211_11258.signalLInfNorm`, `Papers.arxiv_2211_11258.sigmaMax`,
  `Papers.arxiv_2211_11258.symPart`.
- Section 2:
  - Eqs. `(1a)`–`(1b)` (`arXiv_-_01Apr23.tex:162-170`):
    `Papers.arxiv_2211_11258.IsZeroOneMatrix`, `Papers.arxiv_2211_11258.IsSystemTrajectoryOn`,
    `Papers.arxiv_2211_11258.IsSystemCaratheodoryOn`.
  - Eqs. `(2)`–`(3)` (`arXiv_-_01Apr23.tex:184-190`):
    `Papers.arxiv_2211_11258.IsOutputLipschitzOn`,
    `Papers.arxiv_2211_11258.jacobianLipschitzConst`,
    `Papers.arxiv_2211_11258.isOutputLipschitzOn_of_sigmaMax_fderiv_le`,
    `Papers.arxiv_2211_11258.isOutputLipschitzOn_jacobianLipschitzConst`.
  - Eqs. `(4a)`–`(4b)` (`arXiv_-_01Apr23.tex:199-205`):
    `Papers.arxiv_2211_11258.IsInputOutputDataOn`.
  - Eqs. `(5)`–`(6)` (`arXiv_-_01Apr23.tex:210-219`):
    `Papers.arxiv_2211_11258.predictedCost`,
    `Papers.arxiv_2211_11258.TrajectoryConstraintsHold`.
- Section 3:
  - Eq. `(7)` (`arXiv_-_01Apr23.tex:246-248`): `Papers.arxiv_2211_11258.IsParamEstMinimizer`.
  - Eq. `(8)` (`arXiv_-_01Apr23.tex:252-255`): `Papers.arxiv_2211_11258.IsStateEstMinimizer`.
  - Eq. `(9a)` (`arXiv_-_01Apr23.tex:259-269`): `Papers.arxiv_2211_11258.IsOptimalControl`.
- Section 4:
  - Definition 4.1 (`Locally identifiable`, `arXiv_-_01Apr23.tex:323-328`):
    `Papers.arxiv_2211_11258.IsLocallyIdentifiable`.
  - Definition 4.2 (`Locally observable`, `arXiv_-_01Apr23.tex:332-337`):
    `Papers.arxiv_2211_11258.IsLocallyObservable`,
    `Papers.arxiv_2211_11258.isLocallyObservable_linear_of_isObservable`.

## Formalization Notes

None in these definitions; see `README.md#formalization-notes` for global vs. local-domain
Lipschitz behavior in Section 5 and integral normalization in Section 6.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2211_11258

/-! ### 1. Matrix, Euclidean, and Signal Norms (Section 1 Notations) -/

section Notations

/-- For `x : EuclideanSpace ℝ (Fin n)`, the Euclidean norm `‖x‖` equals `√(x.ofLp ⬝ᵥ x.ofLp)`. -/
theorem euclideanNorm_eq_sqrt_dotProduct {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ = Real.sqrt (x.ofLp ⬝ᵥ x.ofLp) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp only [Real.norm_eq_abs, sq_abs, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sq]

/-- The matrix symmetrization `sym(M) = M + Mᵀ` on square matrices. -/
def symPart {n : Type*} (M : Matrix n n ℝ) : Matrix n n ℝ := M + Mᵀ

/-- Definitional unfolding of `Papers.arxiv_2211_11258.symPart`. -/
theorem symPart_def {n : Type*} (M : Matrix n n ℝ) : symPart M = M + Mᵀ := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_11258.symPart`. -/
@[simp, grind =]
theorem symPart_apply {n : Type*} (M : Matrix n n ℝ) (i j : n) :
    symPart M i j = M i j + M j i := by rfl

/-- `Papers.arxiv_2211_11258.symPart M` is symmetric (`IsSymm`). -/
theorem isSymm_symPart {n : Type*} (M : Matrix n n ℝ) : (symPart M).IsSymm := by
  ext i j
  simp [add_comm]

/-- `Papers.arxiv_2211_11258.symPart M` is Hermitian (`IsHermitian`). -/
theorem isHermitian_symPart {n : Type*} (M : Matrix n n ℝ) : (symPart M).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_symPart M)

/-- The quadratic form of `Papers.arxiv_2211_11258.symPart M` equals `2 * (x ⬝ᵥ M *ᵥ x)`. -/
theorem dotProduct_symPart_mulVec {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x : n → ℝ) :
    x ⬝ᵥ symPart M *ᵥ x = 2 * (x ⬝ᵥ M *ᵥ x) := by
  have hT : x ⬝ᵥ Mᵀ *ᵥ x = x ⬝ᵥ M *ᵥ x := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [symPart_def, Matrix.add_mulVec, dotProduct_add, hT, two_mul]

/-- The maximum singular value `σ_max(M)` of a real matrix `M : Matrix (Fin m) (Fin n) ℝ`, defined
as the leading singular value of `M.toEuclideanLin`. -/
noncomputable def sigmaMax {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  M.toEuclideanLin.singularValues 0

/-- Definitional unfolding of `Papers.arxiv_2211_11258.sigmaMax`. -/
theorem sigmaMax_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    sigmaMax M = M.toEuclideanLin.singularValues 0 := by rfl

/-- `Papers.arxiv_2211_11258.sigmaMax M` is nonnegative. -/
theorem sigmaMax_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ sigmaMax M :=
  M.toEuclideanLin.singularValues_nonneg 0

/-- `Papers.arxiv_2211_11258.sigmaMax M` equals the operator norm of
`M.toEuclideanLin.toContinuousLinearMap`. -/
theorem sigmaMax_eq_opNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    sigmaMax M = ‖M.toEuclideanLin.toContinuousLinearMap‖ :=
  M.toEuclideanLin.norm_toContinuousLinearMap_eq_singularValues_zero.symm

section L2OpEq
open scoped Matrix.Norms.L2Operator

/-- `Papers.arxiv_2211_11258.sigmaMax M` equals the `L2Operator` norm `‖M‖` under
`Matrix.Norms.L2Operator`. -/
theorem sigmaMax_eq_l2_opNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    sigmaMax M = ‖M‖ := by
  rw [sigmaMax_eq_opNorm, Matrix.l2_opNorm_def]
  rfl

end L2OpEq

/-- Action bound `‖M.toEuclideanLin x‖ ≤ sigmaMax M * ‖x‖`. -/
theorem norm_toEuclideanLin_le_sigmaMax_mul {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖M.toEuclideanLin x‖ ≤ sigmaMax M * ‖x‖ := by
  rw [sigmaMax_eq_opNorm]
  exact M.toEuclideanLin.toContinuousLinearMap.le_opNorm x

/-- Submultiplicativity of `Papers.arxiv_2211_11258.sigmaMax` under matrix multiplication. -/
theorem sigmaMax_mul_le {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) :
    sigmaMax (A * B) ≤ sigmaMax A * sigmaMax B := by
  rw [sigmaMax_eq_opNorm, sigmaMax_eq_opNorm, sigmaMax_eq_opNorm]
  have hcomp :
      (A * B).toEuclideanLin.toContinuousLinearMap =
        A.toEuclideanLin.toContinuousLinearMap.comp B.toEuclideanLin.toContinuousLinearMap := by
    ext x
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hcomp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- The `L^∞` essential supremum norm `‖w_{[t₀, t₁]}‖_∞` on `[t₀, t₁]` with respect to Lebesgue
measure restricted to `Set.Icc t₀ t₁`. -/
noncomputable def signalLInfNorm {E : Type*} [NormedAddCommGroup E]
    (w : ℝ → E) (t₀ t₁ : ℝ) : ℝ :=
  MeasureTheory.lpNorm w ∞ (volume.restrict (Icc t₀ t₁))

/-- Definitional unfolding of `Papers.arxiv_2211_11258.signalLInfNorm`. -/
theorem signalLInfNorm_def {E : Type*} [NormedAddCommGroup E]
    (w : ℝ → E) (t₀ t₁ : ℝ) :
    signalLInfNorm w t₀ t₁ = MeasureTheory.lpNorm w ∞ (volume.restrict (Icc t₀ t₁)) := by rfl

/-- `Papers.arxiv_2211_11258.signalLInfNorm` is always nonnegative. -/
theorem signalLInfNorm_nonneg {E : Type*} [NormedAddCommGroup E]
    (w : ℝ → E) (t₀ t₁ : ℝ) : 0 ≤ signalLInfNorm w t₀ t₁ :=
  MeasureTheory.lpNorm_nonneg

/-- For an `L^∞` signal on `[t₀, t₁]`, `signalLInfNorm w t₀ t₁` equals `essSup (‖w ·‖)` on
`volume.restrict (Icc t₀ t₁)`. -/
theorem signalLInfNorm_eq_essSup {E : Type*} [NormedAddCommGroup E]
    {w : ℝ → E} {t₀ t₁ : ℝ} (hw : MemLp w ∞ (volume.restrict (Icc t₀ t₁))) :
    signalLInfNorm w t₀ t₁ = essSup (fun t ↦ ‖w t‖) (volume.restrict (Icc t₀ t₁)) :=
  MeasureTheory.lpNorm_exponent_top_eq_essSup hw

/-- Almost-everywhere pointwise bound `‖w t‖ ≤ signalLInfNorm w t₀ t₁` on `[t₀, t₁]`. -/
theorem ae_norm_le_signalLInfNorm {E : Type*} [NormedAddCommGroup E]
    {w : ℝ → E} {t₀ t₁ : ℝ} (hw : MemLp w ∞ (volume.restrict (Icc t₀ t₁))) :
    ∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)), ‖w t‖ ≤ signalLInfNorm w t₀ t₁ :=
  MeasureTheory.ae_le_lpNorm_exponent_top hw

/-- If `w` is continuous on `Icc t₀ t₁` (`t₀ ≤ t₁`), then `w` belongs to `L^∞` on `[t₀, t₁]`. -/
theorem ContinuousOn.memLp_top_Icc {E : Type*} [NormedAddCommGroup E]
    {w : ℝ → E} {t₀ t₁ : ℝ} (hw : ContinuousOn w (Icc t₀ t₁)) :
    MemLp w ∞ (volume.restrict (Icc t₀ t₁)) := by
  have hmeas : AEStronglyMeasurable w (volume.restrict (Icc t₀ t₁)) :=
    hw.aestronglyMeasurable measurableSet_Icc
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  exact memLp_top_of_bound hmeas C (ae_restrict_of_forall_mem measurableSet_Icc hC)

/-- Pointwise bound on `[t₀, t₁]` implies `signalLInfNorm w t₀ t₁ ≤ C` whenever `0 ≤ C`. -/
theorem signalLInfNorm_le_of_forall_mem_Icc {E : Type*} [NormedAddCommGroup E]
    {w : ℝ → E} {t₀ t₁ C : ℝ} (hC : 0 ≤ C) (hw : ∀ t ∈ Icc t₀ t₁, ‖w t‖ ≤ C) :
    signalLInfNorm w t₀ t₁ ≤ C := by
  by_cases hmeas : AEStronglyMeasurable w (volume.restrict (Icc t₀ t₁))
  · rw [signalLInfNorm_def, ← MeasureTheory.toReal_eLpNorm, eLpNorm_exponent_top hmeas]
    have hle : eLpNormEssSup w (volume.restrict (Icc t₀ t₁)) ≤ ENNReal.ofReal C :=
      eLpNormEssSup_le_of_ae_bound (ae_restrict_of_forall_mem measurableSet_Icc hw)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hC)
  · rw [signalLInfNorm_def, MeasureTheory.lpNorm_of_not_aestronglyMeasurable hmeas]
    exact hC

/-- The `L^∞` norm of the identically zero signal on `[t₀, t₁]` is `0`. -/
@[simp]
theorem signalLInfNorm_zero {E : Type*} [NormedAddCommGroup E] (t₀ t₁ : ℝ) :
    signalLInfNorm (0 : ℝ → E) t₀ t₁ = 0 := by
  simp [signalLInfNorm_def]

/-- On a nondegenerate interval `[t₀, t₁]` (`t₀ < t₁`), if `w` is `L^∞` on `[t₀, t₁]` and
continuous within `Icc t₀ t₁` at `t ∈ Icc t₀ t₁`, then `‖w t‖ ≤ signalLInfNorm w t₀ t₁` holds
pointwise at `t`. -/
theorem norm_apply_le_signalLInfNorm_of_continuousWithinAt {E : Type*} [NormedAddCommGroup E]
    {w : ℝ → E} {t₀ t₁ t : ℝ} (ht₀₁ : t₀ < t₁) (ht : t ∈ Icc t₀ t₁)
    (hw_mem : MemLp w ∞ (volume.restrict (Icc t₀ t₁)))
    (hw_cont : ContinuousWithinAt w (Icc t₀ t₁) t) :
    ‖w t‖ ≤ signalLInfNorm w t₀ t₁ := by
  by_contra hnot
  set M : ℝ := signalLInfNorm w t₀ t₁
  set ε : ℝ := (‖w t‖ - M) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith [not_le.mp hnot]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hw_cont ε hε
  let a : ℝ := max t₀ (t - δ / 2)
  let b : ℝ := min t₁ (t + δ / 2)
  have hab : a < b := by
    dsimp only [a, b]
    exact lt_min (max_lt ht₀₁ (by linarith [ht.2]))
      (max_lt (by linarith [ht.1]) (by linarith))
  have hIoo_sub_Icc : Ioo a b ⊆ Icc t₀ t₁ := fun s hs ↦
    ⟨(le_max_left _ _).trans hs.1.le, hs.2.le.trans (min_le_left _ _)⟩
  have hIoo_sub_ball : Ioo a b ⊆ Metric.ball t δ := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have ha1 : t - δ / 2 ≤ a := le_max_right _ _
    have hb1 : b ≤ t + δ / 2 := min_le_right _ _
    constructor <;> linarith [hs.1, hs.2]
  have hvol_pos : 0 < volume.restrict (Icc t₀ t₁) (Ioo a b) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hIoo_sub_Icc,
      Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hae : ∀ᵐ s ∂(volume.restrict (Icc t₀ t₁)), ‖w s‖ ≤ M :=
    ae_norm_le_signalLInfNorm hw_mem
  have hnull : volume.restrict (Icc t₀ t₁) {s | ¬ ‖w s‖ ≤ M} = 0 := ae_iff.mp hae
  have hsub_null : Ioo a b ⊆ {s | ¬ ‖w s‖ ≤ M} := fun s hs ↦ by
    have hdist : ‖w s - w t‖ < ε := by
      simpa only [dist_eq_norm] using hball (hIoo_sub_Icc hs) (hIoo_sub_ball hs)
    have hlow : ‖w t‖ - ‖w s‖ ≤ ‖w s - w t‖ := by
      have htri := norm_le_norm_add_norm_sub' (w t) (w s)
      rw [norm_sub_rev] at htri
      linarith
    have hgt : M < ‖w s‖ := by dsimp only [ε] at hdist; linarith
    exact not_le.mpr hgt
  exact hvol_pos.ne' (measure_mono_null hsub_null hnull)

end Notations

/-! ### 2. Generic Nonlinear Epidemic Model & Lipschitz Bounds (Section 2) -/

section GenericSystem

/-- A matrix `H` is a `{0, 1}`-valued selector matrix if every entry equals `0` or `1`. -/
def IsZeroOneMatrix {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i j, H i j = 0 ∨ H i j = 1

/-- Definitional characterization of `Papers.arxiv_2211_11258.IsZeroOneMatrix`. -/
@[simp, grind =]
theorem isZeroOneMatrix_iff {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ} :
    IsZeroOneMatrix H ↔ ∀ i j, H i j = 0 ∨ H i j = 1 := Iff.rfl

/-- Classical trajectory of the generic nonlinear epidemic system `(1)`:
`x'(t) = A * x(t) + G * f(H * x(t), u(t))` and `y(t) = C * x(t)` on `[t₀, t₁]`. -/
def IsSystemTrajectoryOn {nx ng nf nH ny nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (G : Matrix (Fin nx) (Fin ng) ℝ)
    (C : Matrix (Fin ny) (Fin nx) ℝ) (H : Matrix (Fin nH) (Fin nx) ℝ)
    (f : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nf))
    (hdim : ng = nf)
    (u : ℝ → EuclideanSpace ℝ (Fin nu))
    (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (t₀ t₁ : ℝ) : Prop :=
  let G' : Matrix (Fin nx) (Fin nf) ℝ := hdim ▸ G
  ContinuousOn x (Icc t₀ t₁) ∧
    (∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt x
        (A.toEuclideanLin (x t) + G'.toEuclideanLin (f (H.toEuclideanLin (x t)) (u t)))
        (Icc t₀ t₁) t) ∧
    (∀ t ∈ Icc t₀ t₁, y t = C.toEuclideanLin (x t))

/-- Definitional unfolding of `Papers.arxiv_2211_11258.IsSystemTrajectoryOn`. -/
theorem isSystemTrajectoryOn_iff {nx nf nH ny nu : ℕ}
    {A : Matrix (Fin nx) (Fin nx) ℝ} {G : Matrix (Fin nx) (Fin nf) ℝ}
    {C : Matrix (Fin ny) (Fin nx) ℝ} {H : Matrix (Fin nH) (Fin nx) ℝ}
    {f : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nf)}
    {u : ℝ → EuclideanSpace ℝ (Fin nu)} {x : ℝ → EuclideanSpace ℝ (Fin nx)}
    {y : ℝ → EuclideanSpace ℝ (Fin ny)} {t₀ t₁ : ℝ} :
    IsSystemTrajectoryOn A G C H f rfl u x y t₀ t₁ ↔
      ContinuousOn x (Icc t₀ t₁) ∧
        (∀ t ∈ Icc t₀ t₁,
          HasDerivWithinAt x
            (A.toEuclideanLin (x t) + G.toEuclideanLin (f (H.toEuclideanLin (x t)) (u t)))
            (Icc t₀ t₁) t) ∧
        (∀ t ∈ Icc t₀ t₁, y t = C.toEuclideanLin (x t)) := Iff.rfl

/-- Carathéodory integral trajectory of `(1)` on `[t₀, t₁]`. -/
def IsSystemCaratheodoryOn {nx nf nH ny nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (G : Matrix (Fin nx) (Fin nf) ℝ)
    (C : Matrix (Fin ny) (Fin nx) ℝ) (H : Matrix (Fin nH) (Fin nx) ℝ)
    (f : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nf))
    (u : ℝ → EuclideanSpace ℝ (Fin nu))
    (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (t₀ t₁ : ℝ) : Prop :=
  ContinuousOn x (Icc t₀ t₁) ∧
    IntervalIntegrable (fun s ↦ f (H.toEuclideanLin (x s)) (u s)) volume t₀ t₁ ∧
    (∀ t ∈ Icc t₀ t₁,
      x t = x t₀ +
        ∫ s in t₀..t,
          (A.toEuclideanLin (x s) + G.toEuclideanLin (f (H.toEuclideanLin (x s)) (u s)))) ∧
    (∀ t ∈ Icc t₀ t₁, y t = C.toEuclideanLin (x t))

/-- Definitional characterization of `Papers.arxiv_2211_11258.IsSystemCaratheodoryOn`. -/
@[grind =]
theorem isSystemCaratheodoryOn_iff {nx nf nH ny nu : ℕ}
    {A : Matrix (Fin nx) (Fin nx) ℝ} {G : Matrix (Fin nx) (Fin nf) ℝ}
    {C : Matrix (Fin ny) (Fin nx) ℝ} {H : Matrix (Fin nH) (Fin nx) ℝ}
    {f : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nf)}
    {u : ℝ → EuclideanSpace ℝ (Fin nu)} {x : ℝ → EuclideanSpace ℝ (Fin nx)}
    {y : ℝ → EuclideanSpace ℝ (Fin ny)} {t₀ t₁ : ℝ} :
    IsSystemCaratheodoryOn A G C H f u x y t₀ t₁ ↔
      ContinuousOn x (Icc t₀ t₁) ∧
        IntervalIntegrable (fun s ↦ f (H.toEuclideanLin (x s)) (u s)) volume t₀ t₁ ∧
        (∀ t ∈ Icc t₀ t₁,
          x t = x t₀ +
            ∫ s in t₀..t,
              (A.toEuclideanLin (x s) +
                G.toEuclideanLin (f (H.toEuclideanLin (x s)) (u s)))) ∧
        (∀ t ∈ Icc t₀ t₁, y t = C.toEuclideanLin (x t)) :=
  Iff.rfl

/-- Output-variable Lipschitz condition `(2)`: for all `x, xHat ∈ X_dom` and `u ∈ U_dom`,
`‖f (H x) u - f (H xHat) u‖ ≤ ℓ * ‖H x - H xHat‖`. -/
def IsOutputLipschitzOn {nx nf nH nu : ℕ}
    (H : Matrix (Fin nH) (Fin nx) ℝ)
    (f : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nf))
    (X_dom : Set (EuclideanSpace ℝ (Fin nx)))
    (U_dom : Set (EuclideanSpace ℝ (Fin nu)))
    (ℓ : ℝ) : Prop :=
  0 ≤ ℓ ∧ ∀ x ∈ X_dom, ∀ xHat ∈ X_dom, ∀ u ∈ U_dom,
    ‖f (H.toEuclideanLin x) u - f (H.toEuclideanLin xHat) u‖ ≤
      ℓ * ‖H.toEuclideanLin x - H.toEuclideanLin xHat‖

/-- Global first-argument `ℓ`-Lipschitz condition for `f` on `EuclideanSpace ℝ (Fin nH)` uniformly
across a control set `U_dom`. -/
def IsGlobalFirstArgLipschitz {nf nH nu : ℕ}
    (f : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nf))
    (U_dom : Set (EuclideanSpace ℝ (Fin nu)))
    (ℓ : ℝ) : Prop :=
  0 ≤ ℓ ∧ ∀ z zHat : EuclideanSpace ℝ (Fin nH), ∀ u ∈ U_dom,
    ‖f z u - f zHat u‖ ≤ ℓ * ‖z - zHat‖

/-- Definitional characterization of `Papers.arxiv_2211_11258.IsOutputLipschitzOn`. -/
@[grind =]
theorem isOutputLipschitzOn_iff {nx nf nH nu : ℕ}
    {H : Matrix (Fin nH) (Fin nx) ℝ}
    {f : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nf)}
    {X_dom : Set (EuclideanSpace ℝ (Fin nx))} {U_dom : Set (EuclideanSpace ℝ (Fin nu))}
    {ℓ : ℝ} :
    IsOutputLipschitzOn H f X_dom U_dom ℓ ↔
      0 ≤ ℓ ∧ ∀ x ∈ X_dom, ∀ xHat ∈ X_dom, ∀ u ∈ U_dom,
        ‖f (H.toEuclideanLin x) u - f (H.toEuclideanLin xHat) u‖ ≤
          ℓ * ‖H.toEuclideanLin x - H.toEuclideanLin xHat‖ := Iff.rfl

/-- Definitional characterization of `Papers.arxiv_2211_11258.IsGlobalFirstArgLipschitz`. -/
@[grind =]
theorem isGlobalFirstArgLipschitz_iff {nf nH nu : ℕ}
    {f : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nf)}
    {U_dom : Set (EuclideanSpace ℝ (Fin nu))} {ℓ : ℝ} :
    IsGlobalFirstArgLipschitz f U_dom ℓ ↔
      0 ≤ ℓ ∧ ∀ z zHat : EuclideanSpace ℝ (Fin nH), ∀ u ∈ U_dom,
        ‖f z u - f zHat u‖ ≤ ℓ * ‖z - zHat‖ := Iff.rfl

/-- Equation `(3)`: the supremum of the maximum singular value
of the Jacobian `Jf (H x) u` over `(x, u) ∈ X_dom × U_dom`. -/
noncomputable def jacobianLipschitzConst {nx nf nH nu : ℕ}
    (H : Matrix (Fin nH) (Fin nx) ℝ)
    (Jf : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → Matrix (Fin nf) (Fin nH) ℝ)
    (X_dom : Set (EuclideanSpace ℝ (Fin nx)))
    (U_dom : Set (EuclideanSpace ℝ (Fin nu))) : ℝ :=
  sSup {c : ℝ | ∃ x ∈ X_dom, ∃ u ∈ U_dom, c = sigmaMax (Jf (H.toEuclideanLin x) u)}

/-- Definitional unfolding of `Papers.arxiv_2211_11258.jacobianLipschitzConst`. -/
theorem jacobianLipschitzConst_def {nx nf nH nu : ℕ}
    (H : Matrix (Fin nH) (Fin nx) ℝ)
    (Jf : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → Matrix (Fin nf) (Fin nH) ℝ)
    (X_dom : Set (EuclideanSpace ℝ (Fin nx))) (U_dom : Set (EuclideanSpace ℝ (Fin nu))) :
    jacobianLipschitzConst H Jf X_dom U_dom =
      sSup {c : ℝ | ∃ x ∈ X_dom, ∃ u ∈ U_dom, c = sigmaMax (Jf (H.toEuclideanLin x) u)} := by rfl

/-- Nonnegativity of `Papers.arxiv_2211_11258.jacobianLipschitzConst` when `X_dom`, `U_dom` are
nonempty and the set of Jacobian singular values is bounded above. -/
theorem jacobianLipschitzConst_nonneg {nx nf nH nu : ℕ}
    {H : Matrix (Fin nH) (Fin nx) ℝ}
    {Jf : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → Matrix (Fin nf) (Fin nH) ℝ}
    {X_dom : Set (EuclideanSpace ℝ (Fin nx))} {U_dom : Set (EuclideanSpace ℝ (Fin nu))}
    (hX_ne : X_dom.Nonempty) (hU_ne : U_dom.Nonempty)
    (hbdd : BddAbove {c : ℝ | ∃ x ∈ X_dom, ∃ u ∈ U_dom, c = sigmaMax (Jf (H.toEuclideanLin x) u)}) :
    0 ≤ jacobianLipschitzConst H Jf X_dom U_dom := by
  obtain ⟨x, hx⟩ := hX_ne
  obtain ⟨u, hu⟩ := hU_ne
  exact (sigmaMax_nonneg _).trans (le_csSup hbdd ⟨x, hx, u, hu, rfl⟩)

/-- **Jacobian singular-value Lipschitz bound (`eq:lipschitz_property` & `eq:lipschitz_constant`)**:
if `X_dom` is convex and `z ↦ f z u` is differentiable on `H '' X_dom` with Jacobian matrix
`Jf z u` satisfying `σ_max (Jf (H x) u) ≤ ℓ` for all `x ∈ X_dom` and `u ∈ U_dom`, then `f`
satisfies `IsOutputLipschitzOn H f X_dom U_dom ℓ`. -/
theorem isOutputLipschitzOn_of_sigmaMax_fderiv_le {nx nf nH nu : ℕ}
    {H : Matrix (Fin nH) (Fin nx) ℝ}
    {f : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nf)}
    {Jf : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → Matrix (Fin nf) (Fin nH) ℝ}
    {X_dom : Set (EuclideanSpace ℝ (Fin nx))} {U_dom : Set (EuclideanSpace ℝ (Fin nu))}
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hX_conv : Convex ℝ X_dom)
    (hf_deriv : ∀ u ∈ U_dom, ∀ z ∈ H.toEuclideanLin '' X_dom,
      HasFDerivAt (fun w ↦ f w u) (Jf z u).toEuclideanLin.toContinuousLinearMap z)
    (hbound : ∀ x ∈ X_dom, ∀ u ∈ U_dom, sigmaMax (Jf (H.toEuclideanLin x) u) ≤ ℓ) :
    IsOutputLipschitzOn H f X_dom U_dom ℓ := by
  refine ⟨hℓ, fun x hx xHat hxHat u hu ↦ ?_⟩
  have hconv_img : Convex ℝ (H.toEuclideanLin '' X_dom) :=
    hX_conv.linear_image H.toEuclideanLin
  have hdiff : ∀ z ∈ H.toEuclideanLin '' X_dom, DifferentiableAt ℝ (fun w ↦ f w u) z :=
    fun z hz ↦ (hf_deriv u hu z hz).differentiableAt
  have hnorm : ∀ z ∈ H.toEuclideanLin '' X_dom, ‖fderiv ℝ (fun w ↦ f w u) z‖ ≤ ℓ := by
    rintro z ⟨x', hx', rfl⟩
    rw [(hf_deriv u hu (H.toEuclideanLin x') ⟨x', hx', rfl⟩).fderiv, ← sigmaMax_eq_opNorm]
    exact hbound x' hx' u hu
  exact hconv_img.norm_image_sub_le_of_norm_fderiv_le hdiff hnorm
    ⟨xHat, hxHat, rfl⟩ ⟨x, hx, rfl⟩

/-- **Equation `(3)` specialization**: `jacobianLipschitzConst H Jf X_dom U_dom` certifies
`IsOutputLipschitzOn H f X_dom U_dom` on any nonempty convex `X_dom` and nonempty `U_dom` whenever
the singular values are bounded above. -/
theorem isOutputLipschitzOn_jacobianLipschitzConst {nx nf nH nu : ℕ}
    {H : Matrix (Fin nH) (Fin nx) ℝ}
    {f : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nf)}
    {Jf : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → Matrix (Fin nf) (Fin nH) ℝ}
    {X_dom : Set (EuclideanSpace ℝ (Fin nx))} {U_dom : Set (EuclideanSpace ℝ (Fin nu))}
    (hX_ne : X_dom.Nonempty) (hU_ne : U_dom.Nonempty) (hX_conv : Convex ℝ X_dom)
    (hbdd : BddAbove {c : ℝ | ∃ x ∈ X_dom, ∃ u ∈ U_dom, c = sigmaMax (Jf (H.toEuclideanLin x) u)})
    (hf_deriv : ∀ u ∈ U_dom, ∀ z ∈ H.toEuclideanLin '' X_dom,
      HasFDerivAt (fun w ↦ f w u) (Jf z u).toEuclideanLin.toContinuousLinearMap z) :
    IsOutputLipschitzOn H f X_dom U_dom (jacobianLipschitzConst H Jf X_dom U_dom) :=
  isOutputLipschitzOn_of_sigmaMax_fderiv_le
    (jacobianLipschitzConst_nonneg hX_ne hU_ne hbdd) hX_conv hf_deriv
    fun x hx u hu ↦ le_csSup hbdd ⟨x, hx, u, hu, rfl⟩

/-- Input-output data relation `(4)`: `uBar(t) = u(t) + δ_u(t)` and `yBar(t) = y(t) + δ_y(t)` on
`[t₀, t₁]`. -/
def IsInputOutputDataOn {nu ny : ℕ}
    (u δu uBar : ℝ → EuclideanSpace ℝ (Fin nu))
    (y δy yBar : ℝ → EuclideanSpace ℝ (Fin ny))
    (t₀ t₁ : ℝ) : Prop :=
  (∀ t ∈ Icc t₀ t₁, uBar t = u t + δu t) ∧
    (∀ t ∈ Icc t₀ t₁, yBar t = y t + δy t)

/-- Definitional characterization of `Papers.arxiv_2211_11258.IsInputOutputDataOn`. -/
@[grind =]
theorem isInputOutputDataOn_iff {nu ny : ℕ}
    {u δu uBar : ℝ → EuclideanSpace ℝ (Fin nu)}
    {y δy yBar : ℝ → EuclideanSpace ℝ (Fin ny)}
    {t₀ t₁ : ℝ} :
    IsInputOutputDataOn u δu uBar y δy yBar t₀ t₁ ↔
      (∀ t ∈ Icc t₀ t₁, uBar t = u t + δu t) ∧
        (∀ t ∈ Icc t₀ t₁, yBar t = y t + δy t) := Iff.rfl

/-- Predicted integral cost functional `(5)`:
`J(x, u) = ∫ t in t₁..t₂, q (x t) (u t) t`. -/
noncomputable def predictedCost {nx nu : ℕ}
    (q : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ)
    (t₁ t₂ : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (u : ℝ → EuclideanSpace ℝ (Fin nu)) : ℝ :=
  ∫ t in t₁..t₂, q (x t) (u t) t

/-- Definitional unfolding of `Papers.arxiv_2211_11258.predictedCost`. -/
theorem predictedCost_def {nx nu : ℕ}
    (q : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ)
    (t₁ t₂ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin nx)) (u : ℝ → EuclideanSpace ℝ (Fin nu)) :
    predictedCost q t₁ t₂ x u = ∫ t in t₁..t₂, q (x t) (u t) t := by rfl

/-- Nonnegativity of `Papers.arxiv_2211_11258.predictedCost` when `t₁ ≤ t₂` and `q ≥ 0`. -/
theorem predictedCost_nonneg {nx nu : ℕ}
    {q : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ}
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    {x : ℝ → EuclideanSpace ℝ (Fin nx)} {u : ℝ → EuclideanSpace ℝ (Fin nu)}
    (hq : ∀ t ∈ Icc t₁ t₂, 0 ≤ q (x t) (u t) t) :
    0 ≤ predictedCost q t₁ t₂ x u :=
  intervalIntegral.integral_nonneg ht hq

/-- Equality and inequality constraints `(6)`. -/
def TrajectoryConstraintsHold {nx nu k l : ℕ}
    (r : Fin k → (ℝ → EuclideanSpace ℝ (Fin nx)) → (ℝ → EuclideanSpace ℝ (Fin nu)) → ℝ)
    (s : Fin l → (ℝ → EuclideanSpace ℝ (Fin nx)) → (ℝ → EuclideanSpace ℝ (Fin nu)) → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (u : ℝ → EuclideanSpace ℝ (Fin nu)) : Prop :=
  (∀ i, r i x u = 0) ∧ (∀ j, s j x u ≤ 0)

/-- Definitional characterization of `Papers.arxiv_2211_11258.TrajectoryConstraintsHold`. -/
@[grind =]
theorem trajectoryConstraintsHold_iff {nx nu k l : ℕ}
    {r : Fin k → (ℝ → EuclideanSpace ℝ (Fin nx)) → (ℝ → EuclideanSpace ℝ (Fin nu)) → ℝ}
    {s : Fin l → (ℝ → EuclideanSpace ℝ (Fin nx)) → (ℝ → EuclideanSpace ℝ (Fin nu)) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin nx)} {u : ℝ → EuclideanSpace ℝ (Fin nu)} :
    TrajectoryConstraintsHold r s x u ↔ (∀ i, r i x u = 0) ∧ (∀ j, s j x u ≤ 0) :=
  Iff.rfl

/-! ### 3. Section 3 Problem Formulations (`prob:par_id`, `prob:state_est`, `prob:opt_con`) -/

/-- Parameter estimation problem `(7)`: `θHat ∈ Θ` has integrable fit
residual on `[t₀, t₁]` and minimizes `∫ t in t₀..t₁, ‖yBar(t) - y_map θ t‖` over all integrable
candidates `θ ∈ Θ`. -/
def IsParamEstMinimizer {p ny : ℕ}
    (Θ : Set (EuclideanSpace ℝ (Fin p)))
    (yBar : ℝ → EuclideanSpace ℝ (Fin ny))
    (yMap : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin ny))
    (t₀ t₁ : ℝ)
    (θHat : EuclideanSpace ℝ (Fin p)) : Prop :=
  θHat ∈ Θ ∧
    IntervalIntegrable (fun t ↦ ‖yBar t - yMap θHat t‖) volume t₀ t₁ ∧
    ∀ θ ∈ Θ, IntervalIntegrable (fun t ↦ ‖yBar t - yMap θ t‖) volume t₀ t₁ →
      (∫ t in t₀..t₁, ‖yBar t - yMap θHat t‖) ≤ ∫ t in t₀..t₁, ‖yBar t - yMap θ t‖

/-- Definitional characterization of `Papers.arxiv_2211_11258.IsParamEstMinimizer`. -/
@[grind =]
theorem isParamEstMinimizer_iff {p ny : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {yBar : ℝ → EuclideanSpace ℝ (Fin ny)}
    {yMap : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin ny)}
    {t₀ t₁ : ℝ} {θHat : EuclideanSpace ℝ (Fin p)} :
    IsParamEstMinimizer Θ yBar yMap t₀ t₁ θHat ↔
      θHat ∈ Θ ∧
        IntervalIntegrable (fun t ↦ ‖yBar t - yMap θHat t‖) volume t₀ t₁ ∧
        ∀ θ ∈ Θ, IntervalIntegrable (fun t ↦ ‖yBar t - yMap θ t‖) volume t₀ t₁ →
          (∫ t in t₀..t₁, ‖yBar t - yMap θHat t‖) ≤ ∫ t in t₀..t₁, ‖yBar t - yMap θ t‖ :=
  Iff.rfl

/-- State estimation problem `(8)`: `xHat_t1 ∈ X_dom` has integrable fit
residual on `[t₀, t₁]` and minimizes `∫ t in t₀..t₁, ‖yBar(t) - y_map x_{t₁} t‖` over all
integrable candidates `x_{t₁} ∈ X_dom`. -/
def IsStateEstMinimizer {nx ny : ℕ}
    (X_dom : Set (EuclideanSpace ℝ (Fin nx)))
    (yBar : ℝ → EuclideanSpace ℝ (Fin ny))
    (yMap : EuclideanSpace ℝ (Fin nx) → ℝ → EuclideanSpace ℝ (Fin ny))
    (t₀ t₁ : ℝ)
    (xHat_t1 : EuclideanSpace ℝ (Fin nx)) : Prop :=
  xHat_t1 ∈ X_dom ∧
    IntervalIntegrable (fun t ↦ ‖yBar t - yMap xHat_t1 t‖) volume t₀ t₁ ∧
    ∀ x_t1 ∈ X_dom, IntervalIntegrable (fun t ↦ ‖yBar t - yMap x_t1 t‖) volume t₀ t₁ →
      (∫ t in t₀..t₁, ‖yBar t - yMap xHat_t1 t‖) ≤ ∫ t in t₀..t₁, ‖yBar t - yMap x_t1 t‖

/-- Equivalence characterization of `Papers.arxiv_2211_11258.IsStateEstMinimizer`. -/
@[grind =]
theorem isStateEstMinimizer_iff {nx ny : ℕ}
    {X_dom : Set (EuclideanSpace ℝ (Fin nx))}
    {yBar : ℝ → EuclideanSpace ℝ (Fin ny)}
    {yMap : EuclideanSpace ℝ (Fin nx) → ℝ → EuclideanSpace ℝ (Fin ny)}
    {t₀ t₁ : ℝ} {xHat_t1 : EuclideanSpace ℝ (Fin nx)} :
    IsStateEstMinimizer X_dom yBar yMap t₀ t₁ xHat_t1 ↔
      xHat_t1 ∈ X_dom ∧
        IntervalIntegrable (fun t ↦ ‖yBar t - yMap xHat_t1 t‖) volume t₀ t₁ ∧
        ∀ x_t1 ∈ X_dom, IntervalIntegrable (fun t ↦ ‖yBar t - yMap x_t1 t‖) volume t₀ t₁ →
          (∫ t in t₀..t₁, ‖yBar t - yMap xHat_t1 t‖) ≤ ∫ t in t₀..t₁, ‖yBar t - yMap x_t1 t‖ :=
  Iff.rfl

/-- Constrained optimal control problem `(9a)`: `uStar` (with predicted
state trajectory `xStar` from `xStar(t₁) = xHat_t1`) is admissible (`uStar(t) ∈ U_dom`, satisfies
the predicted dynamics, path constraints, and cost integrability) and minimizes
`predictedCost q t₁ t₂` among all admissible integrable pairs `(x, u)`. -/
def IsOptimalControl {nx nf nH nu k l : ℕ}
    (Ahat : Matrix (Fin nx) (Fin nx) ℝ) (Ghat : Matrix (Fin nx) (Fin nf) ℝ)
    (H : Matrix (Fin nH) (Fin nx) ℝ)
    (f : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nf))
    (U_dom : Set (EuclideanSpace ℝ (Fin nu)))
    (q : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ)
    (r : Fin k → (ℝ → EuclideanSpace ℝ (Fin nx)) → (ℝ → EuclideanSpace ℝ (Fin nu)) → ℝ)
    (s : Fin l → (ℝ → EuclideanSpace ℝ (Fin nx)) → (ℝ → EuclideanSpace ℝ (Fin nu)) → ℝ)
    (xHat_t1 : EuclideanSpace ℝ (Fin nx)) (t₁ t₂ : ℝ)
    (xStar : ℝ → EuclideanSpace ℝ (Fin nx)) (uStar : ℝ → EuclideanSpace ℝ (Fin nu)) : Prop :=
  (∀ t ∈ Icc t₁ t₂, uStar t ∈ U_dom) ∧
    ContinuousOn xStar (Icc t₁ t₂) ∧
    xStar t₁ = xHat_t1 ∧
    (∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt xStar
        (Ahat.toEuclideanLin (xStar t) +
          Ghat.toEuclideanLin (f (H.toEuclideanLin (xStar t)) (uStar t)))
        (Icc t₁ t₂) t) ∧
    TrajectoryConstraintsHold r s xStar uStar ∧
    IntervalIntegrable (fun t ↦ q (xStar t) (uStar t) t) volume t₁ t₂ ∧
    ∀ (x : ℝ → EuclideanSpace ℝ (Fin nx)) (u : ℝ → EuclideanSpace ℝ (Fin nu)),
      (∀ t ∈ Icc t₁ t₂, u t ∈ U_dom) →
      ContinuousOn x (Icc t₁ t₂) →
      x t₁ = xHat_t1 →
      (∀ t ∈ Icc t₁ t₂,
        HasDerivWithinAt x
          (Ahat.toEuclideanLin (x t) +
            Ghat.toEuclideanLin (f (H.toEuclideanLin (x t)) (u t)))
          (Icc t₁ t₂) t) →
      TrajectoryConstraintsHold r s x u →
      IntervalIntegrable (fun t ↦ q (x t) (u t) t) volume t₁ t₂ →
      predictedCost q t₁ t₂ xStar uStar ≤ predictedCost q t₁ t₂ x u

/-- Definitional unfolding of `Papers.arxiv_2211_11258.IsOptimalControl`. -/
theorem isOptimalControl_def {nx nf nH nu k l : ℕ}
    (Ahat : Matrix (Fin nx) (Fin nx) ℝ) (Ghat : Matrix (Fin nx) (Fin nf) ℝ)
    (H : Matrix (Fin nH) (Fin nx) ℝ)
    (f : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nf))
    (U_dom : Set (EuclideanSpace ℝ (Fin nu)))
    (q : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ)
    (r : Fin k → (ℝ → EuclideanSpace ℝ (Fin nx)) → (ℝ → EuclideanSpace ℝ (Fin nu)) → ℝ)
    (s : Fin l → (ℝ → EuclideanSpace ℝ (Fin nx)) → (ℝ → EuclideanSpace ℝ (Fin nu)) → ℝ)
    (xHat_t1 : EuclideanSpace ℝ (Fin nx)) (t₁ t₂ : ℝ)
    (xStar : ℝ → EuclideanSpace ℝ (Fin nx)) (uStar : ℝ → EuclideanSpace ℝ (Fin nu)) :
    IsOptimalControl Ahat Ghat H f U_dom q r s xHat_t1 t₁ t₂ xStar uStar ↔
      (∀ t ∈ Icc t₁ t₂, uStar t ∈ U_dom) ∧
        ContinuousOn xStar (Icc t₁ t₂) ∧
        xStar t₁ = xHat_t1 ∧
        (∀ t ∈ Icc t₁ t₂,
          HasDerivWithinAt xStar
            (Ahat.toEuclideanLin (xStar t) +
              Ghat.toEuclideanLin (f (H.toEuclideanLin (xStar t)) (uStar t)))
            (Icc t₁ t₂) t) ∧
        TrajectoryConstraintsHold r s xStar uStar ∧
        IntervalIntegrable (fun t ↦ q (xStar t) (uStar t) t) volume t₁ t₂ ∧
        ∀ (x : ℝ → EuclideanSpace ℝ (Fin nx)) (u : ℝ → EuclideanSpace ℝ (Fin nu)),
          (∀ t ∈ Icc t₁ t₂, u t ∈ U_dom) →
          ContinuousOn x (Icc t₁ t₂) →
          x t₁ = xHat_t1 →
          (∀ t ∈ Icc t₁ t₂,
            HasDerivWithinAt x
              (Ahat.toEuclideanLin (x t) +
                Ghat.toEuclideanLin (f (H.toEuclideanLin (x t)) (u t)))
              (Icc t₁ t₂) t) →
          TrajectoryConstraintsHold r s x u →
          IntervalIntegrable (fun t ↦ q (x t) (u t) t) volume t₁ t₂ →
          predictedCost q t₁ t₂ xStar uStar ≤ predictedCost q t₁ t₂ x u :=
  Iff.rfl

/-! ### 4. Local Identifiability & Observability (Section 4 Definitions 4.1 & 4.2) -/

/-- **Definition 4.1 (Locally identifiable)**: for Lebesgue-almost every parameter vector `θ ∈ Θ`,
there exists a relative neighborhood `N ⊆ Θ` such that for every `θHat ∈ N`, output agreement on
`[0, ∞)` implies `θ = θHat`. -/
def IsLocallyIdentifiable {p ny : ℕ}
    (Θ : Set (EuclideanSpace ℝ (Fin p)))
    (yMap : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin ny)) : Prop :=
  ∀ᵐ θ ∂(volume.restrict Θ),
    ∃ N ∈ 𝓝[Θ] θ, N ⊆ Θ ∧
      ∀ θHat ∈ N, ((∀ t : ℝ, 0 ≤ t → yMap θ t = yMap θHat t) ↔ θ = θHat)

/-- Definitional characterization of `Papers.arxiv_2211_11258.IsLocallyIdentifiable`. -/
@[simp, grind =]
theorem isLocallyIdentifiable_iff {p ny : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {yMap : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin ny)} :
    IsLocallyIdentifiable Θ yMap ↔
      ∀ᵐ θ ∂(volume.restrict Θ),
        ∃ N ∈ 𝓝[Θ] θ, N ⊆ Θ ∧
          ∀ θHat ∈ N, ((∀ t : ℝ, 0 ≤ t → yMap θ t = yMap θHat t) ↔ θ = θHat) :=
  Iff.rfl

/-- **Definition 4.2 (Locally observable)**: for every `τ ≥ 0`, input `u`, and Lebesgue-almost every
state `xτ ∈ X_dom`, there exists a relative neighborhood `N ⊆ X_dom` such that for every
`xτHat ∈ N`, output agreement on `[τ, ∞)` implies `xτ = xτHat`. Here `yMap u τ xτ t` is the
output at time `t` along the trajectory passing through `xτ` at time `τ`. -/
def IsLocallyObservable {nx nu ny : ℕ}
    (X_dom : Set (EuclideanSpace ℝ (Fin nx)))
    (yMap : (ℝ → EuclideanSpace ℝ (Fin nu)) → ℝ → EuclideanSpace ℝ (Fin nx) → ℝ →
      EuclideanSpace ℝ (Fin ny)) : Prop :=
  ∀ τ : ℝ, 0 ≤ τ → ∀ u : ℝ → EuclideanSpace ℝ (Fin nu),
    ∀ᵐ xτ ∂(volume.restrict X_dom),
      ∃ N ∈ 𝓝[X_dom] xτ, N ⊆ X_dom ∧
        ∀ xτHat ∈ N, ((∀ t : ℝ, τ ≤ t → yMap u τ xτ t = yMap u τ xτHat t) ↔ xτ = xτHat)

/-- Definitional characterization of `Papers.arxiv_2211_11258.IsLocallyObservable`. -/
@[simp, grind =]
theorem isLocallyObservable_iff {nx nu ny : ℕ}
    {X_dom : Set (EuclideanSpace ℝ (Fin nx))}
    {yMap : (ℝ → EuclideanSpace ℝ (Fin nu)) → ℝ → EuclideanSpace ℝ (Fin nx) → ℝ →
      EuclideanSpace ℝ (Fin ny)} :
    IsLocallyObservable X_dom yMap ↔
      ∀ τ : ℝ, 0 ≤ τ → ∀ u : ℝ → EuclideanSpace ℝ (Fin nu),
        ∀ᵐ xτ ∂(volume.restrict X_dom),
          ∃ N ∈ 𝓝[X_dom] xτ, N ⊆ X_dom ∧
            ∀ xτHat ∈ N, ((∀ t : ℝ, τ ≤ t → yMap u τ xτ t = yMap u τ xτHat t) ↔ xτ = xτHat) :=
  Iff.rfl

/-- Bridge to `PaperLib.Analysis.ODE.Observability`: for any linear matrix pair `(A, C)`
that is Kalman observable (`Matrix.IsObservable A C`), any linear trajectory map solving
`x'(t) = A * x(t)` with `x(τ) = xτ` and `y(t) = C * x(t)` is locally observable on any `X_dom`.
-/
theorem isLocallyObservable_linear_of_isObservable {nx nu ny : ℕ}
    {A : Matrix (Fin nx) (Fin nx) ℝ} {C : Matrix (Fin ny) (Fin nx) ℝ}
    (hobs : Matrix.IsObservable A C)
    (X_dom : Set (EuclideanSpace ℝ (Fin nx)))
    (traj : (ℝ → EuclideanSpace ℝ (Fin nu)) → ℝ → EuclideanSpace ℝ (Fin nx) → ℝ →
      EuclideanSpace ℝ (Fin nx))
    (htraj_ode : ∀ u τ xτ t,
      HasDerivAt (fun s ↦ (traj u τ xτ s).ofLp) (A *ᵥ (traj u τ xτ t).ofLp) t)
    (htraj_at : ∀ u τ xτ, traj u τ xτ τ = xτ) :
    IsLocallyObservable X_dom (fun u τ xτ t ↦ C.toEuclideanLin (traj u τ xτ t)) := by
  rw [isLocallyObservable_iff]
  intro τ _ u
  refine ae_of_all _ fun xτ ↦ ⟨X_dom, self_mem_nhdsWithin, Subset.rfl, fun xτHat _ ↦ ?_⟩
  constructor
  · intro hy
    let diff : ℝ → Fin nx → ℝ := fun t ↦ (traj u τ xτ t - traj u τ xτHat t).ofLp
    have hdiff_ode : ∀ t, HasDerivAt diff (A *ᵥ diff t) t := fun t ↦ by
      have hd := (htraj_ode u τ xτ t).sub (htraj_ode u τ xτHat t)
      refine hd.congr_deriv ?_
      change A *ᵥ (traj u τ xτ t).ofLp - A *ᵥ (traj u τ xτHat t).ofLp = A *ᵥ diff t
      rw [← Matrix.mulVec_sub]
      rfl
    have hC_zero : ∀ t ≥ τ, C *ᵥ diff t = 0 := fun t ht ↦ by
      have hyt := congrArg WithLp.ofLp (hy t ht)
      change (C *ᵥ (traj u τ xτ t).ofLp) = (C *ᵥ (traj u τ xτHat t).ofLp) at hyt
      change C *ᵥ ((traj u τ xτ t).ofLp - (traj u τ xτHat t).ofLp) = 0
      rw [Matrix.mulVec_sub, hyt, sub_self]
    have hpow : ∀ k : ℕ, ∀ t, τ < t → (C * A ^ k) *ᵥ diff t = 0 := by
      intro k
      induction k with
      | zero =>
        intro t ht
        simpa [Matrix.mul_one] using hC_zero t ht.le
      | succ k ih =>
        intro t ht
        ext r
        have hev : (fun s ↦ ((C * A ^ k) *ᵥ diff s) r) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds ht] with s hs
          exact congrFun (ih s hs) r
        have hderiv : HasDerivAt (fun s ↦ ((C * A ^ k) *ᵥ diff s) r)
            (((C * A ^ k) *ᵥ (A *ᵥ diff t)) r) t := by
          have hcoord : ∀ j, HasDerivAt (fun s ↦ diff s j) ((A *ᵥ diff t) j) t :=
            hasDerivAt_pi.1 (hdiff_ode t)
          simpa only [Matrix.mulVec, dotProduct] using
            HasDerivAt.fun_sum fun j _ ↦ (hcoord j).const_mul ((C * A ^ k) r j)
        have hzero : ((C * A ^ k) *ᵥ (A *ᵥ diff t)) r = 0 :=
          (hderiv.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const t (0 : ℝ))
        simpa [pow_succ, Matrix.mul_assoc, Matrix.mulVec_mulVec] using hzero
    have hdiff_τ1 : diff (τ + 1) = 0 :=
      Matrix.isObservable_iff_forall_eq_zero.1 hobs (diff (τ + 1)) fun k ↦
        hpow k (τ + 1) (lt_add_one τ)
    -- Backward uniqueness of `diff' = A *ᵥ diff` from `τ + 1` to `τ` via Gronwall on `g`
    let g : ℝ → Fin nx → ℝ := fun s ↦ diff (τ + 1 - s)
    have hg_ode : ∀ s, HasDerivAt g (-(A *ᵥ g s)) s := fun s ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ τ + 1 - r) (-1) s :=
        (hasDerivAt_id' s).const_sub (τ + 1)
      exact ((hdiff_ode (τ + 1 - s)).scomp s hlin).congr_deriv (neg_one_smul ℝ _)
    have hg0 : g 0 = 0 := by simpa [g] using hdiff_τ1
    have hcont_g : ContinuousOn g (Icc 0 1) :=
      Continuous.continuousOn (continuous_iff_continuousAt.mpr fun s ↦ (hg_ode s).continuousAt)
    let ALin : (Fin nx → ℝ) →L[ℝ] (Fin nx → ℝ) := A.mulVecLin.toContinuousLinearMap
    have hg_zero : g 1 = 0 :=
      eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := ‖ALin‖)
        hcont_g (fun s _ ↦ (hg_ode s).hasDerivWithinAt) hg0
        (fun s _ ↦ by simpa [ALin, norm_neg] using ALin.le_opNorm (g s))
        1 ⟨zero_le_one, le_rfl⟩
    have hdiff_τ : diff τ = 0 := by
      have hg_at_1 : g 1 = diff τ := by simp [g]
      rwa [hg_at_1] at hg_zero
    apply WithLp.ofLp_injective 2
    have hsub : (traj u τ xτ τ).ofLp - (traj u τ xτHat τ).ofLp = 0 := hdiff_τ
    rw [htraj_at u τ xτ, htraj_at u τ xτHat] at hsub
    exact sub_eq_zero.mp hsub
  · rintro rfl t _
    rfl

end GenericSystem

attribute [nolint defsWithUnderscore]
  symPart sigmaMax signalLInfNorm IsZeroOneMatrix IsSystemTrajectoryOn IsSystemCaratheodoryOn
  IsOutputLipschitzOn IsGlobalFirstArgLipschitz jacobianLipschitzConst IsInputOutputDataOn
  predictedCost TrajectoryConstraintsHold IsParamEstMinimizer IsStateEstMinimizer
  IsOptimalControl IsLocallyIdentifiable IsLocallyObservable

end Papers.arxiv_2211_11258

end
