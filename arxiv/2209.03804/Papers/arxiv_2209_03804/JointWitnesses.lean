module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Powell, Jia Guo, Sai Tej Parachuri,
   John Burns, Boone Estes, Andrew Kurdila, "Kernel Methods for Regression in Continuous Time
   over Subsets and Manifolds", arXiv:2209.03804, https://arxiv.org/abs/2209.03804. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.MaternKernel
public import PaperLib.Analysis.Fourier.MaternSobolev
public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.PositiveDefinite.MercerSequence
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2209_03804.ApproximationMethods
public import Papers.arxiv_2209_03804.LorenzSystem
public import Papers.arxiv_2209_03804.PersistencyAndConvergence
public import Papers.arxiv_2209_03804.SpectralConvergence
public import Papers.arxiv_2209_03804.SpectralSpaces
public import Papers.arxiv_2209_03804.SubsetRKHS
public import Papers.arxiv_2209_03804.TrajectoryOperator

import PaperLib.Analysis.InnerProductSpace.SpectralScale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Order.Filter.Cofinite

/-! # Joint Intended-Domain Non-Vacuity Witnesses
Constructive intended-domain joint witnesses under standard Lean axioms across `LorenzSystem`,
`TrajectoryOperator`, `SpectralSpaces`, `PersistencyAndConvergence`, `SpectralConvergence`, and
`ApproximationMethods`: (1) Lorenz (`σ = 10, r = 28, b = 8 / 3`) + Matérn-3/2 RKHS (`β = 5`),
(2) `ℓ²(ℕ)` spectral spaces + Repair A, and (3) `2`-periodic `HasSubspacePE` + `T_S`-PE. -/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set
open scoped InnerProductSpace Real Topology

namespace Papers.arxiv_2209_03804

/-! ### 1. Witness 1: Lorenz System + Matérn-3/2 RKHS Continuous Regression -/

/-- Canonical initial state `(1, 1, 1)` for the standard Lorenz trajectory witness. -/
def lorenzWitnessInit : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
/-- Defining equation for `lorenzWitnessInit`. -/
theorem lorenzWitnessInit_def : lorenzWitnessInit = WithLp.toLp 2 ![1, 1, 1] := by rfl
/-- Zeroth coordinate of `lorenzWitnessInit`. -/
@[simp] theorem lorenzWitnessInit_apply_zero : lorenzWitnessInit 0 = 1 := by rfl
/-- First coordinate of `lorenzWitnessInit`. -/
@[simp] theorem lorenzWitnessInit_apply_one : lorenzWitnessInit 1 = 1 := by rfl
/-- Second coordinate of `lorenzWitnessInit`. -/
@[simp] theorem lorenzWitnessInit_apply_two : lorenzWitnessInit 2 = 1 := by rfl

private lemma lorenzWitness_ex : ∃ φ : ℝ → EuclideanSpace ℝ (Fin 3),
    ODE.IsGlobalForwardODESol (lorenzField 10 28 (8 / 3)) univ lorenzWitnessInit φ ∧
    ∀ ψ, ODE.IsGlobalForwardODESol (lorenzField 10 28 (8 / 3)) univ lorenzWitnessInit ψ →
      EqOn ψ φ (Ici 0) :=
  existsUnique_lorenz_globalForwardODESol (by norm_num) (by norm_num) (by norm_num) _

/-- Unique global forward Lorenz trajectory (`σ = 10, r = 28, b = 8 / 3`) from `(1, 1, 1)`. -/
def lorenzWitnessTraj : ℝ → EuclideanSpace ℝ (Fin 3) := lorenzWitness_ex.choose
/-- Defining equation for `lorenzWitnessTraj`. -/
theorem lorenzWitnessTraj_def : lorenzWitnessTraj = (existsUnique_lorenz_globalForwardODESol
    (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 28) (by norm_num : (0 : ℝ) < 8 / 3)
    lorenzWitnessInit).choose := by rfl
/-- `lorenzWitnessTraj` is a global forward ODE solution of the standard Lorenz system. -/
theorem lorenzWitnessTraj_sol : ODE.IsGlobalForwardODESol (lorenzField 10 28 (8 / 3)) univ
    lorenzWitnessInit lorenzWitnessTraj := lorenzWitness_ex.choose_spec.1
/-- Forward uniqueness of `lorenzWitnessTraj` on `[0, ∞)`. -/
theorem lorenzWitnessTraj_unique {ψ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hψ : ODE.IsGlobalForwardODESol (lorenzField 10 28 (8 / 3)) univ lorenzWitnessInit ψ) :
    EqOn ψ lorenzWitnessTraj (Ici 0) := lorenzWitness_ex.choose_spec.2 ψ hψ

/-- Two-dimensional `(x, y)`-projection of `lorenzWitnessTraj` into `EuclideanSpace ℝ (Fin 2)`. -/
def lorenzWitnessTrajXY (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![lorenzWitnessTraj t 0, lorenzWitnessTraj t 1]
/-- Defining equation for `lorenzWitnessTrajXY`. -/
theorem lorenzWitnessTrajXY_def (t : ℝ) : lorenzWitnessTrajXY t =
    WithLp.toLp 2 ![lorenzWitnessTraj t 0, lorenzWitnessTraj t 1] := by rfl
/-- Zeroth coordinate of `lorenzWitnessTrajXY`. -/
@[simp] theorem lorenzWitnessTrajXY_apply_zero (t : ℝ) :
    lorenzWitnessTrajXY t 0 = lorenzWitnessTraj t 0 := by rfl
/-- First coordinate of `lorenzWitnessTrajXY`. -/
@[simp] theorem lorenzWitnessTrajXY_apply_one (t : ℝ) :
    lorenzWitnessTrajXY t 1 = lorenzWitnessTraj t 1 := by rfl
/-- Initial value of `lorenzWitnessTrajXY` at `t = 0`. -/
theorem lorenzWitnessTrajXY_zero : lorenzWitnessTrajXY 0 = WithLp.toLp 2 ![1, 1] := by
  ext i; fin_cases i <;> simp [lorenzWitnessTraj_sol.apply_zero]
/-- Continuity of `lorenzWitnessTrajXY` on `[0, T]` for every `T : ℝ`. -/
theorem continuousOn_lorenzWitnessTrajXY (T : ℝ) :
    ContinuousOn lorenzWitnessTrajXY (Icc 0 T) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn
    (continuousOn_pi.mpr fun i ↦ ?_)
  fin_cases i <;> exact (EuclideanSpace.proj (𝕜 := ℝ) _).continuous.comp_continuousOn
    (lorenzWitnessTraj_sol.continuousOn.mono Icc_subset_Ici_self)

/-- Explicit two-center configuration `ξ = ![0, EuclideanSpace.single 0 1]` on `ℝ²`. -/
def maternWitnessCenters : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, EuclideanSpace.single 0 1]
/-- Defining equation for `maternWitnessCenters`. -/
theorem maternWitnessCenters_def :
    maternWitnessCenters = ![0, EuclideanSpace.single 0 1] := by rfl
/-- Zeroth center of `maternWitnessCenters`. -/
@[simp] theorem maternWitnessCenters_zero : maternWitnessCenters 0 = 0 := by rfl
/-- First center of `maternWitnessCenters`. -/
@[simp] theorem maternWitnessCenters_one :
    maternWitnessCenters 1 = EuclideanSpace.single 0 1 := by rfl

/-- Continuity of the scalar reproducing kernel of `maternThreeHalvesRKHS hβ` (`0 < β`). -/
theorem continuous_kernel_maternThreeHalvesRKHS {β : ℝ} (hβ : 0 < β) :
    Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      RKHS.kernel (maternThreeHalvesRKHS hβ) p.1 p.2 1 :=
  ((Real.continuous_maternCorrelation (ν := 3 / 2) (a := √3 / β) (by norm_num)
    (by positivity)).comp (continuous_fst.sub continuous_snd)).congr fun p ↦ by
      rw [kernel_maternThreeHalvesRKHS_one, maternThreeHalvesKernel_def,
        Real.maternKernel_def]; rfl

/-- Uniform diagonal kernel bound `√(k(x, x)) ≤ 1` for `maternThreeHalvesRKHS hβ` (`0 < β`). -/
theorem sqrt_kernel_maternThreeHalvesRKHS_le_one {β : ℝ} (hβ : 0 < β)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Real.sqrt (RKHS.kernel (maternThreeHalvesRKHS hβ) x x 1) ≤ 1 := by
  rw [kernel_maternThreeHalvesRKHS_one, maternThreeHalvesKernel_def, Real.maternKernel_def,
    sub_self, Real.maternCorrelation_zero, Real.sqrt_one]

/-- Strict positive definiteness of the `2 × 2` sample Gram matrix at `maternWitnessCenters`. -/
theorem posDef_sampleGramMatrix_maternWitnessCenters {β : ℝ} (hβ : 0 < β) :
    (RKHS.sampleGramMatrix (maternThreeHalvesRKHS hβ) maternWitnessCenters).PosDef := by
  let H := maternThreeHalvesRKHS hβ; let K := RKHS.sampleGramMatrix H maternWitnessCenters
  let a := √3 / β; let c := (1 + a) * Real.exp (-a); have ha : 0 < a := by positivity
  have hc_lt : c < 1 := (mul_lt_mul_of_pos_right (add_comm 1 a ▸ Real.add_one_lt_exp ha.ne')
    (Real.exp_pos (-a))).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  have hk : K 0 0 = 1 ∧ K 1 1 = 1 ∧ K 0 1 = c ∧ K 1 0 = c := by
    simp [K, H, Real.maternCorrelation_three_halves ha, c, a]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr
    (RKHS.sampleGramMatrix_isSymm H maternWitnessCenters)) fun α hα ↦ ?_
  rw [show star α ⬝ᵥ K *ᵥ α = (α 0 + c * α 1) ^ 2 + (1 - c ^ 2) * α 1 ^ 2 by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Fin.isValue, hk.1, hk.2.1,
      hk.2.2.1, hk.2.2.2]; ring]
  by_cases h1 : α 1 = 0
  · rw [h1]; simpa using sq_pos_of_ne_zero fun h0 ↦ hα (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩))
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (by nlinarith [show 0 < c by positivity]) (sq_pos_of_ne_zero h1))

/-- Joint Witness 1: `(maternThreeHalvesRKHS (β = 5), lorenzWitnessTrajXY, volume)` and 2-center
nodal subspace satisfy Thm 1, `optRegressor`, `galerkinRegressor`, Method (1), quad opt. -/
theorem witness_lorenz_matern_joint_regression {T γ : ℝ} (hT : 0 ≤ T) (hγ : 0 < γ)
    (G : maternThreeHalvesRKHS (by norm_num : (0 : ℝ) < 5)) :
    let H := maternThreeHalvesRKHS (by norm_num : (0 : ℝ) < 5); let φ := lorenzWitnessTrajXY
    let ξ := maternWitnessCenters; let V := RKHS.nodalSubspace H ξ
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let hInt := integrableOn_evalRankOne H (continuous_kernel_maternThreeHalvesRKHS (by norm_num))
      (continuousOn_lorenzWitnessTrajXY T) (measure_Icc_lt_top (μ := volume)).ne
    let _ : CompleteSpace V := instCompleteSpaceNodalSubspace H ξ
    let T₀ := trajOp H φ volume 0 T; let opt := optRegressor H φ volume γ T hInt hγ G
    let gal := galerkinRegressor H φ volume γ T hInt hγ V G
    let M₁ := method1Matrix H φ volume γ T ξ; let r₁ := method1Rhs H φ volume T ξ G
    ContinuousOn (fun τ ↦ evalRankOne H (φ τ)) (Icc 0 T) ∧
    (∀ g : H, ∀ x, (T₀ g) x = ∫ τ in Icc 0 T, RKHS.kernel H x (φ τ) 1 * g (φ τ) ∂volume) ∧
    IsCompactOperator T₀ ∧ IsSelfAdjoint T₀ ∧ T₀.IsPositive ∧
    T₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule ∧
    T₀.operatorTrace = ∫ τ in Icc 0 T, RKHS.kernel H (φ τ) (φ τ) 1 ∂volume ∧
    T₀.operatorTrace ≤ T ∧ ‖T₀‖ ≤ T ∧ trajRegOp H φ volume γ T opt = T₀ G ∧
    (∀ g : H, errorFunctional H φ volume G γ T opt ≤ errorFunctional H φ volume G γ T g) ∧
    (∀ hV : V, ⟪trajRegOp H φ volume γ T gal, (hV : H)⟫_ℝ = ⟪T₀ G, (hV : H)⟫_ℝ) ∧
    ‖opt - gal‖ ≤ √((T + γ) / γ) * ‖opt - V.starProjection opt‖ ∧
    (RKHS.sampleGramMatrix H ξ).PosDef ∧
    ((∃! α : Fin 2 → ℝ, M₁ *ᵥ α = r₁) ∧ ∀ α : Fin 2 → ℝ, M₁ *ᵥ α = r₁ → α = M₁⁻¹ *ᵥ r₁) ∧
    ((∃! α : Fin 2 → ℝ, IsMinOn (quadErrorFunctional H γ ξ ξ w (fun k ↦ G (ξ k))) univ α) ∧
      ∀ α : Fin 2 → ℝ, IsMinOn (quadErrorFunctional H γ ξ ξ w (fun k ↦ G (ξ k))) univ α →
        α = (quadApproxMatrix H γ ξ ξ w)⁻¹ *ᵥ quadApproxRhs H ξ ξ w (fun k ↦ G (ξ k))) := by
  intro H φ ξ V w hInt _ T₀ opt gal M₁ r₁
  have hkb := sqrt_kernel_maternThreeHalvesRKHS_le_one (by norm_num : (0 : ℝ) < 5)
  obtain ⟨hc, -, -, -, hrep, hcomp, hsa, hpos, htc, htr_eq, htr_le, hnorm⟩ :=
    theorem_trajOp_properties H (continuous_kernel_maternThreeHalvesRKHS (by norm_num)) hkb
      (continuousOn_lorenzWitnessTrajXY T) (measure_Icc_lt_top (μ := volume)).ne (s := 0) (t := T)
  have hK := posDef_sampleGramMatrix_maternWitnessCenters (by norm_num : (0 : ℝ) < 5)
  have hscl : (1 : ℝ) ^ 2 * volume.real (Icc 0 T) = T := by simp [Real.volume_real_Icc_of_le hT]
  exact ⟨hc, hrep, hcomp, hsa, hpos, htc, htr_eq, hscl ▸ htr_le, hscl ▸ hnorm,
    trajRegOp_optRegressor H hInt hγ G, errorFunctional_optRegressor_le H hInt hγ G,
    galerkinRegressor_weak_eq H hInt hγ V G, hscl ▸
      norm_optRegressor_sub_galerkinRegressor_le_sqrt H hkb measure_Icc_lt_top.ne hInt hγ V G,
    hK, existsUnique_method1Matrix_mulVec_eq H φ volume γ T ξ hInt hγ hK G,
    quadApprox_unique_minimizer H γ ξ ξ (fun k ↦ by fin_cases k <;> norm_num [w]) hγ hK _⟩

/-- Sample smooth joint-angle trajectory `θ(t) = (t, 2t)` for the sagittal ankle witness. -/
def sagittalWitnessTraj (t : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 2 * t]
/-- Defining equation for `sagittalWitnessTraj`. -/
theorem sagittalWitnessTraj_def (t : ℝ) :
    sagittalWitnessTraj t = WithLp.toLp 2 ![t, 2 * t] := by rfl
/-- Zeroth coordinate of `sagittalWitnessTraj`. -/
@[simp] theorem sagittalWitnessTraj_apply_zero (t : ℝ) : sagittalWitnessTraj t 0 = t := by rfl
/-- First coordinate of `sagittalWitnessTraj`. -/
@[simp] theorem sagittalWitnessTraj_apply_one (t : ℝ) : sagittalWitnessTraj t 1 = 2 * t := by rfl
/-- Continuity of `sagittalWitnessTraj`. -/
theorem continuous_sagittalWitnessTraj : Continuous sagittalWitnessTraj :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <| continuous_pi fun i ↦ by
    fin_cases i; exacts [continuous_id, continuous_const.mul continuous_id]

/-- Joint witness for `lorenzObservable`, `sagittalAnkleB2Coord`, and Method (2) equivalence. -/
theorem witness_lorenzObservable_sagittalAnkle {T γ : ℝ} (hγ : γ ≠ 0) (α₁ α₂ : ℝ → Fin 2 → ℝ) :
    let H := maternThreeHalvesRKHS (by norm_num : (0 : ℝ) < 5); let ξ := maternWitnessCenters
    let φ₁ := lorenzWitnessTrajXY; let φ₂ := sagittalWitnessTraj
    let y₁ := fun t ↦ lorenzObservable (φ₁ t); let y₂ := fun t ↦ sagittalAnkleB2Coord 1 1 (φ₂ t)
    ContDiff ℝ ⊤ lorenzObservable ∧ ContinuousOn y₁ (Icc 0 T) ∧
    y₁ 0 = -10 * Real.sin (1 / 10) + 8 / 2000 + 200 ∧ ContDiff ℝ ⊤ (sagittalAnkleB2Coord 1 1) ∧
    ContinuousOn y₂ (Icc 0 T) ∧ (∀ θ, |sagittalAnkleB2Coord 1 1 θ| ≤ 2) ∧
    sagittalAnkleB2Coord 1 1 (WithLp.toLp 2 ![Real.pi / 2, 0]) = 2 ∧
    (Method2IntegralSol H ξ φ₁ y₁ γ α₁ T ↔ Method2ODESol H ξ φ₁ y₁ γ α₁ T) ∧
    (Method2IntegralSol H ξ φ₂ y₂ γ α₂ T ↔ Method2ODESol H ξ φ₂ y₂ γ α₂ T) := by
  intro H ξ φ₁ φ₂ y₁ y₂
  have hk := continuous_kernel_maternThreeHalvesRKHS (by norm_num : (0 : ℝ) < 5)
  have hK := (posDef_sampleGramMatrix_maternWitnessCenters (by norm_num : (0 : ℝ) < 5)).isUnit
  have hc1 := continuousOn_lorenzWitnessTrajXY T
  have hc2 : ContinuousOn φ₂ (Icc 0 T) := continuous_sagittalWitnessTraj.continuousOn
  have hy1 := contDiff_lorenzObservable.continuous.comp_continuousOn hc1
  have hy2 := (contDiff_sagittalAnkleB2Coord 1 1).continuous.comp_continuousOn hc2
  refine ⟨contDiff_lorenzObservable, hy1, ?_, contDiff_sagittalAnkleB2Coord 1 1, hy2,
    fun θ ↦ (abs_sagittalAnkleB2Coord_le 1 1 θ).trans_eq (by norm_num), ?_,
    method2IntegralSol_iff_method2ODESol H ξ hk hc1 hy1 hγ hK,
    method2IntegralSol_iff_method2ODESol H ξ hk hc2 hy2 hγ hK⟩
  · simp [y₁, φ₁, lorenzObservable_def, lorenzWitnessTrajXY_def,
      lorenzWitnessTraj_sol.apply_zero]; norm_num
  · simp [sagittalAnkleB2Coord_def, Real.sin_pi_div_two]; norm_num

/-! ### 2. Witness 2: Infinite-Dimensional `ℓ²(ℕ)` Spectral Spaces, Theorem 2 & Repair A -/

/-- Canonical Hilbert basis on the separable infinite-dimensional sequence space `ℓ²(ℕ)`. -/
def witnessL2Basis : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := default
/-- Defining equation for `witnessL2Basis`. -/
theorem witnessL2Basis_def :
    witnessL2Basis = (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by rfl

/-- Strictly positive geometric eigenvalue sequence `λ_n = (1 / 2) ^ (n + 1)`. -/
def witnessL2Ev (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)
/-- Defining equation for `witnessL2Ev`. -/
theorem witnessL2Ev_def (n : ℕ) : witnessL2Ev n = (1 / 2 : ℝ) ^ (n + 1) := by rfl
/-- Evaluation lemma for `witnessL2Ev`. -/
@[simp] theorem witnessL2Ev_apply (n : ℕ) : witnessL2Ev n = (1 / 2 : ℝ) ^ (n + 1) := by rfl
/-- Positivity of `witnessL2Ev n` for all `n : ℕ`. -/
theorem witnessL2Ev_pos (n : ℕ) : 0 < witnessL2Ev n := by rw [witnessL2Ev_apply]; positivity
/-- Upper bound `witnessL2Ev n ≤ 1 / 2` for all `n : ℕ`. -/
theorem witnessL2Ev_le_half (n : ℕ) : witnessL2Ev n ≤ 1 / 2 := by
  simpa only [witnessL2Ev_apply, pow_one] using
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left 1 n)
/-- Uniform upper bound `∃ M, ∀ n, witnessL2Ev n ≤ M`. -/
theorem witnessL2Ev_bdd : ∃ M : ℝ, ∀ n : ℕ, witnessL2Ev n ≤ M := ⟨1 / 2, witnessL2Ev_le_half⟩
/-- Decay `witnessL2Ev n → 0` along `Filter.cofinite`. -/
theorem tendsto_witnessL2Ev_cofinite : Tendsto witnessL2Ev cofinite (𝓝 0) :=
  Nat.cofinite_eq_atTop ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_add_atTop_nat 1)

/-- Compact positive injective diagonal operator on `ℓ²(ℕ)` (`(1 / 2) ^ (n + 1)`). -/
def witnessL2Op : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  spectralOpPow witnessL2Basis witnessL2Ev witnessL2Ev_pos witnessL2Ev_bdd zero_le_one
/-- Defining equation for `witnessL2Op`. -/
theorem witnessL2Op_def : witnessL2Op = spectralOpPow witnessL2Basis witnessL2Ev witnessL2Ev_pos
    witnessL2Ev_bdd zero_le_one := by rfl
/-- Eigenvector action `witnessL2Op (b_n) = λ_n • b_n`. -/
@[simp] theorem witnessL2Op_apply_basis (n : ℕ) :
    witnessL2Op (witnessL2Basis n) = witnessL2Ev n • witnessL2Basis n := by
  rw [witnessL2Op_def, spectralOpPow_apply_basis, Real.rpow_one]
/-- Positivity of `witnessL2Op`. -/
theorem isPositive_witnessL2Op : witnessL2Op.IsPositive :=
  isPositive_spectralOpPow witnessL2Basis witnessL2Ev witnessL2Ev_pos witnessL2Ev_bdd zero_le_one
/-- Injectivity (`ker = ⊥`) of `witnessL2Op`. -/
theorem ker_witnessL2Op_eq_bot :
    LinearMap.ker (witnessL2Op : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) = ⊥ := by
  rw [LinearMap.ker_eq_bot']; intro h hh; refine witnessL2Basis.repr.injective (lp.ext ?_)
  ext n; have hn : witnessL2Basis.repr (witnessL2Op h) n = 0 := by
    rw [show witnessL2Op h = 0 from hh]; simp
  rw [witnessL2Op_def, repr_spectralOpPow, Real.rpow_one] at hn
  exact (mul_eq_zero.mp hn).resolve_left (witnessL2Ev_pos n).ne'
/-- Infinite dimensionality of `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem not_finiteDimensional_witnessL2Space : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  fun _ ↦ Module.Finite.not_linearIndependent_of_infinite (⇑witnessL2Basis)
    witnessL2Basis.orthonormal.linearIndependent

/-- Compactness of `witnessL2Op` by uniform operator-norm approximation by finite-rank cutoffs. -/
theorem isCompactOperator_witnessL2Op : IsCompactOperator witnessL2Op := by
  let b := witnessL2Basis; let ev := witnessL2Ev
  have hbd (n) : |ev n| ≤ 1 / 2 := (abs_of_pos (witnessL2Ev_pos n)).symm ▸ witnessL2Ev_le_half n
  let T_N (N : ℕ) := b.spectralMultiplier (fun n ↦ if n < N then ev n else 0)
    ⟨1 / 2, fun n ↦ by split_ifs; exacts [hbd n, by simp]⟩
  have hT_top : witnessL2Op = b.spectralMultiplier ev ⟨1 / 2, hbd⟩ := by
    rw [witnessL2Op_def, spectralOpPow_def, HilbertBasis.spectralPow_def]
    exact b.spectralMultiplier_congr _ _ fun _ ↦ Real.rpow_one _
  have hT_N_comp (N : ℕ) : IsCompactOperator (T_N N) := by
    suffices hsum : T_N N = ∑ k ∈ Finset.range N, (ContinuousLinearMap.toSpanSingleton ℝ
        (ev k • b k)).comp (innerSL ℝ (b k)) from hsum ▸ Finset.sum_induction _
      (fun (f : _ →L[ℝ] _) ↦ IsCompactOperator f) (fun _ _ hf hg ↦ hf.add hg)
      isCompactOperator_zero fun k _ ↦ (isCompactOperator_of_locallyCompactSpace_dom
        (innerSL ℝ (b k))).clm_comp (ContinuousLinearMap.toSpanSingleton ℝ (ev k • b k))
    refine ContinuousLinearMap.ext fun x ↦ b.repr.injective (lp.ext (funext fun j ↦ ?_))
    classical
    simp only [T_N, b, HilbertBasis.repr_spectralMultiplier, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_smul, map_sum, map_smul,
      ContinuousLinearMap.toSpanSingleton_apply, lp.coeFn_sum, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, ← witnessL2Basis.repr_apply_apply, witnessL2Basis.repr_self, lp.single_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs <;> simp [mul_comm]
  have hnorm_sub (N : ℕ) : ‖T_N N - witnessL2Op‖ ≤ (1 / 2 : ℝ) ^ (N + 1) := by
    have htail (n : ℕ) : |if N ≤ n then ev n else 0| ≤ (1 / 2 : ℝ) ^ (N + 1) := by
      split_ifs with hn
      · exact (abs_of_pos (witnessL2Ev_pos n)).symm ▸ (witnessL2Ev_apply n).symm ▸
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hn 1)
      · simp
    rw [norm_sub_rev, hT_top, b.spectralMultiplier_sub]
    refine (le_of_eq (congrArg norm <| b.spectralMultiplier_congr _ _ fun n ↦ ?_)).trans
      (b.norm_spectralMultiplier_le _ ⟨(1 / 2 : ℝ) ^ (N + 1), htail⟩ (by positivity) htail)
    by_cases hn : N ≤ n <;> simp [hn, not_le.mp, not_lt.mpr]
  exact isCompactOperator_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero
    (fun _ ↦ norm_nonneg _) hnorm_sub (Nat.cofinite_eq_atTop ▸ tendsto_witnessL2Ev_cofinite))
    (.of_forall hT_N_comp)

/-- Joint Witness 2: `ℓ²(ℕ)` inhabits Theorem 2, Erratum 3, and Repair A. -/
theorem witness_l2_spectralSpaces_and_repairA {s s' γ₁ δ : ℝ} (hs : 0 ≤ s) (hs' : 0 < s')
    (hγ₁ : 0 < γ₁) (hδ : 0 < δ) (S : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) :
    let H := lp (fun _ : ℕ ↦ ℝ) 2; let b := witnessL2Basis; let ev := witnessL2Ev
    let T := witnessL2Op; let V_δ := spectralCutoffSubspace b ev δ
    let sub := spectralSpaceSubmodule b ev witnessL2Ev_pos; let nrm := spectralSpaceNorm b ev
    let _ : CompleteSpace V_δ :=
      completeSpace_spectralCutoffSubspace b tendsto_witnessL2Ev_cofinite hδ
    (∀ n, 0 < ev n) ∧ (∀ n, ev n ≤ 1 / 2) ∧ Tendsto ev cofinite (𝓝 0) ∧
    (∀ n, T (b n) = ev n • b n) ∧ IsCompactOperator T ∧ T.IsPositive ∧
    LinearMap.ker (T : H →ₗ[ℝ] H) = ⊥ ∧ ¬ FiniteDimensional ℝ H ∧
    CompleteSpace (SpectralSpace b ev witnessL2Ev_pos s) ∧
    (∀ g : H, ‖spectralOpPowIsometryEquiv b ev witnessL2Ev_pos witnessL2Ev_bdd hs g‖ = ‖g‖) ∧
    (∀ g : H, (spectralOpIsometryEquiv b ev witnessL2Ev_pos witnessL2Ev_bdd g).val = T g) ∧
    ¬ IsClosed (sub s' : Set H) ∧ ¬ (∀ h ∈ sub s', γ₁ * (nrm s' h) ^ 2 ≤ ⟪S h, h⟫_ℝ) ∧
    (∃ h ∈ sub s', ‖h‖ < nrm s' h) ∧ FiniteDimensional ℝ V_δ ∧
    (∀ h ∈ V_δ, (1 / 2 : ℝ) ^ (-s) * ‖h‖ ≤ nrm s h ∧ nrm s h ≤ δ ^ (-s) * ‖h‖) ∧
    (∀ h ∈ sub s, ‖h - V_δ.starProjection h‖ ≤ δ ^ s * nrm s h) := by
  intro H b ev T V_δ sub nrm _
  have hp := witnessL2Ev_pos; have hb := witnessL2Ev_bdd; have hz := tendsto_witnessL2Ev_cofinite
  exact ⟨hp, witnessL2Ev_le_half, hz, witnessL2Op_apply_basis, isCompactOperator_witnessL2Op,
    isPositive_witnessL2Op, ker_witnessL2Op_eq_bot, not_finiteDimensional_witnessL2Space,
    completeSpace_spectralSpace b ev hp hb hs, norm_spectralOpPowIsometryEquiv b ev hp hb hs,
    spectralOpIsometryEquiv_apply_val_of_eigenvectors b ev hp hb T witnessL2Op_apply_basis,
    not_isClosed_spectralSpaceSubmodule b ev hp hz hs',
    not_spectral_pe_of_bounded b ev hp hz S hs' hγ₁,
    exists_norm_lt_spectralSpaceNorm b ev hp hz hs',
    finiteDimensional_spectralCutoffSubspace b hz hδ,
    fun _ ↦ spectralSpaceNorm_bounds_spectralCutoffSubspace b hp hz (by norm_num)
      witnessL2Ev_le_half hδ hs,
    fun _ ↦ norm_sub_starProjection_spectralCutoffSubspace_le b hp hz hδ hs⟩

/-! ### 3. Witness 3: Periodic Orbit PE on 2D Subspace and Infinite-Dim `T`-PE -/

/-- Smooth `2`-periodic curve `φ_per(t) = ((1 - cos(π t)) / 2) e₀` connecting `0` and `e₀`. -/
def periodicOrbit (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ((1 - Real.cos (Real.pi * t)) / 2) • EuclideanSpace.single 0 1
/-- Defining equation for `periodicOrbit`. -/
theorem periodicOrbit_def (t : ℝ) :
    periodicOrbit t = ((1 - Real.cos (Real.pi * t)) / 2) • EuclideanSpace.single 0 1 := by rfl
/-- Evaluation formula for `periodicOrbit`. -/
@[simp] theorem periodicOrbit_apply (t : ℝ) :
    periodicOrbit t = ((1 - Real.cos (Real.pi * t)) / 2) • EuclideanSpace.single 0 1 := by rfl
/-- `2`-periodicity of `periodicOrbit`. -/
theorem periodic_periodicOrbit : Function.Periodic periodicOrbit 2 := fun t ↦ by
  rw [periodicOrbit_apply, periodicOrbit_apply,
    show Real.pi * (t + 2) = Real.pi * t + 2 * Real.pi by ring, Real.cos_add_two_pi]
/-- At `t = 0`, `periodicOrbit 0 = maternWitnessCenters 0`. -/
theorem periodicOrbit_zero : periodicOrbit 0 = maternWitnessCenters 0 := by simp
/-- At `t = 1`, `periodicOrbit 1 = maternWitnessCenters 1`. -/
theorem periodicOrbit_one : periodicOrbit 1 = maternWitnessCenters 1 := by simp
/-- Global continuity of `periodicOrbit`. -/
theorem continuous_periodicOrbit : Continuous periodicOrbit :=
  ((continuous_const.sub (Real.continuous_cos.comp
    (continuous_const.mul continuous_id))).div_const 2).smul continuous_const

/-- Strict positivity of `⟪T_φ(0, 2) g, g⟫` for nonzero `g` in the 2-center nodal subspace. -/
theorem inner_trajOp_periodicOrbit_pos {g : maternThreeHalvesRKHS (by norm_num : (0 : ℝ) < 5)}
    (hgV : g ∈ RKHS.nodalSubspace (maternThreeHalvesRKHS (by norm_num : (0 : ℝ) < 5))
      maternWitnessCenters) (hg_pos : 0 < ‖g‖) :
    0 < ⟪trajOp (maternThreeHalvesRKHS (by norm_num : (0 : ℝ) < 5)) periodicOrbit volume 0 2 g,
      g⟫_ℝ := by
  let H := maternThreeHalvesRKHS (by norm_num : (0 : ℝ) < 5); let ξ := maternWitnessCenters
  rw [inner_trajOp H (integrableOn_evalRankOne H (continuous_kernel_maternThreeHalvesRKHS
    (by norm_num)) continuous_periodicOrbit.continuousOn measure_Icc_lt_top.ne)]
  obtain ⟨α, hα⟩ := RKHS.mem_sampleSubspace_iff_exists_kernelLinComb.mp (by
    rw [RKHS.sampleSubspace_def, ← RKHS.nodalSubspace_def]
    exact hgV : g ∈ RKHS.sampleSubspace H ξ)
  have hα_ne : α ≠ 0 := by rintro rfl; simp [← hα] at hg_pos
  have hmul_ne : RKHS.sampleGramMatrix H ξ *ᵥ α ≠ 0 := fun h0 ↦ absurd
    ((posDef_sampleGramMatrix_maternWitnessCenters
      (by norm_num : (0 : ℝ) < 5)).dotProduct_mulVec_pos hα_ne)
    (by dsimp only [H, ξ] at h0; simp [h0])
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hmul_ne
  have hg_ne : g (ξ j) ≠ 0 := by rwa [← hα, RKHS.kernelLinComb_apply_sample]
  have hf_cont : Continuous fun τ ↦ g (periodicOrbit τ) * g (periodicOrbit τ) :=
    ((Real.continuous_maternRKHS g).comp continuous_periodicOrbit).mul
      ((Real.continuous_maternRKHS g).comp continuous_periodicOrbit)
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦
    mul_self_nonneg _) hf_cont.continuousOn.integrableOn_Icc]
  refine lt_of_lt_of_le ((hf_cont.isOpen_support.inter isOpen_Ioo).measure_pos volume ?_)
    (measure_mono (inter_subset_inter_right _ Ioo_subset_Icc_self))
  fin_cases j
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hf_cont.isOpen_support 0
      (mul_self_ne_zero.mpr (by rwa [periodicOrbit_zero]))
    refine ⟨min (δ / 2) 1, hball ?_, by positivity, (min_le_right _ _).trans_lt one_lt_two⟩
    rw [mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  · exact ⟨1, mul_self_ne_zero.mpr (by rwa [periodicOrbit_one]), zero_lt_one, one_lt_two⟩

/-- Strict persistent excitation on the 2-center nodal subspace `V₂` along `periodicOrbit`. -/
theorem exists_hasSubspacePE_periodicOrbit :
    let H := maternThreeHalvesRKHS (by norm_num : (0 : ℝ) < 5)
    let V₂ := RKHS.nodalSubspace H maternWitnessCenters
    ∃ γ₁ γ₂ : ℝ, HasSubspacePE H periodicOrbit volume V₂ 2 γ₁ γ₂ := by
  intro H V₂
  have hfd : FiniteDimensional ℝ V₂ := (by dsimp only [V₂]; rw [RKHS.nodalSubspace_def,
    RKHS.sampleSubspace_def] : V₂ = RKHS.sampleSubspace H maternWitnessCenters) ▸ inferInstance
  let k₀ : V₂ := ⟨RKHS.kerFun H 0 1, by
    simpa only [maternWitnessCenters_zero] using
      RKHS.kerFun_mem_nodalSubspace maternWitnessCenters 0⟩
  have hk₀ : k₀ ∈ sphere (0 : V₂) 1 := mem_sphere_zero_iff_norm.mpr (by
    change ‖RKHS.kerFun H 0 1‖ = 1; rw [Real.kerFun_maternRKHS_one, Real.norm_maternKerElem])
  let q : V₂ → ℝ := fun u ↦ ⟪trajOp H periodicOrbit volume 0 2 (u : H), (u : H)⟫_ℝ
  have hq : ContinuousOn q (sphere 0 1) := ((trajOp H periodicOrbit volume 0 2).continuous
    |>.comp continuous_subtype_val).inner continuous_subtype_val |>.continuousOn
  obtain ⟨u₁, hu₁S, hu₁_min⟩ := (isCompact_sphere (0 : V₂) 1).exists_isMinOn ⟨k₀, hk₀⟩ hq
  obtain ⟨u₂, hu₂S, hu₂_max⟩ := (isCompact_sphere (0 : V₂) 1).exists_isMaxOn ⟨k₀, hk₀⟩ hq
  have hu₁_norm : ‖(u₁ : H)‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hu₁S
  refine ⟨q u₁, q u₂, (hasSubspacePE_iff periodicOrbit volume V₂ 2 (q u₁) (q u₂)).mpr
    ⟨by norm_num, inner_trajOp_periodicOrbit_pos u₁.2 (by rw [hu₁_norm]; exact zero_lt_one),
      hu₁_min hu₂S, fun t _ g hg ↦ ?_⟩⟩
  rw [trajOp_add_eq_of_periodic periodic_periodicOrbit (by norm_num) t]
  let u : V₂ := ⟨g, hg⟩; by_cases hu0 : u = 0
  · simp [show g = 0 from congrArg Subtype.val hu0]
  · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0; let v : V₂ := (‖u‖⁻¹) • u
    have hvS : v ∈ sphere (0 : V₂) 1 := by rw [mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), inv_mul_cancel₀ hun.ne']
    have huv : q u = ‖u‖ ^ 2 * q v := by
      have hsc : (u : H) = ‖u‖ • (v : H) := by
        rw [← Submodule.coe_smul, smul_smul, mul_inv_cancel₀ hun.ne', one_smul]
      simp only [q, hsc, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
    have hmin : q u₁ ≤ q v := hu₁_min hvS; have hmax : q v ≤ q u₂ := hu₂_max hvS
    change q u₁ * ‖u‖ ^ 2 ≤ q u ∧ q u ≤ q u₂ * ‖u‖ ^ 2; rw [huv]
    exact ⟨by nlinarith [sq_nonneg ‖u‖], by nlinarith [sq_nonneg ‖u‖]⟩

private lemma linearIndependent_maternKer_seq :
    let H := maternThreeHalvesRKHS (by norm_num : (0 : ℝ) < 5)
    LinearIndependent ℝ (fun j : ℕ ↦ RKHS.kerFun H ((1 / (4 * ((j : ℝ) + 2))) •
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) 1) := by
  intro H; have hν : (0 : ℝ) < 3 / 2 := by norm_num
  have ha : 0 < √3 / 5 := by positivity
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let y (j : ℕ) := (1 / (4 * ((j : ℝ) + 2))) • e₀
  let f := Real.maternCycleSpectralDensity (E := EuclideanSpace ℝ (Fin 2)) 2 (3 / 2) (√3 / 5)
  let S (i : ℕ) := (Real.maternKerElem hν ha (y i)).toSobolev
  rw [linearIndependent_iff']; intro s g hg j hj
  let g_fn (ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
    ∑ i ∈ s, (g i : ℂ) * (Real.fourierChar (-⟪y i, ξ⟫_ℝ) : ℂ)
  have hsob0 : ∑ i ∈ s, g i • S i = 0 := by
    simpa only [map_sum, map_smul, Real.maternRKHSToSobolevCLE_apply, map_zero] using
      congrArg (Real.maternRKHSToSobolevCLE hν ha) <| (Finset.sum_congr rfl fun i _ ↦
        congrArg (g i • ·) (Real.kerFun_maternRKHS_one _ _ (y i)).symm).trans hg
  have hwf (t : Finset ℕ) : (Real.maternWeightedFourier hν ha (∑ i ∈ t, g i • S i) :
      EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume] fun ξ ↦ (∑ i ∈ t, (g i : ℂ) *
      (Real.fourierChar (-⟪y i, ξ⟫_ℝ) : ℂ)) * ((√(f ξ)⁻¹ : ℂ) * (f ξ : ℂ)) := by
    let w := Real.maternWeightedFourier (E := EuclideanSpace ℝ (Fin 2)) hν ha
    classical
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Real.maternWeightedFourier_zero, zero_mul]
      exact Lp.coeFn_zero ℂ 2 volume
    | @insert a t ha_nm ih =>
      rw [Finset.sum_insert ha_nm, Real.maternWeightedFourier_add,
        Real.maternWeightedFourier_smul]
      filter_upwards [Lp.coeFn_add ((g a : ℂ) • w (S a)) _, Lp.coeFn_smul (g a : ℂ) (w (S a)),
        Real.maternWeightedFourier_ae hν ha (S a), Real.maternKerElem_fourierLp_ae hν ha (y a),
        ih] with ξ h1 h2 h3 h4 h5
      simp only [finrank_euclideanSpace_fin] at h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, h5, Finset.sum_insert ha_nm, add_mul]
      simp only [smul_eq_mul, Complex.real_smul, Circle.smul_def]; ring
  have hfpos (ξ) : 0 < f ξ := Real.maternCycleSpectralDensity_pos 2 hν ha ξ
  have hfc : Continuous f := Real.continuous_maternCycleSpectralDensity 2 (3 / 2) ha
  have hcont : Continuous fun ξ ↦ g_fn ξ * ((√(f ξ)⁻¹ : ℂ) * (f ξ : ℂ)) :=
    (continuous_finsetSum s fun i _ ↦ continuous_const.mul <| Continuous.subtype_val
      (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id).neg)).mul
      ((Complex.continuous_ofReal.comp <| Real.continuous_sqrt.comp <|
        hfc.inv₀ fun ξ ↦ (hfpos ξ).ne').mul (Complex.continuous_ofReal.comp hfc))
  have hae0 : (fun ξ ↦ g_fn ξ * ((√(f ξ)⁻¹ : ℂ) * (f ξ : ℂ))) =ᵐ[volume] fun _ ↦ (0 : ℂ) := by
    refine (hwf s).symm.trans ?_
    rw [hsob0, Real.maternWeightedFourier_zero]; exact Lp.coeFn_zero ℂ 2 _
  have hvan (ξ) : g_fn ξ = 0 := (mul_eq_zero.mp (congrFun ((Continuous.ae_eq_iff_eq volume hcont
    continuous_const).mp hae0) ξ)).resolve_right <| mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (inv_pos.mpr (hfpos ξ))).ne') (Complex.ofReal_ne_zero.mpr (hfpos ξ).ne')
  let e : Fin s.card ≃ s := s.equivFin.symm
  let z (i : Fin s.card) : ℂ :=
    Complex.exp ((-(Real.pi / (2 * (((e i : ℕ) : ℝ) + 2))) : ℝ) * Complex.I)
  have hz_inj : Function.Injective z := fun i₁ i₂ heq ↦ by
    have hIcc (i : Fin s.card) : Real.pi / (2 * (((e i : ℕ) : ℝ) + 2)) ∈ Icc 0 Real.pi :=
      ⟨by positivity, div_le_self Real.pi_pos.le (by linarith)⟩
    have hpi := Real.strictAntiOn_cos.injOn (hIcc i₁) (hIcc i₂) (by
      simpa only [z, Complex.exp_ofReal_mul_I_re, Real.cos_neg] using congrArg Complex.re heq)
    simp only [div_eq_mul_inv] at hpi
    exact e.injective (Subtype.ext (Nat.cast_injective (R := ℝ) (by
      linarith [inv_injective (mul_left_cancel₀ Real.pi_pos.ne' hpi)])))
  have hc_pow (k : Fin s.card) : (∑ i : Fin s.card, (g (e i) : ℂ) * (z i) ^ (k : ℕ)) = 0 := by
    have hω := hvan (((k : ℕ) : ℝ) • e₀); dsimp only [g_fn] at hω
    rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp e] at hω; rw [← hω]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
    rw [Real.fourierChar_apply, ← Complex.exp_nat_mul]; congr 1
    have hne : ((e i : ℕ) : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : (e i : ℕ) + 2 ≠ 0)
    simp only [y, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
      show ‖e₀‖ = 1 by simp [e₀], RCLike.conj_to_real]; push_cast; field_simp; ring
  simpa using congrArg (fun fn ↦ (fn (e.symm ⟨j, hj⟩)).re)
    (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hz_inj hc_pow)

/-- Infinite dimensionality of `subsetNativeSpace H (Set.range periodicOrbit)`. -/
theorem not_finiteDimensional_subsetNativeSpace_periodicOrbit :
    let H := maternThreeHalvesRKHS (by norm_num : (0 : ℝ) < 5)
    ¬ FiniteDimensional ℝ (subsetNativeSpace H (range periodicOrbit)) := by
  intro H _; let H_S := subsetNativeSpace H (range periodicOrbit)
  have hmem (j : ℕ) : ((1 / (4 * ((j : ℝ) + 2))) • (EuclideanSpace.single 0 1 :
      EuclideanSpace ℝ (Fin 2))) ∈ range periodicOrbit := by
    let c : ℝ := 1 / (4 * ((j : ℝ) + 2))
    have hc1 : c ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    refine ⟨Real.arccos (1 - 2 * c) / Real.pi, ?_⟩
    rw [periodicOrbit_apply, mul_div_cancel₀ _ Real.pi_pos.ne', Real.cos_arccos (by linarith)
      (by linarith [show 0 ≤ c by positivity])]; congr 1; ring
  exact Module.Finite.not_linearIndependent_of_infinite (fun j : ℕ ↦ (⟨RKHS.kerFun H _ 1,
    kerFun_mem_subsetNativeSpace H (hmem j)⟩ : H_S))
    (LinearIndependent.of_comp H_S.subtype linearIndependent_maternKer_seq)

/-- Continuity of the reproducing kernel of `subsetNativeSpace H (Set.range periodicOrbit)`. -/
theorem continuous_kernel_subsetNativeSpace_periodicOrbit :
    let H := maternThreeHalvesRKHS (by norm_num : (0 : ℝ) < 5)
    let H_S := subsetNativeSpace H (range periodicOrbit)
    Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      RKHS.kernel H_S p.1 p.2 1 := by
  intro H H_S; have hk := continuous_kernel_maternThreeHalvesRKHS (by norm_num : (0 : ℝ) < 5)
  let S := range periodicOrbit
  have hker : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ RKHS.kerFun H x 1 := by
    rw [continuous_iff_continuousAt]; intro x₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun x ↦ RKHS.kernel H x x 1 - 2 * RKHS.kernel H x x₀ 1 +
        RKHS.kernel H x₀ x₀ 1) (𝓝 x₀) (𝓝 0) := by
      rw [← show RKHS.kernel H x₀ x₀ 1 - 2 * RKHS.kernel H x₀ x₀ 1 +
          RKHS.kernel H x₀ x₀ 1 = 0 by ring]
      exact ((hk.tendsto (x₀, x₀)).comp (continuous_id.prodMk continuous_id).continuousAt |>.sub
        (tendsto_const_nhds.mul ((hk.tendsto (x₀, x₀)).comp
        (continuous_id.prodMk continuous_const).continuousAt))).add tendsto_const_nhds
    exact (Real.sqrt_zero ▸ (Real.continuous_sqrt.tendsto 0).comp hsq).congr fun x ↦ by
      rw [Function.comp_apply, ← norm_kerFun_one_sub_sq, Real.sqrt_sq (norm_nonneg _)]
  have hproj := (subsetProj H S).continuous.comp hker
  exact ((hproj.comp continuous_fst).inner (hproj.comp continuous_snd)).congr fun p ↦
    (subsetNativeSpace_kernel_eq H S p.1 p.2).symm

/-- Uniform diagonal kernel bound `√(k_S(x, x)) ≤ 1` on `subsetNativeSpace`. -/
theorem sqrt_kernel_subsetNativeSpace_le_one (x : EuclideanSpace ℝ (Fin 2)) :
    let H := maternThreeHalvesRKHS (by norm_num : (0 : ℝ) < 5)
    let H_S := subsetNativeSpace H (range periodicOrbit)
    Real.sqrt (RKHS.kernel H_S x x 1) ≤ 1 := by
  intro H H_S; rw [subsetNativeSpace_kernel_eq H (range periodicOrbit) x x,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  exact (norm_subsetProj_le (range periodicOrbit) (RKHS.kerFun H x 1)).trans_eq
    (by rw [Real.kerFun_maternRKHS_one, Real.norm_maternKerElem])

/-- Injectivity (`ker = ⊥`) of `trajOp H_S periodicOrbit volume 0 2` on `H_S`. -/
theorem ker_trajOp_subsetNativeSpace_periodicOrbit_eq_bot :
    let H := maternThreeHalvesRKHS (by norm_num : (0 : ℝ) < 5)
    let H_S := subsetNativeSpace H (range periodicOrbit)
    LinearMap.ker (trajOp H_S periodicOrbit volume 0 2 : H_S →ₗ[ℝ] H_S) = ⊥ := by
  intro H H_S; rw [LinearMap.ker_eq_bot']; intro g hg
  have hinner0 : ⟪trajOp H_S periodicOrbit volume 0 2 g, g⟫_ℝ = 0 := by
    simp [show trajOp H_S periodicOrbit volume 0 2 g = 0 from hg]
  rw [inner_trajOp H_S (integrableOn_evalRankOne H_S
    continuous_kernel_subsetNativeSpace_periodicOrbit continuous_periodicOrbit.continuousOn
    measure_Icc_lt_top.ne)] at hinner0
  have hg_cont : Continuous fun τ ↦ (g : H) (periodicOrbit τ) :=
    (Real.continuous_maternRKHS (g : H)).comp continuous_periodicOrbit
  have hvan_Ioo : ∀ τ ∈ Ioo (0 : ℝ) 2, (g : H) (periodicOrbit τ) = 0 := fun τ hτ ↦ by
    by_contra hne
    exact absurd ((setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦
      mul_self_nonneg _) (hg_cont.mul hg_cont).continuousOn.integrableOn_Icc).mpr <|
      lt_of_lt_of_le (((hg_cont.mul hg_cont).isOpen_support.inter isOpen_Ioo).measure_pos volume
        ⟨τ, mul_self_ne_zero.mpr hne, hτ⟩) (measure_mono (inter_subset_inter_right _
        Ioo_subset_Icc_self))) (not_lt_of_ge hinner0.le)
  have hvan_Icc : Icc (0 : ℝ) 2 ⊆ (fun τ ↦ (g : H) (periodicOrbit τ)) ⁻¹' {0} :=
    (closure_Ioo (by norm_num : (0 : ℝ) ≠ 2)) ▸ closure_minimal hvan_Ioo
      (isClosed_singleton.preimage hg_cont)
  have horth : (g : H) ∈ H_Sᗮ := by
    rw [mem_orthogonal_subsetNativeSpace_iff]; rintro _ ⟨τ, rfl⟩
    rw [show periodicOrbit τ = periodicOrbit (τ - (⌊τ / 2⌋ : ℤ) * 2) by
      simpa only [zsmul_eq_mul] using (periodic_periodicOrbit.sub_zsmul_eq (x := τ) _).symm]
    exact hvan_Icc
      ⟨by linarith [Int.floor_le (τ / 2)], by linarith [Int.lt_floor_add_one (τ / 2)]⟩
  exact Subtype.ext (inner_self_eq_zero.mp (horth (g : H) g.2))

/-- Joint Witness 3: `periodicOrbit` inhabits `HasSubspacePE`, `HasOperatorPE`, and `T_S`-PE. -/
theorem witness_periodic_pe_and_repairB :
    let H := maternThreeHalvesRKHS (by norm_num : (0 : ℝ) < 5); let φ := periodicOrbit
    let V₂ := RKHS.nodalSubspace H maternWitnessCenters
    let H_S := subsetNativeSpace H (range φ); let T_S := trajOp H_S φ volume 0 2
    let _ : CompleteSpace V₂ := instCompleteSpaceNodalSubspace H maternWitnessCenters
    let hInt (t : ℝ) := integrableOn_evalRankOne H (continuous_kernel_maternThreeHalvesRKHS
      (by norm_num)) continuous_periodicOrbit.continuousOn (measure_Icc_lt_top (μ := volume)).ne
      (s := 0) (t := t)
    let hInt_S (t : ℝ) := integrableOn_evalRankOne H_S
      continuous_kernel_subsetNativeSpace_periodicOrbit continuous_periodicOrbit.continuousOn
      (measure_Icc_lt_top (μ := volume)).ne (s := 0) (t := t)
    (∃ γ₁ γ₂ : ℝ, HasSubspacePE H φ volume V₂ 2 γ₁ γ₂ ∧
      ∀ (γ : ℝ) (hγ : 0 < γ) (m : ℕ) (G : H) (gV : H), gV ∈ V₂ →
        ‖(galerkinRegressor H φ volume γ ((m : ℝ) * 2) (hInt ((m : ℝ) * 2)) hγ V₂ G : H) -
          V₂.starProjection G‖ ≤ (1 ^ 2 * ((m : ℝ) * 2) / (γ₁ * (m : ℝ) + γ)) *
            ‖G - V₂.starProjection G‖ + (γ / (γ₁ * (m : ℝ) + γ)) * ‖V₂.starProjection G‖ ∧
        Tendsto (fun t : ℝ ↦ ‖(galerkinRegressor H φ volume γ t (hInt t) hγ V₂ gV : H) - gV‖)
          atTop (𝓝 0)) ∧
    HasOperatorPE H φ volume (trajOp H φ volume 0 2) 2 1 1 ∧
    ¬ FiniteDimensional ℝ H_S ∧ IsCompactOperator T_S ∧ T_S.IsPositive ∧
    LinearMap.ker (T_S : H_S →ₗ[ℝ] H_S) = ⊥ ∧ HasOperatorPE H_S φ volume T_S 2 1 1 ∧
    (∃ (s_S : Set H_S) (b_S : HilbertBasis s_S ℝ H_S) (ev_S : s_S → ℝ)
      (hev_pos : ∀ i, 0 < ev_S i), (∀ i, T_S (b_S i) = ev_S i • b_S i) ∧
      ∀ (γ : ℝ) (hγ : 0 < γ) (G : H_S),
        Tendsto (fun t : ℝ ↦ ‖optRegressor H_S φ volume γ t (hInt_S t) hγ G - G‖) atTop (𝓝 0) ∧
        ∀ (G₀ : H_S), G₀ ∈ spectralSpaceSubmodule b_S ev_S hev_pos (1 / 2) →
          ∀ (m : ℕ), 1 ≤ m → ∀ (t : ℝ), (m : ℝ) * 2 ≤ t →
            ‖optRegressor H_S φ volume γ t (hInt_S t) hγ G₀ - G₀‖ ≤
              Real.sqrt (γ / ((m : ℝ) * 1)) * spectralSpaceNorm b_S ev_S (1 / 2) G₀) := by
  intro H φ V₂ H_S T_S _ hInt hInt_S
  obtain ⟨γ₁, γ₂, hPE_V⟩ := exists_hasSubspacePE_periodicOrbit
  obtain ⟨-, -, -, -, -, hS_comp, -, hS_pos, -, -, -, -⟩ := theorem_trajOp_properties H_S
    continuous_kernel_subsetNativeSpace_periodicOrbit sqrt_kernel_subsetNativeSpace_le_one
    continuous_periodicOrbit.continuousOn (measure_Icc_lt_top (μ := volume)).ne (s := 0) (t := 2)
  have hS_ker := ker_trajOp_subsetNativeSpace_periodicOrbit_eq_bot
  obtain ⟨s_S, b_S, ev_S, hev_pos, _, hT_eig, _, _⟩ :=
    exists_hilbertBasis_pos_eigenvalues T_S hS_comp hS_pos hS_ker
  have hPE_S := hasOperatorPE_of_periodic (H := H_S) (by norm_num) periodic_periodicOrbit
  refine ⟨⟨γ₁, γ₂, hPE_V, fun γ hγ m G gV hgV ↦
    ⟨norm_galerkinRegressor_sub_starProjection_volume_le_of_hasSubspacePE hPE_V m
      (sqrt_kernel_maternThreeHalvesRKHS_le_one (by norm_num)) _ hγ G,
    tendsto_norm_galerkinRegressor_sub hPE_V hγ _ hgV⟩⟩,
    hasOperatorPE_of_periodic (by norm_num) periodic_periodicOrbit,
    not_finiteDimensional_subsetNativeSpace_periodicOrbit, hS_comp, hS_pos, hS_ker, hPE_S,
    s_S, b_S, ev_S, hev_pos, hT_eig, fun γ hγ G ↦ ⟨tendsto_norm_optRegressor_sub_zero hPE_S
      b_S hev_pos hT_eig _ hγ G, fun G₀ hG₀ m hm_pos t hm ↦
        norm_optRegressor_sub_le_of_hasOperatorPE hPE_S b_S hev_pos hT_eig _ hγ hm_pos hm hG₀⟩⟩

end Papers.arxiv_2209_03804
