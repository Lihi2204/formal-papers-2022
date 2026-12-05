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

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2209_03804.SubsetRKHS
public import TauCeti.Analysis.OperatorIdeal.Carrier
public import TauCeti.Analysis.OperatorIdeal.Family.Carrier
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass
public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Trajectory Operator, Offline Regression Estimate, and Galerkin Approximations

Formalization of Section 2.1 (`sec:offlineoptimal`, including Theorem 1 `th:Tphi` and the Bochner
representation `eq:bochnerT`) and Section 2.2 (`sec:galerkinapprox`, including the weak equation
`eq:weakeq`, the Galerkin equation `eq:weakgalerkin`, and the Céa error bounds) of Powell, Guo,
Parachuri, Burns, Estes, and Kurdila, *Kernel Methods for Regression in Continuous Time over
Subsets and Manifolds* (`arXiv:2209.03804`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_03804.evalRankOne`, `Papers.arxiv_2209_03804.evalRankOneTraceClass`,
  `Papers.arxiv_2209_03804.kernel_self_nonneg`, `Papers.arxiv_2209_03804.norm_kerFun_one_sq`,
  `Papers.arxiv_2209_03804.norm_kerFun_one`,
  `Papers.arxiv_2209_03804.norm_kerFun_one_sub_sq`:
  pointwise rank-one operator `E_x^* E_x = k_x ⊗ k_x`, kernel-section identities, and trace-class
  lift.
* `Papers.arxiv_2209_03804.trajOp`, `Papers.arxiv_2209_03804.theorem_trajOp_properties`:
  the trajectory operator `T_φ(s, t) = ∫_[s, t] E_{φ(τ)}^* E_{φ(τ)} dν(τ)` and Theorem 1.
* `Papers.arxiv_2209_03804.trajOp_add_interval`,
  `Papers.arxiv_2209_03804.trajOp_zero_natMul_eq_sum`,
  `Papers.arxiv_2209_03804.inner_trajOp_mono_right`: interval additivity and monotonicity.
* `Papers.arxiv_2209_03804.errorFunctional`, `Papers.arxiv_2209_03804.trajRegOp`,
  `Papers.arxiv_2209_03804.trajResolvent`, `Papers.arxiv_2209_03804.optRegressor`:
  offline error functional, quadratic form, Gâteaux derivative, resolvent, and optimal regressor.
* `Papers.arxiv_2209_03804.trajBilin`, `Papers.arxiv_2209_03804.projTrajRegOp`,
  `Papers.arxiv_2209_03804.projTrajResolvent`, `Papers.arxiv_2209_03804.galerkinRegressor`,
  `Papers.arxiv_2209_03804.norm_optRegressor_sub_galerkinRegressor_le`,
  `Papers.arxiv_2209_03804.norm_optRegressor_sub_galerkinRegressor_le_sqrt`:
  Galerkin formulation on complete subspaces, uniqueness, optimality, and Céa error bounds.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2209_03804

variable {X : Type*}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-! ### Section 1: Kernel Evaluation Rank-One Operator `k_x ⊗ k_x = E_x^* E_x` -/

section EvalRankOne

/-- The rank-one evaluation operator `E_x^* E_x = k_x ⊗ k_x : H →L[ℝ] H` at `x : X`. -/
def evalRankOne (x : X) : H →L[ℝ] H :=
  (RKHS.kerFun H x).comp (RKHS.eval H x)

/-- Unfolding equation for `evalRankOne`. -/
theorem evalRankOne_def (x : X) :
    evalRankOne H x = (RKHS.kerFun H x).comp (RKHS.eval H x) := by rfl

/-- Applying `evalRankOne H x` to `g : H` gives `g x • RKHS.kerFun H x 1`. -/
@[simp]
theorem evalRankOne_apply (x : X) (g : H) : evalRankOne H x g = g x • RKHS.kerFun H x 1 := by
  rw [evalRankOne_def, ContinuousLinearMap.comp_apply, RKHS.eval_apply]
  have h : g x = g x • (1 : ℝ) := by simp
  conv_lhs => rw [h]
  rw [map_smul]

/-- Identification of `evalRankOne H x` with `InnerProductSpace.rankOne ℝ (k_x) (k_x)`. -/
theorem evalRankOne_eq_rankOne (x : X) :
    evalRankOne H x = InnerProductSpace.rankOne ℝ (RKHS.kerFun H x 1) (RKHS.kerFun H x 1) := by
  ext g
  rw [evalRankOne_apply, InnerProductSpace.rankOne_apply, RKHS.kerFun_inner, Real.inner_apply,
    one_mul]

/-- Inner product of two kernel sections equals the reproducing kernel value. -/
theorem inner_kerFun_one (x y : X) :
    ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_ℝ = RKHS.kernel H x y 1 := by
  have h := RKHS.kernel_inner H x y 1 1
  rw [Real.inner_apply, mul_one, real_inner_comm] at h
  exact h.symm

/-- Squared norm of a kernel section: `‖k_x‖² = k(x, x)`. -/
theorem norm_kerFun_one_sq (x : X) : ‖RKHS.kerFun H x 1‖ ^ 2 = RKHS.kernel H x x 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_kerFun_one]

/-- Nonnegativity of the kernel diagonal: `0 ≤ k(x, x)`. -/
theorem kernel_self_nonneg (x : X) : 0 ≤ RKHS.kernel H x x 1 := by
  rw [← norm_kerFun_one_sq]; exact sq_nonneg _

/-- Norm of a kernel section: `‖k_x‖ = √(k(x, x))`. -/
theorem norm_kerFun_one (x : X) : ‖RKHS.kerFun H x 1‖ = Real.sqrt (RKHS.kernel H x x 1) := by
  rw [← norm_kerFun_one_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Squared distance between kernel sections: `‖k_x - k_y‖² = k(x, x) - 2 k(x, y) + k(y, y)`. -/
theorem norm_kerFun_one_sub_sq (x y : X) :
    ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ ^ 2 =
      RKHS.kernel H x x 1 - 2 * RKHS.kernel H x y 1 + RKHS.kernel H y y 1 := by
  rw [norm_sub_sq_real, norm_kerFun_one_sq, norm_kerFun_one_sq, inner_kerFun_one]

/-- Inner product identity for `evalRankOne`: `⟪(k_x ⊗ k_x) f, g⟫ = f(x) g(x)`. -/
theorem inner_evalRankOne (x : X) (f g : H) : ⟪evalRankOne H x f, g⟫_ℝ = f x * g x := by
  rw [evalRankOne_apply, inner_smul_left, RCLike.conj_to_real, RKHS.kerFun_inner,
    Real.inner_apply, one_mul]

/-- Pointwise evaluation identity: `((k_x ⊗ k_x) g)(ξ) = k(ξ, x) g(x)`. -/
theorem evalRankOne_apply_eval (x ξ : X) (g : H) :
    (evalRankOne H x g) ξ = RKHS.kernel H ξ x 1 * g x := by
  rw [evalRankOne_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, RKHS.kerFun_apply, mul_comm]

/-- Each pointwise operator `evalRankOne H x` is self-adjoint. -/
theorem isSelfAdjoint_evalRankOne (x : X) : IsSelfAdjoint (evalRankOne H x) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  simp only [ContinuousLinearMap.coe_coe]
  rw [inner_evalRankOne, real_inner_comm, inner_evalRankOne, mul_comm]

/-- Each pointwise operator `evalRankOne H x` is positive. -/
theorem isPositive_evalRankOne (x : X) : (evalRankOne H x).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  exact ⟨isSelfAdjoint_evalRankOne H x, fun g ↦ by rw [inner_evalRankOne]; exact mul_self_nonneg _⟩

/-- Operator norm of `evalRankOne H x` equals `k(x, x)`. -/
theorem norm_evalRankOne (x : X) : ‖evalRankOne H x‖ = RKHS.kernel H x x 1 := by
  rw [evalRankOne_eq_rankOne, InnerProductSpace.norm_rankOne, ← sq, norm_kerFun_one_sq]

/-- Operator norm bound `‖evalRankOne H x‖ ≤ kbar²` when `√(k(x, x)) ≤ kbar`. -/
theorem norm_evalRankOne_le (x : X) {kbar : ℝ} (hx : Real.sqrt (RKHS.kernel H x x 1) ≤ kbar) :
    ‖evalRankOne H x‖ ≤ kbar ^ 2 := by
  rw [norm_evalRankOne, ← norm_kerFun_one_sq]
  rw [← norm_kerFun_one] at hx
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

omit [CompleteSpace H] in
private lemma rankOne_sub_self (u v : H) :
    InnerProductSpace.rankOne ℝ u u - InnerProductSpace.rankOne ℝ v v =
      InnerProductSpace.rankOne ℝ u (u - v) + InnerProductSpace.rankOne ℝ (u - v) v := by
  ext g
  simp only [sub_apply, add_apply, InnerProductSpace.rankOne_apply, inner_sub_left, sub_smul,
    smul_sub]
  abel

/-- Difference operator-norm bound `‖k_x ⊗ k_x - k_y ⊗ k_y‖ ≤ (‖k_x‖ + ‖k_y‖) ‖k_x - k_y‖`. -/
theorem norm_evalRankOne_sub_le_sum (x y : X) :
    ‖evalRankOne H x - evalRankOne H y‖ ≤
      (‖RKHS.kerFun H x 1‖ + ‖RKHS.kerFun H y 1‖) * ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ := by
  rw [evalRankOne_eq_rankOne, evalRankOne_eq_rankOne, rankOne_sub_self]
  refine (norm_add_le _ _).trans_eq ?_
  rw [InnerProductSpace.norm_rankOne, InnerProductSpace.norm_rankOne]
  ring

/-- Difference operator-norm bound under a uniform kernel-section bound `‖k_x‖, ‖k_y‖ ≤ kbar`. -/
theorem norm_evalRankOne_sub_le (x y : X) {kbar : ℝ}
    (hx : ‖RKHS.kerFun H x 1‖ ≤ kbar) (hy : ‖RKHS.kerFun H y 1‖ ≤ kbar) :
    ‖evalRankOne H x - evalRankOne H y‖ ≤ 2 * kbar * ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ :=
  (norm_evalRankOne_sub_le_sum H x y).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- Each pointwise evaluation rank-one operator belongs to the trace-class ideal. -/
theorem evalRankOne_mem_traceClass (x : X) :
    evalRankOne H x ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
  rw [evalRankOne_eq_rankOne]
  exact ContinuousLinearMap.rankOne_mem_traceClass _ _

/-- The trace-class carrier element corresponding to `evalRankOne H x`. -/
def evalRankOneTraceClass (x : X) :
    ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).Carrier :=
  ⟨evalRankOne H x, evalRankOne_mem_traceClass H x⟩

/-- Unfolding equation for `evalRankOneTraceClass`. -/
theorem evalRankOneTraceClass_def (x : X) :
    evalRankOneTraceClass H x = ⟨evalRankOne H x, evalRankOne_mem_traceClass H x⟩ := by rfl

/-- The underlying bounded operator of `evalRankOneTraceClass H x` is `evalRankOne H x`. -/
@[simp]
theorem evalRankOneTraceClass_toContinuousLinearMap (x : X) :
    (evalRankOneTraceClass H x).toContinuousLinearMap = evalRankOne H x := by rfl

/-- Trace norm of `evalRankOneTraceClass H x` equals `k(x, x)`. -/
theorem norm_evalRankOneTraceClass (x : X) :
    ‖evalRankOneTraceClass H x‖ = RKHS.kernel H x x 1 := by
  rw [TauCeti.OperatorGauge.Carrier.norm_def, evalRankOneTraceClass_toContinuousLinearMap,
    TauCeti.OperatorIdealFamily.operatorGauge_apply, TauCeti.OperatorIdealFamily.gauge_traceClass,
    evalRankOne_eq_rankOne, ContinuousLinearMap.nuclearENorm_rankOne, ENNReal.toReal_mul,
    toReal_eNorm, ← sq, norm_kerFun_one_sq]

/-- Operator trace of `evalRankOneTraceClass H x` equals `k(x, x)`. -/
theorem traceClassTraceCLM_evalRankOneTraceClass (x : X) :
    TauCeti.traceClassTraceCLM ℝ H (evalRankOneTraceClass H x) = RKHS.kernel H x x 1 := by
  rw [TauCeti.traceClassTraceCLM_apply, evalRankOneTraceClass_toContinuousLinearMap,
    evalRankOne_eq_rankOne, ContinuousLinearMap.operatorTrace_rankOne, inner_kerFun_one]

/-- Trace-norm difference estimate
`‖k_x ⊗ k_x - k_y ⊗ k_y‖₁ ≤ (‖k_x‖ + ‖k_y‖) ‖k_x - k_y‖`. -/
theorem norm_evalRankOneTraceClass_sub_le (x y : X) :
    ‖evalRankOneTraceClass H x - evalRankOneTraceClass H y‖ ≤
      (‖RKHS.kerFun H x 1‖ + ‖RKHS.kerFun H y 1‖) * ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ := by
  set u := RKHS.kerFun H x 1
  set v := RKHS.kerFun H y 1
  have hne : 0 ≤ (‖u‖ + ‖v‖) * ‖u - v‖ := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hne, TauCeti.OperatorGauge.Carrier.ofReal_norm_eq_gauge,
    TauCeti.OperatorIdealFamily.operatorGauge_apply, TauCeti.OperatorIdealFamily.gauge_traceClass,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
    evalRankOneTraceClass_toContinuousLinearMap, evalRankOneTraceClass_toContinuousLinearMap,
    evalRankOne_eq_rankOne, evalRankOne_eq_rankOne, rankOne_sub_self]
  refine (ContinuousLinearMap.nuclearENorm_add_le _ _).trans_eq ?_
  rw [ContinuousLinearMap.nuclearENorm_rankOne, ContinuousLinearMap.nuclearENorm_rankOne,
    add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _),
    ofReal_norm, ofReal_norm, ofReal_norm, mul_comm ‖v‖ₑ ‖u - v‖ₑ]

end EvalRankOne

/-! ### Section 2: Trajectory Operator `T_φ(s, t)` and Theorem 1 -/

section TrajectoryOp

variable {φ : ℝ → X} {ν : Measure ℝ} {s t kbar : ℝ}

/-- The trajectory operator `T_φ(s, t) := ∫_[s, t] E_{φ(τ)}^* E_{φ(τ)} dν(τ)` as a Bochner
integral in `H →L[ℝ] H`. -/
def trajOp (φ : ℝ → X) (ν : Measure ℝ) (s t : ℝ) : H →L[ℝ] H :=
  ∫ τ in Set.Icc s t, evalRankOne H (φ τ) ∂ν

/-- Unfolding equation for `trajOp`. -/
theorem trajOp_def (φ : ℝ → X) (ν : Measure ℝ) (s t : ℝ) :
    trajOp H φ ν s t = ∫ τ in Set.Icc s t, evalRankOne H (φ τ) ∂ν := by rfl

/-- Continuity of `τ ↦ k_{φ(τ)}` on `[s, t]` for a continuous kernel and continuous trajectory. -/
theorem continuousOn_kerFun_comp [TopologicalSpace X]
    (hk_cont : Continuous fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)
    (hφ : ContinuousOn φ (Set.Icc s t)) :
    ContinuousOn (fun τ ↦ RKHS.kerFun H (φ τ) 1) (Set.Icc s t) := by
  intro t₀ ht₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hφ₀ := hφ t₀ ht₀
  have hdiag := (hk_cont.tendsto (φ t₀, φ t₀)).comp (hφ₀.prodMk_nhds hφ₀)
  have hcross := (hk_cont.tendsto (φ t₀, φ t₀)).comp (hφ₀.prodMk_nhds tendsto_const_nhds)
  have hsq : Filter.Tendsto (fun τ ↦ RKHS.kernel H (φ τ) (φ τ) 1 -
      2 * RKHS.kernel H (φ τ) (φ t₀) 1 + RKHS.kernel H (φ t₀) (φ t₀) 1)
      (𝓝[Set.Icc s t] t₀) (𝓝 0) := by
    have h0 : RKHS.kernel H (φ t₀) (φ t₀) 1 - 2 * RKHS.kernel H (φ t₀) (φ t₀) 1 +
        RKHS.kernel H (φ t₀) (φ t₀) 1 = 0 := by ring
    rw [← h0]
    exact (hdiag.sub (tendsto_const_nhds.mul hcross)).add tendsto_const_nhds
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun τ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← norm_kerFun_one_sub_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Continuity of `τ ↦ evalRankOneTraceClass H (φ τ)` on `[s, t]` in the trace norm. -/
theorem continuousOn_evalRankOneTraceClass_comp [TopologicalSpace X]
    (hk_cont : Continuous fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)
    (hφ : ContinuousOn φ (Set.Icc s t)) :
    ContinuousOn (fun τ ↦ evalRankOneTraceClass H (φ τ)) (Set.Icc s t) := by
  have hkφ := continuousOn_kerFun_comp H hk_cont hφ
  intro t₀ ht₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hker := hkφ t₀ ht₀
  have hnorm := (continuous_norm.tendsto _).comp hker
  have hdiff := tendsto_iff_norm_sub_tendsto_zero.mp hker
  have hprod : Filter.Tendsto (fun τ ↦ (‖RKHS.kerFun H (φ τ) 1‖ + ‖RKHS.kerFun H (φ t₀) 1‖) *
      ‖RKHS.kerFun H (φ τ) 1 - RKHS.kerFun H (φ t₀) 1‖) (𝓝[Set.Icc s t] t₀) (𝓝 0) := by
    have hmul := (hnorm.add (tendsto_const_nhds (x := ‖RKHS.kerFun H (φ t₀) 1‖))).mul hdiff
    simpa only [Function.comp_apply, mul_zero] using hmul
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun τ ↦ norm_evalRankOneTraceClass_sub_le H (φ τ) (φ t₀)) hprod

/-- Continuity of `τ ↦ k_{φ(τ)} ⊗ k_{φ(τ)}` on `[s, t]` in operator norm. -/
theorem continuousOn_evalRankOne_comp [TopologicalSpace X]
    (hk_cont : Continuous fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)
    (hφ : ContinuousOn φ (Set.Icc s t)) :
    ContinuousOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc s t) := by
  let ι := TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
    ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H)
  exact (ι.continuous.comp_continuousOn
    (continuousOn_evalRankOneTraceClass_comp H hk_cont hφ)).congr fun τ _ ↦ by
      simp [ι, TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply]

/-- Borel measurability of `τ ↦ k_{φ(τ)} ⊗ k_{φ(τ)}` on `[s, t]`. -/
theorem measurable_evalRankOne_comp_Icc [TopologicalSpace X]
    [MeasurableSpace (H →L[ℝ] H)] [BorelSpace (H →L[ℝ] H)]
    (hk_cont : Continuous fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)
    (hφ : ContinuousOn φ (Set.Icc s t)) :
    Measurable (fun τ : Set.Icc s t ↦ evalRankOne H (φ τ.1)) :=
  (continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_evalRankOne_comp H hk_cont hφ)).measurable

/-- Bochner integrability of `τ ↦ k_{φ(τ)} ⊗ k_{φ(τ)}` on `[s, t]` in operator norm. -/
theorem integrableOn_evalRankOne [TopologicalSpace X]
    (hk_cont : Continuous fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)
    (hφ : ContinuousOn φ (Set.Icc s t)) (hν : ν (Set.Icc s t) ≠ ⊤) :
    IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc s t) ν :=
  (continuousOn_evalRankOne_comp H hk_cont hφ).integrableOn_of_subset_isCompact
    isCompact_Icc measurableSet_Icc Set.Subset.rfl hν

/-- Bochner integrability of `τ ↦ evalRankOneTraceClass H (φ τ)` on `[s, t]` in trace norm. -/
theorem integrableOn_evalRankOneTraceClass [TopologicalSpace X]
    (hk_cont : Continuous fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)
    (hφ : ContinuousOn φ (Set.Icc s t)) (hν : ν (Set.Icc s t) ≠ ⊤) :
    IntegrableOn (fun τ ↦ evalRankOneTraceClass H (φ τ)) (Set.Icc s t) ν :=
  (continuousOn_evalRankOneTraceClass_comp H hk_cont hφ).integrableOn_of_subset_isCompact
    isCompact_Icc measurableSet_Icc Set.Subset.rfl hν

/-- Operator-norm integrability passes from the trace-class lift to `H →L[ℝ] H`. -/
theorem integrableOn_evalRankOne_of_traceClass
    (hIntTC : IntegrableOn (fun τ ↦ evalRankOneTraceClass H (φ τ)) (Set.Icc s t) ν) :
    IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc s t) ν := by
  let ι := TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
    ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H)
  exact (ι.integrable_comp hIntTC).congr (Filter.Eventually.of_forall fun τ ↦ by
    simp only [ι, TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply,
      evalRankOneTraceClass_toContinuousLinearMap])

/-- Integral operator-norm bound `∫_[s, t] ‖k_{φ(τ)} ⊗ k_{φ(τ)}‖ dν(τ) ≤ kbar² ν([s, t])`. -/
theorem integral_norm_evalRankOne_le
    (hk_bound : ∀ x : X, Real.sqrt (RKHS.kernel H x x 1) ≤ kbar)
    (hν : ν (Set.Icc s t) ≠ ⊤)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc s t) ν) :
    ∫ τ in Set.Icc s t, ‖evalRankOne H (φ τ)‖ ∂ν ≤ kbar ^ 2 * ν.real (Set.Icc s t) := by
  calc ∫ τ in Set.Icc s t, ‖evalRankOne H (φ τ)‖ ∂ν
      ≤ ∫ _ in Set.Icc s t, kbar ^ 2 ∂ν :=
        integral_mono_ae hInt.norm (integrableOn_const hν)
          (Filter.Eventually.of_forall fun τ ↦ norm_evalRankOne_le H (φ τ) (hk_bound (φ τ)))
    _ = kbar ^ 2 * ν.real (Set.Icc s t) := by rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- Operator-norm bound `‖T_φ(s, t)‖ ≤ kbar² ν([s, t])`. -/
theorem norm_trajOp_le (hk_bound : ∀ x : X, Real.sqrt (RKHS.kernel H x x 1) ≤ kbar)
    (hν : ν (Set.Icc s t) ≠ ⊤) :
    ‖trajOp H φ ν s t‖ ≤ kbar ^ 2 * ν.real (Set.Icc s t) := by
  rw [trajOp_def]
  exact norm_setIntegral_le_of_norm_le_const hν.lt_top
    fun τ _ ↦ norm_evalRankOne_le H (φ τ) (hk_bound (φ τ))

/-- Application of the trajectory operator commutes with the Bochner integral. -/
theorem trajOp_apply (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc s t) ν) (g : H) :
    trajOp H φ ν s t g = ∫ τ in Set.Icc s t, evalRankOne H (φ τ) g ∂ν := by
  rw [trajOp_def]
  exact ((ContinuousLinearMap.apply ℝ H g).integral_comp_comm hInt).symm

/-- Integral-operator formula `(T_φ(s, t) g)(ξ) = ∫_[s, t] k(ξ, φ(τ)) g(φ(τ)) dν(τ)`. -/
theorem trajOp_apply_eval (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc s t) ν)
    (g : H) (ξ : X) :
    (trajOp H φ ν s t g) ξ = ∫ τ in Set.Icc s t, RKHS.kernel H ξ (φ τ) 1 * g (φ τ) ∂ν := by
  let L : (H →L[ℝ] H) →L[ℝ] ℝ := (RKHS.eval H ξ).comp (ContinuousLinearMap.apply ℝ H g)
  simpa only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    RKHS.eval_apply, trajOp_def, evalRankOne_apply_eval] using (L.integral_comp_comm hInt).symm

/-- Inner-product integral-operator formula
`(T_φ(s, t) g)(ξ) = ∫_[s, t] k(ξ, φ(τ)) ⟪k_{φ(τ)}, g⟫ dν(τ)`. -/
theorem trajOp_apply_eval_inner
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc s t) ν) (g : H) (ξ : X) :
    (trajOp H φ ν s t g) ξ =
      ∫ τ in Set.Icc s t, RKHS.kernel H ξ (φ τ) 1 * ⟪RKHS.kerFun H (φ τ) 1, g⟫_ℝ ∂ν := by
  rw [trajOp_apply_eval H hInt g ξ]
  exact setIntegral_congr_fun measurableSet_Icc fun τ _ ↦ by
    rw [RKHS.kerFun_inner, Real.inner_apply, one_mul]

/-- Quadratic-form / inner-product representation
`⟪T_φ(s, t) f, g⟫ = ∫_[s, t] f(φ(τ)) g(φ(τ)) dν(τ)`. -/
theorem inner_trajOp (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc s t) ν)
    (f g : H) :
    ⟪trajOp H φ ν s t f, g⟫_ℝ = ∫ τ in Set.Icc s t, f (φ τ) * g (φ τ) ∂ν := by
  let L : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ g).comp (ContinuousLinearMap.apply ℝ H f)
  have hcomm := (L.integral_comp_comm hInt).symm
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply] at hcomm
  rw [trajOp_def, real_inner_comm, hcomm]
  exact setIntegral_congr_fun measurableSet_Icc fun τ _ ↦ by
    rw [real_inner_comm, inner_evalRankOne]

/-- Symmetry of the bilinear form `⟪T_φ(s, t) f, g⟫`. -/
theorem trajOp_inner_symm (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc s t) ν)
    (f g : H) :
    ⟪trajOp H φ ν s t f, g⟫_ℝ = ⟪trajOp H φ ν s t g, f⟫_ℝ := by
  rw [inner_trajOp H hInt, inner_trajOp H hInt]
  exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ mul_comm _ _

/-- The trajectory operator `T_φ(s, t)` is self-adjoint. -/
theorem isSelfAdjoint_trajOp (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc s t) ν) :
    IsSelfAdjoint (trajOp H φ ν s t) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  simp only [ContinuousLinearMap.coe_coe]
  rw [trajOp_inner_symm H hInt f g, real_inner_comm]

/-- Quadratic-form nonnegativity: `0 ≤ ⟪T_φ(s, t) g, g⟫`. -/
theorem inner_trajOp_self_nonneg
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc s t) ν) (g : H) :
    0 ≤ ⟪trajOp H φ ν s t g, g⟫_ℝ := by
  rw [inner_trajOp H hInt]
  exact setIntegral_nonneg measurableSet_Icc fun _ _ ↦ mul_self_nonneg _

/-- The trajectory operator `T_φ(s, t)` is positive. -/
theorem isPositive_trajOp (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc s t) ν) :
    (trajOp H φ ν s t).IsPositive :=
  (ContinuousLinearMap.isPositive_iff' _).mpr
    ⟨isSelfAdjoint_trajOp H hInt, inner_trajOp_self_nonneg H hInt⟩

private lemma trajOp_eq_toCLM_integral_traceClass
    (hIntTC : IntegrableOn (fun τ ↦ evalRankOneTraceClass H (φ τ)) (Set.Icc s t) ν) :
    trajOp H φ ν s t =
      (∫ τ in Set.Icc s t, evalRankOneTraceClass H (φ τ) ∂ν).toContinuousLinearMap := by
  let ι := TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
    ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H)
  simpa only [ι, TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply,
    evalRankOneTraceClass_toContinuousLinearMap, trajOp_def] using ι.integral_comp_comm hIntTC

/-- The trajectory operator `T_φ(s, t)` is trace class whenever its trace-class lift is
Bochner integrable on `[s, t]`. -/
theorem trajOp_mem_traceClass
    (hIntTC : IntegrableOn (fun τ ↦ evalRankOneTraceClass H (φ τ)) (Set.Icc s t) ν) :
    trajOp H φ ν s t ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
  rw [trajOp_eq_toCLM_integral_traceClass H hIntTC]
  exact (∫ τ in Set.Icc s t, evalRankOneTraceClass H (φ τ) ∂ν).mem_finiteSubmodule

/-- Trace formula `Tr(T_φ(s, t)) = ∫_[s, t] k(φ(τ), φ(τ)) dν(τ)`. -/
theorem operatorTrace_trajOp
    (hIntTC : IntegrableOn (fun τ ↦ evalRankOneTraceClass H (φ τ)) (Set.Icc s t) ν) :
    (trajOp H φ ν s t).operatorTrace =
      ∫ τ in Set.Icc s t, RKHS.kernel H (φ τ) (φ τ) 1 ∂ν := by
  rw [trajOp_eq_toCLM_integral_traceClass H hIntTC, ← TauCeti.traceClassTraceCLM_apply]
  simpa only [traceClassTraceCLM_evalRankOneTraceClass] using
    ((TauCeti.traceClassTraceCLM ℝ H).integral_comp_comm hIntTC).symm

/-- Trace upper bound `Tr(T_φ(s, t)) ≤ kbar² ν([s, t])`. -/
theorem operatorTrace_trajOp_le (hk_bound : ∀ x : X, Real.sqrt (RKHS.kernel H x x 1) ≤ kbar)
    (hν : ν (Set.Icc s t) ≠ ⊤)
    (hIntTC : IntegrableOn (fun τ ↦ evalRankOneTraceClass H (φ τ)) (Set.Icc s t) ν) :
    (trajOp H φ ν s t).operatorTrace ≤ kbar ^ 2 * ν.real (Set.Icc s t) := by
  rw [operatorTrace_trajOp H hIntTC,
    setIntegral_congr_fun measurableSet_Icc fun τ _ ↦ (norm_evalRankOne H (φ τ)).symm]
  exact integral_norm_evalRankOne_le H hk_bound hν
    (integrableOn_evalRankOne_of_traceClass H hIntTC)

/-- The trajectory operator `T_φ(s, t)` is compact. -/
theorem isCompactOperator_trajOp
    (hIntTC : IntegrableOn (fun τ ↦ evalRankOneTraceClass H (φ τ)) (Set.Icc s t) ν) :
    IsCompactOperator (trajOp H φ ν s t) := by
  have hmem := trajOp_mem_traceClass H hIntTC
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass] at hmem
  exact ContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top hmem.ne

/-- **Theorem 1 (`th:Tphi`)**: under continuity of the reproducing kernel `k`, uniform diagonal
bound `√(k(x, x)) ≤ kbar`, continuity of the trajectory `φ` on `[s, t]`, and finiteness of
`ν([s, t])`, the operator-valued curve `τ ↦ k_{φ(τ)} ⊗ k_{φ(τ)}` is continuous, Borel measurable,
and Bochner integrable on `[s, t]`, and `T_φ(s, t)` is a compact, self-adjoint, positive,
trace-class integral operator satisfying the kernel representation and trace/norm bounds. -/
theorem theorem_trajOp_properties [TopologicalSpace X]
    (hk_cont : Continuous fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)
    (hk_bound : ∀ x : X, Real.sqrt (RKHS.kernel H x x 1) ≤ kbar)
    (hφ : ContinuousOn φ (Set.Icc s t)) (hν : ν (Set.Icc s t) ≠ ⊤) :
    ContinuousOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc s t) ∧
    @Measurable (Set.Icc s t) (H →L[ℝ] H) _ (borel (H →L[ℝ] H))
      (fun τ ↦ evalRankOne H (φ τ.1)) ∧
    IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc s t) ν ∧
    (∀ g : H, ∀ ξ : X, (trajOp H φ ν s t g) ξ =
      ∫ τ in Set.Icc s t, RKHS.kernel H ξ (φ τ) 1 * ⟪RKHS.kerFun H (φ τ) 1, g⟫_ℝ ∂ν) ∧
    (∀ g : H, ∀ ξ : X, (trajOp H φ ν s t g) ξ =
      ∫ τ in Set.Icc s t, RKHS.kernel H ξ (φ τ) 1 * g (φ τ) ∂ν) ∧
    IsCompactOperator (trajOp H φ ν s t) ∧
    IsSelfAdjoint (trajOp H φ ν s t) ∧
    (trajOp H φ ν s t).IsPositive ∧
    trajOp H φ ν s t ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule ∧
    (trajOp H φ ν s t).operatorTrace =
      ∫ τ in Set.Icc s t, RKHS.kernel H (φ τ) (φ τ) 1 ∂ν ∧
    (trajOp H φ ν s t).operatorTrace ≤ kbar ^ 2 * ν.real (Set.Icc s t) ∧
    ‖trajOp H φ ν s t‖ ≤ kbar ^ 2 * ν.real (Set.Icc s t) := by
  have hmeas : @Measurable (Set.Icc s t) (H →L[ℝ] H) _ (borel (H →L[ℝ] H))
      (fun τ ↦ evalRankOne H (φ τ.1)) := by
    let _ : MeasurableSpace (H →L[ℝ] H) := borel (H →L[ℝ] H)
    have : BorelSpace (H →L[ℝ] H) := ⟨rfl⟩
    exact measurable_evalRankOne_comp_Icc H hk_cont hφ
  have hInt := integrableOn_evalRankOne H hk_cont hφ hν
  have hIntTC := integrableOn_evalRankOneTraceClass H hk_cont hφ hν
  exact ⟨continuousOn_evalRankOne_comp H hk_cont hφ, hmeas, hInt,
    trajOp_apply_eval_inner H hInt, trajOp_apply_eval H hInt,
    isCompactOperator_trajOp H hIntTC, isSelfAdjoint_trajOp H hInt, isPositive_trajOp H hInt,
    trajOp_mem_traceClass H hIntTC, operatorTrace_trajOp H hIntTC,
    operatorTrace_trajOp_le H hk_bound hν hIntTC, norm_trajOp_le H hk_bound hν⟩

/-- Interval additivity of `trajOp` for an atomless measure `ν`. -/
theorem trajOp_add_interval [NullSingletonClass ν] {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc a c) ν) :
    trajOp H φ ν a c = trajOp H φ ν a b + trajOp H φ ν b c := by
  rw [trajOp_def, trajOp_def, trajOp_def, integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← Set.Ioc_union_Ioc_eq_Ioc hab hbc]
  exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hInt.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hbc)))
    (hInt.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hab)))

/-- Decomposition of `T_φ(0, m Δ)` into `m` subinterval trajectory operators for an atomless
measure `ν`. -/
theorem trajOp_zero_natMul_eq_sum [NullSingletonClass ν] {Δ : ℝ} (hΔ : 0 ≤ Δ) (m : ℕ)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 (m * Δ)) ν) :
    trajOp H φ ν 0 (m * Δ) = ∑ k ∈ Finset.range m, trajOp H φ ν (k * Δ) ((k + 1) * Δ) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, Finset.range_zero, Finset.sum_empty]
    rw [trajOp_def, integral_Icc_eq_integral_Ioc, Set.Ioc_self, setIntegral_empty]
  | succ m ih =>
    have hm_nonneg : (0 : ℝ) ≤ m * Δ := mul_nonneg (Nat.cast_nonneg m) hΔ
    have hm_le : (m : ℝ) * Δ ≤ ((m + 1 : ℕ) : ℝ) * Δ := by
      rw [Nat.cast_succ, add_mul, one_mul]; linarith
    rw [trajOp_add_interval H hm_nonneg hm_le hInt, Finset.sum_range_succ, Nat.cast_succ,
      ih (hInt.mono_set (Set.Icc_subset_Icc_right hm_le))]

/-- Right monotonicity of the quadratic form `t ↦ ⟪T_φ(0, t) g, g⟫`. -/
theorem inner_trajOp_mono_right (hst : s ≤ t)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (g : H) :
    ⟪trajOp H φ ν 0 s g, g⟫_ℝ ≤ ⟪trajOp H φ ν 0 t g, g⟫_ℝ := by
  rw [inner_trajOp H (hInt.mono_set (Set.Icc_subset_Icc_right hst)), inner_trajOp H hInt]
  let L : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ g).comp (ContinuousLinearMap.apply ℝ H g)
  have hInt_g : IntegrableOn (fun τ ↦ g (φ τ) * g (φ τ)) (Set.Icc 0 t) ν :=
    (L.integrable_comp hInt).congr (Filter.Eventually.of_forall fun τ ↦ by
      simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        innerSL_apply_apply]
      rw [real_inner_comm, inner_evalRankOne])
  exact setIntegral_mono_set hInt_g
    (Filter.Eventually.of_forall fun τ ↦ mul_self_nonneg (g (φ τ)))
    (Filter.Eventually.of_forall (Set.Icc_subset_Icc_right hst))

end TrajectoryOp

/-! ### Section 3: Offline Error Functional, Gâteaux Derivative, Resolvent, and Optimal Regressor -/

section OfflineRegression

variable {φ : ℝ → X} {ν : Measure ℝ} {γ t kbar : ℝ}

omit [CompleteSpace H] in
/-- The offline continuous-time regularized regression error functional
`E(t, g; φ) := (1/2) ∫_[0, t] |G(φ(τ)) - g(φ(τ))|² dν(τ) + (1/2) γ ‖g‖²`. -/
def errorFunctional (φ : ℝ → X) (ν : Measure ℝ) (G : H) (γ t : ℝ) (g : H) : ℝ :=
  (1 / 2 : ℝ) * (∫ τ in Set.Icc 0 t, (G (φ τ) - g (φ τ)) ^ 2 ∂ν) +
    (1 / 2 : ℝ) * γ * ‖g‖ ^ 2

omit [CompleteSpace H] in
/-- Unfolding equation for `errorFunctional`. -/
theorem errorFunctional_def (φ : ℝ → X) (ν : Measure ℝ) (G : H) (γ t : ℝ) (g : H) :
    errorFunctional H φ ν G γ t g =
      (1 / 2 : ℝ) * (∫ τ in Set.Icc 0 t, (G (φ τ) - g (φ τ)) ^ 2 ∂ν) +
        (1 / 2 : ℝ) * γ * ‖g‖ ^ 2 := by rfl

/-- The regularized trajectory operator `T_φ(0, t) + γ I : H →L[ℝ] H`. -/
def trajRegOp (φ : ℝ → X) (ν : Measure ℝ) (γ t : ℝ) : H →L[ℝ] H :=
  trajOp H φ ν 0 t + γ • ContinuousLinearMap.id ℝ H

/-- Unfolding equation for `trajRegOp`. -/
theorem trajRegOp_def (φ : ℝ → X) (ν : Measure ℝ) (γ t : ℝ) :
    trajRegOp H φ ν γ t = trajOp H φ ν 0 t + γ • ContinuousLinearMap.id ℝ H := by rfl

/-- Pointwise evaluation of `trajRegOp`. -/
@[simp]
theorem trajRegOp_apply (φ : ℝ → X) (ν : Measure ℝ) (γ t : ℝ) (g : H) :
    trajRegOp H φ ν γ t g = trajOp H φ ν 0 t g + γ • g := by rfl

/-- Inner product expansion for `trajRegOp`. -/
theorem inner_trajRegOp (φ : ℝ → X) (ν : Measure ℝ) (γ t : ℝ) (g h : H) :
    ⟪trajRegOp H φ ν γ t g, h⟫_ℝ = ⟪trajOp H φ ν 0 t g, h⟫_ℝ + γ * ⟪g, h⟫_ℝ := by
  rw [trajRegOp_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real]

/-- Symmetry of the inner product induced by `trajRegOp`. -/
theorem trajRegOp_inner_symm
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (γ : ℝ) (g h : H) :
    ⟪trajRegOp H φ ν γ t g, h⟫_ℝ = ⟪trajRegOp H φ ν γ t h, g⟫_ℝ := by
  rw [inner_trajRegOp, inner_trajRegOp, trajOp_inner_symm H hInt g h, real_inner_comm g h]

/-- The regularized trajectory operator `T_φ(0, t) + γ I` is self-adjoint. -/
theorem isSelfAdjoint_trajRegOp
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (γ : ℝ) :
    IsSelfAdjoint (trajRegOp H φ ν γ t) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro g h
  simp only [ContinuousLinearMap.coe_coe]
  rw [trajRegOp_inner_symm H hInt γ g h, real_inner_comm]

/-- Coercivity of `trajRegOp`: `γ ‖g‖² ≤ ⟪(T_φ(0, t) + γ I) g, g⟫`. -/
theorem trajRegOp_coercive
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (γ : ℝ) (g : H) :
    γ * ‖g‖ ^ 2 ≤ ⟪trajRegOp H φ ν γ t g, g⟫_ℝ := by
  rw [inner_trajRegOp, real_inner_self_eq_norm_sq]
  linarith [inner_trajOp_self_nonneg H hInt g]

/-- Operator-norm bound `‖T_φ(0, t) + γ I‖ ≤ kbar² ν([0, t]) + γ`. -/
theorem norm_trajRegOp_le (hk_bound : ∀ x : X, Real.sqrt (RKHS.kernel H x x 1) ≤ kbar)
    (hν : ν (Set.Icc 0 t) ≠ ⊤) (hγ : 0 ≤ γ) :
    ‖trajRegOp H φ ν γ t‖ ≤ kbar ^ 2 * ν.real (Set.Icc 0 t) + γ := by
  rw [trajRegOp_def]
  calc ‖trajOp H φ ν 0 t + γ • ContinuousLinearMap.id ℝ H‖
      ≤ ‖trajOp H φ ν 0 t‖ + ‖γ • ContinuousLinearMap.id ℝ H‖ := norm_add_le _ _
    _ ≤ kbar ^ 2 * ν.real (Set.Icc 0 t) + γ * 1 := by
        gcongr
        · exact norm_trajOp_le H hk_bound hν
        · rw [norm_smul, Real.norm_of_nonneg hγ]
          exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hγ
    _ = kbar ^ 2 * ν.real (Set.Icc 0 t) + γ := by ring

/-- Quadratic expansion ("completing the square") of the offline error functional. -/
theorem errorFunctional_eq_quadratic
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (G : H) (γ : ℝ) (g : H) :
    errorFunctional H φ ν G γ t g =
      (1 / 2 : ℝ) * ⟪(trajOp H φ ν 0 t + γ • ContinuousLinearMap.id ℝ H) g, g⟫_ℝ -
        ⟪trajOp H φ ν 0 t G, g⟫_ℝ + (1 / 2 : ℝ) * ⟪trajOp H φ ν 0 t G, G⟫_ℝ := by
  rw [errorFunctional_def]
  have hint_sq : ∫ τ in Set.Icc 0 t, (G (φ τ) - g (φ τ)) ^ 2 ∂ν =
      ⟪trajOp H φ ν 0 t (G - g), G - g⟫_ℝ := by
    rw [inner_trajOp H hInt]
    exact setIntegral_congr_fun measurableSet_Icc fun τ _ ↦ by rw [RKHS.coe_sub, Pi.sub_apply, sq]
  rw [hint_sq, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    trajOp_inner_symm H hInt g G, ← trajRegOp_def, inner_trajRegOp, real_inner_self_eq_norm_sq]
  ring

private lemma errorFunctional_add_smul
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (G : H) (γ : ℝ) (g h : H) (ε : ℝ) :
    errorFunctional H φ ν G γ t (g + ε • h) =
      errorFunctional H φ ν G γ t g +
        ε * ⟪trajRegOp H φ ν γ t g - trajOp H φ ν 0 t G, h⟫_ℝ +
        (1 / 2 : ℝ) * ⟪trajRegOp H φ ν γ t h, h⟫_ℝ * ε ^ 2 := by
  rw [errorFunctional_eq_quadratic H hInt G γ (g + ε • h),
    errorFunctional_eq_quadratic H hInt G γ g, ← trajRegOp_def]
  have hsymm := trajRegOp_inner_symm H hInt γ h g
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_sub_left, RCLike.conj_to_real, hsymm]
  ring

/-- Gâteaux directional derivative of `errorFunctional` at `g` in direction `h`. -/
theorem hasDerivAt_errorFunctional_line
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (G : H) (γ : ℝ) (g h : H) :
    HasDerivAt (fun ε : ℝ ↦ errorFunctional H φ ν G γ t (g + ε • h))
      ⟪(trajOp H φ ν 0 t + γ • ContinuousLinearMap.id ℝ H) g - trajOp H φ ν 0 t G, h⟫_ℝ 0 := by
  rw [funext (errorFunctional_add_smul H hInt G γ g h), ← trajRegOp_def]
  have hd1 := (hasDerivAt_const (0 : ℝ) (errorFunctional H φ ν G γ t g)).fun_add
    ((hasDerivAt_id' (0 : ℝ)).mul_const ⟪trajRegOp H φ ν γ t g - trajOp H φ ν 0 t G, h⟫_ℝ)
  have hd2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul ((1 / 2 : ℝ) * ⟪trajRegOp H φ ν γ t h, h⟫_ℝ)
  convert hd1.fun_add hd2 using 1
  norm_num

/-- The continuous linear equivalence `(T_φ(0, t) + γ I) : H ≃L[ℝ] H` from Lax–Milgram. -/
def trajResolvent (φ : ℝ → X) (ν : Measure ℝ) (γ t : ℝ)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (hγ : 0 < γ) :
    H ≃L[ℝ] H :=
  (laxMilgram_clm_abs (trajRegOp H φ ν γ t) hγ fun g ↦
    (trajRegOp_coercive H hInt γ g).trans (le_abs_self _)).choose

/-- Unfolding equation for `trajResolvent`. -/
theorem trajResolvent_def (φ : ℝ → X) (ν : Measure ℝ) (γ t : ℝ)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (hγ : 0 < γ) :
    trajResolvent H φ ν γ t hInt hγ =
      (laxMilgram_clm_abs (trajRegOp H φ ν γ t) hγ fun g ↦
        (trajRegOp_coercive H hInt γ g).trans (le_abs_self _)).choose := by rfl

/-- As a continuous linear map, `trajResolvent` coincides with `trajRegOp`. -/
theorem trajResolvent_toContinuousLinearMap
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (hγ : 0 < γ) :
    (trajResolvent H φ ν γ t hInt hγ : H →L[ℝ] H) = trajRegOp H φ ν γ t :=
  (laxMilgram_clm_abs (trajRegOp H φ ν γ t) hγ fun g ↦
    (trajRegOp_coercive H hInt γ g).trans (le_abs_self _)).choose_spec.1

/-- Pointwise evaluation of `trajResolvent`. -/
@[simp]
theorem trajResolvent_apply (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (g : H) :
    trajResolvent H φ ν γ t hInt hγ g = trajRegOp H φ ν γ t g :=
  DFunLike.congr_fun (trajResolvent_toContinuousLinearMap H hInt hγ) g

/-- Operator-norm bound on the inverse resolvent: `‖(T_φ(0, t) + γ I)⁻¹‖ ≤ 1 / γ`. -/
theorem norm_trajResolvent_symm_le
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (hγ : 0 < γ) :
    ‖(trajResolvent H φ ν γ t hInt hγ).symm.toContinuousLinearMap‖ ≤ 1 / γ :=
  (laxMilgram_clm_abs (trajRegOp H φ ν γ t) hγ fun g ↦
    (trajRegOp_coercive H hInt γ g).trans (le_abs_self _)).choose_spec.2.1

/-- The optimal offline regression estimate `g_hat(t, ·) := (T_φ(0, t) + γ I)⁻¹ T_φ(0, t) G`. -/
def optRegressor (φ : ℝ → X) (ν : Measure ℝ) (γ t : ℝ)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (G : H) : H :=
  (trajResolvent H φ ν γ t hInt hγ).symm (trajOp H φ ν 0 t G)

/-- Unfolding equation for `optRegressor`. -/
theorem optRegressor_def (φ : ℝ → X) (ν : Measure ℝ) (γ t : ℝ)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (G : H) :
    optRegressor H φ ν γ t hInt hγ G =
      (trajResolvent H φ ν γ t hInt hγ).symm (trajOp H φ ν 0 t G) := by rfl

/-- Operator equation satisfied by `optRegressor`: `(T_φ(0, t) + γ I) g_hat = T_φ(0, t) G`. -/
theorem trajRegOp_optRegressor
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (G : H) :
    trajRegOp H φ ν γ t (optRegressor H φ ν γ t hInt hγ G) = trajOp H φ ν 0 t G := by
  rw [← trajResolvent_apply H hInt hγ, optRegressor_def, ContinuousLinearEquiv.apply_symm_apply]

/-- Weak variational equation (`eq:weakeq`) satisfied by `optRegressor`. -/
theorem optRegressor_weak_eq (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (G h : H) :
    ⟪trajRegOp H φ ν γ t (optRegressor H φ ν γ t hInt hγ G), h⟫_ℝ =
      ⟪trajOp H φ ν 0 t G, h⟫_ℝ := by
  rw [trajRegOp_optRegressor]

/-- Uniqueness of the solution to the weak variational equation `eq:weakeq`. -/
theorem optRegressor_unique_weak_eq
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (G g : H)
    (hg : ∀ h : H, ⟪trajRegOp H φ ν γ t g, h⟫_ℝ = ⟪trajOp H φ ν 0 t G, h⟫_ℝ) :
    g = optRegressor H φ ν γ t hInt hγ G := by
  have heq : trajRegOp H φ ν γ t g = trajOp H φ ν 0 t G := ext_inner_right ℝ hg
  rw [← trajResolvent_apply H hInt hγ] at heq
  rw [optRegressor_def, ← heq, ContinuousLinearEquiv.symm_apply_apply]

/-- Global optimality: `optRegressor` minimizes `errorFunctional` over all of `H`. -/
theorem errorFunctional_optRegressor_le
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (G g : H) :
    errorFunctional H φ ν G γ t (optRegressor H φ ν γ t hInt hγ G) ≤
      errorFunctional H φ ν G γ t g := by
  set ghat := optRegressor H φ ν γ t hInt hγ G
  have hdecomp : g = ghat + (1 : ℝ) • (g - ghat) := by simp
  rw [hdecomp, errorFunctional_add_smul H hInt G γ ghat (g - ghat) 1,
    trajRegOp_optRegressor, sub_self, inner_zero_left, mul_zero, add_zero, one_pow, mul_one]
  linarith [trajRegOp_coercive H hInt γ (g - ghat), mul_nonneg hγ.le (sq_nonneg ‖g - ghat‖)]

/-- Strict global optimality: every `g ≠ optRegressor` has strictly larger error functional. -/
theorem errorFunctional_optRegressor_lt_of_ne
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (G g : H) (hne : g ≠ optRegressor H φ ν γ t hInt hγ G) :
    errorFunctional H φ ν G γ t (optRegressor H φ ν γ t hInt hγ G) <
      errorFunctional H φ ν G γ t g := by
  set ghat := optRegressor H φ ν γ t hInt hγ G
  have hdecomp : g = ghat + (1 : ℝ) • (g - ghat) := by simp
  rw [hdecomp, errorFunctional_add_smul H hInt G γ ghat (g - ghat) 1,
    trajRegOp_optRegressor, sub_self, inner_zero_left, mul_zero, add_zero, one_pow, mul_one]
  have hpos : 0 < γ * ‖g - ghat‖ ^ 2 :=
    mul_pos hγ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  linarith [trajRegOp_coercive H hInt γ (g - ghat)]

end OfflineRegression

/-! ### Section 4: Section 2.2 Galerkin Approximations and Céa Error Bounds -/

section GalerkinApproximation

variable {φ : ℝ → X} {ν : Measure ℝ} {γ t kbar : ℝ}

/-- The continuous bilinear form `a(t)(g, h) := ⟪(T_φ(0, t) + γ I) g, h⟫` on `H`. -/
def trajBilin (φ : ℝ → X) (ν : Measure ℝ) (γ t : ℝ) : H →L[ℝ] H →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (trajRegOp H φ ν γ t)

/-- Unfolding equation for `trajBilin`. -/
theorem trajBilin_def (φ : ℝ → X) (ν : Measure ℝ) (γ t : ℝ) :
    trajBilin H φ ν γ t =
      (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (trajRegOp H φ ν γ t) := by rfl

/-- Evaluation of `trajBilin`: `trajBilin H φ ν γ t g h = ⟪trajRegOp H φ ν γ t g, h⟫_ℝ`. -/
@[simp]
theorem trajBilin_apply (φ : ℝ → X) (ν : Measure ℝ) (γ t : ℝ) (g h : H) :
    trajBilin H φ ν γ t g h = ⟪trajRegOp H φ ν γ t g, h⟫_ℝ := by rfl

/-- Symmetry of the bilinear form `trajBilin`. -/
theorem trajBilin_symm (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (γ : ℝ) (g h : H) :
    trajBilin H φ ν γ t g h = trajBilin H φ ν γ t h g :=
  trajRegOp_inner_symm H hInt γ g h

/-- Continuity bound `|a(t)(g, h)| ≤ (kbar² ν([0, t]) + γ) ‖g‖ ‖h‖`. -/
theorem abs_trajBilin_le (hk_bound : ∀ x : X, Real.sqrt (RKHS.kernel H x x 1) ≤ kbar)
    (hν : ν (Set.Icc 0 t) ≠ ⊤) (hγ : 0 ≤ γ) (g h : H) :
    |trajBilin H φ ν γ t g h| ≤ (kbar ^ 2 * ν.real (Set.Icc 0 t) + γ) * ‖g‖ * ‖h‖ := by
  calc |trajBilin H φ ν γ t g h|
      = |⟪trajRegOp H φ ν γ t g, h⟫_ℝ| := by rw [trajBilin_apply]
    _ ≤ ‖trajRegOp H φ ν γ t g‖ * ‖h‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖trajRegOp H φ ν γ t‖ * ‖g‖) * ‖h‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ g) (norm_nonneg h)
    _ ≤ ((kbar ^ 2 * ν.real (Set.Icc 0 t) + γ) * ‖g‖) * ‖h‖ := by
        gcongr; exact norm_trajRegOp_le H hk_bound hν hγ
    _ = (kbar ^ 2 * ν.real (Set.Icc 0 t) + γ) * ‖g‖ * ‖h‖ := by ring

/-- Coercivity of `trajBilin`: `γ ‖g‖² ≤ a(t)(g, g)`. -/
theorem trajBilin_coercive (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (γ : ℝ) (g : H) :
    γ * ‖g‖ ^ 2 ≤ trajBilin H φ ν γ t g g :=
  trajRegOp_coercive H hInt γ g

omit [CompleteSpace H] in
private lemma inner_orthogonalProjectionOnto_eq (V : Submodule ℝ H) [CompleteSpace V]
    (x : H) (v : V) :
    ⟪V.orthogonalProjectionOnto x, v⟫_ℝ = ⟪x, (v : H)⟫_ℝ := by
  change ⟪(V.orthogonalProjectionOnto x : H), (v : H)⟫_ℝ = ⟪x, (v : H)⟫_ℝ
  rw [Submodule.coe_orthogonalProjectionOnto_apply]
  have h0 : ⟪x - V.starProjection x, (v : H)⟫_ℝ = 0 := V.starProjection_inner_eq_zero x v v.2
  rw [inner_sub_left, sub_eq_zero] at h0
  exact h0.symm

/-- The Galerkin compressed regularized operator `Π_V (T_φ(0, t) + γ I) Π_V` restricted to `V`. -/
def projTrajRegOp (φ : ℝ → X) (ν : Measure ℝ) (γ t : ℝ) (V : Submodule ℝ H) [CompleteSpace V] :
    V →L[ℝ] V :=
  V.orthogonalProjectionOnto.comp ((trajRegOp H φ ν γ t).comp V.subtypeL)

/-- Unfolding equation for `projTrajRegOp`. -/
theorem projTrajRegOp_def (φ : ℝ → X) (ν : Measure ℝ) (γ t : ℝ) (V : Submodule ℝ H)
    [CompleteSpace V] :
    projTrajRegOp H φ ν γ t V =
      V.orthogonalProjectionOnto.comp ((trajRegOp H φ ν γ t).comp V.subtypeL) := by rfl

/-- Pointwise evaluation of `projTrajRegOp`. -/
@[simp]
theorem projTrajRegOp_apply (φ : ℝ → X) (ν : Measure ℝ) (γ t : ℝ) (V : Submodule ℝ H)
    [CompleteSpace V] (u : V) :
    projTrajRegOp H φ ν γ t V u = V.orthogonalProjectionOnto (trajRegOp H φ ν γ t u) := by rfl

/-- Inner product of `projTrajRegOp` agrees with `trajRegOp` on `V`. -/
theorem inner_projTrajRegOp (φ : ℝ → X) (ν : Measure ℝ) (γ t : ℝ) (V : Submodule ℝ H)
    [CompleteSpace V] (u v : V) :
    ⟪projTrajRegOp H φ ν γ t V u, v⟫_ℝ = ⟪trajRegOp H φ ν γ t u, (v : H)⟫_ℝ :=
  inner_orthogonalProjectionOnto_eq H V (trajRegOp H φ ν γ t u) v

/-- Coercivity of `projTrajRegOp` on `V`: `γ ‖u‖² ≤ ⟪projTrajRegOp ... u, u⟫`. -/
theorem projTrajRegOp_coercive
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (γ : ℝ) (V : Submodule ℝ H) [CompleteSpace V] (u : V) :
    γ * ‖u‖ ^ 2 ≤ ⟪projTrajRegOp H φ ν γ t V u, u⟫_ℝ := by
  rw [inner_projTrajRegOp]
  exact trajRegOp_coercive H hInt γ (u : H)

/-- Continuous linear equivalence `Π_V (T_φ(0, t) + γ I) Π_V : V ≃L[ℝ] V` via Lax–Milgram. -/
def projTrajResolvent (φ : ℝ → X) (ν : Measure ℝ) (γ t : ℝ)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (V : Submodule ℝ H) [CompleteSpace V] : V ≃L[ℝ] V :=
  (laxMilgram_clm_abs (projTrajRegOp H φ ν γ t V) hγ fun u ↦
    (projTrajRegOp_coercive H hInt γ V u).trans (le_abs_self _)).choose

/-- Unfolding equation for `projTrajResolvent`. -/
theorem projTrajResolvent_def (φ : ℝ → X) (ν : Measure ℝ) (γ t : ℝ)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (V : Submodule ℝ H) [CompleteSpace V] :
    projTrajResolvent H φ ν γ t hInt hγ V =
      (laxMilgram_clm_abs (projTrajRegOp H φ ν γ t V) hγ fun u ↦
        (projTrajRegOp_coercive H hInt γ V u).trans (le_abs_self _)).choose := by rfl

/-- As a continuous linear map, `projTrajResolvent` coincides with `projTrajRegOp`. -/
theorem projTrajResolvent_toContinuousLinearMap
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (V : Submodule ℝ H) [CompleteSpace V] :
    (projTrajResolvent H φ ν γ t hInt hγ V : V →L[ℝ] V) = projTrajRegOp H φ ν γ t V :=
  (laxMilgram_clm_abs (projTrajRegOp H φ ν γ t V) hγ fun u ↦
    (projTrajRegOp_coercive H hInt γ V u).trans (le_abs_self _)).choose_spec.1

/-- Pointwise evaluation of `projTrajResolvent`. -/
@[simp]
theorem projTrajResolvent_apply
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (V : Submodule ℝ H) [CompleteSpace V] (u : V) :
    projTrajResolvent H φ ν γ t hInt hγ V u = projTrajRegOp H φ ν γ t V u :=
  DFunLike.congr_fun (projTrajResolvent_toContinuousLinearMap H hInt hγ V) u

/-- Inverse operator-norm bound on `V`: `‖(projTrajResolvent ...)⁻¹‖ ≤ 1 / γ`. -/
theorem norm_projTrajResolvent_symm_le
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (V : Submodule ℝ H) [CompleteSpace V] :
    ‖(projTrajResolvent H φ ν γ t hInt hγ V).symm.toContinuousLinearMap‖ ≤ 1 / γ :=
  (laxMilgram_clm_abs (projTrajRegOp H φ ν γ t V) hγ fun u ↦
    (projTrajRegOp_coercive H hInt γ V u).trans (le_abs_self _)).choose_spec.2.1

/-- The Galerkin regression approximation `g_V(t, ·) ∈ V` solving `eq:weakgalerkin` on `V`. -/
def galerkinRegressor (φ : ℝ → X) (ν : Measure ℝ) (γ t : ℝ)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (V : Submodule ℝ H) [CompleteSpace V] (G : H) : V :=
  (projTrajResolvent H φ ν γ t hInt hγ V).symm
    (V.orthogonalProjectionOnto (trajOp H φ ν 0 t G))

/-- Unfolding equation for `galerkinRegressor`. -/
theorem galerkinRegressor_def (φ : ℝ → X) (ν : Measure ℝ) (γ t : ℝ)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (V : Submodule ℝ H) [CompleteSpace V] (G : H) :
    galerkinRegressor H φ ν γ t hInt hγ V G =
      (projTrajResolvent H φ ν γ t hInt hγ V).symm
        (V.orthogonalProjectionOnto (trajOp H φ ν 0 t G)) := by rfl

/-- Projected operator equation satisfied by `galerkinRegressor`. -/
theorem projTrajRegOp_galerkinRegressor
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (V : Submodule ℝ H) [CompleteSpace V] (G : H) :
    projTrajRegOp H φ ν γ t V (galerkinRegressor H φ ν γ t hInt hγ V G) =
      V.orthogonalProjectionOnto (trajOp H φ ν 0 t G) := by
  rw [← projTrajResolvent_apply H hInt hγ V, galerkinRegressor_def,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Galerkin weak variational equation (`eq:weakgalerkin`) satisfied by `galerkinRegressor`. -/
theorem galerkinRegressor_weak_eq
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (V : Submodule ℝ H) [CompleteSpace V] (G : H) (hV : V) :
    ⟪trajRegOp H φ ν γ t (galerkinRegressor H φ ν γ t hInt hγ V G), (hV : H)⟫_ℝ =
      ⟪trajOp H φ ν 0 t G, (hV : H)⟫_ℝ := by
  rw [← inner_projTrajRegOp, projTrajRegOp_galerkinRegressor, inner_orthogonalProjectionOnto_eq]

/-- Uniqueness of the solution in `V` to the Galerkin variational equation `eq:weakgalerkin`. -/
theorem galerkinRegressor_unique_weak_eq
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (V : Submodule ℝ H) [CompleteSpace V] (G : H) {u : V}
    (hu : ∀ hV : V, ⟪trajRegOp H φ ν γ t u, (hV : H)⟫_ℝ = ⟪trajOp H φ ν 0 t G, (hV : H)⟫_ℝ) :
    u = galerkinRegressor H φ ν γ t hInt hγ V G := by
  have heq : projTrajRegOp H φ ν γ t V u = V.orthogonalProjectionOnto (trajOp H φ ν 0 t G) :=
    ext_inner_right ℝ fun hV ↦ by
      rw [inner_projTrajRegOp, inner_orthogonalProjectionOnto_eq, hu hV]
  rw [← projTrajResolvent_apply H hInt hγ V] at heq
  rw [galerkinRegressor_def, ← heq, ContinuousLinearEquiv.symm_apply_apply]

/-- Optimality on `V`: `galerkinRegressor` minimizes `errorFunctional` among all `v ∈ V`. -/
theorem errorFunctional_galerkinRegressor_le
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (V : Submodule ℝ H) [CompleteSpace V] (G : H) (v : V) :
    errorFunctional H φ ν G γ t (galerkinRegressor H φ ν γ t hInt hγ V G) ≤
      errorFunctional H φ ν G γ t v := by
  set gV := galerkinRegressor H φ ν γ t hInt hγ V G
  have hdecomp : (v : H) = (gV : H) + (1 : ℝ) • ((v - gV : V) : H) := by simp
  have hlin : ⟪trajRegOp H φ ν γ t gV - trajOp H φ ν 0 t G, ((v - gV : V) : H)⟫_ℝ = 0 := by
    rw [inner_sub_left, galerkinRegressor_weak_eq H hInt hγ V G (v - gV), sub_self]
  rw [hdecomp, errorFunctional_add_smul H hInt G γ gV ((v - gV : V) : H) 1, hlin, mul_zero,
    add_zero, one_pow, mul_one]
  linarith [trajRegOp_coercive H hInt γ ((v - gV : V) : H),
    mul_nonneg hγ.le (sq_nonneg ‖((v - gV : V) : H)‖)]

/-- Strict optimality on `V`: every `v ∈ V` distinct from `galerkinRegressor` has strictly larger
error functional. -/
theorem errorFunctional_galerkinRegressor_lt_of_ne
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (V : Submodule ℝ H) [CompleteSpace V] (G : H) {v : V}
    (hv : v ≠ galerkinRegressor H φ ν γ t hInt hγ V G) :
    errorFunctional H φ ν G γ t (galerkinRegressor H φ ν γ t hInt hγ V G) <
      errorFunctional H φ ν G γ t v := by
  set gV := galerkinRegressor H φ ν γ t hInt hγ V G
  have hdecomp : (v : H) = (gV : H) + (1 : ℝ) • ((v - gV : V) : H) := by simp
  have hlin : ⟪trajRegOp H φ ν γ t gV - trajOp H φ ν 0 t G, ((v - gV : V) : H)⟫_ℝ = 0 := by
    rw [inner_sub_left, galerkinRegressor_weak_eq H hInt hγ V G (v - gV), sub_self]
  rw [hdecomp, errorFunctional_add_smul H hInt G γ gV ((v - gV : V) : H) 1, hlin, mul_zero,
    add_zero, one_pow, mul_one]
  have hne : ((v - gV : V) : H) ≠ 0 := fun h0 ↦ hv (sub_eq_zero.mp (Subtype.ext h0))
  have hpos : 0 < γ * ‖((v - gV : V) : H)‖ ^ 2 :=
    mul_pos hγ (sq_pos_of_pos (norm_pos_iff.mpr hne))
  linarith [trajRegOp_coercive H hInt γ ((v - gV : V) : H)]

/-- Galerkin orthogonality: `a(t)(g_hat - g_V, h_V) = 0` for all `h_V ∈ V`. -/
theorem galerkinRegressor_orthogonal
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (V : Submodule ℝ H) [CompleteSpace V] (G : H) (hV : V) :
    trajBilin H φ ν γ t
      (optRegressor H φ ν γ t hInt hγ G - galerkinRegressor H φ ν γ t hInt hγ V G) hV = 0 := by
  rw [trajBilin_apply, map_sub, inner_sub_left, optRegressor_weak_eq, galerkinRegressor_weak_eq,
    sub_self]

/-- **Repaired linear Céa bound for Galerkin regression**: for any complete subspace `V ⊆ H`,
`‖g_hat - g_V‖ ≤ ((kbar² ν([0, t]) + γ) / γ) * ‖g_hat - Π_V g_hat‖`.
(The source text prints `G` in place of `g_hat` on the right-hand side; applying Céa's lemma to
the continuous variational solution yields `‖(I - Π_V) g_hat‖`.) -/
theorem norm_optRegressor_sub_galerkinRegressor_le
    (hk_bound : ∀ x : X, Real.sqrt (RKHS.kernel H x x 1) ≤ kbar) (hν : ν (Set.Icc 0 t) ≠ ⊤)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (V : Submodule ℝ H) [CompleteSpace V] (G : H) :
    ‖optRegressor H φ ν γ t hInt hγ G - galerkinRegressor H φ ν γ t hInt hγ V G‖ ≤
      ((kbar ^ 2 * ν.real (Set.Icc 0 t) + γ) / γ) *
        ‖optRegressor H φ ν γ t hInt hγ G -
          V.starProjection (optRegressor H φ ν γ t hInt hγ G)‖ :=
  cea_error_bound_abs (trajBilin H φ ν γ t) (by positivity) hγ
    (abs_trajBilin_le H hk_bound hν hγ.le)
    (fun u ↦ (trajBilin_coercive H hInt γ u).trans (le_abs_self _))
    V (optRegressor H φ ν γ t hInt hγ G) (galerkinRegressor H φ ν γ t hInt hγ V G)
    (galerkinRegressor_orthogonal H hInt hγ V G)

/-- **Repaired symmetric square-root Céa bound for Galerkin regression**: because `a(t)` is
symmetric and positively coercive,
`‖g_hat - g_V‖ ≤ √((kbar² ν([0, t]) + γ) / γ) * ‖g_hat - Π_V g_hat‖`. -/
theorem norm_optRegressor_sub_galerkinRegressor_le_sqrt
    (hk_bound : ∀ x : X, Real.sqrt (RKHS.kernel H x x 1) ≤ kbar) (hν : ν (Set.Icc 0 t) ≠ ⊤)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (V : Submodule ℝ H) [CompleteSpace V] (G : H) :
    ‖optRegressor H φ ν γ t hInt hγ G - galerkinRegressor H φ ν γ t hInt hγ V G‖ ≤
      Real.sqrt ((kbar ^ 2 * ν.real (Set.Icc 0 t) + γ) / γ) *
        ‖optRegressor H φ ν γ t hInt hγ G -
          V.starProjection (optRegressor H φ ν γ t hInt hγ G)‖ :=
  cea_error_bound_symm_sqrt (trajBilin H φ ν γ t) (trajBilin_symm H hInt γ) (by positivity) hγ
    (abs_trajBilin_le H hk_bound hν hγ.le) (trajBilin_coercive H hInt γ)
    V (optRegressor H φ ν γ t hInt hγ G) (galerkinRegressor H φ ν γ t hInt hγ V G)
    (galerkinRegressor_orthogonal H hInt hγ V G)

end GalerkinApproximation

end Papers.arxiv_2209_03804
