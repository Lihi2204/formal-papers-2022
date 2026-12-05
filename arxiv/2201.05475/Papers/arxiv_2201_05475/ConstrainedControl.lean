module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingwei Meng, Zhen Zhang, Jérôme Darbon,
   George Em Karniadakis, "SympOCnet: Solving Optimal Control Problems with Applications to
   High-Dimensional Multiagent Path Planning Problems", arXiv:2201.05475,
   https://arxiv.org/abs/2201.05475, DOI: https://doi.org/10.1137/22m1472206. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.InteriorPoint.LogPenalty
public import Papers.arxiv_2201_05475.UnconstrainedControl

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# SympOCnet for Optimal Control Problems with State Constraints

Formalization under standard Lean axioms of Section 4 of `arXiv:2201.05475`, covering
state-constrained optimal control equivalence, the quadratic-extended logarithmic soft penalty
method and its asymptotic indicator convergence, penalized and time-dependent Lagrangian control
Hamiltonians, and the physics-informed neural network log-penalty, quadratic-penalty, and
augmented Lagrangian training losses with multiplier fixed-point complementarity:

1. **State-constrained optimal control equivalence**: equivalence between the state-control pair
   and pure-trajectory formulations under pointwise state inequality constraints $h(x(s)) \ge 0$
   on $[0, T]$ for feasible cost sets, `sInf`, and `IsLeast`.
2. **Soft penalty method and indicator convergence**: scalar and multi-dimensional logarithmic
   penalties $\beta_a$, $C^2$ smoothness and convexity, penalized running and trajectory costs,
   pointwise and trajectory-integral convergence to the indicator of $[0, \infty)^m$, autonomous
   penalized Hamiltonian $H_{\varepsilon, a}(x, p) = H(x, p) - \varepsilon \beta_a(h(x))$ with
   partial gradients, and non-autonomy of time-dependent Lagrangian Hamiltonians.
3. **Training penalty losses**: symmetric boundary and collocation logarithmic penalty loss
   $\mathcal{L}_{\mathrm{log}}$ with boundary minimum characterization, negative-part operator
   $\min(w, 0)$ with $\|\min(w,0)\|^2 + \|\min(-w,0)\|^2 = \|w\|^2$, and quadratic penalty loss
   $\mathcal{L}_{\mathrm{quad}}$ zero characterization.
4. **Augmented Lagrangian training and multiplier updates**: positive-part operator $\max(0, w)$,
   augmented Lagrangian loss $\mathcal{L}_{\mathrm{aug}}$, multiplier updates for
   $(\mu, \lambda_1, \lambda_2)$, reduction at zero multipliers, and exact KKT complementarity
   characterization of multiplier fixed points.

## Main declarations

- **State-constrained equivalence**: `IsConstrainedControlPair`, `IsConstrainedTrajectory`,
  `setOf_isConstrainedControlPair_runningCostIntegral_eq`,
  `sInf_constrained_runningCostIntegral_eq_sInf_trajCostIntegral`,
  `isLeast_constrained_runningCostIntegral_iff_isLeast_trajCostIntegral`.
- **Soft penalty & indicator convergence**: `logPenalty1D`, `logPenaltyHD`,
  `penalizedRunningCost`, `penalizedTrajCost`, `penalizedTrajCost_eq_add`,
  `tendsto_mul_logPenalty1D_zero_of_nonneg`, `tendsto_mul_logPenalty1D_atTop_of_neg`,
  `tendsto_mul_logPenaltyHD_zero_of_nonneg`, `tendsto_mul_logPenaltyHD_atTop_of_exists_neg`,
  `tendsto_penalizedTrajCost_of_feasible`, `tendsto_penalizedTrajCost_atTop_of_infeasible`,
  `penalizedHamiltonian`, `controlHamiltonian_penalizedRunningCost_eq`,
  `gradient_penalizedHamiltonian_snd`, `hasGradientAt_penalizedHamiltonian_fst`,
  `timeDepLagRunningCost`, `timeDepLagHamiltonian`, `controlHamiltonian_timeDepLagRunningCost_eq`,
  `timeDepLagHamiltonian_ne_of_inner_ne`.
- **Training penalty losses**: `sympLogPenaltyLoss`, `sympLogPenaltyLoss_bd_ge`,
  `sympLogPenaltyLoss_bd_eq_min_iff`, `vecNegPart`, `norm_vecNegPart_sq_add_neg_eq_norm_sq`,
  `sympQuadPenaltyLoss`, `sympQuadPenaltyLoss_nonneg`, `sympQuadPenaltyLoss_eq_zero_iff`.
- **Augmented Lagrangian training**: `vecPosPart`, `sympAugLagLoss`, `augLagUpdateMu`,
  `augLagUpdateLam1`, `augLagUpdateLam2`, `sympAugLagLoss_nonneg`,
  `sympAugLagLoss_eq_via_updates`, `sympAugLagLoss_zero_multipliers`,
  `augLagUpdateMu_nonneg`, `augLagUpdate_fixedPoint_iff`.

## Source correspondence

From `arXiv:2201.05475`, `sec_constrained.tex`:
-  (lines 2–15): `IsConstrainedControlPair`,
  `IsConstrainedTrajectory`,
  `isLeast_constrained_runningCostIntegral_iff_isLeast_trajCostIntegral`.
- , , ,
  , , Remark 1 (lines 21–62):
  `logPenalty1D`, `logPenaltyHD`, `penalizedRunningCost`, `penalizedTrajCost`,
  `tendsto_penalizedTrajCost_of_feasible`, `tendsto_penalizedTrajCost_atTop_of_infeasible`,
  `penalizedHamiltonian`, `controlHamiltonian_penalizedRunningCost_eq`,
  `timeDepLagRunningCost`, `timeDepLagHamiltonian`.
- , ,  (lines 64–82):
  `sympLogPenaltyLoss`, `sympLogPenaltyLoss_bd_eq_min_iff`, `vecNegPart`,
  `norm_vecNegPart_sq_add_neg_eq_norm_sq`, `sympQuadPenaltyLoss`,
  `sympQuadPenaltyLoss_eq_zero_iff`.
- ,  (lines 83–107): `vecPosPart`,
  `sympAugLagLoss`, `augLagUpdateMu`, `augLagUpdateLam1`, `augLagUpdateLam2`,
  `sympAugLagLoss_zero_multipliers`, `augLagUpdate_fixedPoint_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_05475

open Dynamics NeuralNetwork Optimization Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace

/-! ### State-Constrained Optimal Control Equivalence -/

section ConstrainedControlEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- State-constrained admissibility of a state-control pair `(x, v)` on `[0, T]` with control set
`U`, state constraint `h : E → EuclideanSpace ℝ (Fin m)`, and endpoints `x 0 = x₀`, `x T = xT`. -/
def IsConstrainedControlPair (U : Set E) (h : E → EuclideanSpace ℝ (Fin m)) (T : ℝ)
    (x₀ xT : E) (x v : ℝ → E) : Prop :=
  x 0 = x₀ ∧ x T = xT ∧ ContinuousOn x (Icc 0 T) ∧ IntervalIntegrable v volume 0 T ∧
    (∀ s ∈ Icc 0 T, ∀ i : Fin m, 0 ≤ h (x s) i) ∧ ∀ s ∈ Icc 0 T, HasDerivAt x (v s) s ∧ v s ∈ U

lemma isConstrainedControlPair_def (U : Set E) (h : E → EuclideanSpace ℝ (Fin m)) (T : ℝ)
    (x₀ xT : E) : IsConstrainedControlPair U h T x₀ xT = fun x v ↦
      x 0 = x₀ ∧ x T = xT ∧ ContinuousOn x (Icc 0 T) ∧ IntervalIntegrable v volume 0 T ∧
        (∀ s ∈ Icc 0 T, ∀ i : Fin m, 0 ≤ h (x s) i) ∧
        ∀ s ∈ Icc 0 T, HasDerivAt x (v s) s ∧ v s ∈ U := by rfl
@[simp, grind =] lemma isConstrainedControlPair_iff {U : Set E} {h : E → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {x₀ xT : E} {x v : ℝ → E} : IsConstrainedControlPair U h T x₀ xT x v ↔
      x 0 = x₀ ∧ x T = xT ∧ ContinuousOn x (Icc 0 T) ∧ IntervalIntegrable v volume 0 T ∧
        (∀ s ∈ Icc 0 T, ∀ i : Fin m, 0 ≤ h (x s) i) ∧
        ∀ s ∈ Icc 0 T, HasDerivAt x (v s) s ∧ v s ∈ U := Iff.rfl

/-- State-constrained admissibility of a pure trajectory `x` on `[0, T]` with velocity set `U`,
state constraint `h : E → EuclideanSpace ℝ (Fin m)`, and endpoints `x 0 = x₀`, `x T = xT`. -/
def IsConstrainedTrajectory (U : Set E) (h : E → EuclideanSpace ℝ (Fin m)) (T : ℝ)
    (x₀ xT : E) (x : ℝ → E) : Prop :=
  x 0 = x₀ ∧ x T = xT ∧ ContinuousOn x (Icc 0 T) ∧ IntervalIntegrable (deriv x) volume 0 T ∧
    (∀ s ∈ Icc 0 T, ∀ i : Fin m, 0 ≤ h (x s) i) ∧
    ∀ s ∈ Icc 0 T, DifferentiableAt ℝ x s ∧ deriv x s ∈ U

lemma isConstrainedTrajectory_def (U : Set E) (h : E → EuclideanSpace ℝ (Fin m)) (T : ℝ)
    (x₀ xT : E) : IsConstrainedTrajectory U h T x₀ xT = fun x ↦
      x 0 = x₀ ∧ x T = xT ∧ ContinuousOn x (Icc 0 T) ∧ IntervalIntegrable (deriv x) volume 0 T ∧
        (∀ s ∈ Icc 0 T, ∀ i : Fin m, 0 ≤ h (x s) i) ∧
        ∀ s ∈ Icc 0 T, DifferentiableAt ℝ x s ∧ deriv x s ∈ U := by rfl
@[simp, grind =] lemma isConstrainedTrajectory_iff {U : Set E} {h : E → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {x₀ xT : E} {x : ℝ → E} : IsConstrainedTrajectory U h T x₀ xT x ↔
      x 0 = x₀ ∧ x T = xT ∧ ContinuousOn x (Icc 0 T) ∧ IntervalIntegrable (deriv x) volume 0 T ∧
        (∀ s ∈ Icc 0 T, ∀ i : Fin m, 0 ≤ h (x s) i) ∧
        ∀ s ∈ Icc 0 T, DifferentiableAt ℝ x s ∧ deriv x s ∈ U := Iff.rfl

/-- Every constrained control pair is an unconstrained admissible control pair. -/
theorem IsConstrainedControlPair.isAdmissibleControlPair {U : Set E}
    {h : E → EuclideanSpace ℝ (Fin m)} {T : ℝ} {x₀ xT : E} {x v : ℝ → E}
    (hc : IsConstrainedControlPair U h T x₀ xT x v) : IsAdmissibleControlPair U T x₀ xT x v :=
  isAdmissibleControlPair_iff.mpr ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
    fun s hs ↦ hc.2.2.2.2.2 s (Ioo_subset_Icc_self hs)⟩

/-- Every constrained trajectory is an unconstrained admissible trajectory. -/
theorem IsConstrainedTrajectory.isAdmissibleTrajectory {U : Set E}
    {h : E → EuclideanSpace ℝ (Fin m)} {T : ℝ} {x₀ xT : E} {x : ℝ → E}
    (hc : IsConstrainedTrajectory U h T x₀ xT x) : IsAdmissibleTrajectory U T x₀ xT x :=
  isAdmissibleTrajectory_iff.mpr ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
    fun s hs ↦ hc.2.2.2.2.2 s (Ioo_subset_Icc_self hs)⟩

/-- Every state-constrained control pair `(x, v)` on `[0, T]` (`0 ≤ T`) yields a
state-constrained trajectory `x`. -/
theorem IsConstrainedControlPair.isConstrainedTrajectory {U : Set E}
    {h : E → EuclideanSpace ℝ (Fin m)} {T : ℝ} (hT : 0 ≤ T) {x₀ xT : E} {x v : ℝ → E}
    (hc : IsConstrainedControlPair U h T x₀ xT x v) : IsConstrainedTrajectory U h T x₀ xT x := by
  have hadm := isAdmissibleTrajectory_iff.mp (hc.isAdmissibleControlPair.isAdmissibleTrajectory hT)
  rcases hc with ⟨hx0, hxT, hcont, _, hfeas, hd⟩
  exact ⟨hx0, hxT, hcont, hadm.2.2.2.1, hfeas,
    fun s hs ↦ ⟨(hd s hs).1.differentiableAt, (hd s hs).1.deriv.symm ▸ (hd s hs).2⟩⟩

/-- Along any state-constrained control pair `(x, v)` on `[0, T]` (`0 ≤ T`),
`runningCostIntegral` equals `trajCostIntegral`. -/
theorem IsConstrainedControlPair.runningCostIntegral_eq_trajCostIntegral {U : Set E}
    {h : E → EuclideanSpace ℝ (Fin m)} {T : ℝ} (hT : 0 ≤ T) {x₀ xT : E} {x v : ℝ → E}
    (hc : IsConstrainedControlPair U h T x₀ xT x v) (ℓ : E → E → ℝ) :
    runningCostIntegral ℓ T x v = trajCostIntegral ℓ T x :=
  hc.isAdmissibleControlPair.runningCostIntegral_eq_trajCostIntegral hT ℓ

/-- Every state-constrained trajectory `x` forms a state-constrained control pair `(x, deriv x)`. -/
theorem IsConstrainedTrajectory.isConstrainedControlPair_deriv {U : Set E}
    {h : E → EuclideanSpace ℝ (Fin m)} {T : ℝ} {x₀ xT : E} {x : ℝ → E}
    (hc : IsConstrainedTrajectory U h T x₀ xT x) :
    IsConstrainedControlPair U h T x₀ xT x (deriv x) := by
  rcases hc with ⟨hx0, hxT, hcont, hd_int, hfeas, hd⟩
  exact ⟨hx0, hxT, hcont, hd_int, hfeas, fun s hs ↦ ⟨(hd s hs).1.hasDerivAt, (hd s hs).2⟩⟩

/-- For `0 ≤ T`, the feasible cost sets of state-constrained control pairs and state-constrained
trajectories coincide. -/
theorem setOf_isConstrainedControlPair_runningCostIntegral_eq {U : Set E}
    (h : E → EuclideanSpace ℝ (Fin m)) {T : ℝ} (hT : 0 ≤ T) (ℓ : E → E → ℝ) (x₀ xT : E) :
    {c : ℝ | ∃ x v, IsConstrainedControlPair U h T x₀ xT x v ∧ runningCostIntegral ℓ T x v = c} =
      {c : ℝ | ∃ x, IsConstrainedTrajectory U h T x₀ xT x ∧ trajCostIntegral ℓ T x = c} := by
  ext c
  exact ⟨fun ⟨x, v, hpair, hcost⟩ ↦ ⟨x, hpair.isConstrainedTrajectory hT,
    (hpair.runningCostIntegral_eq_trajCostIntegral hT ℓ).symm.trans hcost⟩,
    fun ⟨x, htraj, hcost⟩ ↦ ⟨x, deriv x, htraj.isConstrainedControlPair_deriv,
      by rwa [runningCostIntegral_apply, ← trajCostIntegral_apply]⟩⟩

/-- Equivalence of the infimal values of the state-constrained control-pair and pure-trajectory
formulations for `0 ≤ T`. -/
theorem sInf_constrained_runningCostIntegral_eq_sInf_trajCostIntegral {U : Set E}
    (h : E → EuclideanSpace ℝ (Fin m)) {T : ℝ} (hT : 0 ≤ T) (ℓ : E → E → ℝ) (x₀ xT : E) :
    sInf {c : ℝ | ∃ x v, IsConstrainedControlPair U h T x₀ xT x v ∧
        runningCostIntegral ℓ T x v = c} =
      sInf {c : ℝ | ∃ x, IsConstrainedTrajectory U h T x₀ xT x ∧ trajCostIntegral ℓ T x = c} :=
  congrArg sInf (setOf_isConstrainedControlPair_runningCostIntegral_eq h hT ℓ x₀ xT)

/-- Attained-minimum (`IsLeast`) equivalence of the state-constrained control-pair and
pure-trajectory formulations for `0 ≤ T`, avoiding empty or unbounded `sInf` defaults. -/
theorem isLeast_constrained_runningCostIntegral_iff_isLeast_trajCostIntegral {U : Set E}
    (h : E → EuclideanSpace ℝ (Fin m)) {T : ℝ} (hT : 0 ≤ T) (ℓ : E → E → ℝ) (x₀ xT : E)
    (c₀ : ℝ) :
    IsLeast {c : ℝ | ∃ x v, IsConstrainedControlPair U h T x₀ xT x v ∧
        runningCostIntegral ℓ T x v = c} c₀ ↔
      IsLeast {c : ℝ | ∃ x, IsConstrainedTrajectory U h T x₀ xT x ∧
        trajCostIntegral ℓ T x = c} c₀ := by
  rw [setOf_isConstrainedControlPair_runningCostIntegral_eq h hT ℓ x₀ xT]

end ConstrainedControlEquivalence

/-! ### Soft Penalty Method, Indicator Convergence, and Penalized Hamiltonians -/

section SoftPenaltyFunctions

/-- One-dimensional quadratic-extended logarithmic penalty $\beta_a \colon \mathbb{R} \to
\mathbb{R}$, equal to $-\log x$ for $x > a$ and $-\log a + \frac{1}{2}(((x - 2a)/a)^2 - 1)$ for
$x \le a$. -/
noncomputable def logPenalty1D (a x : ℝ) : ℝ := Optimization.quadLogBarrier 1 a x

lemma logPenalty1D_def (a : ℝ) : logPenalty1D a = fun x ↦ Optimization.quadLogBarrier 1 a x := by
  rfl

/-- Evaluation of `logPenalty1D a x` above the switching threshold `a < x`. -/
@[simp, grind =] theorem logPenalty1D_of_gt {a x : ℝ} (hax : a < x) :
    logPenalty1D a x = -Real.log x := by
  change Optimization.quadLogBarrier 1 a x = -Real.log x
  rw [Optimization.quadLogBarrier_of_lt hax, one_mul]

/-- Evaluation of `logPenalty1D a x` at or below the switching threshold `x ≤ a`. -/
@[simp, grind =] theorem logPenalty1D_of_le {a x : ℝ} (hxa : x ≤ a) :
    logPenalty1D a x = -Real.log a + (1 / 2) * (((x - 2 * a) / a) ^ 2 - 1) := by
  change Optimization.quadLogBarrier 1 a x = _
  rw [Optimization.quadLogBarrier_of_le hxa, one_mul]

/-- Scaling identity $\varepsilon \beta_a(x) = \phi_{\varepsilon, a}(x)$ relating `logPenalty1D`
to `Optimization.quadLogBarrier`. -/
theorem mul_logPenalty1D (ε a x : ℝ) :
    ε * logPenalty1D a x = Optimization.quadLogBarrier ε a x := by
  change ε * Optimization.quadLogBarrier 1 a x = Optimization.quadLogBarrier ε a x
  rw [← Optimization.quadLogBarrier_mul, mul_one]

/-- Global $C^2$ smoothness of `logPenalty1D a` on `ℝ` for `0 < a`. -/
theorem contDiff_two_logPenalty1D {a : ℝ} (ha : 0 < a) : ContDiff ℝ 2 (logPenalty1D a) :=
  Optimization.contDiff_two_quadLogBarrier ha 1

/-- Strict convexity of `logPenalty1D a` on `Set.univ` for `0 < a`. -/
theorem strictConvexOn_univ_logPenalty1D {a : ℝ} (ha : 0 < a) :
    StrictConvexOn ℝ Set.univ (logPenalty1D a) :=
  Optimization.strictConvexOn_univ_quadLogBarrier zero_lt_one ha

/-- Multi-dimensional quadratic-extended logarithmic penalty
$\beta_a(x) = \sum_{i=1}^m \beta_a(x_i)$ on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def logPenaltyHD {m : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Optimization.vecQuadLogBarrier 1 a x

lemma logPenaltyHD_def {m : ℕ} (a : ℝ) :
    logPenaltyHD (m := m) a = fun x ↦ Optimization.vecQuadLogBarrier 1 a x.ofLp := by rfl
@[simp, grind =] lemma logPenaltyHD_apply {m : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    logPenaltyHD a x = ∑ i : Fin m, logPenalty1D a (x i) :=
  Optimization.vecQuadLogBarrier_apply 1 a x

/-- On `EuclideanSpace ℝ (Fin 1)`, `logPenaltyHD` reduces to `logPenalty1D` at coordinate `0`. -/
theorem logPenaltyHD_fin_one (a : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    logPenaltyHD a x = logPenalty1D a (x 0) := by simp

/-- Scaling identity $\varepsilon \beta_a(x) = \Phi_{\varepsilon, a}(x)$ relating `logPenaltyHD`
to `Optimization.vecQuadLogBarrier`. -/
theorem mul_logPenaltyHD {m : ℕ} (ε a : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ε * logPenaltyHD a x = Optimization.vecQuadLogBarrier ε a x := by
  change ε * Optimization.vecQuadLogBarrier 1 a x = Optimization.vecQuadLogBarrier ε a x
  rw [← Optimization.vecQuadLogBarrier_mul, mul_one]

/-- Global $C^2$ smoothness of `logPenaltyHD a` on `EuclideanSpace ℝ (Fin m)` for `0 < a`. -/
theorem contDiff_two_logPenaltyHD {m : ℕ} {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ 2 (logPenaltyHD (m := m) a) :=
  Optimization.contDiff_two_vecQuadLogBarrier_euclidean ha 1

/-- Global convexity of `logPenaltyHD a` on `EuclideanSpace ℝ (Fin m)` for `0 < a`. -/
theorem convexOn_univ_logPenaltyHD {m : ℕ} {a : ℝ} (ha : 0 < a) :
    ConvexOn ℝ Set.univ (logPenaltyHD (m := m) a) :=
  Optimization.convexOn_univ_vecQuadLogBarrier_euclidean zero_le_one ha

/-- Explicit Euclidean gradient of `y ↦ ε * logPenaltyHD a y` for `0 < a`. -/
theorem hasGradientAt_mul_logPenaltyHD {m : ℕ} {a : ℝ} (ha : 0 < a) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin m) ↦ ε * logPenaltyHD a y)
      (WithLp.toLp 2 fun i : Fin m ↦ Optimization.quadLogBarrierDeriv ε a (x i)) x := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin m) ↦ ε * logPenaltyHD a y) =
      fun y ↦ Optimization.vecQuadLogBarrier ε a y.ofLp := funext (mul_logPenaltyHD ε a)
  rw [hfun]
  exact Optimization.hasGradientAt_vecQuadLogBarrier_euclidean ha ε x

end SoftPenaltyFunctions

section PenalizedCostAndConvergence

/-- Soft-penalized running cost $\ell(x, v) + \varepsilon \beta_a(h(x))$. -/
noncomputable def penalizedRunningCost {E : Type*} {m : ℕ} (ℓ : E → E → ℝ)
    (h : E → EuclideanSpace ℝ (Fin m)) (ε a : ℝ) (x v : E) : ℝ :=
  ℓ x v + ε * logPenaltyHD a (h x)

lemma penalizedRunningCost_def {E : Type*} {m : ℕ} (ℓ : E → E → ℝ)
    (h : E → EuclideanSpace ℝ (Fin m)) (ε a : ℝ) :
    penalizedRunningCost ℓ h ε a = fun x v ↦ ℓ x v + ε * logPenaltyHD a (h x) := by rfl
@[simp, grind =] lemma penalizedRunningCost_apply {E : Type*} {m : ℕ} (ℓ : E → E → ℝ)
    (h : E → EuclideanSpace ℝ (Fin m)) (ε a : ℝ) (x v : E) :
    penalizedRunningCost ℓ h ε a x v = ℓ x v + ε * logPenaltyHD a (h x) := by rfl

section NormedState

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- Soft-penalized trajectory cost functional
$\int_0^T (\ell(x(s), \dot{x}(s)) + \varepsilon \beta_a(h(x(s))))\,ds$. -/
noncomputable def penalizedTrajCost (ℓ : E → E → ℝ) (h : E → EuclideanSpace ℝ (Fin m))
    (ε a T : ℝ) (x : ℝ → E) : ℝ :=
  trajCostIntegral (penalizedRunningCost ℓ h ε a) T x

lemma penalizedTrajCost_def (ℓ : E → E → ℝ) (h : E → EuclideanSpace ℝ (Fin m)) (ε a T : ℝ) :
    penalizedTrajCost ℓ h ε a T = fun x ↦ trajCostIntegral (penalizedRunningCost ℓ h ε a) T x := by
  rfl
@[simp, grind =] lemma penalizedTrajCost_apply (ℓ : E → E → ℝ) (h : E → EuclideanSpace ℝ (Fin m))
    (ε a T : ℝ) (x : ℝ → E) :
    penalizedTrajCost ℓ h ε a T x = trajCostIntegral (penalizedRunningCost ℓ h ε a) T x := by rfl

/-- Additivity of `penalizedTrajCost` into `trajCostIntegral` plus the integrated penalty along a
continuous constraint composition `h ∘ x` on `[0, T]` (`0 ≤ T`, `0 < a`). -/
theorem penalizedTrajCost_eq_add {ℓ : E → E → ℝ} {h : E → EuclideanSpace ℝ (Fin m)}
    {ε a T : ℝ} (hT : 0 ≤ T) (ha : 0 < a) {x : ℝ → E} (hhx : ContinuousOn (h ∘ x) (Icc 0 T))
    (hℓ_int : IntervalIntegrable (fun s ↦ ℓ (x s) (deriv x s)) volume 0 T) :
    penalizedTrajCost ℓ h ε a T x =
      trajCostIntegral ℓ T x + ∫ s in (0 : ℝ)..T, ε * logPenaltyHD a (h (x s)) := by
  have hpen_cont : ContinuousOn (fun s ↦ ε * logPenaltyHD a (h (x s))) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    have hfun : (fun s ↦ ε * logPenaltyHD a (h (x s))) =
        (fun y : EuclideanSpace ℝ (Fin m) ↦ Optimization.vecQuadLogBarrier ε a y) ∘ (h ∘ x) := by
      ext s; exact mul_logPenaltyHD ε a (h (x s))
    rw [hfun]
    exact (Optimization.continuous_vecQuadLogBarrier_euclidean ha ε).comp_continuousOn hhx
  simp only [penalizedTrajCost_apply, trajCostIntegral_apply, penalizedRunningCost_apply]
  exact intervalIntegral.integral_add hℓ_int hpen_cont.intervalIntegrable

/-- Scalar indicator convergence on `[0, ∞)`: if `0 ≤ x`, `0 < a k` eventually, `ε k → 0`,
`a k → 0`, and `ε k * Real.log (a k) → 0`, then `ε k * logPenalty1D (a k) x → 0`. -/
theorem tendsto_mul_logPenalty1D_zero_of_nonneg {α : Type*} {l : Filter α} {ε a : α → ℝ}
    {x : ℝ} (hx : 0 ≤ x) (ha_pos : ∀ᶠ k in l, 0 < a k) (hε : Tendsto ε l (𝓝 0))
    (ha : Tendsto a l (𝓝 0)) (hlog : Tendsto (fun k ↦ ε k * Real.log (a k)) l (𝓝 0)) :
    Tendsto (fun k ↦ ε k * logPenalty1D (a k) x) l (𝓝 0) := by
  simp only [mul_logPenalty1D]
  exact Optimization.tendsto_quadLogBarrier_zero_of_nonneg hx ha_pos hε ha hlog

/-- Scalar indicator divergence on `(-∞, 0)`: if `x < 0`, `0 < ε k` and `0 < a k` eventually,
`ε k → 0`, `ε k * Real.log (a k) → 0`, and `(a k) ^ 2 / ε k → 0`, then
`ε k * logPenalty1D (a k) x → +∞`. -/
theorem tendsto_mul_logPenalty1D_atTop_of_neg {α : Type*} {l : Filter α} {ε a : α → ℝ}
    {x : ℝ} (hx : x < 0) (hpos : ∀ᶠ k in l, 0 < ε k ∧ 0 < a k) (hε : Tendsto ε l (𝓝 0))
    (hlog : Tendsto (fun k ↦ ε k * Real.log (a k)) l (𝓝 0))
    (hdiv : Tendsto (fun k ↦ (a k) ^ 2 / ε k) l (𝓝 0)) :
    Tendsto (fun k ↦ ε k * logPenalty1D (a k) x) l atTop := by
  simp only [mul_logPenalty1D]
  exact Optimization.tendsto_quadLogBarrier_atTop_of_neg hx hpos hε hlog hdiv

/-- Vector indicator convergence on `[0, ∞)^m`: if `0 ≤ x i` for all `i`, `0 < a k` eventually,
`ε k → 0`, `a k → 0`, and `ε k * Real.log (a k) → 0`, then `ε k * logPenaltyHD (a k) x → 0`. -/
theorem tendsto_mul_logPenaltyHD_zero_of_nonneg {α : Type*} {l : Filter α} {ε a : α → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hx : ∀ i : Fin m, 0 ≤ x i) (ha_pos : ∀ᶠ k in l, 0 < a k)
    (hε : Tendsto ε l (𝓝 0)) (ha : Tendsto a l (𝓝 0))
    (hlog : Tendsto (fun k ↦ ε k * Real.log (a k)) l (𝓝 0)) :
    Tendsto (fun k ↦ ε k * logPenaltyHD (a k) x) l (𝓝 0) := by
  simp only [mul_logPenaltyHD]
  exact Optimization.tendsto_vecQuadLogBarrier_zero_of_nonneg hx ha_pos hε ha hlog

/-- Vector indicator divergence outside `[0, ∞)^m`: if `x i < 0` for some `i`, `0 < ε k` and
`0 < a k` eventually, `ε k → 0`, `a k → 0`, `ε k * Real.log (a k) → 0`, and
`(a k) ^ 2 / ε k → 0`, then `ε k * logPenaltyHD (a k) x → +∞`. -/
theorem tendsto_mul_logPenaltyHD_atTop_of_exists_neg {α : Type*} {l : Filter α} {ε a : α → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hx : ∃ i : Fin m, x i < 0)
    (hpos : ∀ᶠ k in l, 0 < ε k ∧ 0 < a k) (hε : Tendsto ε l (𝓝 0)) (ha : Tendsto a l (𝓝 0))
    (hlog : Tendsto (fun k ↦ ε k * Real.log (a k)) l (𝓝 0))
    (hdiv : Tendsto (fun k ↦ (a k) ^ 2 / ε k) l (𝓝 0)) :
    Tendsto (fun k ↦ ε k * logPenaltyHD (a k) x) l atTop := by
  simp only [mul_logPenaltyHD]
  exact Optimization.tendsto_vecQuadLogBarrier_atTop_of_exists_neg hx hpos hε ha hlog hdiv

/-- Along any state-feasible trajectory `x` (`∀ s ∈ [0, T], ∀ i, 0 ≤ h (x s) i`) with `0 ≤ T`,
continuous `h ∘ x`, and interval-integrable running cost, `penalizedTrajCost` converges to
`trajCostIntegral ℓ T x`. -/
theorem tendsto_penalizedTrajCost_of_feasible {α : Type*} {l : Filter α} {ℓ : E → E → ℝ}
    {h : E → EuclideanSpace ℝ (Fin m)} {T : ℝ} {ε a : α → ℝ} {x : ℝ → E}
    (hT : 0 ≤ T) (hhx : ContinuousOn (h ∘ x) (Icc 0 T))
    (hℓ_int : IntervalIntegrable (fun s ↦ ℓ (x s) (deriv x s)) volume 0 T)
    (hfeas : ∀ s ∈ Icc 0 T, ∀ i : Fin m, 0 ≤ h (x s) i)
    (ha_pos : ∀ᶠ k in l, 0 < a k) (hε : Tendsto ε l (𝓝 0)) (ha : Tendsto a l (𝓝 0))
    (hlog : Tendsto (fun k ↦ ε k * Real.log (a k)) l (𝓝 0)) :
    Tendsto (fun k ↦ penalizedTrajCost ℓ h (ε k) (a k) T x) l (𝓝 (trajCostIntegral ℓ T x)) := by
  have hg_cont : ContinuousOn (fun s ↦ (h (x s)).ofLp) (Icc 0 T) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)).comp_continuousOn hhx
  have hint_zero := Optimization.tendsto_integral_vecQuadLogBarrier_zero_of_nonneg
    hT hg_cont hfeas ha_pos hε ha hlog
  have hsum : Tendsto (fun k ↦ trajCostIntegral ℓ T x +
      ∫ s in (0 : ℝ)..T, Optimization.vecQuadLogBarrier (ε k) (a k) (h (x s)))
      l (𝓝 (trajCostIntegral ℓ T x)) := by simpa using tendsto_const_nhds.add hint_zero
  refine hsum.congr' ?_
  filter_upwards [ha_pos] with k hk
  simp only [penalizedTrajCost_eq_add hT hk hhx hℓ_int, mul_logPenaltyHD]

/-- Along any state-infeasible trajectory `x` (`∃ s₀ ∈ [0, T], ∃ i, h (x s₀) i < 0`) on a
nondegenerate horizon `0 < T` with continuous `h ∘ x` and interval-integrable running cost,
`penalizedTrajCost` diverges to `+∞`. -/
theorem tendsto_penalizedTrajCost_atTop_of_infeasible {α : Type*} {l : Filter α}
    {ℓ : E → E → ℝ} {h : E → EuclideanSpace ℝ (Fin m)} {T : ℝ} {ε a : α → ℝ} {x : ℝ → E}
    (hT : 0 < T) (hhx : ContinuousOn (h ∘ x) (Icc 0 T))
    (hℓ_int : IntervalIntegrable (fun s ↦ ℓ (x s) (deriv x s)) volume 0 T)
    (hinfeas : ∃ s₀ ∈ Icc 0 T, ∃ i : Fin m, h (x s₀) i < 0)
    (hpos : ∀ᶠ k in l, 0 < ε k ∧ 0 < a k) (hε : Tendsto ε l (𝓝 0)) (ha : Tendsto a l (𝓝 0))
    (hlog : Tendsto (fun k ↦ ε k * Real.log (a k)) l (𝓝 0))
    (hdiv : Tendsto (fun k ↦ (a k) ^ 2 / ε k) l (𝓝 0)) :
    Tendsto (fun k ↦ penalizedTrajCost ℓ h (ε k) (a k) T x) l atTop := by
  have hg_cont : ContinuousOn (fun s ↦ (h (x s)).ofLp) (Icc 0 T) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)).comp_continuousOn hhx
  have hint_top := Optimization.tendsto_integral_vecQuadLogBarrier_atTop_of_exists_neg
    hT hg_cont hinfeas hpos hε ha hlog hdiv
  refine (tendsto_const_nhds.add_atTop (C := trajCostIntegral ℓ T x) hint_top).congr' ?_
  filter_upwards [hpos] with k hk
  simp only [penalizedTrajCost_eq_add hT.le hk.2 hhx hℓ_int, mul_logPenaltyHD]

end NormedState

end PenalizedCostAndConvergence

section PenalizedAndLagrangianHamiltonians

/-- Autonomous soft-penalized Hamiltonian $H_{\varepsilon, a}(x, p) = H(x, p) -
\varepsilon \beta_a(h(x))$ on phase space `E × E`. -/
noncomputable def penalizedHamiltonian {E : Type*} {m : ℕ} (H : E × E → ℝ)
    (h : E → EuclideanSpace ℝ (Fin m)) (ε a : ℝ) (z : E × E) : ℝ :=
  H z - ε * logPenaltyHD a (h z.1)

lemma penalizedHamiltonian_def {E : Type*} {m : ℕ} (H : E × E → ℝ)
    (h : E → EuclideanSpace ℝ (Fin m)) (ε a : ℝ) :
    penalizedHamiltonian H h ε a = fun z ↦ H z - ε * logPenaltyHD a (h z.1) := by rfl
@[simp, grind =] lemma penalizedHamiltonian_apply {E : Type*} {m : ℕ} (H : E × E → ℝ)
    (h : E → EuclideanSpace ℝ (Fin m)) (ε a : ℝ) (z : E × E) :
    penalizedHamiltonian H h ε a z = H z - ε * logPenaltyHD a (h z.1) := by rfl

/-- Time-dependent Lagrangian running cost $\ell(x, v) - \langle \mu(s), h(x) \rangle$ induced by
a time-varying multiplier `μ : ℝ → EuclideanSpace ℝ (Fin m)`. -/
noncomputable def timeDepLagRunningCost {E : Type*} {m : ℕ} (ℓ : E → E → ℝ)
    (h : E → EuclideanSpace ℝ (Fin m)) (μ : ℝ → EuclideanSpace ℝ (Fin m)) (s : ℝ) (x v : E) : ℝ :=
  ℓ x v - ⟪μ s, h x⟫_ℝ

lemma timeDepLagRunningCost_def {E : Type*} {m : ℕ} (ℓ : E → E → ℝ)
    (h : E → EuclideanSpace ℝ (Fin m)) (μ : ℝ → EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    timeDepLagRunningCost ℓ h μ s = fun x v ↦ ℓ x v - ⟪μ s, h x⟫_ℝ := by rfl
@[simp, grind =] lemma timeDepLagRunningCost_apply {E : Type*} {m : ℕ} (ℓ : E → E → ℝ)
    (h : E → EuclideanSpace ℝ (Fin m)) (μ : ℝ → EuclideanSpace ℝ (Fin m)) (s : ℝ) (x v : E) :
    timeDepLagRunningCost ℓ h μ s x v = ℓ x v - ⟪μ s, h x⟫_ℝ := by rfl

/-- Time-dependent Lagrangian Hamiltonian $H(x, p) + \langle \mu(s), h(x) \rangle$. -/
noncomputable def timeDepLagHamiltonian {E : Type*} {m : ℕ} (H : E × E → ℝ)
    (h : E → EuclideanSpace ℝ (Fin m)) (μ : ℝ → EuclideanSpace ℝ (Fin m)) (s : ℝ)
    (z : E × E) : ℝ :=
  H z + ⟪μ s, h z.1⟫_ℝ

lemma timeDepLagHamiltonian_def {E : Type*} {m : ℕ} (H : E × E → ℝ)
    (h : E → EuclideanSpace ℝ (Fin m)) (μ : ℝ → EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    timeDepLagHamiltonian H h μ s = fun z ↦ H z + ⟪μ s, h z.1⟫_ℝ := by rfl
@[simp, grind =] lemma timeDepLagHamiltonian_apply {E : Type*} {m : ℕ} (H : E × E → ℝ)
    (h : E → EuclideanSpace ℝ (Fin m)) (μ : ℝ → EuclideanSpace ℝ (Fin m)) (s : ℝ) (z : E × E) :
    timeDepLagHamiltonian H h μ s z = H z + ⟪μ s, h z.1⟫_ℝ := by rfl

/-- Non-autonomy of `timeDepLagHamiltonian`: whenever `⟪μ s₁, h z.1⟫_ℝ ≠ ⟪μ s₂, h z.1⟫_ℝ`, the
Lagrangian Hamiltonian takes distinct values at times `s₁` and `s₂`. -/
theorem timeDepLagHamiltonian_ne_of_inner_ne {E : Type*} {m : ℕ} (H : E × E → ℝ)
    (h : E → EuclideanSpace ℝ (Fin m)) {μ : ℝ → EuclideanSpace ℝ (Fin m)} {s₁ s₂ : ℝ} {z : E × E}
    (hne : ⟪μ s₁, h z.1⟫_ℝ ≠ ⟪μ s₂, h z.1⟫_ℝ) :
    timeDepLagHamiltonian H h μ s₁ z ≠ timeDepLagHamiltonian H h μ s₂ z := by simp [hne]

private lemma csSup_image_add_const {α : Type*} {S : Set α} (hS : S.Nonempty) {f : α → ℝ}
    (hbdd : BddAbove (f '' S)) (c : ℝ) :
    sSup ((fun v ↦ f v + c) '' S) = sSup (f '' S) + c := by
  rcases hbdd with ⟨M, hM⟩
  have hbdd' : BddAbove ((fun v ↦ f v + c) '' S) :=
    ⟨M + c, by rintro _ ⟨v, hv, rfl⟩; linarith [hM (mem_image_of_mem f hv)]⟩
  refine le_antisymm (csSup_le (hS.image _) ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩; linarith [le_csSup ⟨M, hM⟩ (mem_image_of_mem f hv)]
  · have hle : sSup (f '' S) ≤ sSup ((fun v ↦ f v + c) '' S) - c := by
      refine csSup_le (hS.image f) ?_
      rintro _ ⟨v, hv, rfl⟩
      linarith [le_csSup hbdd' (mem_image_of_mem (fun w ↦ f w + c) hv)]
    linarith

section InnerState

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-- When `U` is nonempty and `v ↦ ⟪v, p⟫ - ℓ(x, v)` is bounded above on `U`, the control
Hamiltonian of `penalizedRunningCost ℓ h ε a` equals
`penalizedHamiltonian (controlHamiltonian U ℓ) h ε a`. -/
theorem controlHamiltonian_penalizedRunningCost_eq {U : Set E} (hU : U.Nonempty)
    {ℓ : E → E → ℝ} (h : E → EuclideanSpace ℝ (Fin m)) (ε a : ℝ) {z : E × E}
    (hbdd : BddAbove ((fun v ↦ ⟪v, z.2⟫_ℝ - ℓ z.1 v) '' U)) :
    controlHamiltonian U (penalizedRunningCost ℓ h ε a) z =
      penalizedHamiltonian (controlHamiltonian U ℓ) h ε a z := by
  simp only [controlHamiltonian_apply, penalizedRunningCost_apply, penalizedHamiltonian_apply]
  have hrew : (fun v ↦ ⟪v, z.2⟫_ℝ - (ℓ z.1 v + ε * logPenaltyHD a (h z.1))) =
      fun v ↦ (⟪v, z.2⟫_ℝ - ℓ z.1 v) + -(ε * logPenaltyHD a (h z.1)) := by ext v; ring
  rw [hrew, csSup_image_add_const hU hbdd, sub_eq_add_neg]

/-- Compact-control specialization of `controlHamiltonian_penalizedRunningCost_eq`. -/
theorem controlHamiltonian_penalizedRunningCost_eq_of_isCompact {U : Set E} (hU_comp : IsCompact U)
    (hU : U.Nonempty) {ℓ : E → E → ℝ} (h : E → EuclideanSpace ℝ (Fin m)) (ε a : ℝ) {z : E × E}
    (hℓ : ContinuousOn (ℓ z.1) U) :
    controlHamiltonian U (penalizedRunningCost ℓ h ε a) z =
      penalizedHamiltonian (controlHamiltonian U ℓ) h ε a z :=
  controlHamiltonian_penalizedRunningCost_eq hU h ε a
    (bddAbove_controlHamiltonian_of_isCompact hU_comp hℓ)

/-- Control Hamiltonian identity for `timeDepLagRunningCost` when `U` is nonempty and bounded
above in the Fenchel–Pontryagin pairing. -/
theorem controlHamiltonian_timeDepLagRunningCost_eq {U : Set E} (hU : U.Nonempty)
    {ℓ : E → E → ℝ} (h : E → EuclideanSpace ℝ (Fin m)) (μ : ℝ → EuclideanSpace ℝ (Fin m))
    (s : ℝ) {z : E × E} (hbdd : BddAbove ((fun v ↦ ⟪v, z.2⟫_ℝ - ℓ z.1 v) '' U)) :
    controlHamiltonian U (timeDepLagRunningCost ℓ h μ s) z =
      timeDepLagHamiltonian (controlHamiltonian U ℓ) h μ s z := by
  simp only [controlHamiltonian_apply, timeDepLagRunningCost_apply, timeDepLagHamiltonian_apply]
  have hrew : (fun v ↦ ⟪v, z.2⟫_ℝ - (ℓ z.1 v - ⟪μ s, h z.1⟫_ℝ)) =
      fun v ↦ (⟪v, z.2⟫_ℝ - ℓ z.1 v) + ⟪μ s, h z.1⟫_ℝ := by ext v; ring
  rw [hrew, csSup_image_add_const hU hbdd]

section CompleteInnerState

variable [CompleteSpace E]

/-- Costate gradient invariance $\nabla_p H_{\varepsilon, a}(x, p) = \nabla_p H(x, p)$:
subtracting the state-only penalty leaves the momentum partial gradient unchanged. -/
theorem gradient_penalizedHamiltonian_snd (H : E × E → ℝ) (h : E → EuclideanSpace ℝ (Fin m))
    (ε a : ℝ) (x p : E) :
    gradient (fun q ↦ penalizedHamiltonian H h ε a (x, q)) p = gradient (fun q ↦ H (x, q)) p := by
  refine (InnerProductSpace.toDual ℝ E).injective ?_
  rw [toDual_gradient, toDual_gradient]
  exact fderiv_sub_const (ε * logPenaltyHD a (h x))

/-- State partial gradient of `penalizedHamiltonian` when `0 < a`, `y ↦ H(y, p)` is differentiable
at `x`, and `h` is differentiable at `x`. -/
theorem hasGradientAt_penalizedHamiltonian_fst {H : E × E → ℝ}
    {h : E → EuclideanSpace ℝ (Fin m)} {ε a : ℝ} (ha : 0 < a) {x p : E}
    (hH : DifferentiableAt ℝ (fun y ↦ H (y, p)) x) (hh : DifferentiableAt ℝ h x) :
    HasGradientAt (fun y ↦ penalizedHamiltonian H h ε a (y, p))
      (gradient (fun y ↦ H (y, p)) x -
        ∑ i : Fin m,
          Optimization.quadLogBarrierDeriv ε a (h x i) • gradient (fun y ↦ h y i) x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hpen : HasFDerivAt (fun y ↦ ε * logPenaltyHD a (h y))
      (InnerProductSpace.toDual ℝ E (∑ i : Fin m,
        Optimization.quadLogBarrierDeriv ε a (h x i) • gradient (fun y ↦ h y i) x)) x := by
    have hfun : (fun y ↦ ε * logPenaltyHD a (h y)) =
        fun y ↦ ∑ i : Fin m, Optimization.quadLogBarrier ε a (h y i) := by
      ext y; rw [mul_logPenaltyHD, Optimization.vecQuadLogBarrier_apply]
    rw [hfun]
    have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin m, Optimization.quadLogBarrier ε a (h y i))
        (∑ i : Fin m, Optimization.quadLogBarrierDeriv ε a (h x i) •
          InnerProductSpace.toDual ℝ E (gradient (fun y ↦ h y i) x)) x := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have hi_diff : DifferentiableAt ℝ (fun y ↦ h y i) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hh
      have hcomp := (Optimization.hasDerivAt_quadLogBarrier ha ε (h x i)).hasFDerivAt.comp x
        hi_diff.hasGradientAt.hasFDerivAt
      exact hcomp.congr_fderiv (by ext v; simp [mul_comm])
    exact hsum.congr_fderiv (by ext v; simp [map_sum])
  exact (hH.hasGradientAt.hasFDerivAt.sub hpen).congr_fderiv (by ext v; simp [map_sub])

end CompleteInnerState

end InnerState

end PenalizedAndLagrangianHamiltonians

/-! ### Training Penalty Losses: Logarithmic and Quadratic Penalties -/

section TrainingPenaltyLosses

/-- SympOCnet training loss $\mathcal{L}_{\mathrm{log}}$ with collocation state logarithmic
penalties and symmetric boundary logarithmic penalties on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def sympLogPenaltyLoss {n m : ℕ}
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (lam lam_tilde ε a : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (y₀ q₀ u : EuclideanSpace ℝ (Fin n)) (T : ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n))
    {N : ℕ} (pts : Fin N → ℝ) : ℝ :=
  sympLoss H lam φ y₀ q₀ u T x₀ xT pts +
    (lam_tilde / (N : ℝ)) * (∑ j : Fin N, ε * logPenaltyHD a (h ((φ (y₀ + pts j • u, q₀)).1))) +
    ε * logPenaltyHD a (x₀ - (φ (y₀, q₀)).1) + ε * logPenaltyHD a ((φ (y₀, q₀)).1 - x₀) +
    ε * logPenaltyHD a (xT - (φ (y₀ + T • u, q₀)).1) +
    ε * logPenaltyHD a ((φ (y₀ + T • u, q₀)).1 - xT)

lemma sympLogPenaltyLoss_def {n m : ℕ}
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (lam lam_tilde ε a : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (y₀ q₀ u : EuclideanSpace ℝ (Fin n)) (T : ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n))
    {N : ℕ} (pts : Fin N → ℝ) : sympLogPenaltyLoss H h lam lam_tilde ε a φ y₀ q₀ u T x₀ xT pts =
      sympLoss H lam φ y₀ q₀ u T x₀ xT pts +
        (lam_tilde / (N : ℝ)) *
          (∑ j : Fin N, ε * logPenaltyHD a (h ((φ (y₀ + pts j • u, q₀)).1))) +
        ε * logPenaltyHD a (x₀ - (φ (y₀, q₀)).1) + ε * logPenaltyHD a ((φ (y₀, q₀)).1 - x₀) +
        ε * logPenaltyHD a (xT - (φ (y₀ + T • u, q₀)).1) +
        ε * logPenaltyHD a ((φ (y₀ + T • u, q₀)).1 - xT) := by rfl
@[simp, grind =] lemma sympLogPenaltyLoss_apply {n m : ℕ}
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (lam lam_tilde ε a : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (y₀ q₀ u : EuclideanSpace ℝ (Fin n)) (T : ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n))
    {N : ℕ} (pts : Fin N → ℝ) : sympLogPenaltyLoss H h lam lam_tilde ε a φ y₀ q₀ u T x₀ xT pts =
      sympLoss H lam φ y₀ q₀ u T x₀ xT pts +
        (lam_tilde / (N : ℝ)) *
          (∑ j : Fin N, ε * logPenaltyHD a (h ((φ (y₀ + pts j • u, q₀)).1))) +
        ε * logPenaltyHD a (x₀ - (φ (y₀, q₀)).1) + ε * logPenaltyHD a ((φ (y₀, q₀)).1 - x₀) +
        ε * logPenaltyHD a (xT - (φ (y₀ + T • u, q₀)).1) +
        ε * logPenaltyHD a ((φ (y₀ + T • u, q₀)).1 - xT) := by rfl

/-- Symmetric lower bound on the four boundary logarithmic penalty terms in `sympLogPenaltyLoss`
for `0 ≤ ε` and `0 < a`. -/
theorem sympLogPenaltyLoss_bd_ge {n : ℕ} {ε a : ℝ} (hε : 0 ≤ ε) (ha : 0 < a)
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (y₀ q₀ u : EuclideanSpace ℝ (Fin n)) (T : ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) :
    4 * (ε * logPenaltyHD a (0 : EuclideanSpace ℝ (Fin n))) ≤
      ε * logPenaltyHD a (x₀ - (φ (y₀, q₀)).1) + ε * logPenaltyHD a ((φ (y₀, q₀)).1 - x₀) +
        ε * logPenaltyHD a (xT - (φ (y₀ + T • u, q₀)).1) +
        ε * logPenaltyHD a ((φ (y₀ + T • u, q₀)).1 - xT) := by
  have h0 := Optimization.two_mul_vecQuadLogBarrier_zero_le_add_neg hε ha
    (x₀ - (φ (y₀, q₀)).1).ofLp
  have hT_bd := Optimization.two_mul_vecQuadLogBarrier_zero_le_add_neg hε ha
    (xT - (φ (y₀ + T • u, q₀)).1).ofLp
  have hneg0 : -(x₀ - (φ (y₀, q₀)).1) = (φ (y₀, q₀)).1 - x₀ := neg_sub x₀ _
  have hnegT : -(xT - (φ (y₀ + T • u, q₀)).1) = (φ (y₀ + T • u, q₀)).1 - xT := neg_sub xT _
  simp only [mul_logPenaltyHD, ← hneg0, ← hnegT, WithLp.ofLp_zero, WithLp.ofLp_neg] at h0 hT_bd ⊢
  linarith

/-- For `0 < ε` and `0 < a`, the four boundary logarithmic penalty terms achieve their global
minimum `4 * (ε * logPenaltyHD a 0)` iff `(φ (y₀, q₀)).1 = x₀` and `(φ (y₀ + T • u, q₀)).1 = xT`. -/
theorem sympLogPenaltyLoss_bd_eq_min_iff {n : ℕ} {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a)
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {y₀ q₀ u : EuclideanSpace ℝ (Fin n)} {T : ℝ} {x₀ xT : EuclideanSpace ℝ (Fin n)} :
    ε * logPenaltyHD a (x₀ - (φ (y₀, q₀)).1) + ε * logPenaltyHD a ((φ (y₀, q₀)).1 - x₀) +
        ε * logPenaltyHD a (xT - (φ (y₀ + T • u, q₀)).1) +
        ε * logPenaltyHD a ((φ (y₀ + T • u, q₀)).1 - xT) =
      4 * (ε * logPenaltyHD a (0 : EuclideanSpace ℝ (Fin n))) ↔
        (φ (y₀, q₀)).1 = x₀ ∧ (φ (y₀ + T • u, q₀)).1 = xT := by
  have h0_le := Optimization.two_mul_vecQuadLogBarrier_zero_le_add_neg hε.le ha
    (x₀ - (φ (y₀, q₀)).1).ofLp
  have hT_le := Optimization.two_mul_vecQuadLogBarrier_zero_le_add_neg hε.le ha
    (xT - (φ (y₀ + T • u, q₀)).1).ofLp
  have h0_iff := Optimization.two_mul_vecQuadLogBarrier_zero_eq_add_neg_iff hε ha
    (x₀ - (φ (y₀, q₀)).1).ofLp
  have hT_iff := Optimization.two_mul_vecQuadLogBarrier_zero_eq_add_neg_iff hε ha
    (xT - (φ (y₀ + T • u, q₀)).1).ofLp
  have hneg0 : -(x₀ - (φ (y₀, q₀)).1) = (φ (y₀, q₀)).1 - x₀ := neg_sub x₀ _
  have hnegT : -(xT - (φ (y₀ + T • u, q₀)).1) = (φ (y₀ + T • u, q₀)).1 - xT := neg_sub xT _
  simp only [mul_logPenaltyHD, ← hneg0, ← hnegT, WithLp.ofLp_zero, WithLp.ofLp_neg]
    at h0_le hT_le h0_iff hT_iff ⊢
  constructor
  · intro heq
    have heq0 : 2 * Optimization.vecQuadLogBarrier ε a (0 : Fin n → ℝ) =
        Optimization.vecQuadLogBarrier ε a (x₀ - (φ (y₀, q₀)).1).ofLp +
          Optimization.vecQuadLogBarrier ε a (-(x₀ - (φ (y₀, q₀)).1).ofLp) := by linarith
    have heqT : 2 * Optimization.vecQuadLogBarrier ε a (0 : Fin n → ℝ) =
        Optimization.vecQuadLogBarrier ε a (xT - (φ (y₀ + T • u, q₀)).1).ofLp +
          Optimization.vecQuadLogBarrier ε a (-(xT - (φ (y₀ + T • u, q₀)).1).ofLp) := by linarith
    have hw0 : x₀ - (φ (y₀, q₀)).1 = 0 := PiLp.ext fun i ↦ congrFun (h0_iff.mp heq0) i
    have hwT : xT - (φ (y₀ + T • u, q₀)).1 = 0 := PiLp.ext fun i ↦ congrFun (hT_iff.mp heqT) i
    exact ⟨(sub_eq_zero.mp hw0).symm, (sub_eq_zero.mp hwT).symm⟩
  · rintro ⟨hx0, hxT⟩
    rw [hx0, hxT, sub_self, sub_self, WithLp.ofLp_zero, neg_zero]
    ring

/-- Coordinatewise negative-part operator $w \mapsto (\min(w_i, 0))_{i=1}^m$ on
`EuclideanSpace ℝ (Fin m)`. -/
def vecNegPart {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ min (w i) 0)

lemma vecNegPart_def {m : ℕ} :
    vecNegPart (m := m) = fun w ↦ WithLp.toLp 2 (fun i ↦ min (w i) 0) := by rfl
@[simp, grind =] lemma vecNegPart_apply {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    vecNegPart w i = min (w i) 0 := by rfl

/-- Squared Euclidean norm of `vecNegPart w` as $\sum_{i=1}^m \min(w_i, 0)^2$. -/
theorem norm_vecNegPart_sq {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) :
    ‖vecNegPart w‖ ^ 2 = ∑ i : Fin m, min (w i) 0 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- `vecNegPart w = 0` iff `w` is coordinatewise nonnegative (`∀ i, 0 ≤ w i`). -/
theorem vecNegPart_eq_zero_iff {m : ℕ} {w : EuclideanSpace ℝ (Fin m)} :
    vecNegPart w = 0 ↔ ∀ i : Fin m, 0 ≤ w i := by
  rw [PiLp.ext_iff]
  exact forall_congr' fun i ↦ by simp

/-- Symmetric negative-part Pythagorean identity $\|\min(w, 0)\|^2 + \|\min(-w, 0)\|^2 = \|w\|^2$,
establishing that two-sided quadratic endpoint penalties coincide with `sympBdLoss`. -/
theorem norm_vecNegPart_sq_add_neg_eq_norm_sq {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) :
    ‖vecNegPart w‖ ^ 2 + ‖vecNegPart (-w)‖ ^ 2 = ‖w‖ ^ 2 := by
  rw [norm_vecNegPart_sq, norm_vecNegPart_sq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change min (w i) 0 ^ 2 + min (-w i) 0 ^ 2 = ‖w i‖ ^ 2
  rw [Real.norm_eq_abs, sq_abs]
  rcases le_total 0 (w i) with h | h
  · rw [min_eq_right h, min_eq_left (neg_nonpos.mpr h)]; ring
  · rw [min_eq_left h, min_eq_right (neg_nonneg.mpr h)]; ring

section QuadPenalty

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ}

/-- SympOCnet training loss $\mathcal{L}_{\mathrm{quad}}$ with collocation quadratic state-violation
penalty $\frac{\tilde{\lambda}}{N}\sum_{j=1}^N \|\min(h(\varphi_1(y_0 + s_j u, q_0)), 0)\|^2$. -/
noncomputable def sympQuadPenaltyLoss (H : E × E → ℝ) (h : E → EuclideanSpace ℝ (Fin m))
    (lam lam_tilde : ℝ) (φ : E × E → E × E) (y₀ q₀ u : E) (T : ℝ) (x₀ xT : E)
    {N : ℕ} (pts : Fin N → ℝ) : ℝ :=
  sympLoss H lam φ y₀ q₀ u T x₀ xT pts +
    (lam_tilde / (N : ℝ)) * ∑ j : Fin N, ‖vecNegPart (h ((φ (y₀ + pts j • u, q₀)).1))‖ ^ 2

lemma sympQuadPenaltyLoss_def (H : E × E → ℝ) (h : E → EuclideanSpace ℝ (Fin m))
    (lam lam_tilde : ℝ) (φ : E × E → E × E) (y₀ q₀ u : E) (T : ℝ) (x₀ xT : E)
    {N : ℕ} (pts : Fin N → ℝ) : sympQuadPenaltyLoss H h lam lam_tilde φ y₀ q₀ u T x₀ xT pts =
      sympLoss H lam φ y₀ q₀ u T x₀ xT pts + (lam_tilde / (N : ℝ)) *
        ∑ j : Fin N, ‖vecNegPart (h ((φ (y₀ + pts j • u, q₀)).1))‖ ^ 2 := by rfl
@[simp, grind =] lemma sympQuadPenaltyLoss_apply (H : E × E → ℝ) (h : E → EuclideanSpace ℝ (Fin m))
    (lam lam_tilde : ℝ) (φ : E × E → E × E) (y₀ q₀ u : E) (T : ℝ) (x₀ xT : E)
    {N : ℕ} (pts : Fin N → ℝ) : sympQuadPenaltyLoss H h lam lam_tilde φ y₀ q₀ u T x₀ xT pts =
      sympLoss H lam φ y₀ q₀ u T x₀ xT pts + (lam_tilde / (N : ℝ)) *
        ∑ j : Fin N, ‖vecNegPart (h ((φ (y₀ + pts j • u, q₀)).1))‖ ^ 2 := by rfl

/-- Nonnegativity of `sympQuadPenaltyLoss` for `0 ≤ lam` and `0 ≤ lam_tilde`. -/
theorem sympQuadPenaltyLoss_nonneg {lam lam_tilde : ℝ} (hlam : 0 ≤ lam)
    (hlam_tilde : 0 ≤ lam_tilde) (H : E × E → ℝ) (h : E → EuclideanSpace ℝ (Fin m))
    (φ : E × E → E × E) (y₀ q₀ u : E) (T : ℝ) (x₀ xT : E) {N : ℕ} (pts : Fin N → ℝ) :
    0 ≤ sympQuadPenaltyLoss H h lam lam_tilde φ y₀ q₀ u T x₀ xT pts :=
  add_nonneg (sympLoss_nonneg hlam H φ y₀ q₀ u T x₀ xT pts)
    (mul_nonneg (div_nonneg hlam_tilde (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- For `0 < lam`, `0 < lam_tilde`, and `0 < N`, `sympQuadPenaltyLoss` vanishes iff the Hamiltonian
residual vanishes, both boundary conditions hold, and `0 ≤ h ((φ (y₀ + pts j • u, q₀)).1) i` at
every collocation point `j` and constraint index `i`. -/
theorem sympQuadPenaltyLoss_eq_zero_iff {lam lam_tilde : ℝ} (hlam : 0 < lam)
    (hlam_tilde : 0 < lam_tilde) {N : ℕ} (hN : 0 < N) {H : E × E → ℝ}
    {h : E → EuclideanSpace ℝ (Fin m)} {φ : E × E → E × E} {y₀ q₀ u : E} {T : ℝ}
    {x₀ xT : E} {pts : Fin N → ℝ} :
    sympQuadPenaltyLoss H h lam lam_tilde φ y₀ q₀ u T x₀ xT pts = 0 ↔
      sympResLoss H φ y₀ q₀ u pts = 0 ∧ (φ (y₀, q₀)).1 = x₀ ∧ (φ (y₀ + T • u, q₀)).1 = xT ∧
        ∀ j : Fin N, ∀ i : Fin m, 0 ≤ h ((φ (y₀ + pts j • u, q₀)).1) i := by
  have hcoef : 0 < lam_tilde / (N : ℝ) := div_pos hlam_tilde (Nat.cast_pos.mpr hN)
  have hsum_nn : 0 ≤ ∑ j : Fin N, ‖vecNegPart (h ((φ (y₀ + pts j • u, q₀)).1))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [sympQuadPenaltyLoss_apply, add_eq_zero_iff_of_nonneg
    (sympLoss_nonneg hlam.le H φ y₀ q₀ u T x₀ xT pts) (mul_nonneg hcoef.le hsum_nn),
    sympLoss_eq_zero_iff hlam, mul_eq_zero, or_iff_right hcoef.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero,
    vecNegPart_eq_zero_iff, and_assoc]

end QuadPenalty

end TrainingPenaltyLosses

/-! ### Augmented Lagrangian Loss and Multiplier Updates -/

section AugmentedLagrangianTraining

/-- Coordinatewise positive-part operator $w \mapsto (\max(0, w_i))_{i=1}^m$ on
`EuclideanSpace ℝ (Fin m)`. -/
def vecPosPart {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ max 0 (w i))

lemma vecPosPart_def {m : ℕ} :
    vecPosPart (m := m) = fun w ↦ WithLp.toLp 2 (fun i ↦ max 0 (w i)) := by rfl
@[simp, grind =] lemma vecPosPart_apply {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    vecPosPart w i = max 0 (w i) := by rfl

/-- Squared Euclidean norm of `vecPosPart w` as $\sum_{i=1}^m \max(0, w_i)^2$. -/
theorem norm_vecPosPart_sq {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) :
    ‖vecPosPart w‖ ^ 2 = ∑ i : Fin m, max 0 (w i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- Coordinatewise nonnegativity of `vecPosPart w`. -/
theorem vecPosPart_nonneg {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    0 ≤ vecPosPart w i := le_max_left 0 (w i)

section AugLagUpdates

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}

/-- Augmented Lagrangian update $\mu^{k+1}(s_j) = \max(0, \mu^k(s_j) - \rho_1 h(\varphi_1(y_0 +
s_j u, q_0)))$ for the state-constraint multipliers across collocation points `j : Fin N`. -/
def augLagUpdateMu (h : E → EuclideanSpace ℝ (Fin m)) (ρ₁ : ℝ) (φ : E × E → E × E)
    (y₀ q₀ u : E) {N : ℕ} (pts : Fin N → ℝ) (μ : Fin N → EuclideanSpace ℝ (Fin m))
    (j : Fin N) : EuclideanSpace ℝ (Fin m) :=
  vecPosPart (μ j - ρ₁ • h ((φ (y₀ + pts j • u, q₀)).1))

lemma augLagUpdateMu_def (h : E → EuclideanSpace ℝ (Fin m)) (ρ₁ : ℝ) (φ : E × E → E × E)
    (y₀ q₀ u : E) {N : ℕ} (pts : Fin N → ℝ) (μ : Fin N → EuclideanSpace ℝ (Fin m)) :
    augLagUpdateMu h ρ₁ φ y₀ q₀ u pts μ =
      fun j ↦ vecPosPart (μ j - ρ₁ • h ((φ (y₀ + pts j • u, q₀)).1)) := by rfl
@[simp, grind =] lemma augLagUpdateMu_apply (h : E → EuclideanSpace ℝ (Fin m)) (ρ₁ : ℝ)
    (φ : E × E → E × E) (y₀ q₀ u : E) {N : ℕ} (pts : Fin N → ℝ)
    (μ : Fin N → EuclideanSpace ℝ (Fin m)) (j : Fin N) :
    augLagUpdateMu h ρ₁ φ y₀ q₀ u pts μ j =
      vecPosPart (μ j - ρ₁ • h ((φ (y₀ + pts j • u, q₀)).1)) := by rfl

/-- Augmented Lagrangian update $\lambda_1^{k+1} = \lambda_1^k - \rho_2(x_0 -
\varphi_1(y_0, q_0))$ for the initial-state multiplier. -/
def augLagUpdateLam1 (ρ₂ : ℝ) (φ : E × E → E × E) (y₀ q₀ x₀ lam₁ : E) : E :=
  lam₁ - ρ₂ • (x₀ - (φ (y₀, q₀)).1)

lemma augLagUpdateLam1_def (ρ₂ : ℝ) (φ : E × E → E × E) (y₀ q₀ x₀ : E) :
    augLagUpdateLam1 ρ₂ φ y₀ q₀ x₀ = fun lam₁ ↦ lam₁ - ρ₂ • (x₀ - (φ (y₀, q₀)).1) := by rfl
@[simp, grind =] lemma augLagUpdateLam1_apply (ρ₂ : ℝ) (φ : E × E → E × E) (y₀ q₀ x₀ lam₁ : E) :
    augLagUpdateLam1 ρ₂ φ y₀ q₀ x₀ lam₁ = lam₁ - ρ₂ • (x₀ - (φ (y₀, q₀)).1) := by rfl

/-- Augmented Lagrangian update $\lambda_2^{k+1} = \lambda_2^k - \rho_2(x_T -
\varphi_1(y_0 + T u, q_0))$ for the terminal-state multiplier. -/
def augLagUpdateLam2 (ρ₂ : ℝ) (φ : E × E → E × E) (y₀ q₀ u : E) (T : ℝ) (xT lam₂ : E) : E :=
  lam₂ - ρ₂ • (xT - (φ (y₀ + T • u, q₀)).1)

lemma augLagUpdateLam2_def (ρ₂ : ℝ) (φ : E × E → E × E) (y₀ q₀ u : E) (T : ℝ) (xT : E) :
    augLagUpdateLam2 ρ₂ φ y₀ q₀ u T xT =
      fun lam₂ ↦ lam₂ - ρ₂ • (xT - (φ (y₀ + T • u, q₀)).1) := by rfl
@[simp, grind =] lemma augLagUpdateLam2_apply (ρ₂ : ℝ) (φ : E × E → E × E) (y₀ q₀ u : E)
    (T : ℝ) (xT lam₂ : E) :
    augLagUpdateLam2 ρ₂ φ y₀ q₀ u T xT lam₂ = lam₂ - ρ₂ • (xT - (φ (y₀ + T • u, q₀)).1) := by rfl

/-- Coordinatewise nonnegativity of the updated state-constraint multiplier `augLagUpdateMu`. -/
theorem augLagUpdateMu_nonneg (h : E → EuclideanSpace ℝ (Fin m)) (ρ₁ : ℝ) (φ : E × E → E × E)
    (y₀ q₀ u : E) {N : ℕ} (pts : Fin N → ℝ) (μ : Fin N → EuclideanSpace ℝ (Fin m))
    (j : Fin N) (i : Fin m) : 0 ≤ augLagUpdateMu h ρ₁ φ y₀ q₀ u pts μ j i :=
  vecPosPart_nonneg _ i

end AugLagUpdates

private lemma max_zero_sub_mul_eq_iff {ρ μ_i c_i : ℝ} (hρ : 0 < ρ) (hμ : 0 ≤ μ_i) :
    max 0 (μ_i - ρ * c_i) = μ_i ↔ 0 ≤ c_i ∧ μ_i * c_i = 0 := by
  constructor
  · intro heq
    rcases hμ.eq_or_lt with rfl | hμ_pos
    · rw [zero_sub, max_eq_left_iff, neg_nonpos] at heq
      exact ⟨nonneg_of_mul_nonneg_right heq hρ, zero_mul c_i⟩
    · by_cases hle : μ_i - ρ * c_i ≤ 0
      · rw [max_eq_left hle] at heq; linarith
      · push Not at hle
        rw [max_eq_right hle.le] at heq
        have hc : c_i = 0 := (mul_eq_zero.mp (by linarith : ρ * c_i = 0)).resolve_left hρ.ne'
        exact ⟨hc.ge, by rw [hc, mul_zero]⟩
  · rintro ⟨hc, hcomp⟩
    rcases mul_eq_zero.mp hcomp with rfl | rfl
    · rw [zero_sub, max_eq_left_iff, neg_nonpos]; exact mul_nonneg hρ.le hc
    · rw [mul_zero, sub_zero, max_eq_right hμ]

section AugLagFixedPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- **KKT complementarity fixed-point characterization of augmented Lagrangian multiplier
updates**: for `0 < ρ₁`, `0 < ρ₂`, and coordinatewise nonnegative `μ`, `(μ, lam₁, lam₂)` is a fixed
point of `(augLagUpdateMu, augLagUpdateLam1, augLagUpdateLam2)` iff collocation state feasibility
`0 ≤ h(...)_i`, complementarity `μ_j,i * h(...)_i = 0`, and both boundary conditions hold. -/
theorem augLagUpdate_fixedPoint_iff {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    {h : E → EuclideanSpace ℝ (Fin m)} {φ : E × E → E × E} {y₀ q₀ u : E} {T : ℝ} {x₀ xT : E}
    {N : ℕ} {pts : Fin N → ℝ} {μ : Fin N → EuclideanSpace ℝ (Fin m)}
    (hμ : ∀ j : Fin N, ∀ i : Fin m, 0 ≤ μ j i) {lam₁ lam₂ : E} :
    (augLagUpdateMu h ρ₁ φ y₀ q₀ u pts μ = μ ∧
        augLagUpdateLam1 ρ₂ φ y₀ q₀ x₀ lam₁ = lam₁ ∧
        augLagUpdateLam2 ρ₂ φ y₀ q₀ u T xT lam₂ = lam₂) ↔
      (∀ j : Fin N, ∀ i : Fin m,
          0 ≤ h ((φ (y₀ + pts j • u, q₀)).1) i ∧
            μ j i * h ((φ (y₀ + pts j • u, q₀)).1) i = 0) ∧
        (φ (y₀, q₀)).1 = x₀ ∧ (φ (y₀ + T • u, q₀)).1 = xT := by
  have hmu_iff : augLagUpdateMu h ρ₁ φ y₀ q₀ u pts μ = μ ↔
      ∀ j : Fin N, ∀ i : Fin m, 0 ≤ h ((φ (y₀ + pts j • u, q₀)).1) i ∧
        μ j i * h ((φ (y₀ + pts j • u, q₀)).1) i = 0 := by
    rw [funext_iff]
    refine forall_congr' fun j ↦ ?_
    rw [PiLp.ext_iff]
    refine forall_congr' fun i ↦ ?_
    simpa only [augLagUpdateMu_apply, vecPosPart_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul] using max_zero_sub_mul_eq_iff hρ₁ (hμ j i)
  have hlam1_iff : augLagUpdateLam1 ρ₂ φ y₀ q₀ x₀ lam₁ = lam₁ ↔ (φ (y₀, q₀)).1 = x₀ := by
    rw [augLagUpdateLam1_apply, sub_eq_self, smul_eq_zero, or_iff_right hρ₂.ne', sub_eq_zero,
      eq_comm]
  have hlam2_iff : augLagUpdateLam2 ρ₂ φ y₀ q₀ u T xT lam₂ = lam₂ ↔
      (φ (y₀ + T • u, q₀)).1 = xT := by
    rw [augLagUpdateLam2_apply, sub_eq_self, smul_eq_zero, or_iff_right hρ₂.ne', sub_eq_zero,
      eq_comm]
  rw [hmu_iff, hlam1_iff, hlam2_iff]

end AugLagFixedPoint

section AugLagLoss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ}

/-- Augmented Lagrangian SympOCnet training loss $\mathcal{L}_{\mathrm{aug}}$ with inequality
multipliers `μ : Fin N → EuclideanSpace ℝ (Fin m)`, endpoint multipliers `lam₁ lam₂ : E`, and
positive penalty parameters `ρ₁ ρ₂ : ℝ`. -/
noncomputable def sympAugLagLoss (H : E × E → ℝ) (h : E → EuclideanSpace ℝ (Fin m))
    (lam ρ₁ ρ₂ : ℝ) (φ : E × E → E × E) (y₀ q₀ u : E) (T : ℝ) (x₀ xT : E)
    {N : ℕ} (pts : Fin N → ℝ) (μ : Fin N → EuclideanSpace ℝ (Fin m)) (lam₁ lam₂ : E) : ℝ :=
  sympLoss H lam φ y₀ q₀ u T x₀ xT pts +
    (1 / (2 * ρ₁)) *
      (∑ j : Fin N, ‖vecPosPart (μ j - ρ₁ • h ((φ (y₀ + pts j • u, q₀)).1))‖ ^ 2) +
    (1 / (2 * ρ₂)) *
      (‖lam₁ - ρ₂ • (x₀ - (φ (y₀, q₀)).1)‖ ^ 2 +
        ‖lam₂ - ρ₂ • (xT - (φ (y₀ + T • u, q₀)).1)‖ ^ 2)

lemma sympAugLagLoss_def (H : E × E → ℝ) (h : E → EuclideanSpace ℝ (Fin m))
    (lam ρ₁ ρ₂ : ℝ) (φ : E × E → E × E) (y₀ q₀ u : E) (T : ℝ) (x₀ xT : E)
    {N : ℕ} (pts : Fin N → ℝ) : sympAugLagLoss H h lam ρ₁ ρ₂ φ y₀ q₀ u T x₀ xT pts =
      fun μ lam₁ lam₂ ↦ sympLoss H lam φ y₀ q₀ u T x₀ xT pts +
        (1 / (2 * ρ₁)) *
          (∑ j : Fin N, ‖vecPosPart (μ j - ρ₁ • h ((φ (y₀ + pts j • u, q₀)).1))‖ ^ 2) +
        (1 / (2 * ρ₂)) * (‖lam₁ - ρ₂ • (x₀ - (φ (y₀, q₀)).1)‖ ^ 2 +
          ‖lam₂ - ρ₂ • (xT - (φ (y₀ + T • u, q₀)).1)‖ ^ 2) := by rfl
@[simp, grind =] lemma sympAugLagLoss_apply (H : E × E → ℝ) (h : E → EuclideanSpace ℝ (Fin m))
    (lam ρ₁ ρ₂ : ℝ) (φ : E × E → E × E) (y₀ q₀ u : E) (T : ℝ) (x₀ xT : E)
    {N : ℕ} (pts : Fin N → ℝ) (μ : Fin N → EuclideanSpace ℝ (Fin m)) (lam₁ lam₂ : E) :
    sympAugLagLoss H h lam ρ₁ ρ₂ φ y₀ q₀ u T x₀ xT pts μ lam₁ lam₂ =
      sympLoss H lam φ y₀ q₀ u T x₀ xT pts +
        (1 / (2 * ρ₁)) *
          (∑ j : Fin N, ‖vecPosPart (μ j - ρ₁ • h ((φ (y₀ + pts j • u, q₀)).1))‖ ^ 2) +
        (1 / (2 * ρ₂)) * (‖lam₁ - ρ₂ • (x₀ - (φ (y₀, q₀)).1)‖ ^ 2 +
          ‖lam₂ - ρ₂ • (xT - (φ (y₀ + T • u, q₀)).1)‖ ^ 2) := by rfl

/-- Nonnegativity of `sympAugLagLoss` for `0 ≤ lam`, `0 < ρ₁`, and `0 < ρ₂`. -/
theorem sympAugLagLoss_nonneg {lam ρ₁ ρ₂ : ℝ} (hlam : 0 ≤ lam) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (H : E × E → ℝ) (h : E → EuclideanSpace ℝ (Fin m)) (φ : E × E → E × E)
    (y₀ q₀ u : E) (T : ℝ) (x₀ xT : E) {N : ℕ} (pts : Fin N → ℝ)
    (μ : Fin N → EuclideanSpace ℝ (Fin m)) (lam₁ lam₂ : E) :
    0 ≤ sympAugLagLoss H h lam ρ₁ ρ₂ φ y₀ q₀ u T x₀ xT pts μ lam₁ lam₂ := by
  have hc1 : 0 ≤ 1 / (2 * ρ₁) := div_nonneg zero_le_one (by linarith)
  have hc2 : 0 ≤ 1 / (2 * ρ₂) := div_nonneg zero_le_one (by linarith)
  exact add_nonneg
    (add_nonneg (sympLoss_nonneg hlam H φ y₀ q₀ u T x₀ xT pts)
      (mul_nonneg hc1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    (mul_nonneg hc2 (add_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- Representation of `sympAugLagLoss` directly in terms of the updated multipliers
`augLagUpdateMu`, `augLagUpdateLam1`, and `augLagUpdateLam2`. -/
theorem sympAugLagLoss_eq_via_updates (H : E × E → ℝ) (h : E → EuclideanSpace ℝ (Fin m))
    (lam ρ₁ ρ₂ : ℝ) (φ : E × E → E × E) (y₀ q₀ u : E) (T : ℝ) (x₀ xT : E)
    {N : ℕ} (pts : Fin N → ℝ) (μ : Fin N → EuclideanSpace ℝ (Fin m)) (lam₁ lam₂ : E) :
    sympAugLagLoss H h lam ρ₁ ρ₂ φ y₀ q₀ u T x₀ xT pts μ lam₁ lam₂ =
      sympLoss H lam φ y₀ q₀ u T x₀ xT pts +
        (1 / (2 * ρ₁)) * (∑ j : Fin N, ‖augLagUpdateMu h ρ₁ φ y₀ q₀ u pts μ j‖ ^ 2) +
        (1 / (2 * ρ₂)) * (‖augLagUpdateLam1 ρ₂ φ y₀ q₀ x₀ lam₁‖ ^ 2 +
          ‖augLagUpdateLam2 ρ₂ φ y₀ q₀ u T xT lam₂‖ ^ 2) := by rfl

/-- At zero Lagrange multipliers (`μ = 0`, `lam₁ = 0`, `lam₂ = 0`) with `0 < ρ₁` and `0 < ρ₂`,
`sympAugLagLoss` reduces to quadratic boundary and negative-part state penalties with weights
`lam + ρ₂ / 2` and `ρ₁ / 2`. -/
theorem sympAugLagLoss_zero_multipliers {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (H : E × E → ℝ) (h : E → EuclideanSpace ℝ (Fin m)) (lam : ℝ) (φ : E × E → E × E)
    (y₀ q₀ u : E) (T : ℝ) (x₀ xT : E) {N : ℕ} (pts : Fin N → ℝ) :
    sympAugLagLoss H h lam ρ₁ ρ₂ φ y₀ q₀ u T x₀ xT pts 0 0 0 =
      sympResLoss H φ y₀ q₀ u pts + (lam + ρ₂ / 2) * sympBdLoss φ y₀ q₀ u T x₀ xT +
        (ρ₁ / 2) * ∑ j : Fin N, ‖vecNegPart (h ((φ (y₀ + pts j • u, q₀)).1))‖ ^ 2 := by
  have hpos_neg : ∀ w : EuclideanSpace ℝ (Fin m),
      ‖vecPosPart ((0 : EuclideanSpace ℝ (Fin m)) - ρ₁ • w)‖ ^ 2 =
        ρ₁ ^ 2 * ‖vecNegPart w‖ ^ 2 := by
    intro w
    rw [norm_vecPosPart_sq, norm_vecNegPart_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change max 0 (0 - ρ₁ * w i) ^ 2 = ρ₁ ^ 2 * min (w i) 0 ^ 2
    rcases le_total 0 (w i) with hw | hw
    · rw [max_eq_left (by nlinarith : 0 - ρ₁ * w i ≤ 0), min_eq_right hw]; ring
    · rw [max_eq_right (by nlinarith : 0 ≤ 0 - ρ₁ * w i), min_eq_left hw]; ring
  have hbd1 : ‖(0 : E) - ρ₂ • (x₀ - (φ (y₀, q₀)).1)‖ ^ 2 =
      ρ₂ ^ 2 * ‖(φ (y₀, q₀)).1 - x₀‖ ^ 2 := by
    rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hρ₂, mul_pow, norm_sub_rev]
  have hbd2 : ‖(0 : E) - ρ₂ • (xT - (φ (y₀ + T • u, q₀)).1)‖ ^ 2 =
      ρ₂ ^ 2 * ‖(φ (y₀ + T • u, q₀)).1 - xT‖ ^ 2 := by
    rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hρ₂, mul_pow, norm_sub_rev]
  simp only [sympAugLagLoss_apply, sympLoss_apply, sympBdLoss_apply, Pi.zero_apply,
    hpos_neg, ← Finset.mul_sum, hbd1, hbd2]
  field_simp [hρ₁.ne', hρ₂.ne']
  ring

end AugLagLoss

end AugmentedLagrangianTraining

end Papers.arxiv_2201_05475
