/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongyu Wang, Peng Yi, Jie Chen, "An Optimal
   Distributed Algorithm with Operator Extrapolation for Stochastic Aggregative Games",
   arXiv:2205.07003, https://arxiv.org/abs/2205.07003. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07003.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Strong

/-!
# Bregman Divergence Bounds, Local Operator Bounds, and Operator Extrapolation Telescope

Quadratic lower bounds and three-point proximal optimality inequalities for the Bregman divergence,
trajectory feasibility, uniform local operator bounds, one-step primal displacement bounds, and
the deterministic operator extrapolation telescoping inequality for `arXiv:2205.07003`.

## Main declarations

- Lemma 2: `bregmanDiv_ge_half_norm_sq`, `jointBregmanDiv_ge_half_norm_sq`,
  `bregman_optimality_step_le`.
- Trajectory feasibility & displacement bounds: `algTrajectory_mem_jointStrategySet`,
  `norm_localAggOperator_le_gradBound`, `gradNoise`, `gradNoise_def`, `gradNoise_apply`,
  `norm_x_sub_x_succ_le`.
- Lemma 3: `consensusError`, `consensusError_def`, `consensusError_nonneg`,
  `consensusError_le`, `deterministic_oe_telescope`.

## Source correspondence

- `Automatica_OE_AggregativeGame_0301.tex` (`arXiv:2205.07003v1`):
  - Section 3.1 (`Automatica_OE_AggregativeGame_0301.tex:458`, Eq. (11)): `gradNoise`.
  - Section 3.2 (`Automatica_OE_AggregativeGame_0301.tex:504`, Eq. (18)): `consensusError`.
  - Section 4.1 (`Automatica_OE_AggregativeGame_0301.tex:589-635`, Lemma 2, Eqs. (24)--(26),
    (30)): `bregmanDiv_ge_half_norm_sq`, `jointBregmanDiv_ge_half_norm_sq`,
    `bregman_optimality_step_le`, `deterministic_oe_telescope`.
  - Section 4.3 (`Automatica_OE_AggregativeGame_0301.tex:929,956`):
    `algTrajectory_mem_jointStrategySet`, `norm_localAggOperator_le_gradBound`,
    `norm_x_sub_x_succ_le`.
  - Section 4.4 (`Automatica_OE_AggregativeGame_0301.tex:968`): `consensusError_nonneg`,
    `consensusError_le`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2205_07003

/-! ### 1. Lemma 2: Bregman Divergence Quadratic Lower Bounds and Optimality Step -/

section BregmanBounds

/-- Quadratic lower bound $D(x_i, y_i) \ge \frac{1}{2} \|x_i - y_i\|^2$ for a $1$-strongly
convex differentiable regularizer $h$ (`Automatica_OE_AggregativeGame_0301.tex:592`, Eq. (24)). -/
theorem bregmanDiv_ge_half_norm_sq {m : ℕ} {h : StrategySpace m → ℝ}
    (hh_sc : StrongConvexOn Set.univ 1 h) (hh_diff : ContDiff ℝ 1 h)
    (xi yi : StrategySpace m) :
    (1 / 2 : ℝ) * ‖xi - yi‖ ^ 2 ≤ bregmanDiv h xi yi := by
  have h1 := Optimization.bregmanDivergence_ge_half_mul_norm_sq hh_sc (Set.mem_univ yi)
    (Set.mem_univ xi) ((hh_diff.differentiable one_ne_zero).differentiableAt)
  rw [norm_sub_rev yi xi] at h1
  rw [bregmanDiv_def]
  exact h1

/-- Joint quadratic lower bound $\widehat{D}(\mathbf{x}, \mathbf{y}) \ge
\frac{1}{2} \|\mathbf{x} - \mathbf{y}\|^2$
(`Automatica_OE_AggregativeGame_0301.tex:604`, Eq. (26)). -/
theorem jointBregmanDiv_ge_half_norm_sq {N m : ℕ} {h : StrategySpace m → ℝ}
    (hh_sc : StrongConvexOn Set.univ 1 h) (hh_diff : ContDiff ℝ 1 h)
    (x y : JointStrategy N m) :
    (1 / 2 : ℝ) * ‖x - y‖ ^ 2 ≤ jointBregmanDiv h x y := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, jointBregmanDiv_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact bregmanDiv_ge_half_norm_sq hh_sc hh_diff (x i) (y i)

/-- Three-point optimality inequality (`Automatica_OE_AggregativeGame_0301.tex:594`, Eq. (25))
for the mirror-descent strategy update (Eq. (9)): for every $x_i \in X_i$,
$\alpha \langle (1 + \lambda) q_i - \lambda q_{i,\mathrm{prev}}, x_{i,\mathrm{next}} - x_i \rangle
+ D(x_{i,\mathrm{curr}}, x_{i,\mathrm{next}}) \le
D(x_{i,\mathrm{curr}}, x_i) - D(x_{i,\mathrm{next}}, x_i)$. -/
theorem bregman_optimality_step_le {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    (hgame : IsValidPayoffGame X f) (hh_sc : StrongConvexOn Set.univ 1 h)
    (hh_diff : ContDiff ℝ 1 h) {α lam : ℝ} (hα : 0 < α)
    (qCurr qPrev : Fin N → StrategySpace m) (xCurr : JointStrategy N m)
    (i : Fin N) {xi : StrategySpace m} (hxi : xi ∈ X i) :
    α * inner ℝ ((1 + lam) • qCurr i - lam • qPrev i)
        (algStrategyUpdate X h α lam qCurr qPrev xCurr i - xi) +
      bregmanDiv h (xCurr i) (algStrategyUpdate X h α lam qCurr qPrev xCurr i) ≤
      bregmanDiv h (xCurr i) xi -
        bregmanDiv h (algStrategyUpdate X h α lam qCurr qPrev xCurr i) xi := by
  set v := innerSL ℝ ((1 + lam) • qCurr i - lam • qPrev i)
  set xNext := Optimization.bregmanProx (X i) h v α⁻¹ (xCurr i)
  have hconv : ConvexOn ℝ (X i) h :=
    (strongConvexOn_zero.mp (hh_sc.mono zero_le_one)).subset (Set.subset_univ _)
      (hgame.convex_set i)
  have hcont : ContinuousOn h (X i) := hh_diff.continuous.continuousOn
  have hxNext : xNext ∈ X i :=
    Optimization.bregmanProx_mem v α⁻¹ (xCurr i) (hgame.compact i) (hgame.nonempty i) hcont
  have hmin : IsMinOn (Optimization.bregmanProxObj h v α⁻¹ (xCurr i)) (X i) xNext :=
    Optimization.isMinOn_bregmanProx v α⁻¹ (xCurr i) (hgame.compact i) (hgame.nonempty i) hcont
  have hdiff_xNext : DifferentiableAt ℝ h xNext :=
    (hh_diff.differentiable one_ne_zero).differentiableAt
  have h3 := Optimization.bregman_three_point_prox_le hconv (inv_nonneg.mpr hα.le) hxNext hxi
    hmin hdiff_xNext
  have hv : v (xNext - xi) = inner ℝ ((1 + lam) • qCurr i - lam • qPrev i) (xNext - xi) :=
    innerSL_apply_apply ℝ _ _
  rw [hv, ← bregmanDiv_def, ← bregmanDiv_def, ← bregmanDiv_def] at h3
  have hmul := mul_le_mul_of_nonneg_left h3 hα.le
  rw [mul_inv_cancel_left₀ hα.ne'] at hmul
  rw [algStrategyUpdate_apply]
  change α * inner ℝ ((1 + lam) • qCurr i - lam • qPrev i) (xNext - xi) +
      bregmanDiv h (xCurr i) xNext ≤
    bregmanDiv h (xCurr i) xi - bregmanDiv h xNext xi
  linarith

end BregmanBounds

/-! ### 2. Trajectory Feasibility, Local Operator Bound, and One-Step Displacement -/

section TrajectoryAndDisplacement

/-- Every iterate $\mathbf{x}_k$ ($k \ge 0$) generated by `AlgTrajectory` lies in the joint
strategy set $X = \prod_{i=1}^N X_i$. -/
theorem algTrajectory_mem_jointStrategySet {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {qSample : ℕ → Fin N → StrategySpace m} {x : ℕ → JointStrategy N m}
    {v vHat : ℕ → Fin N → StrategySpace m}
    (halg : AlgTrajectory X h W α lam qSample x v vHat)
    (hgame : IsValidPayoffGame X f) (hh_diff : ContDiff ℝ 1 h) (k : ℕ) :
    x k ∈ jointStrategySet X := by
  cases k with
  | zero =>
    rw [halg.init_x]
    exact halg.init_mem
  | succ k =>
    cases k with
    | zero => exact halg.init_mem
    | succ k =>
      rw [halg.strategy_step (k + 1) (Nat.succ_pos k), mem_jointStrategySet]
      intro i
      rw [algStrategyUpdate_apply]
      exact Optimization.bregmanProx_mem _ _ _ (hgame.compact i) (hgame.nonempty i)
        hh_diff.continuous.continuousOn

private lemma bddAbove_norm_pseudoGradComponent {N m : ℕ}
    {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ}
    {L : ℝ} {Lf : Fin N → ℝ} {R : ℝ}
    (hgame : IsValidPayoffGame X f) (hlip : IsLipschitzGame X f L Lf R) (i : Fin N) :
    BddAbove ((fun x ↦ ‖pseudoGradComponent f x i‖) '' jointStrategySet X) := by
  let x₀ : JointStrategy N m := WithLp.toLp 2 (fun j ↦ (hgame.nonempty j).some)
  have hx₀ : x₀ ∈ jointStrategySet X :=
    mem_jointStrategySet.mpr fun j ↦ (hgame.nonempty j).some_mem
  let B₀ : ℝ := ‖pseudoGrad f x₀‖ +
    L * Real.sqrt (∑ j : Fin N, (2 * playerBound (X j)) ^ 2)
  refine ⟨B₀, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hcomp_le : ‖pseudoGradComponent f y i‖ ≤ ‖pseudoGrad f y‖ := by
    rw [← pseudoGrad_apply]
    exact PiLp.norm_apply_le (pseudoGrad f y) i
  have hpg_le : ‖pseudoGrad f y‖ ≤ ‖pseudoGrad f x₀‖ + L * ‖y - x₀‖ := by
    calc ‖pseudoGrad f y‖
        = ‖pseudoGrad f x₀ + (pseudoGrad f y - pseudoGrad f x₀)‖ := by abel_nf
      _ ≤ ‖pseudoGrad f x₀‖ + ‖pseudoGrad f y - pseudoGrad f x₀‖ := norm_add_le _ _
      _ ≤ ‖pseudoGrad f x₀‖ + L * ‖y - x₀‖ := by
          linarith [hlip.pseudoGrad_lipschitz y hy x₀ hx₀]
  have hdiff_le : ‖y - x₀‖ ≤ Real.sqrt (∑ j : Fin N, (2 * playerBound (X j)) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (y - x₀))]
    refine Real.sqrt_le_sqrt ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj1 : ‖y j‖ ≤ playerBound (X j) :=
      norm_le_playerBound (hgame.compact j) (mem_jointStrategySet.mp hy j)
    have hj2 : ‖x₀ j‖ ≤ playerBound (X j) :=
      norm_le_playerBound (hgame.compact j) (mem_jointStrategySet.mp hx₀ j)
    have hj : ‖(y - x₀) j‖ ≤ 2 * playerBound (X j) := by
      calc ‖(y - x₀) j‖ = ‖y j - x₀ j‖ := rfl
        _ ≤ ‖y j‖ + ‖x₀ j‖ := norm_sub_le _ _
        _ ≤ 2 * playerBound (X j) := by linarith
    have hpb_nn : 0 ≤ 2 * playerBound (X j) :=
      mul_nonneg (by norm_num) (playerBound_nonneg (hgame.nonempty j) (hgame.compact j))
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg hpb_nn]; exact hj)
  have hLmul : L * ‖y - x₀‖ ≤ L * Real.sqrt (∑ j : Fin N, (2 * playerBound (X j)) ^ 2) :=
    mul_le_mul_of_nonneg_left hdiff_le hlip.L_nonneg
  dsimp only [B₀]
  linarith

private lemma norm_smul_vHat_sub_strategyAggregate_le {N m : ℕ}
    {x : JointStrategy N m} {vHat : Fin N → StrategySpace m} {Ctilde : ℝ} {i : Fin N}
    (hN : 1 ≤ N) (hcons : ‖(N : ℝ)⁻¹ • strategyAggregate x - vHat i‖ ≤ Ctilde) :
    ‖(N : ℝ) • vHat i - strategyAggregate x‖ ≤ (N : ℝ) * Ctilde := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hvec : (N : ℝ) • vHat i - strategyAggregate x =
      (N : ℝ) • (vHat i - (N : ℝ)⁻¹ • strategyAggregate x) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hN_pos.ne', one_smul]
  rw [hvec, norm_smul, Real.norm_of_nonneg hN_pos.le, norm_sub_rev]
  exact mul_le_mul_of_nonneg_left hcons hN_pos.le

/-- Local operator norm bound $\|F_i(x_i, N \hat{v}_i)\| \le C_i$
(`Automatica_OE_AggregativeGame_0301.tex:929`). -/
theorem norm_localAggOperator_le_gradBound {N m : ℕ}
    {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ}
    {L η : ℝ} {B : ℕ} {Lf : Fin N → ℝ}
    (hgame : IsValidPayoffGame X f)
    (hlip : IsLipschitzGame X f L Lf
      ((N : ℝ) * consensusConstant N η B (totalStrategyBound X) + totalStrategyBound X))
    (hC_nonneg : 0 ≤ consensusConstant N η B (totalStrategyBound X))
    {x : JointStrategy N m} (hx : x ∈ jointStrategySet X)
    {vHat : Fin N → StrategySpace m} {i : Fin N}
    (hcons : ‖(N : ℝ)⁻¹ • strategyAggregate x - vHat i‖ ≤
      consensusConstant N η B (totalStrategyBound X))
    (hN : 1 ≤ N) :
    ‖localAggOperator (f i) (x i) ((N : ℝ) • vHat i)‖ ≤ gradBound X f η B Lf i := by
  set MH := totalStrategyBound X
  set Ctilde := consensusConstant N η B MH
  set R := (N : ℝ) * Ctilde + MH
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hdiff_z : ‖(N : ℝ) • vHat i - strategyAggregate x‖ ≤ (N : ℝ) * Ctilde :=
    norm_smul_vHat_sub_strategyAggregate_le hN hcons
  have hagg_le : ‖strategyAggregate x‖ ≤ MH := norm_strategyAggregate_le hgame hx
  have hz1 : ‖(N : ℝ) • vHat i‖ ≤ R := by
    calc ‖(N : ℝ) • vHat i‖
        = ‖((N : ℝ) • vHat i - strategyAggregate x) + strategyAggregate x‖ := by abel_nf
      _ ≤ ‖(N : ℝ) • vHat i - strategyAggregate x‖ + ‖strategyAggregate x‖ := norm_add_le _ _
      _ ≤ (N : ℝ) * Ctilde + MH := add_le_add hdiff_z hagg_le
  have hz2 : ‖strategyAggregate x‖ ≤ R := by
    have : 0 ≤ (N : ℝ) * Ctilde := mul_nonneg hN_nonneg hC_nonneg
    dsimp only [R]
    linarith
  have hlip_F : ‖localAggOperator (f i) (x i) ((N : ℝ) • vHat i) -
      pseudoGradComponent f x i‖ ≤ (N : ℝ) * Ctilde * Lf i := by
    rw [pseudoGradComponent_def]
    calc ‖localAggOperator (f i) (x i) ((N : ℝ) • vHat i) -
          localAggOperator (f i) (x i) (strategyAggregate x)‖
        ≤ Lf i * ‖(N : ℝ) • vHat i - strategyAggregate x‖ :=
          hlip.localAgg_lipschitz i (x i) (mem_jointStrategySet.mp hx i)
            ((N : ℝ) • vHat i) (strategyAggregate x) hz1 hz2
      _ ≤ Lf i * ((N : ℝ) * Ctilde) :=
          mul_le_mul_of_nonneg_left hdiff_z (hlip.Lf_nonneg i)
      _ = (N : ℝ) * Ctilde * Lf i := by ring
  have hsup_F : ‖pseudoGradComponent f x i‖ ≤
      sSup ((fun y ↦ ‖pseudoGradComponent f y i‖) '' jointStrategySet X) :=
    le_csSup (bddAbove_norm_pseudoGradComponent hgame hlip i) ⟨x, hx, rfl⟩
  calc ‖localAggOperator (f i) (x i) ((N : ℝ) • vHat i)‖
      = ‖(localAggOperator (f i) (x i) ((N : ℝ) • vHat i) - pseudoGradComponent f x i) +
          pseudoGradComponent f x i‖ := by abel_nf
    _ ≤ ‖localAggOperator (f i) (x i) ((N : ℝ) • vHat i) - pseudoGradComponent f x i‖ +
          ‖pseudoGradComponent f x i‖ := norm_add_le _ _
    _ ≤ (N : ℝ) * Ctilde * Lf i +
          sSup ((fun y ↦ ‖pseudoGradComponent f y i‖) '' jointStrategySet X) :=
        add_le_add hlip_F hsup_F
    _ = gradBound X f η B Lf i := (gradBound_def X f η B Lf i).symm

/-- Gradient sampling noise $\bm{\zeta}_k$ (Eq. (11), `Automatica_OE_AggregativeGame_0301.tex:458`)
with coordinates $\zeta_{i,k} = q_{i,k} - F_i(x_{i,k}, N \hat{v}_{i,k+1})$. -/
noncomputable def gradNoise {N m : ℕ}
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (x : ℕ → JointStrategy N m) (vHat : ℕ → Fin N → StrategySpace m)
    (qSample : ℕ → Fin N → StrategySpace m) (k : ℕ) : JointStrategy N m :=
  WithLp.toLp 2 fun i ↦
    qSample k i - localAggOperator (f i) (x k i) ((N : ℝ) • vHat (k + 1) i)

theorem gradNoise_def {N m : ℕ}
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (x : ℕ → JointStrategy N m) (vHat : ℕ → Fin N → StrategySpace m)
    (qSample : ℕ → Fin N → StrategySpace m) (k : ℕ) :
    gradNoise f x vHat qSample k = WithLp.toLp 2 fun i ↦
      qSample k i - localAggOperator (f i) (x k i) ((N : ℝ) • vHat (k + 1) i) := by
  unfold gradNoise
  rfl

@[simp, grind =]
theorem gradNoise_apply {N m : ℕ}
    (f : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (x : ℕ → JointStrategy N m) (vHat : ℕ → Fin N → StrategySpace m)
    (qSample : ℕ → Fin N → StrategySpace m) (k : ℕ) (i : Fin N) :
    gradNoise f x vHat qSample k i =
      qSample k i - localAggOperator (f i) (x k i) ((N : ℝ) • vHat (k + 1) i) := by
  unfold gradNoise
  rfl

/-- One-step primal displacement bound (line 956):
$\|x_{i,k} - x_{i,k+1}\| \le \alpha_k ((1 + 2\lambda_k) C_i + (1 + \lambda_k) \|\zeta_{i,k}\|
+ \lambda_k \|\zeta_{i,k-1}\|)$. -/
theorem norm_x_sub_x_succ_le {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {qSample : ℕ → Fin N → StrategySpace m} {x : ℕ → JointStrategy N m}
    {v vHat : ℕ → Fin N → StrategySpace m} {η : ℝ} {B : ℕ} {Lf : Fin N → ℝ}
    (halg : AlgTrajectory X h W α lam qSample x v vHat)
    (hgame : IsValidPayoffGame X f) (hh_sc : StrongConvexOn Set.univ 1 h)
    (hh_diff : ContDiff ℝ 1 h) {k : ℕ} (hk : 1 ≤ k)
    (hα : 0 < α k) (hlam : 0 ≤ lam k) (i : Fin N)
    (hC_curr : ‖localAggOperator (f i) (x k i) ((N : ℝ) • vHat (k + 1) i)‖ ≤
      gradBound X f η B Lf i)
    (hC_prev : ‖localAggOperator (f i) (x (k - 1) i) ((N : ℝ) • vHat k i)‖ ≤
      gradBound X f η B Lf i) :
    ‖x k i - x (k + 1) i‖ ≤
      α k * ((1 + 2 * lam k) * gradBound X f η B Lf i +
        (1 + lam k) * ‖gradNoise f x vHat qSample k i‖ +
        lam k * ‖gradNoise f x vHat qSample (k - 1) i‖) := by
  set g := (1 + lam k) • qSample k i - lam k • qSample (k - 1) i
  set dualVec := innerSL ℝ g
  have hΦ : StrongConvexOn (X i) 1 h :=
    ⟨hgame.convex_set i, fun x _ y _ a b ha hb hab ↦
      hh_sc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab⟩
  have hcont : ContinuousOn h (X i) := hh_diff.continuous.continuousOn
  have hx_curr : x k i ∈ X i :=
    mem_jointStrategySet.mp (algTrajectory_mem_jointStrategySet halg hgame hh_diff k) i
  have hx_next : x (k + 1) i ∈ X i :=
    mem_jointStrategySet.mp (algTrajectory_mem_jointStrategySet halg hgame hh_diff (k + 1)) i
  have hmin : IsMinOn (Optimization.bregmanProxObj h dualVec (α k)⁻¹ (x k i)) (X i)
      (x (k + 1) i) := by
    rw [halg.strategy_step k hk, algStrategyUpdate_apply]
    exact Optimization.isMinOn_bregmanProx dualVec (α k)⁻¹ (x k i) (hgame.compact i)
      (hgame.nonempty i) hcont
  have hdiff_op := Optimization.norm_sub_le_of_isMinOn_bregmanProxObj hΦ zero_lt_one
    (inv_pos.mpr hα) hx_next hx_curr hmin
    ((hh_diff.differentiable one_ne_zero).differentiableAt)
    ((hh_diff.differentiable one_ne_zero).differentiableAt)
  have hdual_norm : ‖dualVec‖ = ‖g‖ := innerSL_apply_norm ℝ g
  rw [norm_sub_rev, hdual_norm, one_mul, div_inv_eq_mul, mul_comm] at hdiff_op
  set FCurr := localAggOperator (f i) (x k i) ((N : ℝ) • vHat (k + 1) i)
  set FPrev := localAggOperator (f i) (x (k - 1) i) ((N : ℝ) • vHat k i)
  set ζCurr := gradNoise f x vHat qSample k i
  set ζPrev := gradNoise f x vHat qSample (k - 1) i
  have hqCurr : qSample k i = FCurr + ζCurr := by
    simp only [ζCurr, gradNoise_apply, FCurr, add_sub_cancel]
  have hqPrev : qSample (k - 1) i = FPrev + ζPrev := by
    have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
    simp only [ζPrev, gradNoise_apply, FPrev, hk_eq, add_sub_cancel]
  have hg_decomp : g =
      ((1 + lam k) • FCurr + (- lam k) • FPrev) + ((1 + lam k) • ζCurr + (- lam k) • ζPrev) := by
    dsimp only [g]
    rw [hqCurr, hqPrev, smul_add, smul_add, neg_smul, neg_smul]
    abel
  have hg_norm : ‖g‖ ≤
      (1 + 2 * lam k) * gradBound X f η B Lf i +
        (1 + lam k) * ‖ζCurr‖ + lam k * ‖ζPrev‖ := by
    have h1 : ‖(1 + lam k) • FCurr + (- lam k) • FPrev‖ ≤
        (1 + lam k) * ‖FCurr‖ + lam k * ‖FPrev‖ := by
      calc ‖(1 + lam k) • FCurr + (- lam k) • FPrev‖
          ≤ ‖(1 + lam k) • FCurr‖ + ‖(- lam k) • FPrev‖ := norm_add_le _ _
        _ = |1 + lam k| * ‖FCurr‖ + |- lam k| * ‖FPrev‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ = (1 + lam k) * ‖FCurr‖ + lam k * ‖FPrev‖ := by
            rw [abs_of_nonneg (by linarith), abs_neg, abs_of_nonneg hlam]
    have h2 : ‖(1 + lam k) • ζCurr + (- lam k) • ζPrev‖ ≤
        (1 + lam k) * ‖ζCurr‖ + lam k * ‖ζPrev‖ := by
      calc ‖(1 + lam k) • ζCurr + (- lam k) • ζPrev‖
          ≤ ‖(1 + lam k) • ζCurr‖ + ‖(- lam k) • ζPrev‖ := norm_add_le _ _
        _ = |1 + lam k| * ‖ζCurr‖ + |- lam k| * ‖ζPrev‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ = (1 + lam k) * ‖ζCurr‖ + lam k * ‖ζPrev‖ := by
            rw [abs_of_nonneg (by linarith), abs_neg, abs_of_nonneg hlam]
    calc ‖g‖
        ≤ ‖(1 + lam k) • FCurr + (- lam k) • FPrev‖ +
            ‖(1 + lam k) • ζCurr + (- lam k) • ζPrev‖ := by
          rw [hg_decomp]; exact norm_add_le _ _
      _ ≤ ((1 + lam k) * ‖FCurr‖ + lam k * ‖FPrev‖) +
            ((1 + lam k) * ‖ζCurr‖ + lam k * ‖ζPrev‖) := add_le_add h1 h2
      _ ≤ ((1 + lam k) * gradBound X f η B Lf i + lam k * gradBound X f η B Lf i) +
            ((1 + lam k) * ‖ζCurr‖ + lam k * ‖ζPrev‖) := by
          have := mul_le_mul_of_nonneg_left hC_curr (by linarith : 0 ≤ 1 + lam k)
          have := mul_le_mul_of_nonneg_left hC_prev hlam
          linarith
      _ = (1 + 2 * lam k) * gradBound X f η B Lf i +
            (1 + lam k) * ‖ζCurr‖ + lam k * ‖ζPrev‖ := by ring
  exact hdiff_op.trans (mul_le_mul_of_nonneg_left hg_norm hα.le)

end TrajectoryAndDisplacement

/-! ### 3. Lemma 3: Consensus Tracking Error and Deterministic OE Telescoping Bound -/

section Lemma3Telescope

/-- Consensus tracking error term
$\varepsilon_k = 2 \sum_{i=1}^N L_{f_i} M_i (\|N \hat{v}_{i,k+1} - \sigma(\mathbf{x}_k)\| +
\|N \hat{v}_{i,k} - \sigma(\mathbf{x}_{k-1})\|)$ (Eq. (18),
`Automatica_OE_AggregativeGame_0301.tex:504`). -/
noncomputable def consensusError {N m : ℕ} (X : Fin N → Set (StrategySpace m))
    (Lf : Fin N → ℝ) (x : ℕ → JointStrategy N m) (vHat : ℕ → Fin N → StrategySpace m)
    (k : ℕ) : ℝ :=
  2 * ∑ i : Fin N, Lf i * playerBound (X i) *
    (‖(N : ℝ) • vHat (k + 1) i - strategyAggregate (x k)‖ +
      ‖(N : ℝ) • vHat k i - strategyAggregate (x (k - 1))‖)

theorem consensusError_def {N m : ℕ} (X : Fin N → Set (StrategySpace m))
    (Lf : Fin N → ℝ) (x : ℕ → JointStrategy N m) (vHat : ℕ → Fin N → StrategySpace m)
    (k : ℕ) :
    consensusError X Lf x vHat k =
      2 * ∑ i : Fin N, Lf i * playerBound (X i) *
        (‖(N : ℝ) • vHat (k + 1) i - strategyAggregate (x k)‖ +
          ‖(N : ℝ) • vHat k i - strategyAggregate (x (k - 1))‖) := by
  unfold consensusError
  rfl

/-- Nonnegativity of $\varepsilon_k$. -/
theorem consensusError_nonneg {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {L : ℝ} {Lf : Fin N → ℝ} {R : ℝ}
    (hgame : IsValidPayoffGame X f) (hlip : IsLipschitzGame X f L Lf R)
    (x : ℕ → JointStrategy N m) (vHat : ℕ → Fin N → StrategySpace m) (k : ℕ) :
    0 ≤ consensusError X Lf x vHat k := by
  rw [consensusError_def]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ ?_)
  have h1 : 0 ≤ Lf i * playerBound (X i) :=
    mul_nonneg (hlip.Lf_nonneg i) (playerBound_nonneg (hgame.nonempty i) (hgame.compact i))
  exact mul_nonneg h1 (add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Uniform upper bound $\varepsilon_k \le 4 N \tilde{C} \sum_{i=1}^N L_{f_i} M_i$ for $k \ge 1$
(`Automatica_OE_AggregativeGame_0301.tex:968`). -/
theorem consensusError_le {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ}
    {L η : ℝ} {B : ℕ} {Lf : Fin N → ℝ} {R : ℝ}
    (hgame : IsValidPayoffGame X f) (hlip : IsLipschitzGame X f L Lf R)
    {x : ℕ → JointStrategy N m} {vHat : ℕ → Fin N → StrategySpace m}
    {k : ℕ} (hk : 1 ≤ k)
    (hcons : ∀ r i, ‖(N : ℝ) • vHat (r + 1) i - strategyAggregate (x r)‖ ≤
      (N : ℝ) * consensusConstant N η B (totalStrategyBound X)) :
    consensusError X Lf x vHat k ≤
      4 * (N : ℝ) * consensusConstant N η B (totalStrategyBound X) *
        ∑ i : Fin N, Lf i * playerBound (X i) := by
  set Ctilde := consensusConstant N η B (totalStrategyBound X)
  rw [consensusError_def]
  have hsum : ∑ i : Fin N, Lf i * playerBound (X i) *
      (‖(N : ℝ) • vHat (k + 1) i - strategyAggregate (x k)‖ +
        ‖(N : ℝ) • vHat k i - strategyAggregate (x (k - 1))‖) ≤
      (2 * ((N : ℝ) * Ctilde)) * ∑ i : Fin N, Lf i * playerBound (X i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := hcons k i
    have h2 : ‖(N : ℝ) • vHat k i - strategyAggregate (x (k - 1))‖ ≤ (N : ℝ) * Ctilde := by
      have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
      simpa only [hk_eq] using hcons (k - 1) i
    have hcoeff : 0 ≤ Lf i * playerBound (X i) :=
      mul_nonneg (hlip.Lf_nonneg i) (playerBound_nonneg (hgame.nonempty i) (hgame.compact i))
    calc Lf i * playerBound (X i) *
          (‖(N : ℝ) • vHat (k + 1) i - strategyAggregate (x k)‖ +
            ‖(N : ℝ) • vHat k i - strategyAggregate (x (k - 1))‖)
        ≤ Lf i * playerBound (X i) * ((N : ℝ) * Ctilde + (N : ℝ) * Ctilde) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hcoeff
      _ = 2 * ((N : ℝ) * Ctilde) * (Lf i * playerBound (X i)) := by ring
  calc 2 * ∑ i : Fin N, Lf i * playerBound (X i) *
        (‖(N : ℝ) • vHat (k + 1) i - strategyAggregate (x k)‖ +
          ‖(N : ℝ) • vHat k i - strategyAggregate (x (k - 1))‖)
      ≤ 2 * ((2 * ((N : ℝ) * Ctilde)) * ∑ i : Fin N, Lf i * playerBound (X i)) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = 4 * (N : ℝ) * Ctilde * ∑ i : Fin N, Lf i * playerBound (X i) := by ring

private lemma sum_Icc_sub_prev {β : Type*} [AddCommGroup β] (g : ℕ → β) {t : ℕ} (ht : 1 ≤ t) :
    ∑ k ∈ Finset.Icc 1 t, (g (k - 1) - g k) = g 0 - g t := by
  induction t, ht using Nat.le_induction with
  | base =>
    simp
  | succ t ht ih =>
    have hnot : t + 1 ∉ Finset.Icc 1 t := by simp
    have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert hnot, ih, Nat.add_sub_cancel]
    abel

private lemma sum_Icc_shift_sub_one (g : ℕ → ℝ) (hg0 : g 0 = 0) {t : ℕ} (ht : 1 ≤ t) :
    (∑ k ∈ Finset.Icc 1 t, g (k - 1)) + g t = ∑ k ∈ Finset.Icc 1 t, g k := by
  induction t, ht using Nat.le_induction with
  | base =>
    simp [hg0]
  | succ t ht ih =>
    have hnot : t + 1 ∉ Finset.Icc 1 t := by simp
    have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot, Nat.add_sub_cancel]
    linarith

private lemma sum_localAgg_diff_inner_ge {N m : ℕ}
    {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ}
    {L η : ℝ} {B : ℕ} {Lf : Fin N → ℝ}
    (hgame : IsValidPayoffGame X f)
    (hlip : IsLipschitzGame X f L Lf
      ((N : ℝ) * consensusConstant N η B (totalStrategyBound X) + totalStrategyBound X))
    (hC_nonneg : 0 ≤ consensusConstant N η B (totalStrategyBound X))
    {x : ℕ → JointStrategy N m} {vHat : ℕ → Fin N → StrategySpace m}
    (hx : ∀ r, x r ∈ jointStrategySet X)
    (hcons : ∀ r i, ‖(N : ℝ) • vHat (r + 1) i - strategyAggregate (x r)‖ ≤
      (N : ℝ) * consensusConstant N η B (totalStrategyBound X))
    {s : ℕ} (hs : 1 ≤ s) {u w : JointStrategy N m}
    (hu : u ∈ jointStrategySet X) (hw : w ∈ jointStrategySet X) :
    - consensusError X Lf x vHat s - L * ‖x s - x (s - 1)‖ * ‖u - w‖ ≤
      ∑ i : Fin N, inner ℝ
        (localAggOperator (f i) (x s i) ((N : ℝ) • vHat (s + 1) i) -
          localAggOperator (f i) (x (s - 1) i) ((N : ℝ) • vHat s i))
        (u i - w i) := by
  set MH := totalStrategyBound X
  set Ctilde := consensusConstant N η B MH
  set R := (N : ℝ) * Ctilde + MH
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hz_ball : ∀ r i, ‖(N : ℝ) • vHat (r + 1) i‖ ≤ R := by
    intro r i
    calc ‖(N : ℝ) • vHat (r + 1) i‖
        = ‖((N : ℝ) • vHat (r + 1) i - strategyAggregate (x r)) +
            strategyAggregate (x r)‖ := by abel_nf
      _ ≤ ‖(N : ℝ) • vHat (r + 1) i - strategyAggregate (x r)‖ +
            ‖strategyAggregate (x r)‖ := norm_add_le _ _
      _ ≤ (N : ℝ) * Ctilde + MH :=
          add_le_add (hcons r i) (norm_strategyAggregate_le hgame (hx r))
  have hagg_ball : ∀ r, ‖strategyAggregate (x r)‖ ≤ R := by
    intro r
    have : 0 ≤ (N : ℝ) * Ctilde := mul_nonneg hN_nonneg hC_nonneg
    dsimp only [R]
    linarith [norm_strategyAggregate_le hgame (hx r)]
  have hcoord : ∀ i : Fin N,
      - (2 * Lf i * playerBound (X i) *
          (‖(N : ℝ) • vHat (s + 1) i - strategyAggregate (x s)‖ +
            ‖(N : ℝ) • vHat s i - strategyAggregate (x (s - 1))‖)) +
        inner ℝ (pseudoGradComponent f (x s) i - pseudoGradComponent f (x (s - 1)) i)
          (u i - w i) ≤
      inner ℝ
        (localAggOperator (f i) (x s i) ((N : ℝ) • vHat (s + 1) i) -
          localAggOperator (f i) (x (s - 1) i) ((N : ℝ) • vHat s i))
        (u i - w i) := by
    intro i
    set F1 := localAggOperator (f i) (x s i) ((N : ℝ) • vHat (s + 1) i)
    set F2 := localAggOperator (f i) (x (s - 1) i) ((N : ℝ) • vHat s i)
    set φ1 := pseudoGradComponent f (x s) i
    set φ2 := pseudoGradComponent f (x (s - 1)) i
    have hsplit : inner ℝ (F1 - F2) (u i - w i) =
        inner ℝ (F1 - φ1) (u i - w i) + inner ℝ (φ2 - F2) (u i - w i) +
          inner ℝ (φ1 - φ2) (u i - w i) := by
      have : F1 - F2 = (F1 - φ1) + (φ2 - F2) + (φ1 - φ2) := by abel
      rw [this, inner_add_left, inner_add_left]
    have huw : ‖u i - w i‖ ≤ 2 * playerBound (X i) := by
      calc ‖u i - w i‖ ≤ ‖u i‖ + ‖w i‖ := norm_sub_le _ _
        _ ≤ playerBound (X i) + playerBound (X i) :=
            add_le_add (norm_le_playerBound (hgame.compact i) (mem_jointStrategySet.mp hu i))
              (norm_le_playerBound (hgame.compact i) (mem_jointStrategySet.mp hw i))
        _ = 2 * playerBound (X i) := by ring
    have hb1 : ‖F1 - φ1‖ * ‖u i - w i‖ ≤
        2 * Lf i * playerBound (X i) *
          ‖(N : ℝ) • vHat (s + 1) i - strategyAggregate (x s)‖ := by
      have hlip1 : ‖F1 - φ1‖ ≤ Lf i * ‖(N : ℝ) • vHat (s + 1) i - strategyAggregate (x s)‖ := by
        dsimp only [F1, φ1]
        rw [pseudoGradComponent_def]
        exact hlip.localAgg_lipschitz i (x s i) (mem_jointStrategySet.mp (hx s) i)
          ((N : ℝ) • vHat (s + 1) i) (strategyAggregate (x s)) (hz_ball s i) (hagg_ball s)
      calc ‖F1 - φ1‖ * ‖u i - w i‖
          ≤ (Lf i * ‖(N : ℝ) • vHat (s + 1) i - strategyAggregate (x s)‖) *
              (2 * playerBound (X i)) :=
            mul_le_mul hlip1 huw (norm_nonneg _)
              (mul_nonneg (hlip.Lf_nonneg i) (norm_nonneg _))
        _ = 2 * Lf i * playerBound (X i) *
              ‖(N : ℝ) • vHat (s + 1) i - strategyAggregate (x s)‖ := by ring
    have hb2 : ‖φ2 - F2‖ * ‖u i - w i‖ ≤
        2 * Lf i * playerBound (X i) *
          ‖(N : ℝ) • vHat s i - strategyAggregate (x (s - 1))‖ := by
      have hs_eq : (s - 1) + 1 = s := Nat.sub_add_cancel hs
      have hlip2 : ‖φ2 - F2‖ ≤ Lf i * ‖(N : ℝ) • vHat s i - strategyAggregate (x (s - 1))‖ := by
        rw [norm_sub_rev]
        dsimp only [F2, φ2]
        rw [pseudoGradComponent_def]
        have h := hlip.localAgg_lipschitz i (x (s - 1) i) (mem_jointStrategySet.mp (hx (s - 1)) i)
          ((N : ℝ) • vHat ((s - 1) + 1) i) (strategyAggregate (x (s - 1)))
          (hz_ball (s - 1) i) (hagg_ball (s - 1))
        simpa only [hs_eq] using h
      calc ‖φ2 - F2‖ * ‖u i - w i‖
          ≤ (Lf i * ‖(N : ℝ) • vHat s i - strategyAggregate (x (s - 1))‖) *
              (2 * playerBound (X i)) :=
            mul_le_mul hlip2 huw (norm_nonneg _)
              (mul_nonneg (hlip.Lf_nonneg i) (norm_nonneg _))
        _ = 2 * Lf i * playerBound (X i) *
              ‖(N : ℝ) • vHat s i - strategyAggregate (x (s - 1))‖ := by ring
    have hi1 : - (‖F1 - φ1‖ * ‖u i - w i‖) ≤ inner ℝ (F1 - φ1) (u i - w i) :=
      neg_le_of_abs_le (abs_real_inner_le_norm _ _)
    have hi2 : - (‖φ2 - F2‖ * ‖u i - w i‖) ≤ inner ℝ (φ2 - F2) (u i - w i) :=
      neg_le_of_abs_le (abs_real_inner_le_norm _ _)
    rw [hsplit]
    linarith
  have hsum_coord := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hcoord i
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum_coord
  have herr_eq : - ∑ i : Fin N, 2 * Lf i * playerBound (X i) *
      (‖(N : ℝ) • vHat (s + 1) i - strategyAggregate (x s)‖ +
        ‖(N : ℝ) • vHat s i - strategyAggregate (x (s - 1))‖) =
      - consensusError X Lf x vHat s := by
    rw [consensusError_def]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hpg_inner : ∑ i : Fin N,
      inner ℝ (pseudoGradComponent f (x s) i - pseudoGradComponent f (x (s - 1)) i) (u i - w i) =
      inner ℝ (pseudoGrad f (x s) - pseudoGrad f (x (s - 1))) (u - w) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.sub_apply, pseudoGrad_apply]
  have hpg_ge : - L * ‖x s - x (s - 1)‖ * ‖u - w‖ ≤
      inner ℝ (pseudoGrad f (x s) - pseudoGrad f (x (s - 1))) (u - w) := by
    have hcs : - (‖pseudoGrad f (x s) - pseudoGrad f (x (s - 1))‖ * ‖u - w‖) ≤
        inner ℝ (pseudoGrad f (x s) - pseudoGrad f (x (s - 1))) (u - w) :=
      neg_le_of_abs_le (abs_real_inner_le_norm _ _)
    have hlip_pg := mul_le_mul_of_nonneg_right
      (hlip.pseudoGrad_lipschitz (x s) (hx s) (x (s - 1)) (hx (s - 1))) (norm_nonneg (u - w))
    linarith
  rw [herr_eq, hpg_inner] at hsum_coord
  linarith

private lemma young_noise_step {θ α lam D Z : ℝ} (hθ : 0 < θ) :
    - 2 * θ * α ^ 2 * lam ^ 2 * D ^ 2 ≤ - (θ * α * lam) * D * Z + (θ / 8) * Z ^ 2 := by
  have hsq : 0 ≤ (θ / 8) * (Z - 4 * α * lam * D) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith [show (θ / 8) * (Z - 4 * α * lam * D) ^ 2 =
    - (θ * α * lam) * D * Z + (θ / 8) * Z ^ 2 + 2 * θ * α ^ 2 * lam ^ 2 * D ^ 2 by ring]

private lemma young_lipschitz_step {θ α lam L A B : ℝ} (hθ : 0 < θ) {θPrev : ℝ}
    (hrela : 16 * α ^ 2 * lam ^ 2 * L ^ 2 * θ ≤ θPrev) :
    0 ≤ - θ * α * lam * L * A * B + (θ / 8) * B ^ 2 + (θPrev / 8) * A ^ 2 := by
  have hsq : 0 ≤ (θ / 8) * (B - 4 * α * lam * L * A) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
  nlinarith [show (θ / 8) * (B - 4 * α * lam * L * A) ^ 2 =
    - θ * α * lam * L * A * B + (θ / 8) * B ^ 2 +
      (16 * α ^ 2 * lam ^ 2 * L ^ 2 * θ / 8) * A ^ 2 by ring]

/-- Deterministic operator extrapolation telescoping inequality (Lemma 3):
for any $t \ge 1$ and $\mathbf{x}^* \in X$,
$$\sum_{k=1}^t \theta_k \Big(\alpha_k \sum_{i=1}^N \langle q_{i,k+1}, x_{i,k+1} - x_i^* \rangle +
\widehat{D}(\mathbf{x}_{k+1}, \mathbf{x}^*) +
\frac{1}{4} \widehat{D}(\mathbf{x}_k, \mathbf{x}_{k+1})\Big)
- 2 \alpha_t^2 \theta_t L^2 \|\mathbf{x}_{t+1} - \mathbf{x}^*\|^2
- \alpha_t \theta_t \langle \bm{\zeta}_{t+1} - \bm{\zeta}_t, \mathbf{x}_{t+1} - \mathbf{x}^* \rangle
\le \sum_{k=1}^t \theta_k \widehat{D}(\mathbf{x}_k, \mathbf{x}^*) +
\sum_{k=1}^t \theta_k \alpha_k \lambda_k \varepsilon_k +
2 \sum_{k=1}^t \theta_k \alpha_k^2 \lambda_k^2 \|\bm{\zeta}_k - \bm{\zeta}_{k-1}\|^2 +
\alpha_t \theta_t \varepsilon_{t+1}.$$ -/
theorem deterministic_oe_telescope {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {qSample : ℕ → Fin N → StrategySpace m} {x : ℕ → JointStrategy N m}
    {v vHat : ℕ → Fin N → StrategySpace m} {L η : ℝ} {B : ℕ} {Lf : Fin N → ℝ}
    (halg : AlgTrajectory X h W α lam qSample x v vHat)
    (hgame : IsValidPayoffGame X f)
    (hlip : IsLipschitzGame X f L Lf
      ((N : ℝ) * consensusConstant N η B (totalStrategyBound X) + totalStrategyBound X))
    (hh_sc : StrongConvexOn Set.univ 1 h) (hh_diff : ContDiff ℝ 1 h)
    (hC_nonneg : 0 ≤ consensusConstant N η B (totalStrategyBound X))
    (hcons : ∀ r i, ‖(N : ℝ) • vHat (r + 1) i - strategyAggregate (x r)‖ ≤
      (N : ℝ) * consensusConstant N η B (totalStrategyBound X))
    {t : ℕ} (ht : 1 ≤ t) {xStar : JointStrategy N m} (hxStar : xStar ∈ jointStrategySet X)
    {θ : ℕ → ℝ} (hθ0 : θ 0 = 0)
    (hθ_pos : ∀ k ≥ 1, 0 < θ k) (hα_pos : ∀ k ≥ 1, 0 < α k) (hlam_nonneg : ∀ k ≥ 1, 0 ≤ lam k)
    (hrela1 : ∀ k ≥ 1, θ (k + 1) * α (k + 1) * lam (k + 1) = θ k * α k)
    (hrela2 : ∀ k ≥ 2, 16 * α k ^ 2 * lam k ^ 2 * L ^ 2 * θ k ≤ θ (k - 1)) :
    (∑ k ∈ Finset.Icc 1 t, θ k *
      (α k * ∑ i : Fin N, inner ℝ (qSample (k + 1) i) (x (k + 1) i - xStar i) +
        jointBregmanDiv h (x (k + 1)) xStar +
        (1 / 4 : ℝ) * jointBregmanDiv h (x k) (x (k + 1)))) -
      2 * α t ^ 2 * θ t * L ^ 2 * ‖x (t + 1) - xStar‖ ^ 2 -
      α t * θ t * inner ℝ (gradNoise f x vHat qSample (t + 1) -
        gradNoise f x vHat qSample t) (x (t + 1) - xStar) ≤
    (∑ k ∈ Finset.Icc 1 t, θ k * jointBregmanDiv h (x k) xStar) +
      (∑ k ∈ Finset.Icc 1 t, θ k * α k * lam k * consensusError X Lf x vHat k) +
      2 * ∑ k ∈ Finset.Icc 1 t, θ k * α k ^ 2 * lam k ^ 2 *
        ‖gradNoise f x vHat qSample k - gradNoise f x vHat qSample (k - 1)‖ ^ 2 +
      α t * θ t * consensusError X Lf x vHat (t + 1) := by
  have hx_mem : ∀ r, x r ∈ jointStrategySet X :=
    algTrajectory_mem_jointStrategySet halg hgame hh_diff
  let Δq : ℕ → Fin N → StrategySpace m := fun k i ↦ qSample k i - qSample (k - 1) i
  -- Step 1: Per-step weighted Bregman descent inequality (Eq. (31)).
  have hstep : ∀ k ∈ Finset.Icc 1 t,
      θ k * α k * ∑ i : Fin N, inner ℝ (qSample (k + 1) i) (x (k + 1) i - xStar i) +
      θ k * jointBregmanDiv h (x (k + 1)) xStar +
      θ k * jointBregmanDiv h (x k) (x (k + 1)) +
      (θ k * α k * lam k * ∑ i : Fin N, inner ℝ (Δq k i) (x k i - xStar i) -
        θ k * α k * ∑ i : Fin N, inner ℝ (Δq (k + 1) i) (x (k + 1) i - xStar i)) +
      θ k * α k * lam k * ∑ i : Fin N, inner ℝ (Δq k i) (x (k + 1) i - x k i) ≤
      θ k * jointBregmanDiv h (x k) xStar := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hcoord_le : ∀ i : Fin N,
        α k * inner ℝ (qSample (k + 1) i) (x (k + 1) i - xStar i) +
        bregmanDiv h (x (k + 1) i) (xStar i) +
        bregmanDiv h (x k i) (x (k + 1) i) +
        (α k * lam k * inner ℝ (Δq k i) (x k i - xStar i) -
          α k * inner ℝ (Δq (k + 1) i) (x (k + 1) i - xStar i)) +
        α k * lam k * inner ℝ (Δq k i) (x (k + 1) i - x k i) ≤
        bregmanDiv h (x k i) (xStar i) := by
      intro i
      have hopt := bregman_optimality_step_le hgame hh_sc hh_diff (lam := lam k) (hα_pos k hk1)
        (qSample k) (qSample (k - 1)) (x k) i (mem_jointStrategySet.mp hxStar i)
      rw [← halg.strategy_step k hk1] at hopt
      have hlin : inner ℝ ((1 + lam k) • qSample k i - lam k • qSample (k - 1) i)
          (x (k + 1) i - xStar i) =
          inner ℝ (qSample (k + 1) i) (x (k + 1) i - xStar i) -
            inner ℝ (Δq (k + 1) i) (x (k + 1) i - xStar i) +
            lam k * inner ℝ (Δq k i) (x k i - xStar i) +
            lam k * inner ℝ (Δq k i) (x (k + 1) i - x k i) := by
        have hq_id : (1 + lam k) • qSample k i - lam k • qSample (k - 1) i =
            qSample (k + 1) i - Δq (k + 1) i + lam k • Δq k i := by
          dsimp only [Δq]
          rw [add_smul, one_smul, smul_sub]
          abel_nf
          rw [add_comm, add_assoc]
        have hx_id : x (k + 1) i - xStar i = (x k i - xStar i) + (x (k + 1) i - x k i) := by abel
        rw [hq_id, inner_add_left, inner_sub_left, inner_smul_left]
        simp only [RCLike.conj_to_real]
        have hlast : inner ℝ (Δq k i) (x (k + 1) i - xStar i) =
            inner ℝ (Δq k i) (x k i - xStar i) + inner ℝ (Δq k i) (x (k + 1) i - x k i) := by
          rw [hx_id, inner_add_right]
        rw [hlast]
        ring
      rw [hlin] at hopt
      linarith
    have hsum_i := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hcoord_le i
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← jointBregmanDiv_def] at hsum_i
    have hmul := mul_le_mul_of_nonneg_left hsum_i (hθ_pos k hk1).le
    linarith
  have hsum_step := Finset.sum_le_sum hstep
  simp only [Finset.sum_add_distrib] at hsum_step
  -- Step 2: Telescope the extrapolated inner-product boundary terms (Eq. (33)).
  let Bnd : ℕ → ℝ := fun k ↦
    θ k * α k * ∑ i : Fin N, inner ℝ (Δq (k + 1) i) (x (k + 1) i - xStar i)
  have hBnd0 : Bnd 0 = 0 := by simp [Bnd, hθ0]
  have htele_sum : ∑ k ∈ Finset.Icc 1 t,
      (θ k * α k * lam k * ∑ i : Fin N, inner ℝ (Δq k i) (x k i - xStar i) -
        θ k * α k * ∑ i : Fin N, inner ℝ (Δq (k + 1) i) (x (k + 1) i - xStar i)) =
      - (θ t * α t * ∑ i : Fin N, inner ℝ (Δq (t + 1) i) (x (t + 1) i - xStar i)) := by
    have hcongr : ∑ k ∈ Finset.Icc 1 t,
        (θ k * α k * lam k * ∑ i : Fin N, inner ℝ (Δq k i) (x k i - xStar i) -
          θ k * α k * ∑ i : Fin N, inner ℝ (Δq (k + 1) i) (x (k + 1) i - xStar i)) =
        ∑ k ∈ Finset.Icc 1 t, (Bnd (k - 1) - Bnd k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      congr 1
      rcases Nat.eq_or_lt_of_le hk1 with rfl | hgt
      · have hq0 : ∀ i : Fin N, Δq 1 i = 0 := fun i ↦ by
          dsimp only [Δq]
          exact sub_eq_zero.mpr (congrFun halg.init_q.symm i)
        simp [Bnd, hθ0, hq0]
      · have hm1 : 1 ≤ k - 1 := by omega
        have hm_eq : (k - 1) + 1 = k := by omega
        have hrel := hrela1 (k - 1) hm1
        rw [hm_eq] at hrel
        dsimp only [Bnd]
        rw [hm_eq, hrel]
    rw [hcongr, sum_Icc_sub_prev Bnd ht, hBnd0, zero_sub]
  -- Step 3: Split \widehat{D}(x_k, x_{k+1}) into 1/4 + 3/8 ||x_{k+1} - x_k||^2.
  have hD_split : (1 / 4 : ℝ) * (∑ k ∈ Finset.Icc 1 t, θ k * jointBregmanDiv h (x k) (x (k + 1))) +
      (∑ k ∈ Finset.Icc 1 t, (θ k / 8) * ‖x (k + 1) - x k‖ ^ 2) +
      (∑ k ∈ Finset.Icc 1 t, (θ k / 8) * ‖x (k + 1) - x k‖ ^ 2) +
      ((∑ k ∈ Finset.Icc 1 t, (θ (k - 1) / 8) * ‖x (k - 1) - x k‖ ^ 2) +
        (θ t / 8) * ‖x (t + 1) - x t‖ ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 t, θ k * jointBregmanDiv h (x k) (x (k + 1)) := by
    let gNorm : ℕ → ℝ := fun k ↦ (θ k / 8) * ‖x (k + 1) - x k‖ ^ 2
    have hg0 : gNorm 0 = 0 := by simp [gNorm, hθ0]
    have hshift : (∑ k ∈ Finset.Icc 1 t, (θ (k - 1) / 8) * ‖x (k - 1) - x k‖ ^ 2) +
        (θ t / 8) * ‖x (t + 1) - x t‖ ^ 2 = ∑ k ∈ Finset.Icc 1 t, gNorm k := by
      have hprev_eq : ∑ k ∈ Finset.Icc 1 t, (θ (k - 1) / 8) * ‖x (k - 1) - x k‖ ^ 2 =
          ∑ k ∈ Finset.Icc 1 t, gNorm (k - 1) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hsucc : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
        dsimp only [gNorm]
        rw [hsucc, norm_sub_rev]
      rw [hprev_eq]
      exact sum_Icc_shift_sub_one gNorm hg0 ht
    rw [hshift]
    have h38 : 3 * ∑ k ∈ Finset.Icc 1 t, gNorm k ≤
        (3 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 t, θ k * jointBregmanDiv h (x k) (x (k + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hquad := jointBregmanDiv_ge_half_norm_sq hh_sc hh_diff (x k) (x (k + 1))
      rw [norm_sub_rev] at hquad
      have hmul := mul_le_mul_of_nonneg_left hquad (hθ_pos k hk1).le
      dsimp only [gNorm]
      linarith
    have hg_eq : ∑ k ∈ Finset.Icc 1 t, (θ k / 8) * ‖x (k + 1) - x k‖ ^ 2 =
        ∑ k ∈ Finset.Icc 1 t, gNorm k := rfl
    rw [hg_eq]
    linarith
  -- Step 4: Lower bound Q_t (Eq. (38)).
  set ζ := gradNoise f x vHat qSample
  have hQ_bound : (1 / 4 : ℝ) * (∑ k ∈ Finset.Icc 1 t, θ k * jointBregmanDiv h (x k) (x (k + 1))) -
      2 * (∑ k ∈ Finset.Icc 1 t, θ k * α k ^ 2 * lam k ^ 2 * ‖ζ k - ζ (k - 1)‖ ^ 2) +
      (θ t / 8) * ‖x (t + 1) - x t‖ ^ 2 -
      ∑ k ∈ Finset.Icc 1 t, θ k * α k * lam k * consensusError X Lf x vHat k ≤
      (1 / 4 : ℝ) * (∑ k ∈ Finset.Icc 1 t, θ k * jointBregmanDiv h (x k) (x (k + 1))) +
      (∑ k ∈ Finset.Icc 1 t, (θ k / 8) * ‖x (k + 1) - x k‖ ^ 2) +
      (∑ k ∈ Finset.Icc 1 t, (θ k / 8) * ‖x (k + 1) - x k‖ ^ 2) +
      ((∑ k ∈ Finset.Icc 1 t, (θ (k - 1) / 8) * ‖x (k - 1) - x k‖ ^ 2) +
        (θ t / 8) * ‖x (t + 1) - x t‖ ^ 2) +
      ∑ k ∈ Finset.Icc 1 t, θ k * α k * lam k *
        ∑ i : Fin N, inner ℝ (Δq k i) (x (k + 1) i - x k i) := by
    have hterm_k : ∀ k ∈ Finset.Icc 1 t,
        - 2 * θ k * α k ^ 2 * lam k ^ 2 * ‖ζ k - ζ (k - 1)‖ ^ 2 -
          θ k * α k * lam k * consensusError X Lf x vHat k ≤
        (θ k / 8) * ‖x (k + 1) - x k‖ ^ 2 +
          ((θ k / 8) * ‖x (k + 1) - x k‖ ^ 2 + (θ (k - 1) / 8) * ‖x (k - 1) - x k‖ ^ 2) +
          θ k * α k * lam k * ∑ i : Fin N, inner ℝ (Δq k i) (x (k + 1) i - x k i) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hc_nn : 0 ≤ θ k * α k * lam k :=
        mul_nonneg (mul_nonneg (hθ_pos k hk1).le (hα_pos k hk1).le) (hlam_nonneg k hk1)
      have hdecomp_q : ∑ i : Fin N, inner ℝ (Δq k i) (x (k + 1) i - x k i) =
          inner ℝ (ζ k - ζ (k - 1)) (x (k + 1) - x k) +
          ∑ i : Fin N, inner ℝ
            (localAggOperator (f i) (x k i) ((N : ℝ) • vHat (k + 1) i) -
              localAggOperator (f i) (x (k - 1) i) ((N : ℝ) • vHat k i))
            (x (k + 1) i - x k i) := by
        have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
        rw [PiLp.inner_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [PiLp.sub_apply, ζ, gradNoise_apply, Δq, hk_eq]
        have hvec : qSample k i - qSample (k - 1) i =
            (qSample k i - localAggOperator (f i) (x k i) ((N : ℝ) • vHat (k + 1) i) -
              (qSample (k - 1) i - localAggOperator (f i) (x (k - 1) i) ((N : ℝ) • vHat k i))) +
            (localAggOperator (f i) (x k i) ((N : ℝ) • vHat (k + 1) i) -
              localAggOperator (f i) (x (k - 1) i) ((N : ℝ) • vHat k i)) := by abel
        rw [hvec, inner_add_left]
      have hζ_cs : - (‖ζ k - ζ (k - 1)‖ * ‖x (k + 1) - x k‖) ≤
          inner ℝ (ζ k - ζ (k - 1)) (x (k + 1) - x k) :=
        neg_le_of_abs_le (abs_real_inner_le_norm _ _)
      have hF_le := sum_localAgg_diff_inner_ge hgame hlip hC_nonneg hx_mem hcons hk1
        (hx_mem (k + 1)) (hx_mem k)
      have hyoung1 := young_noise_step (hθ_pos k hk1) (α := α k) (lam := lam k)
        (D := ‖ζ k - ζ (k - 1)‖) (Z := ‖x (k + 1) - x k‖)
      have hyoung2 : 0 ≤ - θ k * α k * lam k * L * ‖x k - x (k - 1)‖ * ‖x (k + 1) - x k‖ +
          (θ k / 8) * ‖x (k + 1) - x k‖ ^ 2 + (θ (k - 1) / 8) * ‖x (k - 1) - x k‖ ^ 2 := by
        rcases Nat.eq_or_lt_of_le hk1 with rfl | hgt
        · have hx10 : ‖x 1 - x 0‖ = 0 := by rw [halg.init_x, sub_self, norm_zero]
          have hx01 : ‖x 0 - x 1‖ = 0 := by rw [halg.init_x, sub_self, norm_zero]
          simp only [Nat.sub_self, hx10, hx01, mul_zero, zero_mul, zero_add, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
          exact mul_nonneg (by linarith [hθ_pos 1 le_rfl]) (sq_nonneg _)
        · have hk2 : 2 ≤ k := hgt
          have h := young_lipschitz_step (hθ_pos k hk1) (hrela2 k hk2)
            (A := ‖x k - x (k - 1)‖) (B := ‖x (k + 1) - x k‖)
          rwa [norm_sub_rev (x (k - 1)) (x k)]
      have hmul_inner : θ k * α k * lam k *
          (- (‖ζ k - ζ (k - 1)‖ * ‖x (k + 1) - x k‖) +
            (- consensusError X Lf x vHat k - L * ‖x k - x (k - 1)‖ * ‖x (k + 1) - x k‖)) ≤
          θ k * α k * lam k * ∑ i : Fin N, inner ℝ (Δq k i) (x (k + 1) i - x k i) := by
        rw [hdecomp_q]
        exact mul_le_mul_of_nonneg_left (add_le_add hζ_cs hF_le) hc_nn
      linarith
    have hsum_k := Finset.sum_le_sum hterm_k
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, neg_mul,
      Finset.sum_neg_distrib] at hsum_k
    have h2_sum : 2 * ∑ k ∈ Finset.Icc 1 t, θ k * α k ^ 2 * lam k ^ 2 * ‖ζ k - ζ (k - 1)‖ ^ 2 =
        ∑ k ∈ Finset.Icc 1 t, 2 * θ k * α k ^ 2 * lam k ^ 2 * ‖ζ k - ζ (k - 1)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h2_sum]
    linarith
  -- Step 5: Terminal boundary bound at t + 1 (lines 740--763).
  have hterm_t : - 2 * α t ^ 2 * θ t * L ^ 2 * ‖x (t + 1) - xStar‖ ^ 2 -
      α t * θ t * inner ℝ (ζ (t + 1) - ζ t) (x (t + 1) - xStar) -
      α t * θ t * consensusError X Lf x vHat (t + 1) ≤
      (θ t / 8) * ‖x (t + 1) - x t‖ ^ 2 -
      θ t * α t * ∑ i : Fin N, inner ℝ (Δq (t + 1) i) (x (t + 1) i - xStar i) := by
    have ht1 : 1 ≤ t + 1 := Nat.le_add_left 1 t
    have hθt_pos : 0 < θ t := hθ_pos t ht
    have hαt_pos : 0 < α t := hα_pos t ht
    have hdecomp_t : ∑ i : Fin N, inner ℝ (Δq (t + 1) i) (x (t + 1) i - xStar i) =
        inner ℝ (ζ (t + 1) - ζ t) (x (t + 1) - xStar) +
        ∑ i : Fin N, inner ℝ
          (localAggOperator (f i) (x (t + 1) i) ((N : ℝ) • vHat (t + 2) i) -
            localAggOperator (f i) (x t i) ((N : ℝ) • vHat (t + 1) i))
          (x (t + 1) i - xStar i) := by
      rw [PiLp.inner_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.sub_apply, ζ, gradNoise_apply, Δq, Nat.add_sub_cancel]
      have hvec : qSample (t + 1) i - qSample t i =
          (qSample (t + 1) i - localAggOperator (f i) (x (t + 1) i) ((N : ℝ) • vHat (t + 2) i) -
            (qSample t i - localAggOperator (f i) (x t i) ((N : ℝ) • vHat (t + 1) i))) +
          (localAggOperator (f i) (x (t + 1) i) ((N : ℝ) • vHat (t + 2) i) -
            localAggOperator (f i) (x t i) ((N : ℝ) • vHat (t + 1) i)) := by abel
      rw [hvec, inner_add_left]
    have hFt_le : - consensusError X Lf x vHat (t + 1) -
        L * ‖x (t + 1) - x t‖ * ‖x (t + 1) - xStar‖ ≤
        - ∑ i : Fin N, inner ℝ
          (localAggOperator (f i) (x (t + 1) i) ((N : ℝ) • vHat (t + 2) i) -
            localAggOperator (f i) (x t i) ((N : ℝ) • vHat (t + 1) i))
          (x (t + 1) i - xStar i) := by
      have hraw := sum_localAgg_diff_inner_ge hgame hlip hC_nonneg hx_mem hcons ht1
        hxStar (hx_mem (t + 1))
      simp only [Nat.add_sub_cancel] at hraw
      rw [norm_sub_rev xStar (x (t + 1))] at hraw
      have hneg_sum : ∑ i : Fin N, inner ℝ
          (localAggOperator (f i) (x (t + 1) i) ((N : ℝ) • vHat (t + 2) i) -
            localAggOperator (f i) (x t i) ((N : ℝ) • vHat (t + 1) i))
          (xStar i - x (t + 1) i) =
          - ∑ i : Fin N, inner ℝ
            (localAggOperator (f i) (x (t + 1) i) ((N : ℝ) • vHat (t + 2) i) -
              localAggOperator (f i) (x t i) ((N : ℝ) • vHat (t + 1) i))
            (x (t + 1) i - xStar i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← inner_neg_right, neg_sub]
      linarith
    have hsq_t : 0 ≤ (θ t / 8) * (‖x (t + 1) - x t‖ - 4 * α t * L * ‖x (t + 1) - xStar‖) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hyoung_t : - 2 * α t ^ 2 * θ t * L ^ 2 * ‖x (t + 1) - xStar‖ ^ 2 ≤
        (θ t / 8) * ‖x (t + 1) - x t‖ ^ 2 -
        θ t * α t * L * ‖x (t + 1) - x t‖ * ‖x (t + 1) - xStar‖ := by
      linarith [show (θ t / 8) * (‖x (t + 1) - x t‖ - 4 * α t * L * ‖x (t + 1) - xStar‖) ^ 2 =
        (θ t / 8) * ‖x (t + 1) - x t‖ ^ 2 -
          θ t * α t * L * ‖x (t + 1) - x t‖ * ‖x (t + 1) - xStar‖ +
          2 * α t ^ 2 * θ t * L ^ 2 * ‖x (t + 1) - xStar‖ ^ 2 by ring]
    have hmul_t : θ t * α t *
        (- consensusError X Lf x vHat (t + 1) - L * ‖x (t + 1) - x t‖ * ‖x (t + 1) - xStar‖) ≤
        - (θ t * α t * ∑ i : Fin N, inner ℝ
          (localAggOperator (f i) (x (t + 1) i) ((N : ℝ) • vHat (t + 2) i) -
            localAggOperator (f i) (x t i) ((N : ℝ) • vHat (t + 1) i))
          (x (t + 1) i - xStar i)) := by
      have h := mul_le_mul_of_nonneg_left hFt_le (mul_pos hθt_pos hαt_pos).le
      linarith [show θ t * α t * (- ∑ i : Fin N, inner ℝ
          (localAggOperator (f i) (x (t + 1) i) ((N : ℝ) • vHat (t + 2) i) -
            localAggOperator (f i) (x t i) ((N : ℝ) • vHat (t + 1) i))
          (x (t + 1) i - xStar i)) =
        - (θ t * α t * ∑ i : Fin N, inner ℝ
          (localAggOperator (f i) (x (t + 1) i) ((N : ℝ) • vHat (t + 2) i) -
            localAggOperator (f i) (x t i) ((N : ℝ) • vHat (t + 1) i))
          (x (t + 1) i - xStar i)) by ring]
    have hcomm1 : θ t * α t * inner ℝ (ζ (t + 1) - ζ t) (x (t + 1) - xStar) =
        α t * θ t * inner ℝ (ζ (t + 1) - ζ t) (x (t + 1) - xStar) := by ring
    calc - 2 * α t ^ 2 * θ t * L ^ 2 * ‖x (t + 1) - xStar‖ ^ 2 -
          α t * θ t * inner ℝ (ζ (t + 1) - ζ t) (x (t + 1) - xStar) -
          α t * θ t * consensusError X Lf x vHat (t + 1)
        ≤ ((θ t / 8) * ‖x (t + 1) - x t‖ ^ 2 -
            θ t * α t * L * ‖x (t + 1) - x t‖ * ‖x (t + 1) - xStar‖) -
          θ t * α t * inner ℝ (ζ (t + 1) - ζ t) (x (t + 1) - xStar) -
          α t * θ t * consensusError X Lf x vHat (t + 1) := by
          linarith [hyoung_t, hcomm1]
      _ = (θ t / 8) * ‖x (t + 1) - x t‖ ^ 2 -
            θ t * α t * inner ℝ (ζ (t + 1) - ζ t) (x (t + 1) - xStar) +
            θ t * α t * (- consensusError X Lf x vHat (t + 1) -
              L * ‖x (t + 1) - x t‖ * ‖x (t + 1) - xStar‖) := by
          ring
      _ ≤ (θ t / 8) * ‖x (t + 1) - x t‖ ^ 2 -
            θ t * α t * inner ℝ (ζ (t + 1) - ζ t) (x (t + 1) - xStar) -
            θ t * α t * ∑ i : Fin N, inner ℝ
              (localAggOperator (f i) (x (t + 1) i) ((N : ℝ) • vHat (t + 2) i) -
                localAggOperator (f i) (x t i) ((N : ℝ) • vHat (t + 1) i))
              (x (t + 1) i - xStar i) := by
          linarith [hmul_t]
      _ = (θ t / 8) * ‖x (t + 1) - x t‖ ^ 2 -
            θ t * α t * ∑ i : Fin N, inner ℝ (Δq (t + 1) i) (x (t + 1) i - xStar i) := by
          rw [hdecomp_t]
          ring
  -- Step 6: Combine Steps 1--5.
  have hlhs_eq : (∑ k ∈ Finset.Icc 1 t, θ k *
      (α k * ∑ i : Fin N, inner ℝ (qSample (k + 1) i) (x (k + 1) i - xStar i) +
        jointBregmanDiv h (x (k + 1)) xStar +
        (1 / 4 : ℝ) * jointBregmanDiv h (x k) (x (k + 1)))) =
      (∑ k ∈ Finset.Icc 1 t,
        θ k * α k * ∑ i : Fin N, inner ℝ (qSample (k + 1) i) (x (k + 1) i - xStar i)) +
      (∑ k ∈ Finset.Icc 1 t, θ k * jointBregmanDiv h (x (k + 1)) xStar) +
      (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 t, θ k * jointBregmanDiv h (x k) (x (k + 1)) := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlhs_eq]
  linarith

end Lemma3Telescope

end Papers.arxiv_2205_07003
