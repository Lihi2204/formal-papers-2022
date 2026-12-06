module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania Bellavia, Eugenio Fabrizi,
   Benedetta Morini, "Linesearch Newton-CG methods for convex optimization with noise",
   arXiv:2205.06710, https://arxiv.org/abs/2205.06710. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06710.Setting

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Card

/-!
# Finite-Sum Minimization, Subsampling Sample-Size Bounds, and Algorithm 5.1

Formalizes Section 5 of Bellavia, Fabrizi, and Morini (`arXiv:2205.06710`):
- Finite-sum objective `f(x) = (1 / N) ∑_{i=1}^N f_i(x)` (eq. (36)), full-batch
  gradient/Hessian, and subsampled derivative estimators `g_k`, `H_k` (eq. (37));
- Operator-Bernstein sample-size lower bounds `gradSampleSizeBound` (eq. (38)) and
  `hessSampleSizeBound` (eq. (39)), with nonnegativity, monotonicity, and
  full-batch saturation bounds;
- **Algorithm 5.1**: parameter bundle `FiniteSumParams`, adaptive gradient
  subsampling loop `subsampledGradLoop` (Steps 2.1–2.2) with finite-time termination bound, and
  sufficient-decrease step-size update `finiteSumStepUpdate` (Step 5, eq. (40)), including
  `finiteSumStepUpdate_stepsize_eq_inv_mul`;
- Structural inheritance of **Assumption 2.2** (`SmoothStronglyConvexObjective`) and
  **Assumption 2.6** (`HasLoewnerBounds` / `HasUniformlyBoundedSPDModel`) under uniform averaging
  and arbitrary nonempty subsampling, plus `exactEval_hasControllableFunctionNoise` connecting
  exact-$f$ evaluation (`main.tex:905`) to `HasControllableFunctionNoise`;
- Concrete counterexample (`erratum_algo_max_stepsize_exceeds_tmax`) showing both failure modes of
  the printed update `max t_max (τ⁻¹ * t_k)` (`t_0 = t_max` violates `t_{k+1} ≤ t_max` and
  `t_1 < τ * t_max` violates `t_{k+1} = τ⁻¹ * t_k`), whereas `min t_max (τ⁻¹ * t_k)` handles both.
-/

public section

open Filter Set
open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2205_06710

section FiniteSumEstimators

variable {n : ℕ}

/-- Finite-sum objective `f(x) = (1 / N) * ∑ i : Fin N, f_i i x` (eq. (36)). -/
@[expose] noncomputable def finiteSumObjective (N : ℕ)
    (f_i : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, f_i i x

theorem finiteSumObjective_def (N : ℕ)
    (f_i : Fin N → EuclideanSpace ℝ (Fin n) → ℝ) :
    finiteSumObjective N f_i = fun x ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f_i i x :=
  rfl

@[simp] theorem finiteSumObjective_apply (N : ℕ)
    (f_i : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    finiteSumObjective N f_i x = (1 / (N : ℝ)) * ∑ i : Fin N, f_i i x :=
  rfl

/-- Full-batch finite-sum gradient `(1 / N) • ∑ i : Fin N, grad_i i x`. -/
@[expose] noncomputable def finiteSumGrad (N : ℕ)
    (grad_i : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (1 / (N : ℝ)) • ∑ i : Fin N, grad_i i x

theorem finiteSumGrad_def (N : ℕ)
    (grad_i : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    finiteSumGrad N grad_i = fun x ↦ (1 / (N : ℝ)) • ∑ i : Fin N, grad_i i x :=
  rfl

@[simp] theorem finiteSumGrad_apply (N : ℕ)
    (grad_i : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    finiteSumGrad N grad_i x = (1 / (N : ℝ)) • ∑ i : Fin N, grad_i i x :=
  rfl

/-- Full-batch finite-sum Hessian `(1 / N) • ∑ i : Fin N, hess_i i x`. -/
@[expose] noncomputable def finiteSumHess (N : ℕ)
    (hess_i : Fin N → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / (N : ℝ)) • ∑ i : Fin N, hess_i i x

theorem finiteSumHess_def (N : ℕ)
    (hess_i : Fin N → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) :
    finiteSumHess N hess_i = fun x ↦ (1 / (N : ℝ)) • ∑ i : Fin N, hess_i i x :=
  rfl

@[simp] theorem finiteSumHess_apply (N : ℕ)
    (hess_i : Fin N → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    finiteSumHess N hess_i x = (1 / (N : ℝ)) • ∑ i : Fin N, hess_i i x :=
  rfl

/-- Subsampled gradient estimator `g_k = (1 / |N_{g,k}|) • ∑ i ∈ N_{g,k}, grad_i i x`
(eq. (37)). -/
@[expose] noncomputable def subsampledGrad (N : ℕ)
    (grad_i : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (N_g : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (1 / (N_g.card : ℝ)) • ∑ i ∈ N_g, grad_i i x

theorem subsampledGrad_def (N : ℕ)
    (grad_i : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (N_g : Finset (Fin N)) :
    subsampledGrad N grad_i N_g = fun x ↦ (1 / (N_g.card : ℝ)) • ∑ i ∈ N_g, grad_i i x :=
  rfl

@[simp] theorem subsampledGrad_apply (N : ℕ)
    (grad_i : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (N_g : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin n)) :
    subsampledGrad N grad_i N_g x = (1 / (N_g.card : ℝ)) • ∑ i ∈ N_g, grad_i i x :=
  rfl

theorem subsampledGrad_empty (N : ℕ)
    (grad_i : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    subsampledGrad N grad_i ∅ x = 0 := by
  simp [subsampledGrad]

/-- Subsampled Hessian estimator `H_k = (1 / |N_{H,k}|) • ∑ i ∈ N_{H,k}, hess_i i x`
(eq. (37)). -/
@[expose] noncomputable def subsampledHess (N : ℕ)
    (hess_i : Fin N → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (N_H : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / (N_H.card : ℝ)) • ∑ i ∈ N_H, hess_i i x

theorem subsampledHess_def (N : ℕ)
    (hess_i : Fin N → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (N_H : Finset (Fin N)) :
    subsampledHess N hess_i N_H = fun x ↦ (1 / (N_H.card : ℝ)) • ∑ i ∈ N_H, hess_i i x :=
  rfl

@[simp] theorem subsampledHess_apply (N : ℕ)
    (hess_i : Fin N → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (N_H : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin n)) :
    subsampledHess N hess_i N_H x = (1 / (N_H.card : ℝ)) • ∑ i ∈ N_H, hess_i i x :=
  rfl

theorem subsampledHess_empty (N : ℕ)
    (hess_i : Fin N → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    subsampledHess N hess_i ∅ x = 0 := by
  simp [subsampledHess]

/-- Full-batch gradient identity: when `N_g = Finset.univ`, `subsampledGrad = finiteSumGrad`. -/
theorem fullBatch_subsampledGrad_eq (N : ℕ)
    (grad_i : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    subsampledGrad N grad_i Finset.univ x = finiteSumGrad N grad_i x := by
  simp only [subsampledGrad_apply, finiteSumGrad_apply, Finset.card_univ, Fintype.card_fin]

/-- Full-batch Hessian identity: when `N_H = Finset.univ`, `subsampledHess = finiteSumHess`. -/
theorem fullBatch_subsampledHess_eq (N : ℕ)
    (hess_i : Fin N → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    subsampledHess N hess_i Finset.univ x = finiteSumHess N hess_i x := by
  simp only [subsampledHess_apply, finiteSumHess_apply, Finset.card_univ, Fintype.card_fin]

/-- Uniform component-norm bound `‖subsampledGrad N grad_i N_g x‖ ≤ κ_fg` under
`max_{i} ‖grad_i i x‖ ≤ κ_fg` (line 929). -/
theorem norm_subsampledGrad_le {N : ℕ}
    {grad_i : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {N_g : Finset (Fin N)} {x : EuclideanSpace ℝ (Fin n)} {κ_fg : ℝ}
    (hκ : 0 ≤ κ_fg) (hbound : ∀ i ∈ N_g, ‖grad_i i x‖ ≤ κ_fg) :
    ‖subsampledGrad N grad_i N_g x‖ ≤ κ_fg := by
  by_cases hcard : N_g.card = 0
  · have hemp : N_g = ∅ := Finset.card_eq_zero.mp hcard
    simpa [hemp] using hκ
  · have hpos : (0 : ℝ) < N_g.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    rw [subsampledGrad_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsum : ‖∑ i ∈ N_g, grad_i i x‖ ≤ (N_g.card : ℝ) * κ_fg := by
      calc
        ‖∑ i ∈ N_g, grad_i i x‖ ≤ ∑ i ∈ N_g, ‖grad_i i x‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ N_g, κ_fg := Finset.sum_le_sum hbound
        _ = (N_g.card : ℝ) * κ_fg := by simp
    calc
      1 / (N_g.card : ℝ) * ‖∑ i ∈ N_g, grad_i i x‖ ≤
          1 / (N_g.card : ℝ) * ((N_g.card : ℝ) * κ_fg) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = κ_fg := by field_simp [hpos.ne']

end FiniteSumEstimators

section SampleSizeBounds

/-- Operator-Bernstein gradient sample-size lower bound (eq. (38)):
`min N ((4 * κ_fg / γ_g) * (κ_fg / γ_g + 1 / 3) * log((n + 1) / δ_g))`. -/
@[expose] noncomputable def gradSampleSizeBound (N n : ℕ) (κ_fg γ_g δ_g : ℝ) : ℝ :=
  min (N : ℝ) ((4 * κ_fg / γ_g) * (κ_fg / γ_g + 1 / 3) * Real.log ((n + 1 : ℝ) / δ_g))

theorem gradSampleSizeBound_def (N n : ℕ) (κ_fg γ_g δ_g : ℝ) :
    gradSampleSizeBound N n κ_fg γ_g δ_g =
      min (N : ℝ) ((4 * κ_fg / γ_g) * (κ_fg / γ_g + 1 / 3) * Real.log ((n + 1 : ℝ) / δ_g)) :=
  rfl

/-- Operator-Bernstein Hessian sample-size lower bound (eq. (39)):
`min N ((4 * κ_fH / (C * η)) * (κ_fH / (C * η) + 1 / 3) * log((2 * n) / δ_H))`. -/
@[expose] noncomputable def hessSampleSizeBound (N n : ℕ) (κ_fH C η δ_H : ℝ) : ℝ :=
  min (N : ℝ) ((4 * κ_fH / (C * η)) * (κ_fH / (C * η) + 1 / 3) * Real.log ((2 * n : ℝ) / δ_H))

theorem hessSampleSizeBound_def (N n : ℕ) (κ_fH C η δ_H : ℝ) :
    hessSampleSizeBound N n κ_fH C η δ_H =
      min (N : ℝ)
        ((4 * κ_fH / (C * η)) * (κ_fH / (C * η) + 1 / 3) * Real.log ((2 * n : ℝ) / δ_H)) :=
  rfl

theorem gradSampleSizeBound_le_N (N n : ℕ) (κ_fg γ_g δ_g : ℝ) :
    gradSampleSizeBound N n κ_fg γ_g δ_g ≤ (N : ℝ) :=
  min_le_left _ _

theorem hessSampleSizeBound_le_N (N n : ℕ) (κ_fH C η δ_H : ℝ) :
    hessSampleSizeBound N n κ_fH C η δ_H ≤ (N : ℝ) :=
  min_le_left _ _

private lemma log_nat_add_one_div_nonneg (n : ℕ) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    0 ≤ Real.log ((n + 1 : ℝ) / δ) := by
  refine Real.log_nonneg ?_
  rw [le_div_iff₀ hδ_pos, one_mul]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

private lemma log_two_mul_nat_div_nonneg (n : ℕ) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    0 ≤ Real.log ((2 * n : ℝ) / δ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine Real.log_nonneg ?_
    rw [le_div_iff₀ hδ_pos, one_mul]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) := by linarith
    linarith

/-- Nonnegativity of `gradSampleSizeBound` for `κ_fg ≥ 0`, `γ_g > 0`, `δ_g ∈ (0, 1]`. -/
theorem gradSampleSizeBound_nonneg (N n : ℕ) {κ_fg γ_g δ_g : ℝ}
    (hκ : 0 ≤ κ_fg) (hγ : 0 < γ_g) (hδ_pos : 0 < δ_g) (hδ_le : δ_g ≤ 1) :
    0 ≤ gradSampleSizeBound N n κ_fg γ_g δ_g := by
  refine le_min (Nat.cast_nonneg N) ?_
  have hlog := log_nat_add_one_div_nonneg n hδ_pos hδ_le
  positivity

/-- Nonnegativity of `hessSampleSizeBound` for `κ_fH ≥ 0`, `C > 0`, `η > 0`, `δ_H ∈ (0, 1]`. -/
theorem hessSampleSizeBound_nonneg (N n : ℕ) {κ_fH C η δ_H : ℝ}
    (hκ : 0 ≤ κ_fH) (hC : 0 < C) (hη : 0 < η) (hδ_pos : 0 < δ_H) (hδ_le : δ_H ≤ 1) :
    0 ≤ hessSampleSizeBound N n κ_fH C η δ_H := by
  refine le_min (Nat.cast_nonneg N) ?_
  have hlog := log_two_mul_nat_div_nonneg n hδ_pos hδ_le
  positivity

/-- Antitonicity of `gradSampleSizeBound` in `γ_g`: tightening `γ_1 ≤ γ_2` increases the
required sample size. -/
theorem gradSampleSizeBound_anti_gamma (N n : ℕ) {κ_fg γ_1 γ_2 δ_g : ℝ}
    (hκ : 0 ≤ κ_fg) (hγ1 : 0 < γ_1) (hγ12 : γ_1 ≤ γ_2) (hδ_pos : 0 < δ_g) (hδ_le : δ_g ≤ 1) :
    gradSampleSizeBound N n κ_fg γ_2 δ_g ≤ gradSampleSizeBound N n κ_fg γ_1 δ_g := by
  refine le_min (min_le_left _ _) ((min_le_right _ _).trans ?_)
  have hγ2 : 0 < γ_2 := lt_of_lt_of_le hγ1 hγ12
  have hlog := log_nat_add_one_div_nonneg n hδ_pos hδ_le
  have h1 : 4 * κ_fg / γ_2 ≤ 4 * κ_fg / γ_1 :=
    div_le_div_of_nonneg_left (by positivity) hγ1 hγ12
  have h2 : κ_fg / γ_2 + 1 / 3 ≤ κ_fg / γ_1 + 1 / 3 := by
    linarith [div_le_div_of_nonneg_left hκ hγ1 hγ12]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul h1 h2 (by positivity) (by positivity)) hlog

/-- Monotonicity of `gradSampleSizeBound` in the gradient norm upper bound `κ_fg`. -/
theorem gradSampleSizeBound_mono_kappa (N n : ℕ) {κ_1 κ_2 γ_g δ_g : ℝ}
    (hκ1 : 0 ≤ κ_1) (hκ12 : κ_1 ≤ κ_2) (hγ : 0 < γ_g) (hδ_pos : 0 < δ_g) (hδ_le : δ_g ≤ 1) :
    gradSampleSizeBound N n κ_1 γ_g δ_g ≤ gradSampleSizeBound N n κ_2 γ_g δ_g := by
  refine le_min (min_le_left _ _) ((min_le_right _ _).trans ?_)
  have hκ2 : 0 ≤ κ_2 := le_trans hκ1 hκ12
  have hlog := log_nat_add_one_div_nonneg n hδ_pos hδ_le
  have h1 : 4 * κ_1 / γ_g ≤ 4 * κ_2 / γ_g :=
    div_le_div_of_nonneg_right (by linarith) hγ.le
  have h2 : κ_1 / γ_g + 1 / 3 ≤ κ_2 / γ_g + 1 / 3 := by
    linarith [div_le_div_of_nonneg_right hκ12 hγ.le]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul h1 h2 (by positivity) (by positivity)) hlog

/-- Antitonicity of `gradSampleSizeBound` in the failure probability `δ_g`. -/
theorem gradSampleSizeBound_anti_delta (N n : ℕ) {κ_fg γ_g δ_1 δ_2 : ℝ}
    (hκ : 0 ≤ κ_fg) (hγ : 0 < γ_g) (hδ1 : 0 < δ_1) (hδ12 : δ_1 ≤ δ_2) :
    gradSampleSizeBound N n κ_fg γ_g δ_2 ≤ gradSampleSizeBound N n κ_fg γ_g δ_1 := by
  refine le_min (min_le_left _ _) ((min_le_right _ _).trans ?_)
  have hδ2_pos : 0 < δ_2 := lt_of_lt_of_le hδ1 hδ12
  have hlog : Real.log ((n + 1 : ℝ) / δ_2) ≤ Real.log ((n + 1 : ℝ) / δ_1) := by
    refine Real.log_le_log (by positivity) ?_
    exact div_le_div_of_nonneg_left (by positivity) hδ1 hδ12
  exact mul_le_mul_of_nonneg_left hlog (by positivity)

/-- Antitonicity of `hessSampleSizeBound` in the forcing term `η`. -/
theorem hessSampleSizeBound_anti_eta (N n : ℕ) {κ_fH C η_1 η_2 δ_H : ℝ}
    (hκ : 0 ≤ κ_fH) (hC : 0 < C) (hη1 : 0 < η_1) (hη12 : η_1 ≤ η_2)
    (hδ_pos : 0 < δ_H) (hδ_le : δ_H ≤ 1) :
    hessSampleSizeBound N n κ_fH C η_2 δ_H ≤ hessSampleSizeBound N n κ_fH C η_1 δ_H := by
  refine le_min (min_le_left _ _) ((min_le_right _ _).trans ?_)
  have hη2 : 0 < η_2 := lt_of_lt_of_le hη1 hη12
  have hlog := log_two_mul_nat_div_nonneg n hδ_pos hδ_le
  have hCη1 : 0 < C * η_1 := mul_pos hC hη1
  have hCη12 : C * η_1 ≤ C * η_2 := mul_le_mul_of_nonneg_left hη12 hC.le
  have h1 : 4 * κ_fH / (C * η_2) ≤ 4 * κ_fH / (C * η_1) :=
    div_le_div_of_nonneg_left (by positivity) hCη1 hCη12
  have h2 : κ_fH / (C * η_2) + 1 / 3 ≤ κ_fH / (C * η_1) + 1 / 3 := by
    linarith [div_le_div_of_nonneg_left hκ hCη1 hCη12]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul h1 h2 (by positivity) (by positivity)) hlog

/-- Monotonicity of `hessSampleSizeBound` in the Hessian norm upper bound `κ_fH`. -/
theorem hessSampleSizeBound_mono_kappa (N n : ℕ) {κ_1 κ_2 C η δ_H : ℝ}
    (hκ1 : 0 ≤ κ_1) (hκ12 : κ_1 ≤ κ_2) (hC : 0 < C) (hη : 0 < η)
    (hδ_pos : 0 < δ_H) (hδ_le : δ_H ≤ 1) :
    hessSampleSizeBound N n κ_1 C η δ_H ≤ hessSampleSizeBound N n κ_2 C η δ_H := by
  refine le_min (min_le_left _ _) ((min_le_right _ _).trans ?_)
  have hκ2 : 0 ≤ κ_2 := le_trans hκ1 hκ12
  have hlog := log_two_mul_nat_div_nonneg n hδ_pos hδ_le
  have hCη : 0 < C * η := mul_pos hC hη
  have h1 : 4 * κ_1 / (C * η) ≤ 4 * κ_2 / (C * η) :=
    div_le_div_of_nonneg_right (by linarith) hCη.le
  have h2 : κ_1 / (C * η) + 1 / 3 ≤ κ_2 / (C * η) + 1 / 3 := by
    linarith [div_le_div_of_nonneg_right hκ12 hCη.le]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul h1 h2 (by positivity) (by positivity)) hlog

/-- Antitonicity of `hessSampleSizeBound` in the failure probability `δ_H`. -/
theorem hessSampleSizeBound_anti_delta (N n : ℕ) {κ_fH C η δ_1 δ_2 : ℝ}
    (hκ : 0 ≤ κ_fH) (hC : 0 < C) (hη : 0 < η)
    (hδ1 : 0 < δ_1) (hδ12 : δ_1 ≤ δ_2) :
    hessSampleSizeBound N n κ_fH C η δ_2 ≤ hessSampleSizeBound N n κ_fH C η δ_1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hessSampleSizeBound]
  · refine le_min (min_le_left _ _) ((min_le_right _ _).trans ?_)
    have hδ2_pos : 0 < δ_2 := lt_of_lt_of_le hδ1 hδ12
    have hlog : Real.log ((2 * n : ℝ) / δ_2) ≤ Real.log ((2 * n : ℝ) / δ_1) := by
      refine Real.log_le_log (by positivity) ?_
      exact div_le_div_of_nonneg_left (by positivity) hδ1 hδ12
    exact mul_le_mul_of_nonneg_left hlog (by positivity)

/-- Full-batch saturation: once `γ_g` is small enough that
`3 * N * γ_g ≤ 4 * κ_fg * log((n + 1) / δ_g)`, `gradSampleSizeBound` saturates at `N`. -/
theorem gradSampleSizeBound_eq_N_of_small_gamma (N n : ℕ) {κ_fg γ_g δ_g : ℝ}
    (hκ : 0 < κ_fg) (hγ : 0 < γ_g) (hδ_pos : 0 < δ_g) (hδ_lt : δ_g < 1)
    (hsmall : 3 * (N : ℝ) * γ_g ≤ 4 * κ_fg * Real.log ((n + 1 : ℝ) / δ_g)) :
    gradSampleSizeBound N n κ_fg γ_g δ_g = (N : ℝ) := by
  refine min_eq_left ?_
  have hlog_pos : 0 < Real.log ((n + 1 : ℝ) / δ_g) := by
    refine Real.log_pos ?_
    rw [one_lt_div hδ_pos]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have h1 : (1 / 3 : ℝ) ≤ κ_fg / γ_g + 1 / 3 := by
    have : 0 ≤ κ_fg / γ_g := div_nonneg hκ.le hγ.le
    linarith
  have h2 : (4 * κ_fg / γ_g) * (1 / 3) * Real.log ((n + 1 : ℝ) / δ_g) ≤
      (4 * κ_fg / γ_g) * (κ_fg / γ_g + 1 / 3) * Real.log ((n + 1 : ℝ) / δ_g) := by
    refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : (N : ℝ) ≤ (4 * κ_fg / γ_g) * (1 / 3) * Real.log ((n + 1 : ℝ) / δ_g) := by
    have hmul_pos : 0 < γ_g * 3 := mul_pos hγ (by norm_num)
    rw [div_mul_div_comm, mul_one, div_mul_eq_mul_div (4 * κ_fg), le_div_iff₀ hmul_pos]
    linarith
  exact h3.trans h2

end SampleSizeBounds

section Algorithm5_1

variable {n : ℕ}

/-- Hyperparameters of **Algorithm 5.1** (`main.tex:938`):
`c, η_bar, τ, κ_γ ∈ (0, 1)`, `γ_0 > 0`, and `t_max > 0`. -/
structure FiniteSumParams where
  /-- Armijo sufficient-decrease slope constant `c ∈ (0, 1)`. -/
  c : ℝ
  /-- Upper bound `η_bar ∈ (0, 1)` on the inexact-Newton forcing term `η_k`. -/
  etaBar : ℝ
  /-- Backtracking contraction factor `τ ∈ (0, 1)`. -/
  tau : ℝ
  /-- Inner-loop accuracy contraction factor `κ_γ ∈ (0, 1)`. -/
  kappaGamma : ℝ
  /-- Initial inner-loop gradient accuracy threshold `γ_0 > 0`. -/
  gamma0 : ℝ
  /-- Maximum admissible step size `t_max > 0`. -/
  tMax : ℝ
  hc_pos : 0 < c
  hc_lt : c < 1
  heta_pos : 0 < etaBar
  heta_lt : etaBar < 1
  htau_pos : 0 < tau
  htau_lt : tau < 1
  hkappa_pos : 0 < kappaGamma
  hkappa_lt : kappaGamma < 1
  hgamma0_pos : 0 < gamma0
  htmax_pos : 0 < tMax

/-- Inner-loop accuracy threshold `γ_k^{(i)} = γ_0 * κ_γ ^ i` in Step 2 of Algorithm 5.1. -/
@[expose] def gammaIter (params : FiniteSumParams) (i : ℕ) : ℝ :=
  params.gamma0 * params.kappaGamma ^ i

theorem gammaIter_def (params : FiniteSumParams) :
    gammaIter params = fun i ↦ params.gamma0 * params.kappaGamma ^ i :=
  rfl

@[simp] theorem gammaIter_zero (params : FiniteSumParams) :
    gammaIter params 0 = params.gamma0 := by
  change params.gamma0 * params.kappaGamma ^ 0 = params.gamma0
  simp

theorem gammaIter_succ (params : FiniteSumParams) (i : ℕ) :
    gammaIter params (i + 1) = params.kappaGamma * gammaIter params i := by
  simp only [gammaIter, pow_succ']
  ring

theorem gammaIter_pos (params : FiniteSumParams) (i : ℕ) :
    0 < gammaIter params i :=
  mul_pos params.hgamma0_pos (pow_pos params.hkappa_pos i)

/-- Step 2 adaptive gradient subsampling loop (`main.tex:938-947`, Steps 2.1–2.2) executed for
up to `fuel` steps starting at inner index `i`, returning `(i_exit, g_k)`. -/
noncomputable def subsampledGradLoop (params : FiniteSumParams) (N : ℕ)
    (grad_i : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (N_g_seq : ℕ → Finset (Fin N)) (x : EuclideanSpace ℝ (Fin n))
    (t η : ℝ) : ℕ → ℕ → ℕ × EuclideanSpace ℝ (Fin n)
  | 0, i => (i, subsampledGrad N grad_i (N_g_seq i) x)
  | fuel + 1, i =>
    let g := subsampledGrad N grad_i (N_g_seq i) x
    if gammaIter params i ≤ t * η * ‖g‖ then (i, g)
    else subsampledGradLoop params N grad_i N_g_seq x t η fuel (i + 1)

private lemma subsampledGradLoop_spec (params : FiniteSumParams) (N : ℕ)
    (grad_i : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (N_g_seq : ℕ → Finset (Fin N)) (x : EuclideanSpace ℝ (Fin n))
    (t η : ℝ) :
    ∀ (fuel i : ℕ),
      (subsampledGradLoop params N grad_i N_g_seq x t η fuel i).2 =
        subsampledGrad N grad_i
          (N_g_seq (subsampledGradLoop params N grad_i N_g_seq x t η fuel i).1) x ∧
      (∀ d ≤ fuel,
        gammaIter params (i + d) ≤
          t * η * ‖subsampledGrad N grad_i (N_g_seq (i + d)) x‖ →
        (subsampledGradLoop params N grad_i N_g_seq x t η fuel i).1 ≤ i + d ∧
        gammaIter params (subsampledGradLoop params N grad_i N_g_seq x t η fuel i).1 ≤
          t * η * ‖(subsampledGradLoop params N grad_i N_g_seq x t η fuel i).2‖)
  | 0, i => by
    refine ⟨rfl, fun d hd hstop ↦ ?_⟩
    have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd
    subst hd0
    simpa [subsampledGradLoop] using hstop
  | fuel + 1, i => by
    dsimp only [subsampledGradLoop]
    split_ifs with h0
    · refine ⟨rfl, fun d _ _ ↦ ⟨Nat.le_add_right i d, h0⟩⟩
    · obtain ⟨ih_eq, ih_stop⟩ := subsampledGradLoop_spec params N grad_i N_g_seq x t η fuel (i + 1)
      refine ⟨ih_eq, fun d hd hstop ↦ ?_⟩
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · exact False.elim (h0 (by simpa using hstop))
      · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
        have hd' : d' ≤ fuel := Nat.succ_le_succ_iff.mp hd
        have hidx : i + (d' + 1) = (i + 1) + d' := by omega
        rw [hidx] at hstop ⊢
        exact ih_stop d' hd' hstop

/-- Second-component invariant of `subsampledGradLoop`: the returned gradient estimator equals
`subsampledGrad` evaluated at the returned subsample index `i_exit`. -/
theorem subsampledGradLoop_snd_eq (params : FiniteSumParams) (N : ℕ)
    (grad_i : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (N_g_seq : ℕ → Finset (Fin N)) (x : EuclideanSpace ℝ (Fin n))
    (t η : ℝ) (fuel i : ℕ) :
    (subsampledGradLoop params N grad_i N_g_seq x t η fuel i).2 =
      subsampledGrad N grad_i
        (N_g_seq (subsampledGradLoop params N grad_i N_g_seq x t η fuel i).1) x :=
  (subsampledGradLoop_spec params N grad_i N_g_seq x t η fuel i).1

/-- Finite-time termination of Step 2 (`subsampledGradLoop`) in **Algorithm 5.1**: whenever
`finiteSumGrad N grad_i x ≠ 0`, `t > 0`, `η > 0`, `δ_g ∈ (0, 1)`, `‖grad_i j x‖ ≤ κ_fg`, and
every inner sample `N_g_seq i` meets `gradSampleSizeBound N n κ_fg (gammaIter params i) δ_g`,
there is a finite horizon `M` such that for all `fuel ≥ M`, `subsampledGradLoop` terminates in
at most `M` steps with `gammaIter params i_exit ≤ t * η * ‖g_k‖`. -/
theorem subsampledGradLoop_terminates (params : FiniteSumParams) (N : ℕ)
    (grad_i : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) {t η κ_fg δ_g : ℝ}
    (ht : 0 < t) (hη : 0 < η) (hδ_pos : 0 < δ_g) (hδ_lt : δ_g < 1)
    (hbound : ∀ j : Fin N, ‖grad_i j x‖ ≤ κ_fg)
    (hgrad_ne : finiteSumGrad N grad_i x ≠ 0) :
    ∃ M : ℕ, ∀ (N_g_seq : ℕ → Finset (Fin N)),
      (∀ i : ℕ, gradSampleSizeBound N n κ_fg (gammaIter params i) δ_g ≤ ((N_g_seq i).card : ℝ)) →
      ∀ fuel ≥ M,
        let res := subsampledGradLoop params N grad_i N_g_seq x t η fuel 0
        res.1 ≤ M ∧ gammaIter params res.1 ≤ t * η * ‖res.2‖ := by
  have hN_pos : 0 < N := by
    by_contra hN0
    have hN_eq : N = 0 := by omega
    subst hN_eq
    apply hgrad_ne
    simp [finiteSumGrad]
  have hκ_pos : 0 < κ_fg := by
    by_contra hκ0
    push Not at hκ0
    have hzero : ∀ j : Fin N, grad_i j x = 0 := fun j ↦ by
      have h1 : ‖grad_i j x‖ ≤ 0 := (hbound j).trans hκ0
      exact norm_le_zero_iff.mp h1
    apply hgrad_ne
    simp [finiteSumGrad, hzero]
  have hlog_pos : 0 < Real.log ((n + 1 : ℝ) / δ_g) := by
    refine Real.log_pos ?_
    rw [one_lt_div hδ_pos]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hthresh_grad : 0 < t * η * ‖finiteSumGrad N grad_i x‖ :=
    mul_pos (mul_pos ht hη) (norm_pos_iff.mpr hgrad_ne)
  have hthresh_sat : 0 < (4 * κ_fg * Real.log ((n + 1 : ℝ) / δ_g)) / (3 * (N : ℝ)) := by
    have hN_cast : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    positivity
  have htend : Tendsto (gammaIter params) atTop (nhds 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ params.kappaGamma ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one params.hkappa_pos.le params.hkappa_lt
    simpa [gammaIter_def] using hpow.const_mul params.gamma0
  have hev1 : ∀ᶠ m in atTop, gammaIter params m < t * η * ‖finiteSumGrad N grad_i x‖ :=
    htend.eventually (Iio_mem_nhds hthresh_grad)
  have hev2 : ∀ᶠ m in atTop,
      gammaIter params m < (4 * κ_fg * Real.log ((n + 1 : ℝ) / δ_g)) / (3 * (N : ℝ)) :=
    htend.eventually (Iio_mem_nhds hthresh_sat)
  obtain ⟨M, hM⟩ := (eventually_atTop.mp (hev1.and hev2))
  refine ⟨M, fun N_g_seq hcard fuel hfuel ↦ ?_⟩
  obtain ⟨hM1, hM2⟩ := hM M le_rfl
  have hN_cast : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have h3N_pos : 0 < 3 * (N : ℝ) := mul_pos (by norm_num) hN_cast
  have hsmall : 3 * (N : ℝ) * gammaIter params M ≤ 4 * κ_fg * Real.log ((n + 1 : ℝ) / δ_g) := by
    have h := (le_div_iff₀ h3N_pos).mp hM2.le
    linarith
  have hsat : gradSampleSizeBound N n κ_fg (gammaIter params M) δ_g = (N : ℝ) :=
    gradSampleSizeBound_eq_N_of_small_gamma N n hκ_pos (gammaIter_pos params M) hδ_pos hδ_lt hsmall
  have hcard_ge : N ≤ (N_g_seq M).card := by
    have h1 := hcard M
    rw [hsat] at h1
    exact Nat.cast_le.mp h1
  have hcard_le : (N_g_seq M).card ≤ Fintype.card (Fin N) := by
    simpa using (N_g_seq M).card_le_univ
  have huniv : N_g_seq M = Finset.univ := by
    refine Finset.eq_univ_of_card (N_g_seq M) ?_
    have hfin : Fintype.card (Fin N) = N := Fintype.card_fin N
    omega
  have hgrad_eq : subsampledGrad N grad_i (N_g_seq M) x = finiteSumGrad N grad_i x := by
    rw [huniv]
    exact fullBatch_subsampledGrad_eq N grad_i x
  have hstop : gammaIter params (0 + M) ≤
      t * η * ‖subsampledGrad N grad_i (N_g_seq (0 + M)) x‖ := by
    rw [zero_add, hgrad_eq]
    exact hM1.le
  obtain ⟨_, hspec⟩ := subsampledGradLoop_spec params N grad_i N_g_seq x t η fuel 0
  simpa using hspec M hfuel hstop

/-- Step 5 iterate and step-size update of **Algorithm 5.1** (eq. (40), lines 951–958), using
the upper cap `min params.tMax (params.tau⁻¹ * t)` so `t_{k+1} ∈ (0, t_max]`. -/
noncomputable def finiteSumStepUpdate (params : FiniteSumParams)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x g s : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ :=
  if f (x + t • s) ≤ f x + params.c * t * ⟪s, g⟫_ℝ then
    (x + t • s, min params.tMax (params.tau⁻¹ * t))
  else
    (x, params.tau * t)

theorem finiteSumStepUpdate_succ (params : FiniteSumParams)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x g s : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hsuff : f (x + t • s) ≤ f x + params.c * t * ⟪s, g⟫_ℝ) :
    finiteSumStepUpdate params f x g s t =
      (x + t • s, min params.tMax (params.tau⁻¹ * t)) := by
  change (if f (x + t • s) ≤ f x + params.c * t * ⟪s, g⟫_ℝ then _ else _) = _
  simp only [hsuff, ↓reduceIte]

theorem finiteSumStepUpdate_fail (params : FiniteSumParams)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x g s : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hfail : ¬ f (x + t • s) ≤ f x + params.c * t * ⟪s, g⟫_ℝ) :
    finiteSumStepUpdate params f x g s t = (x, params.tau * t) := by
  change (if f (x + t • s) ≤ f x + params.c * t * ⟪s, g⟫_ℝ then _ else _) = _
  simp only [hfail, ↓reduceIte]

/-- Step-size invariant `t_{k+1} ∈ (0, t_max]` preserved by `finiteSumStepUpdate`. -/
theorem finiteSumStepUpdate_stepsize_mem (params : FiniteSumParams)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x g s : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht_pos : 0 < t) (ht_le : t ≤ params.tMax) :
    0 < (finiteSumStepUpdate params f x g s t).2 ∧
      (finiteSumStepUpdate params f x g s t).2 ≤ params.tMax := by
  by_cases hsuff : f (x + t • s) ≤ f x + params.c * t * ⟪s, g⟫_ℝ
  · rw [finiteSumStepUpdate_succ params hsuff]
    exact ⟨lt_min params.htmax_pos (mul_pos (inv_pos.mpr params.htau_pos) ht_pos), min_le_left _ _⟩
  · rw [finiteSumStepUpdate_fail params hsuff]
    refine ⟨mul_pos params.htau_pos ht_pos, ?_⟩
    calc
      params.tau * t ≤ 1 * params.tMax :=
        mul_le_mul params.htau_lt.le ht_le ht_pos.le zero_le_one
      _ = params.tMax := one_mul _

/-- When `t ≤ τ * t_max` and the sufficient-decrease step succeeds,
`min t_max (τ⁻¹ * t) = τ⁻¹ * t`. -/
theorem finiteSumStepUpdate_stepsize_eq_inv_mul (params : FiniteSumParams)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x g s : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (ht_le : t ≤ params.tau * params.tMax)
    (hsuff : f (x + t • s) ≤ f x + params.c * t * ⟪s, g⟫_ℝ) :
    (finiteSumStepUpdate params f x g s t).2 = params.tau⁻¹ * t := by
  rw [finiteSumStepUpdate_succ params hsuff]
  refine min_eq_right ?_
  rw [inv_mul_eq_div, div_le_iff₀ params.htau_pos]
  linarith

end Algorithm5_1

section StructuralInheritance

variable {n : ℕ}

private lemma sum_posSemidef {ι : Type*} (s : Finset ι) (M : ι → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i ∈ s, (M i).PosSemidef) :
    (∑ i ∈ s, M i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (Matrix.PosSemidef.zero : (0 : Matrix (Fin n) (Fin n) ℝ).PosSemidef)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hM a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hM i (Finset.mem_insert_of_mem hi))

private lemma sum_isSymm {ι : Type*} (s : Finset ι) (M : ι → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i ∈ s, (M i).IsSymm) :
    (∑ i ∈ s, M i).IsSymm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hM a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hM i (Finset.mem_insert_of_mem hi))

/-- Any nonempty subsampled Hessian `subsampledHess N hess_i N_H x` inherits the Loewner
spectral bounds `lam1 • I ⪯ H ⪯ lamN • I` (Assumption 2.6) from the component Hessians. -/
theorem subsampledHess_hasLoewnerBounds {N : ℕ}
    {hess_i : Fin N → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {N_H : Finset (Fin N)} (hN_H : N_H.Nonempty)
    {x : EuclideanSpace ℝ (Fin n)} {lam1 lamN : ℝ}
    (hhess : ∀ i ∈ N_H, HasLoewnerBounds (hess_i i x) lam1 lamN) :
    HasLoewnerBounds (subsampledHess N hess_i N_H x) lam1 lamN := by
  have hcard_pos : (0 : ℝ) < N_H.card := Nat.cast_pos.mpr hN_H.card_pos
  have hc_nonneg : 0 ≤ 1 / (N_H.card : ℝ) := by positivity
  have hsymm : (subsampledHess N hess_i N_H x).IsSymm :=
    (sum_isSymm N_H (fun i ↦ hess_i i x) fun i hi ↦ (hasLoewnerBounds_def.mp (hhess i hi)).1).smul _
  have hconst_sum : ∀ c : ℝ,
      (∑ _i ∈ N_H, c • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        ((N_H.card : ℝ) * c) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    intro c
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hlow_id : subsampledHess N hess_i N_H x - lam1 • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (1 / (N_H.card : ℝ)) • ∑ i ∈ N_H, (hess_i i x - lam1 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [Finset.sum_sub_distrib, hconst_sum lam1, smul_sub, smul_smul]
    have hcancel : (1 / (N_H.card : ℝ)) * ((N_H.card : ℝ) * lam1) = lam1 := by
      field_simp [hcard_pos.ne']
    rw [hcancel, subsampledHess_apply]
  have hup_id : lamN • (1 : Matrix (Fin n) (Fin n) ℝ) - subsampledHess N hess_i N_H x =
      (1 / (N_H.card : ℝ)) • ∑ i ∈ N_H, (lamN • (1 : Matrix (Fin n) (Fin n) ℝ) - hess_i i x) := by
    rw [Finset.sum_sub_distrib, hconst_sum lamN, smul_sub, smul_smul]
    have hcancel : (1 / (N_H.card : ℝ)) * ((N_H.card : ℝ) * lamN) = lamN := by
      field_simp [hcard_pos.ne']
    rw [hcancel, subsampledHess_apply]
  refine hasLoewnerBounds_def.mpr ⟨hsymm, ?_, ?_⟩
  · rw [hlow_id]
    exact (sum_posSemidef N_H _ fun i hi ↦
      (hasLoewnerBounds_def.mp (hhess i hi)).2.1).smul hc_nonneg
  · rw [hup_id]
    exact (sum_posSemidef N_H _ fun i hi ↦
      (hasLoewnerBounds_def.mp (hhess i hi)).2.2).smul hc_nonneg

/-- Any sequence of nonempty subsampled Hessians satisfies **Assumption 2.6**
(`HasUniformlyBoundedSPDModel`) whenever the component Hessians satisfy Assumption 2.2. -/
theorem subsampledHess_uniformlyBoundedSPD {N : ℕ}
    {f_i : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_i : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess_i : Fin N → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN : ℝ} (hN : 0 < N)
    (hf : ∀ i : Fin N, SmoothStronglyConvexObjective (f_i i) (grad_i i) (hess_i i) lam1 lamN)
    (N_H_seq : ℕ → Finset (Fin N)) (hN_H : ∀ k : ℕ, (N_H_seq k).Nonempty)
    (x_seq : ℕ → EuclideanSpace ℝ (Fin n)) :
    HasUniformlyBoundedSPDModel
      (fun k ↦ subsampledHess N hess_i (N_H_seq k) (x_seq k)) lam1 lamN := by
  let i0 : Fin N := ⟨0, hN⟩
  exact hasUniformlyBoundedSPDModel_def.mpr ⟨(hf i0).lam1_pos, (hf i0).lam1_le_lamn,
    fun k ↦ subsampledHess_hasLoewnerBounds (hN_H k) fun i _ ↦ (hf i).hess_loewner (x_seq k)⟩

/-- Inheritance of **Assumption 2.2** (`SmoothStronglyConvexObjective`): for `0 < N`, the
uniform finite-sum objective `finiteSumObjective N f_i` is `C^2` and strongly convex with
the same Loewner bounds `lam1, lamN` as its component functions. -/
theorem finiteSumObjective_smoothStronglyConvex {N : ℕ}
    {f_i : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_i : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess_i : Fin N → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN : ℝ} (hN : 0 < N)
    (hf : ∀ i : Fin N, SmoothStronglyConvexObjective (f_i i) (grad_i i) (hess_i i) lam1 lamN) :
    SmoothStronglyConvexObjective
      (finiteSumObjective N f_i) (finiteSumGrad N grad_i) (finiteSumHess N hess_i) lam1 lamN where
  contDiff := by
    have hsum : ContDiff ℝ 2 (fun x ↦ ∑ i : Fin N, f_i i x) :=
      ContDiff.sum fun i _ ↦ (hf i).contDiff
    simpa [finiteSumObjective_def] using contDiff_const.mul hsum
  hasGradientAt x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsum_fn : (∑ i : Fin N, f_i i) = fun z ↦ ∑ i : Fin N, f_i i z := by
      ext z; simp
    have hsum : HasFDerivAt (fun z ↦ ∑ i : Fin N, f_i i z)
        (∑ i : Fin N, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (grad_i i x)) x := by
      rw [← hsum_fn]
      exact HasFDerivAt.sum fun i _ ↦ ((hf i).hasGradientAt x).hasFDerivAt
    have hmul : HasFDerivAt (fun z ↦ (1 / (N : ℝ)) * ∑ i : Fin N, f_i i z)
        ((1 / (N : ℝ)) • ∑ i : Fin N,
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (grad_i i x)) x :=
      hsum.const_smul (1 / (N : ℝ))
    have heq : ((1 / (N : ℝ)) • ∑ i : Fin N,
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (grad_i i x)) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (finiteSumGrad N grad_i x) := by
      ext v
      simp [finiteSumGrad_apply, InnerProductSpace.toDual_apply_apply, Finset.mul_sum]
    rwa [heq] at hmul
  hasFDerivAt_grad x := by
    have hsum_fn : (∑ i : Fin N, grad_i i) = fun z ↦ ∑ i : Fin N, grad_i i z := by
      ext z; simp
    have hsum : HasFDerivAt (fun z ↦ ∑ i : Fin N, grad_i i z)
        (∑ i : Fin N, (hess_i i x).toEuclideanLin.toContinuousLinearMap) x := by
      rw [← hsum_fn]
      exact HasFDerivAt.sum fun i _ ↦ (hf i).hasFDerivAt_grad x
    have hsmul : HasFDerivAt (fun z ↦ (1 / (N : ℝ)) • ∑ i : Fin N, grad_i i z)
        ((1 / (N : ℝ)) • ∑ i : Fin N, (hess_i i x).toEuclideanLin.toContinuousLinearMap) x :=
      hsum.const_smul (1 / (N : ℝ))
    have heq : ((1 / (N : ℝ)) • ∑ i : Fin N, (hess_i i x).toEuclideanLin.toContinuousLinearMap) =
        (finiteSumHess N hess_i x).toEuclideanLin.toContinuousLinearMap := by
      ext v
      simp [finiteSumHess_apply, map_sum, map_smul]
    rwa [heq] at hsmul
  hess_loewner x := by
    have huniv : (Finset.univ : Finset (Fin N)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ((@Fin.pos_iff_nonempty N).mp hN)
    simpa [fullBatch_subsampledHess_eq] using
      subsampledHess_hasLoewnerBounds huniv fun i _ ↦ (hf i).hess_loewner x
  lam1_pos := (hf ⟨0, hN⟩).lam1_pos
  lam1_le_lamn := (hf ⟨0, hN⟩).lam1_le_lamn

/-- Exact function evaluations (`ftilde = f`, `main.tex:905`) automatically satisfy
**Assumption 2.4** (`HasControllableFunctionNoise f f x g s t θ`) for any CG iterate
`s = H.cgIterate (-g) 0 m` with `H.PosDef`, `0 ≤ t`, and `0 < θ`, because
`cgIterate_zero_inner_self` gives `-⟪s, g⟫_ℝ = ⟪s, H.toEuclideanLin s⟫_ℝ ≥ 0`. -/
theorem exactEval_hasControllableFunctionNoise
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (x g : EuclideanSpace ℝ (Fin n)) {s : EuclideanSpace ℝ (Fin n)} {m : ℕ}
    (hs : s = H.cgIterate (-g) 0 m) {t θ : ℝ} (ht : 0 ≤ t) (hθ : 0 < θ) :
    HasControllableFunctionNoise f f x g s t θ := by
  subst hs
  have hinner_eq : -⟪H.cgIterate (-g) 0 m, g⟫_ℝ =
      ⟪H.cgIterate (-g) 0 m, H.toEuclideanLin (H.cgIterate (-g) 0 m)⟫_ℝ :=
    (cgIterate_zero_inner_self hH g m).symm
  have hquad : 0 ≤ ⟪H.cgIterate (-g) 0 m, H.toEuclideanLin (H.cgIterate (-g) 0 m)⟫_ℝ := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
    simpa using hH.posSemidef.dotProduct_mulVec_nonneg (H.cgIterate (-g) 0 m).ofLp
  have hnonneg : 0 ≤ -θ * t * ⟪H.cgIterate (-g) 0 m, g⟫_ℝ := by
    have hrhs : -θ * t * ⟪H.cgIterate (-g) 0 m, g⟫_ℝ =
        θ * t * (-⟪H.cgIterate (-g) 0 m, g⟫_ℝ) := by ring
    rw [hrhs, hinner_eq]
    exact mul_nonneg (mul_nonneg hθ.le ht) hquad
  refine hasControllableFunctionNoise_def.mpr ⟨hθ, ?_, ?_⟩ <;> simpa [sub_self,
    abs_zero] using hnonneg

end StructuralInheritance

section ErratumCounterexample

/-- Concrete counterexample (`t_max = 1`, `τ = 1 / 2`, `t_0 = 1`, `t_1 = 1 / 4`) showing both
failure modes of the printed successful step-size update `max t_max (τ⁻¹ * t_k)` in Algorithms 3.1,
4.1, and 5.1:
- `(a)` at `t_0 = t_max = 1`, `max t_max (τ⁻¹ * t_0) = 2 > 1 = t_max` (violates `t_{k+1} ≤ t_max`);
- `(b)` at `t_1 = 1 / 4 < τ * t_max = 1 / 2`, `max t_max (τ⁻¹ * t_1) = 1 ≠ 1 / 2 = τ⁻¹ * t_1`
  (violates item (ii) `t_{k+1} = τ⁻¹ * t_k`),
whereas `min t_max (τ⁻¹ * t)` handles both. -/
theorem erratum_algo_max_stepsize_exceeds_tmax :
    ∃ t_max tau t_0 t_1 : ℝ,
      0 < t_max ∧ 0 < tau ∧ tau < 1 ∧
      0 < t_0 ∧ t_0 = t_max ∧
      0 < t_1 ∧ t_1 < tau * t_max ∧
      t_max < max t_max (tau⁻¹ * t_0) ∧
      0 < min t_max (tau⁻¹ * t_0) ∧ min t_max (tau⁻¹ * t_0) ≤ t_max ∧
      max t_max (tau⁻¹ * t_1) = t_max ∧ max t_max (tau⁻¹ * t_1) ≠ tau⁻¹ * t_1 ∧
      min t_max (tau⁻¹ * t_1) = tau⁻¹ * t_1 ∧
      0 < min t_max (tau⁻¹ * t_1) ∧ min t_max (tau⁻¹ * t_1) ≤ t_max :=
  ⟨1, 1 / 2, 1, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

end ErratumCounterexample

section Algorithm5_1Witness

private lemma diagonal_fin_two_hasLoewnerBounds {a b lam1 lamN : ℝ}
    (ha1 : lam1 ≤ a) (haN : a ≤ lamN) (hb1 : lam1 ≤ b) (hbN : b ≤ lamN) :
    HasLoewnerBounds (Matrix.diagonal (![a, b] : Fin 2 → ℝ)) lam1 lamN := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
  refine hasLoewnerBounds_def.mpr ⟨Matrix.isSymm_diagonal _, ?_, ?_⟩
  · have hsub : H - lam1 • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![a - lam1, b - lam1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H]
    rw [hsub]
    exact Matrix.PosSemidef.diagonal
      (Fin.forall_fin_two.mpr ⟨sub_nonneg.mpr ha1, sub_nonneg.mpr hb1⟩)
  · have hsub : lamN • (1 : Matrix (Fin 2) (Fin 2) ℝ) - H =
        Matrix.diagonal ![lamN - a, lamN - b] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H]
    rw [hsub]
    exact Matrix.PosSemidef.diagonal
      (Fin.forall_fin_two.mpr ⟨sub_nonneg.mpr haN, sub_nonneg.mpr hbN⟩)

private lemma smoothStronglyConvex_quad_fin_two {a b : ℝ}
    (ha1 : 1 ≤ a) (ha3 : a ≤ 3) (hb1 : 1 ≤ b) (hb3 : b ≤ 3) :
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    SmoothStronglyConvexObjective
      (fun x ↦ (1 / 2) * (a * p0 x ^ 2 + b * p1 x ^ 2) + 2 * p0 x)
      (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) H x + e0)
      (fun _ ↦ H) 1 3 := by
  intro p0 p1 H e0
  refine ⟨by fun_prop, ?_, fun _ ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) H).hasFDerivAt.add_const e0,
    fun _ ↦ diagonal_fin_two_hasLoewnerBounds ha1 ha3 hb1 hb3, by norm_num, by norm_num⟩
  intro x
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := ((p0.hasFDerivAt (x := x)).pow 2).const_mul a
  have h2 := ((p1.hasFDerivAt (x := x)).pow 2).const_mul b
  have hq := (h1.add h2).const_mul (1 / 2)
  have hl := (p0.hasFDerivAt (x := x)).const_mul 2
  convert hq.add hl using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply, smul_eq_mul]
  rw [inner_add_left, real_inner_comm, Matrix.inner_toEuclideanCLM]
  simp [p0, p1, H, e0, Fin.sum_univ_two, dotProduct, Matrix.mulVec,
    EuclideanSpace.inner_eq_star_dotProduct]
  ring

/-- Unconditional non-degenerate joint-hypothesis witness for **Section 5** and **Algorithm 5.1**
on `N = 2`, `n = 2` with distinct strongly convex quadratic components (`lam1 = 1 < lamN = 3`),
proper alternating Hessian subsamples `N_H_seq k`, finite-time termination of `subsampledGradLoop`,
and sufficient-decrease step-size expansion via `finiteSumStepUpdate`. -/
theorem finiteSum_algorithm5_1_witness_fin_two :
    ∃ (params : FiniteSumParams)
      (f_i : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (grad_i : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (hess_i : Fin 2 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (N_H_seq : ℕ → Finset (Fin 2)),
      params.c = 1 / 2 ∧ params.etaBar = 1 / 2 ∧ params.tau = 1 / 2 ∧
      params.kappaGamma = 1 / 2 ∧ params.gamma0 = 1 ∧ params.tMax = 1 ∧
      f_i 0 ≠ f_i 1 ∧
      (∀ i : Fin 2, SmoothStronglyConvexObjective (f_i i) (grad_i i) (hess_i i) 1 3) ∧
      SmoothStronglyConvexObjective
        (finiteSumObjective 2 f_i) (finiteSumGrad 2 grad_i) (finiteSumHess 2 hess_i) 1 3 ∧
      (∀ k : ℕ, (N_H_seq k).card = 1 ∧ (N_H_seq k).card < 2) ∧
      (∀ x_seq : ℕ → EuclideanSpace ℝ (Fin 2),
        HasUniformlyBoundedSPDModel
          (fun k ↦ subsampledHess 2 hess_i (N_H_seq k) (x_seq k)) 1 3) ∧
      finiteSumGrad 2 grad_i 0 ≠ 0 ∧
      (∃ M : ℕ, ∀ (N_g_seq : ℕ → Finset (Fin 2)),
        (∀ i : ℕ,
          gradSampleSizeBound 2 2 2 (gammaIter params i) (1 / 2) ≤ ((N_g_seq i).card : ℝ)) →
        ∀ fuel ≥ M,
          let res := subsampledGradLoop params 2 grad_i N_g_seq 0 1 (1 / 4) fuel 0
          res.1 ≤ M ∧
          gammaIter params res.1 ≤ (1 : ℝ) * (1 / 4) * ‖res.2‖ ∧
          res.2 = subsampledGrad 2 grad_i (N_g_seq res.1) 0) ∧
      (let g := finiteSumGrad 2 grad_i 0
       let upd := finiteSumStepUpdate params (finiteSumObjective 2 f_i) 0 g (-g) (1 / 4)
       0 < upd.2 ∧ upd.2 ≤ params.tMax ∧ upd.2 = params.tau⁻¹ * (1 / 4)) := by
  let params : FiniteSumParams :=
    { c := 1 / 2
      etaBar := 1 / 2
      tau := 1 / 2
      kappaGamma := 1 / 2
      gamma0 := 1
      tMax := 1
      hc_pos := by norm_num
      hc_lt := by norm_num
      heta_pos := by norm_num
      heta_lt := by norm_num
      htau_pos := by norm_num
      htau_lt := by norm_num
      hkappa_pos := by norm_num
      hkappa_lt := by norm_num
      hgamma0_pos := by norm_num
      htmax_pos := by norm_num }
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  let H0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let H1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let f_i : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦
    if i = 0 then (1 / 2) * (1 * p0 x ^ 2 + 2 * p1 x ^ 2) + 2 * p0 x
    else (1 / 2) * (2 * p0 x ^ 2 + 3 * p1 x ^ 2) + 2 * p0 x
  let grad_i : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i x ↦
    if i = 0 then Matrix.toEuclideanCLM (𝕜 := ℝ) H0 x + e0
    else Matrix.toEuclideanCLM (𝕜 := ℝ) H1 x + e0
  let hess_i : Fin 2 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun i _ ↦
    if i = 0 then H0 else H1
  let N_H_seq : ℕ → Finset (Fin 2) := fun k ↦ if k % 2 = 0 then {0} else {1}
  have hf_distinct : f_i 0 ≠ f_i 1 := by
    intro heq
    have hval := congr_fun heq (WithLp.toLp 2 ![1, 0])
    simp [f_i, p0, p1] at hval
  have hf_comp : ∀ i : Fin 2, SmoothStronglyConvexObjective (f_i i) (grad_i i) (hess_i i) 1 3 := by
    intro i
    fin_cases i
    · simpa [f_i, grad_i, hess_i, H0, e0, p0, p1] using
        smoothStronglyConvex_quad_fin_two (a := 1) (b := 2)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simpa [f_i, grad_i, hess_i, H1, e0, p0, p1] using
        smoothStronglyConvex_quad_fin_two (a := 2) (b := 3)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf_sum : SmoothStronglyConvexObjective
      (finiteSumObjective 2 f_i) (finiteSumGrad 2 grad_i) (finiteSumHess 2 hess_i) 1 3 :=
    finiteSumObjective_smoothStronglyConvex (by norm_num) hf_comp
  have hNH_card : ∀ k : ℕ, (N_H_seq k).card = 1 ∧ (N_H_seq k).card < 2 := by
    intro k
    by_cases hk : k % 2 = 0 <;> simp [N_H_seq, hk]
  have hNH_model : ∀ x_seq : ℕ → EuclideanSpace ℝ (Fin 2),
      HasUniformlyBoundedSPDModel
        (fun k ↦ subsampledHess 2 hess_i (N_H_seq k) (x_seq k)) 1 3 := by
    intro x_seq
    exact subsampledHess_uniformlyBoundedSPD (by norm_num) hf_comp N_H_seq
      (fun k ↦ Finset.card_pos.mp (by rw [(hNH_card k).1]; norm_num)) x_seq
  have hgrad0 : finiteSumGrad 2 grad_i 0 = e0 := by
    apply WithLp.ofLp_injective 2
    ext j
    fin_cases j <;> simp [finiteSumGrad_apply, grad_i, e0]
  have hgrad_ne : finiteSumGrad 2 grad_i 0 ≠ 0 := by
    rw [hgrad0]
    intro h0
    have hval := congr_fun (congr_arg WithLp.ofLp h0) 0
    simp [e0] at hval
  have hbound : ∀ j : Fin 2, ‖grad_i j 0‖ ≤ (2 : ℝ) := by
    intro j
    have he0_norm : ‖e0‖ = 2 := by
      rw [EuclideanSpace.norm_eq]
      simp [e0, Fin.sum_univ_two]
    fin_cases j <;> simp [grad_i, he0_norm]
  obtain ⟨M, hM⟩ := subsampledGradLoop_terminates params 2 grad_i 0 (t := 1) (η := 1 / 4)
    (κ_fg := 2) (δ_g := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hbound hgrad_ne
  have hloop : ∃ M : ℕ, ∀ (N_g_seq : ℕ → Finset (Fin 2)),
      (∀ i : ℕ,
        gradSampleSizeBound 2 2 2 (gammaIter params i) (1 / 2) ≤ ((N_g_seq i).card : ℝ)) →
      ∀ fuel ≥ M,
        let res := subsampledGradLoop params 2 grad_i N_g_seq 0 1 (1 / 4) fuel 0
        res.1 ≤ M ∧
        gammaIter params res.1 ≤ (1 : ℝ) * (1 / 4) * ‖res.2‖ ∧
        res.2 = subsampledGrad 2 grad_i (N_g_seq res.1) 0 := by
    refine ⟨M, fun N_g_seq hcard fuel hfuel ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hM N_g_seq hcard fuel hfuel
    exact ⟨h1, h2, subsampledGradLoop_snd_eq params 2 grad_i N_g_seq 0 1 (1 / 4) fuel 0⟩
  have hstep :
      let g := finiteSumGrad 2 grad_i 0
      let upd := finiteSumStepUpdate params (finiteSumObjective 2 f_i) 0 g (-g) (1 / 4)
      0 < upd.2 ∧ upd.2 ≤ params.tMax ∧ upd.2 = params.tau⁻¹ * (1 / 4) := by
    dsimp only
    set g := finiteSumGrad 2 grad_i 0
    have hsuff : finiteSumObjective 2 f_i (0 + (1 / 4 : ℝ) • (-g)) ≤
        finiteSumObjective 2 f_i 0 + params.c * (1 / 4 : ℝ) * ⟪-g, g⟫_ℝ := by
      have hg_sq : ⟪-g, g⟫_ℝ = -4 := by
        rw [hgrad0, inner_neg_left, EuclideanSpace.inner_eq_star_dotProduct]
        simp [e0, Fin.sum_univ_two, dotProduct]
        norm_num
      have hx : 0 + (1 / 4 : ℝ) • (-g) = WithLp.toLp 2 ![-1 / 2, 0] := by
        rw [hgrad0]
        apply WithLp.ofLp_injective 2
        ext j
        fin_cases j <;> simp [e0]
        norm_num
      have hf0 : finiteSumObjective 2 f_i 0 = 0 := by
        simp [finiteSumObjective_apply, f_i, p0, p1]
      have hf1 : finiteSumObjective 2 f_i (0 + (1 / 4 : ℝ) • (-g)) = -13 / 16 := by
        rw [hx]
        simp [finiteSumObjective_apply, f_i, p0, p1]
        norm_num
      rw [hf0, hf1, hg_sq]
      simp [params]
      norm_num
    obtain ⟨hmem1, hmem2⟩ := finiteSumStepUpdate_stepsize_mem params (finiteSumObjective 2 f_i)
      0 g (-g) (t := 1 / 4) (by norm_num) (by simp [params]; norm_num)
    have hexp := finiteSumStepUpdate_stepsize_eq_inv_mul params
      (f := finiteSumObjective 2 f_i) (x := 0) (g := g) (s := -g) (t := 1 / 4)
      (by simp [params]; norm_num) hsuff
    exact ⟨hmem1, hmem2, hexp⟩
  exact ⟨params, f_i, grad_i, hess_i, N_H_seq,
    rfl, rfl, rfl, rfl, rfl, rfl,
    hf_distinct, hf_comp, hf_sum, hNH_card, hNH_model, hgrad_ne, hloop, hstep⟩

end Algorithm5_1Witness

end Papers.arxiv_2205_06710
