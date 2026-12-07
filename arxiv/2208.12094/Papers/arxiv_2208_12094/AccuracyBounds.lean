module

/- Source paper attribution (adapted work):
Manuel Berkemeier, Sebastian Peitz, "Multi-Objective Trust-Region Filter Method for Nonlinear
Constraints using Inexact Gradients", arXiv:2208.12094 (v2, 2023-04-19),
https://arxiv.org/abs/2208.12094. Copyright © 2022 Manuel Berkemeier, Sebastian Peitz.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. -/

public import Papers.arxiv_2208_12094.Algorithm

import Papers.arxiv_2208_12094.KKTConvergence

/-!
# Gradient Bounds, Accuracy Requirements, Constraint Violation Bounds, and Criticality Routine

Formalization of uniform gradient bounds, constraint-model accuracy requirements, constraint
violation upper bounds, Criticality Routine loop bounds, and infinite Criticality Routine
convergence from Manuel Berkemeier and Sebastian Peitz, *Multi-Objective Trust-Region Filter
Method for Nonlinear Constraints using Inexact Gradients* (`arXiv:2208.12094v2`).

## Main declarations

- **Uniform gradient bounds**: `exists_gradient_bound_on_compact`,
  `exists_family_gradient_bound_on_compact`, `bounded_model_gradients`.
- **Accuracy requirements**: `accConst`, `linConViolation`, `linConViolation_le_accConst_mul`,
  `linConViolation_le_accConst_sq`, `accuracy_requirements_normal`,
  `accuracy_requirements_normal_sq`, `accuracy_requirements_step_sq`.
- **First constraint-violation bound**: `infeasibility_le_linConViolation_add_grad`,
  `infeasibility_le_mul_seminorm`, `bound_on_constraint_violation1`,
  `exists_bound_on_constraint_violation1`.
- **Second constraint-violation bound**: `cUbθConst`, `infeasibility_le_cUbθ_max_pow`,
  `infeasibility_add_step_le_cUbθ_sq`, `bound_on_constraint_violation2`,
  `exists_bound_on_constraint_violation2`.
- **Criticality Routine bounds**: `critRoutine_inloop_bounds`,
  `critRoutineFinite_inloop_bounds`, `bound_on_constraint_violation1_finCrit`,
  `bound_on_constraint_violation2_finCrit`.
- **Infinite Criticality Routine and KKT limit**: `infinite_crit_routine`,
  `infinite_crit_routine_isMultiobjectiveKKT`.

## Source correspondence

Anchored to (`arXiv:2208.12094v2`):
`multiobjective_trust_region_filter_method_for_nonlinear_constraints_using_inexact_gradients.tex`

- Corollary 2 (`.tex:1643-1690`):
  `exists_gradient_bound_on_compact`, `bounded_model_gradients`.
- Lemma 3 and Eqs. `(4.1)-(4.2)` (`.tex:1724-1774`):
  `accConst`, `linConViolation`, `linConViolation_le_accConst_mul`,
  `linConViolation_le_accConst_sq`, `accuracy_requirements_normal`,
  `accuracy_requirements_normal_sq`, `accuracy_requirements_step_sq`.
- Lemma 4 and Eq. `(4.4)` (`.tex:1834-1860`):
  `infeasibility_le_linConViolation_add_grad`, `infeasibility_le_mul_seminorm`,
  `bound_on_constraint_violation1`, `exists_bound_on_constraint_violation1`.
- Lemma 5 and Eq. `(4.5)` (`.tex:1870-1891`):
  `cUbθConst`, `infeasibility_le_cUbθ_max_pow`, `infeasibility_add_step_le_cUbθ_sq`,
  `bound_on_constraint_violation2`, `exists_bound_on_constraint_violation2`.
- Corollary 3 and Eqs. `(4.7)-(4.8)` (`.tex:1958-1993`): `critRoutine_inloop_bounds`,
  `critRoutineFinite_inloop_bounds`, `bound_on_constraint_violation1_finCrit`,
  `bound_on_constraint_violation2_finCrit`.
- Lemma 6 (`.tex:2090-2113`): `infinite_crit_routine`,
  `infinite_crit_routine_isMultiobjectiveKKT`.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2208_12094

/-! ### 1. Uniform Gradient Bound -/

section UniformGradientBounds

variable {n K M P : ℕ}

/-- Any function with Lipschitz gradient on a compact set `Kset ⊆ ℝⁿ` admits a positive uniform
upper bound on `‖gradient f x‖` over `Kset`. -/
theorem exists_gradient_bound_on_compact {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Kset : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    (hK : IsCompact Kset) (hf : IsSmoothLipGradOn f Kset L) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ Kset, ‖gradient f x‖ ≤ B := by
  rcases Kset.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, zero_lt_one, fun _ hx ↦ False.elim hx⟩
  · obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall x₀
    let R' : ℝ := max R 0
    have hR'_nn : 0 ≤ R' := le_max_right R 0
    refine ⟨‖gradient f x₀‖ + L * R' + 1, by positivity [hf.L_pos], fun x hx ↦ ?_⟩
    have hdist : ‖x - x₀‖ ≤ R' :=
      (dist_eq_norm x x₀ ▸ Metric.mem_closedBall.mp (hKR hx)).trans (le_max_left R 0)
    have hlip := hf.lipschitzOnWith.dist_le_mul x hx x₀ hx₀
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hf.L_pos.le] at hlip
    have htri : ‖gradient f x‖ ≤ ‖gradient f x₀‖ + ‖gradient f x - gradient f x₀‖ := by
      simpa using norm_add_le (gradient f x₀) (gradient f x - gradient f x₀)
    have hmul : L * ‖x - x₀‖ ≤ L * R' := mul_le_mul_of_nonneg_left hdist hf.L_pos.le
    linarith

/-- Any finite family of functions with Lipschitz gradients on a compact set `Kset ⊆ ℝⁿ` admits a
common positive uniform upper bound on all component gradient norms over `Kset`. -/
theorem exists_family_gradient_bound_on_compact {m : ℕ}
    {F : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {Kset : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    (hK : IsCompact Kset) (hF : IsSmoothLipGradFamilyOn F Kset L) :
    ∃ B : ℝ, 0 < B ∧ ∀ l : Fin m, ∀ x ∈ Kset, ‖gradient (F l) x‖ ≤ B := by
  rw [isSmoothLipGradFamilyOn_def] at hF
  choose B _ hB_le using fun l ↦ exists_gradient_bound_on_compact hK (hF.2 l)
  exact ⟨1 + finMaxZero B, by linarith [zero_le_finMaxZero B],
    fun l x hx ↦ (hB_le l x hx).trans ((le_finMaxZero B l).trans (by linarith))⟩

/-- **Uniform gradient bound**:
under `AssClosedBoundedSmooth` and `IsFullyLinearProblemModels`, there is a uniform constant
`cUbj > 0` bounding the Euclidean norms of all true and surrogate gradients, as well as the `ℓ_∞`
norms of all surrogate gradients, at every iterate `run.xSeq k`. -/
theorem bounded_model_gradients [NeZero K] {prob : MultiobjectiveProblem n K M P}
    {C : AlgorithmConstants} (run : TrustRegionFilterRun n K M P prob C)
    {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH : ℝ}
    (hcb : AssClosedBoundedSmooth prob run.covering Lf Lg Lh)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH) :
    ∃ cUbj : ℝ, 0 < cUbj ∧ ∀ k : ℕ,
      (∀ l : Fin K, ‖gradient (prob.obj l) (run.xSeq k)‖ ≤ cUbj ∧
        ‖gradient (run.mf k l) (run.xSeq k)‖ ≤ cUbj ∧
        normInfSeminorm n (gradient (run.mf k l) (run.xSeq k)) ≤ cUbj) ∧
      (∀ j : Fin P, ‖gradient (prob.ineqCon j) (run.xSeq k)‖ ≤ cUbj ∧
        ‖gradient (run.mg k j) (run.xSeq k)‖ ≤ cUbj ∧
        normInfSeminorm n (gradient (run.mg k j) (run.xSeq k)) ≤ cUbj) ∧
      (∀ i : Fin M, ‖gradient (prob.eqCon i) (run.xSeq k)‖ ≤ cUbj ∧
        ‖gradient (run.mh k i) (run.xSeq k)‖ ≤ cUbj ∧
        normInfSeminorm n (gradient (run.mh k i) (run.xSeq k)) ≤ cUbj) := by
  obtain ⟨Kset, hK_comp, hSK, hsm⟩ := (assClosedBoundedSmooth_iff ..).mp hcb
  obtain ⟨hsf, hsg, hsh⟩ := (isProblemSmoothOn_def ..).mp hsm
  obtain ⟨Bf, hBf_pos, hBf⟩ := exists_family_gradient_bound_on_compact hK_comp hsf
  obtain ⟨Bg, _, hBg⟩ := exists_family_gradient_bound_on_compact hK_comp hsg
  obtain ⟨Bh, _, hBh⟩ := exists_family_gradient_bound_on_compact hK_comp hsh
  let B : ℝ := max Bf (max Bg Bh)
  let edotMax : ℝ := max edotF (max edotG edotH)
  have hB_pos : 0 < B := lt_of_lt_of_le hBf_pos (le_max_left Bf _)
  have hedotF_pos : 0 < edotF :=
    ((isFullyLinearVecOn_def ..).mp (((isFullyLinearProblemModels_def ..).mp hfl).2.2.2 0).1).2.1
  have hedMax_pos : 0 < edotMax := lt_of_lt_of_le hedotF_pos (le_max_left edotF _)
  let cUbj : ℝ := B + edotMax * C.ΔMax
  refine ⟨cUbj, add_pos hB_pos (mul_pos hedMax_pos C.hΔMax_pos), fun k ↦ ?_⟩
  have hxK : run.xSeq k ∈ Kset := hSK (run.iterate_mem_covering k)
  have hxBall : run.xSeq k ∈
      trustRegionBall (run.νTr k) (run.xSeq k) (run.ΔSeq k) ∩ run.covering :=
    ⟨self_mem_trustRegionBall (run.νTr k) (run.xSeq k) (run.hΔ_pos k).le,
      run.iterate_mem_covering k⟩
  have hΔ_le : run.ΔSeq k ≤ C.ΔMax := (run.hΔ_le_ΔBar k).trans (run.hΔBar_le_ΔMax k)
  rcases ((isFullyLinearProblemModels_def ..).mp hfl).2.2.2 k with ⟨hmf, hmg, hmh, -⟩
  rw [isFullyLinearVecOn_def] at hmf hmg hmh
  have hstep : ∀ {φ m : EuclideanSpace ℝ (Fin n) → ℝ} {edot : ℝ},
      ‖gradient φ (run.xSeq k)‖ ≤ B →
      ‖gradient φ (run.xSeq k) - gradient m (run.xSeq k)‖ ≤ edot * run.ΔSeq k →
      edot ≤ edotMax →
      ‖gradient φ (run.xSeq k)‖ ≤ cUbj ∧ ‖gradient m (run.xSeq k)‖ ≤ cUbj ∧
        normInfSeminorm n (gradient m (run.xSeq k)) ≤ cUbj := by
    intro φ m edot htrue herr hed
    have htri : ‖gradient m (run.xSeq k)‖ ≤
        ‖gradient φ (run.xSeq k)‖ + ‖gradient φ (run.xSeq k) - gradient m (run.xSeq k)‖ := by
      simpa [sub_sub_cancel] using
        norm_sub_le (gradient φ (run.xSeq k)) (gradient φ (run.xSeq k) - gradient m (run.xSeq k))
    have herr_le : edot * run.ΔSeq k ≤ edotMax * C.ΔMax :=
      (mul_le_mul_of_nonneg_right hed (run.hΔ_pos k).le).trans
        (mul_le_mul_of_nonneg_left hΔ_le hedMax_pos.le)
    have hm2 : ‖gradient m (run.xSeq k)‖ ≤ cUbj := by linarith
    exact ⟨by linarith [mul_pos hedMax_pos C.hΔMax_pos], hm2,
      (normInfSeminorm_le_normTwoSeminorm n _).trans (by simpa using hm2)⟩
  exact ⟨fun l ↦ hstep ((hBf l _ hxK).trans (le_max_left _ _))
      ((hmf.2.2.2 l).gradient_error_le hxBall) (le_max_left _ _),
    fun j ↦ hstep ((hBg j _ hxK).trans ((le_max_left _ _).trans (le_max_right _ _)))
      ((hmg.2.2.2 j).gradient_error_le hxBall) ((le_max_left _ _).trans (le_max_right _ _)),
    fun i ↦ hstep ((hBh i _ hxK).trans ((le_max_right _ _).trans (le_max_right _ _)))
      ((hmh.2.2.2 i).gradient_error_le hxBall) ((le_max_right _ _).trans (le_max_right _ _))⟩

end UniformGradientBounds

/-! ### 2. Accuracy Requirements -/

section AccuracyRequirements

variable {n K M P : ℕ}

/-- Accuracy constant `c_acc := c * max edotG edotH`. -/
def accConst (c edotG edotH : ℝ) : ℝ := c * max edotG edotH
/-- Definitional unfolding of `accConst`. -/
lemma accConst_def (c edotG edotH : ℝ) : accConst c edotG edotH = c * max edotG edotH := by rfl
/-- Evaluation rule for `accConst`. -/
@[simp, grind =] lemma accConst_apply (c edotG edotH : ℝ) :
    accConst c edotG edotH = c * max edotG edotH := by rfl

/-- Positivity of `accConst` when `0 < c` and `0 < max edotG edotH`. -/
theorem accConst_pos {c edotG edotH : ℝ} (hc : 0 < c) (hedot : 0 < max edotG edotH) :
    0 < accConst c edotG edotH := by rw [accConst_apply]; exact mul_pos hc hedot

/-- Nonnegativity of `accConst` when `0 ≤ c` and `0 ≤ max edotG edotH`. -/
theorem accConst_nonneg {c edotG edotH : ℝ} (hc : 0 ≤ c) (hedot : 0 ≤ max edotG edotH) :
    0 ≤ accConst c edotG edotH := by rw [accConst_apply]; exact mul_nonneg hc hedot

/-- Nonnegative linearized constraint violation of `prob` at `x` along step `v`:
`max(0, max_i |h_i(x) + ⟪∇ h_i(x), v⟫|, max_j (g_j(x) + ⟪∇ g_j(x), v⟫))`. -/
noncomputable def linConViolation (prob : MultiobjectiveProblem n K M P)
    (x v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max (finMaxZero fun i ↦ |prob.eqCon i x + ⟪gradient (prob.eqCon i) x, v⟫_ℝ|)
    (finMaxZero fun j ↦ prob.ineqCon j x + ⟪gradient (prob.ineqCon j) x, v⟫_ℝ)

/-- Definitional unfolding of `linConViolation`. -/
lemma linConViolation_def (prob : MultiobjectiveProblem n K M P) (x v : EuclideanSpace ℝ (Fin n)) :
    linConViolation prob x v =
      max (finMaxZero fun i ↦ |prob.eqCon i x + ⟪gradient (prob.eqCon i) x, v⟫_ℝ|)
        (finMaxZero fun j ↦ prob.ineqCon j x + ⟪gradient (prob.ineqCon j) x, v⟫_ℝ) := by rfl

/-- `linConViolation prob x v` is always nonnegative. -/
theorem linConViolation_nonneg (prob : MultiobjectiveProblem n K M P)
    (x v : EuclideanSpace ℝ (Fin n)) : 0 ≤ linConViolation prob x v := by
  rw [linConViolation_def prob x v]
  exact le_max_of_le_left (zero_le_finMaxZero _)

/-- Every linearized equality residual is bounded above by `linConViolation`. -/
theorem abs_eqCon_add_inner_le_linConViolation (prob : MultiobjectiveProblem n K M P)
    (x v : EuclideanSpace ℝ (Fin n)) (i : Fin M) :
    |prob.eqCon i x + ⟪gradient (prob.eqCon i) x, v⟫_ℝ| ≤ linConViolation prob x v :=
  le_max_of_le_left (le_finMaxZero (fun l ↦ |prob.eqCon l x + ⟪gradient (prob.eqCon l) x, v⟫_ℝ|) i)

/-- Every linearized inequality value is bounded above by `linConViolation`. -/
theorem ineqCon_add_inner_le_linConViolation (prob : MultiobjectiveProblem n K M P)
    (x v : EuclideanSpace ℝ (Fin n)) (j : Fin P) :
    prob.ineqCon j x + ⟪gradient (prob.ineqCon j) x, v⟫_ℝ ≤ linConViolation prob x v :=
  le_max_of_le_right
    (le_finMaxZero (fun l ↦ prob.ineqCon l x + ⟪gradient (prob.ineqCon l) x, v⟫_ℝ) j)

/-- Characterization of upper bounds on `linConViolation`. -/
@[grind =] lemma linConViolation_le_iff (prob : MultiobjectiveProblem n K M P)
    {x v : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    linConViolation prob x v ≤ r ↔
      0 ≤ r ∧ (∀ i, |prob.eqCon i x + ⟪gradient (prob.eqCon i) x, v⟫_ℝ| ≤ r) ∧
        (∀ j, prob.ineqCon j x + ⟪gradient (prob.ineqCon j) x, v⟫_ℝ ≤ r) := by
  simp only [linConViolation_def, max_le_iff, finMaxZero_le_iff]; tauto

/-- Pointwise accuracy requirement: for fully linear, interpolating
constraint models `(mg, mh)` at `(x, Δ)` with `x ∈ S`, `0 ≤ Δ`, and `c`-equivalent seminorm `νTr`,
every step `v` with `x + v ∈ approxLinearizedFeasibleSet mh mg x` obeys
`linConViolation prob x v ≤ accConst c edotG edotH * Δ * νTr v`. -/
theorem linConViolation_le_accConst_mul {prob : MultiobjectiveProblem n K M P}
    {mg : Fin P → EuclideanSpace ℝ (Fin n) → ℝ} {mh : Fin M → EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x v : EuclideanSpace ℝ (Fin n)}
    {νTr : Seminorm ℝ (EuclideanSpace ℝ (Fin n))} {c Δ eg edotG LhatG eh edotH LhatH : ℝ}
    (hν : IsEquivNorm c νTr)
    (hfl_g : IsFullyLinearVecOn prob.ineqCon mg S x Δ νTr eg edotG LhatG)
    (hfl_h : IsFullyLinearVecOn prob.eqCon mh S x Δ νTr eh edotH LhatH)
    (hint_g : IsInterpolatingVecAt prob.ineqCon mg x)
    (hint_h : IsInterpolatingVecAt prob.eqCon mh x)
    (hxS : x ∈ S) (hΔ : 0 ≤ Δ) (hv : x + v ∈ approxLinearizedFeasibleSet mh mg x) :
    linConViolation prob x v ≤ accConst c edotG edotH * Δ * νTr v := by
  rw [isFullyLinearVecOn_def] at hfl_g hfl_h
  rw [isInterpolatingVecAt_def] at hint_g hint_h
  have hacc_pos := accConst_pos hν.pos (lt_of_lt_of_le hfl_g.2.1 (le_max_left edotG edotH))
  have hxBall : x ∈ trustRegionBall νTr x Δ ∩ S := ⟨self_mem_trustRegionBall νTr x hΔ, hxS⟩
  obtain ⟨hv_h, hv_g⟩ := (add_mem_approxLinearizedFeasibleSet_iff mh mg).mp hv
  rw [linConViolation_le_iff]
  refine ⟨mul_nonneg (mul_nonneg hacc_pos.le hΔ) (apply_nonneg νTr v), fun i ↦ ?_, fun j ↦ ?_⟩
  · have hi : prob.eqCon i x + ⟪gradient (mh i) x, v⟫_ℝ = 0 := by rw [← hint_h i]; exact hv_h i
    rw [show prob.eqCon i x + ⟪gradient (prob.eqCon i) x, v⟫_ℝ =
        ⟪gradient (prob.eqCon i) x - gradient (mh i) x, v⟫_ℝ by rw [inner_sub_left]; linarith]
    calc |⟪gradient (prob.eqCon i) x - gradient (mh i) x, v⟫_ℝ|
        ≤ ‖gradient (prob.eqCon i) x - gradient (mh i) x‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ (edotH * Δ) * (c * νTr v) :=
          mul_le_mul ((hfl_h.2.2.2 i).gradient_error_le hxBall) (hν.norm_le_mul v)
            (norm_nonneg v) (mul_nonneg hfl_h.2.1.le hΔ)
      _ = (c * edotH) * Δ * νTr v := by ring
      _ ≤ accConst c edotG edotH * Δ * νTr v := by
          rw [accConst_apply]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right edotG edotH) hν.pos.le) hΔ)
            (apply_nonneg νTr v)
  · have hj : prob.ineqCon j x + ⟪gradient (mg j) x, v⟫_ℝ ≤ 0 := by rw [← hint_g j]; exact hv_g j
    calc prob.ineqCon j x + ⟪gradient (prob.ineqCon j) x, v⟫_ℝ
        ≤ ⟪gradient (prob.ineqCon j) x - gradient (mg j) x, v⟫_ℝ := by rw [inner_sub_left]; linarith
      _ ≤ |⟪gradient (prob.ineqCon j) x - gradient (mg j) x, v⟫_ℝ| := le_abs_self _
      _ ≤ ‖gradient (prob.ineqCon j) x - gradient (mg j) x‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ (edotG * Δ) * (c * νTr v) :=
          mul_le_mul ((hfl_g.2.2.2 j).gradient_error_le hxBall) (hν.norm_le_mul v)
            (norm_nonneg v) (mul_nonneg hfl_g.2.1.le hΔ)
      _ = (c * edotG) * Δ * νTr v := by ring
      _ ≤ accConst c edotG edotH * Δ * νTr v := by
          rw [accConst_apply]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_left edotG edotH) hν.pos.le) hΔ)
            (apply_nonneg νTr v)

/-- Pointwise squared accuracy requirement: if `νTr v ≤ Δ`, then
`linConViolation prob x v ≤ accConst c edotG edotH * Δ ^ 2`. -/
theorem linConViolation_le_accConst_sq {prob : MultiobjectiveProblem n K M P}
    {mg : Fin P → EuclideanSpace ℝ (Fin n) → ℝ} {mh : Fin M → EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x v : EuclideanSpace ℝ (Fin n)}
    {νTr : Seminorm ℝ (EuclideanSpace ℝ (Fin n))} {c Δ eg edotG LhatG eh edotH LhatH : ℝ}
    (hν : IsEquivNorm c νTr)
    (hfl_g : IsFullyLinearVecOn prob.ineqCon mg S x Δ νTr eg edotG LhatG)
    (hfl_h : IsFullyLinearVecOn prob.eqCon mh S x Δ νTr eh edotH LhatH)
    (hint_g : IsInterpolatingVecAt prob.ineqCon mg x)
    (hint_h : IsInterpolatingVecAt prob.eqCon mh x)
    (hxS : x ∈ S) (hv : x + v ∈ approxLinearizedFeasibleSet mh mg x) (hv_le : νTr v ≤ Δ) :
    linConViolation prob x v ≤ accConst c edotG edotH * Δ ^ 2 := by
  have hΔ : 0 ≤ Δ := (apply_nonneg νTr v).trans hv_le
  have hedG : 0 < edotG := ((isFullyLinearVecOn_def ..).mp hfl_g).2.1
  have hacc_nn := (accConst_pos hν.pos (lt_of_lt_of_le hedG (le_max_left edotG edotH))).le
  calc linConViolation prob x v
      ≤ accConst c edotG edotH * Δ * νTr v :=
        linConViolation_le_accConst_mul hν hfl_g hfl_h hint_g hint_h hxS hΔ hv
    _ ≤ accConst c edotG edotH * Δ * Δ := mul_le_mul_of_nonneg_left hv_le (mul_nonneg hacc_nn hΔ)
    _ = accConst c edotG edotH * Δ ^ 2 := by ring

section RunAccuracy

variable [NeZero K] {prob : MultiobjectiveProblem n K M P} {C : AlgorithmConstants}
  (run : TrustRegionFilterRun n K M P prob C)
  {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH : ℝ}

/-- **Normal-step accuracy**: on a `TrustRegionFilterRun`,
every step `nStep` with `run.xSeq k + nStep ∈ run.linFeas k` satisfies the linearized constraint
accuracy bound for both `run.ΔSeq k` and `run.ΔBarSeq k`. -/
theorem accuracy_requirements_normal
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    {k : ℕ} {nStep : EuclideanSpace ℝ (Fin n)} (hn : run.xSeq k + nStep ∈ run.linFeas k) :
    linConViolation prob (run.xSeq k) nStep ≤
        accConst c edotG edotH * run.ΔSeq k * run.νTr k nStep ∧
      linConViolation prob (run.xSeq k) nStep ≤
        accConst c edotG edotH * run.ΔBarSeq k * run.νTr k nStep := by
  rw [run.linFeas_def] at hn
  rcases ((isFullyLinearProblemModels_def ..).mp hfl).2.2.2 k with
    ⟨-, hmg, hmh, -, hint_g, hint_h⟩
  have h1 := linConViolation_le_accConst_mul (hnorms.tr k) hmg hmh hint_g hint_h
    (run.iterate_mem_covering k) (run.hΔ_pos k).le hn
  have hedG : 0 < edotG := ((isFullyLinearVecOn_def ..).mp hmg).2.1
  have hacc_nn : 0 ≤ accConst c edotG edotH :=
    (accConst_pos (hnorms.tr k).pos (lt_of_lt_of_le hedG (le_max_left edotG edotH))).le
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (run.hΔ_le_ΔBar k) hacc_nn) (apply_nonneg _ _))⟩

/-- **Squared normal-step accuracy**: on a
`TrustRegionFilterRun`, any step `nStep` with `run.xSeq k + nStep ∈ run.linFeas k` and
`run.νTr k nStep ≤ run.ΔBarSeq k` obeys
`linConViolation prob (run.xSeq k) nStep ≤ accConst c edotG edotH * (run.ΔBarSeq k) ^ 2`. -/
theorem accuracy_requirements_normal_sq
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    {k : ℕ} {nStep : EuclideanSpace ℝ (Fin n)} (hn : run.xSeq k + nStep ∈ run.linFeas k)
    (hbd : run.νTr k nStep ≤ run.ΔBarSeq k) :
    linConViolation prob (run.xSeq k) nStep ≤ accConst c edotG edotH * (run.ΔBarSeq k) ^ 2 := by
  have h2 := (accuracy_requirements_normal run hnorms hfl hn).2
  have hedG : 0 < edotG :=
    ((isFullyLinearVecOn_def ..).mp
      (((isFullyLinearProblemModels_def ..).mp hfl).2.2.2 k).2.1).2.1
  have hacc_nn : 0 ≤ accConst c edotG edotH :=
    (accConst_pos (hnorms.tr k).pos (lt_of_lt_of_le hedG (le_max_left edotG edotH))).le
  calc linConViolation prob (run.xSeq k) nStep
      ≤ accConst c edotG edotH * run.ΔBarSeq k * run.νTr k nStep := h2
    _ ≤ accConst c edotG edotH * run.ΔBarSeq k * run.ΔBarSeq k :=
        mul_le_mul_of_nonneg_left hbd (mul_nonneg hacc_nn (run.ΔBar_pos k).le)
    _ = accConst c edotG edotH * (run.ΔBarSeq k) ^ 2 := by ring

/-- **Composite trial-step accuracy**: on every
non-restoration iteration `k ∉ run.restoreIndices`, the composite trial step `run.sSeq k` obeys
`linConViolation prob (run.xSeq k) (run.sSeq k) ≤ accConst c edotG edotH * (run.ΔSeq k) ^ 2`. -/
theorem accuracy_requirements_step_sq
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    {k : ℕ} (hkR : k ∉ run.restoreIndices) :
    linConViolation prob (run.xSeq k) (run.sSeq k) ≤
      accConst c edotG edotH * (run.ΔSeq k) ^ 2 := by
  rcases ((isFullyLinearProblemModels_def ..).mp hfl).2.2.2 k with
    ⟨-, hmg, hmh, -, hint_g, hint_h⟩
  have hmem := (run.hnonrestore_step_mem k hkR).2
  rw [← run.sSeq_def k] at hmem
  exact linConViolation_le_accConst_sq (hnorms.tr k) hmg hmh hint_g hint_h
    (run.iterate_mem_covering k) hmem.1 (by simpa [mem_trustRegionBall_iff] using hmem.2)

end RunAccuracy

end AccuracyRequirements

/-! ### 3. First Bound on Constraint Violation -/

section ConstraintViolationBound1

variable {n K M P : ℕ}

/-- Pointwise triangle-inequality and Cauchy–Schwarz comparison between constraint violation and
linearized constraint violation: if all constraint gradients at `x` have norm at most `cUbj ≥ 0`,
then `prob.infeasibility x ≤ linConViolation prob x v + cUbj * ‖v‖`. -/
theorem infeasibility_le_linConViolation_add_grad {prob : MultiobjectiveProblem n K M P}
    {x v : EuclideanSpace ℝ (Fin n)} {cUbj : ℝ} (hcUbj : 0 ≤ cUbj)
    (hgrad_h : ∀ i : Fin M, ‖gradient (prob.eqCon i) x‖ ≤ cUbj)
    (hgrad_g : ∀ j : Fin P, ‖gradient (prob.ineqCon j) x‖ ≤ cUbj) :
    prob.infeasibility x ≤ linConViolation prob x v + cUbj * ‖v‖ := by
  rw [prob.infeasibility_le_iff]
  refine ⟨add_nonneg (linConViolation_nonneg prob x v) (mul_nonneg hcUbj (norm_nonneg v)),
    fun i ↦ ?_, fun j ↦ ?_⟩
  · calc |prob.eqCon i x|
        = |(prob.eqCon i x + ⟪gradient (prob.eqCon i) x, v⟫_ℝ) -
            ⟪gradient (prob.eqCon i) x, v⟫_ℝ| := by ring_nf
      _ ≤ |prob.eqCon i x + ⟪gradient (prob.eqCon i) x, v⟫_ℝ| +
            |⟪gradient (prob.eqCon i) x, v⟫_ℝ| := abs_sub _ _
      _ ≤ linConViolation prob x v + ‖gradient (prob.eqCon i) x‖ * ‖v‖ :=
          add_le_add (abs_eqCon_add_inner_le_linConViolation prob x v i)
            (abs_real_inner_le_norm _ _)
      _ ≤ linConViolation prob x v + cUbj * ‖v‖ := by gcongr; exact hgrad_h i
  · calc prob.ineqCon j x
        = (prob.ineqCon j x + ⟪gradient (prob.ineqCon j) x, v⟫_ℝ) -
            ⟪gradient (prob.ineqCon j) x, v⟫_ℝ := by ring
      _ ≤ (prob.ineqCon j x + ⟪gradient (prob.ineqCon j) x, v⟫_ℝ) +
            |⟪gradient (prob.ineqCon j) x, v⟫_ℝ| := by
          linarith [neg_le_abs ⟪gradient (prob.ineqCon j) x, v⟫_ℝ]
      _ ≤ linConViolation prob x v + ‖gradient (prob.ineqCon j) x‖ * ‖v‖ :=
          add_le_add (ineqCon_add_inner_le_linConViolation prob x v j)
            (abs_real_inner_le_norm _ _)
      _ ≤ linConViolation prob x v + cUbj * ‖v‖ := by gcongr; exact hgrad_g j

/-- Pointwise seminorm bound: combining `infeasibility_le_linConViolation_add_grad` with
`IsEquivNorm c νTr` and the accuracy requirement gives
`prob.infeasibility x ≤ (accConst c edotG edotH * Δ + cUbj * c) * νTr v`. -/
theorem infeasibility_le_mul_seminorm {prob : MultiobjectiveProblem n K M P}
    {x v : EuclideanSpace ℝ (Fin n)} {νTr : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {c edotG edotH Δ cUbj : ℝ} (hν : IsEquivNorm c νTr) (hcUbj : 0 ≤ cUbj)
    (hgrad_h : ∀ i : Fin M, ‖gradient (prob.eqCon i) x‖ ≤ cUbj)
    (hgrad_g : ∀ j : Fin P, ‖gradient (prob.ineqCon j) x‖ ≤ cUbj)
    (hacc : linConViolation prob x v ≤ accConst c edotG edotH * Δ * νTr v) :
    prob.infeasibility x ≤ (accConst c edotG edotH * Δ + cUbj * c) * νTr v := by
  calc prob.infeasibility x
      ≤ linConViolation prob x v + cUbj * ‖v‖ :=
        infeasibility_le_linConViolation_add_grad hcUbj hgrad_h hgrad_g
    _ ≤ accConst c edotG edotH * Δ * νTr v + cUbj * (c * νTr v) :=
        add_le_add hacc (mul_le_mul_of_nonneg_left (hν.norm_le_mul v) hcUbj)
    _ = (accConst c edotG edotH * Δ + cUbj * c) * νTr v := by ring

section RunBound1

variable [NeZero K] {prob : MultiobjectiveProblem n K M P} {C : AlgorithmConstants}
  (run : TrustRegionFilterRun n K M P prob C)
  {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH : ℝ}

/-- **First bound on constraint violation**: explicit-constant form on a `TrustRegionFilterRun`
for both
`run.ΔSeq k` and `run.ΔBarSeq k`. -/
theorem bound_on_constraint_violation1 {cUbj : ℝ}
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    (hcUbj : 0 ≤ cUbj) {k : ℕ}
    (hgrad_h : ∀ i : Fin M, ‖gradient (prob.eqCon i) (run.xSeq k)‖ ≤ cUbj)
    (hgrad_g : ∀ j : Fin P, ‖gradient (prob.ineqCon j) (run.xSeq k)‖ ≤ cUbj)
    {nStep : EuclideanSpace ℝ (Fin n)} (hn : run.xSeq k + nStep ∈ run.linFeas k) :
    run.θ k ≤ (accConst c edotG edotH * run.ΔSeq k + cUbj * c) * run.νTr k nStep ∧
      run.θ k ≤ (accConst c edotG edotH * run.ΔBarSeq k + cUbj * c) * run.νTr k nStep := by
  obtain ⟨h1, h2⟩ := accuracy_requirements_normal run hnorms hfl hn
  rw [run.θ_def k]
  exact ⟨infeasibility_le_mul_seminorm (hnorms.tr k) hcUbj hgrad_h hgrad_g h1,
    infeasibility_le_mul_seminorm (hnorms.tr k) hcUbj hgrad_h hgrad_g h2⟩

/-- Existential **first bound on constraint violation**: under `AssClosedBoundedSmooth`,
`IsUniformlyEquivNorms`, and `IsFullyLinearProblemModels`, there is a uniform constant `cUbj > 0`
independent of `k` yielding Eq. `(4.4)` (`.tex:1852`). -/
theorem exists_bound_on_constraint_violation1
    (hcb : AssClosedBoundedSmooth prob run.covering Lf Lg Lh)
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH) :
    ∃ cUbj : ℝ, 0 < cUbj ∧ ∀ (k : ℕ) (nStep : EuclideanSpace ℝ (Fin n)),
      run.xSeq k + nStep ∈ run.linFeas k →
        run.θ k ≤ (accConst c edotG edotH * run.ΔSeq k + cUbj * c) * run.νTr k nStep ∧
          run.θ k ≤ (accConst c edotG edotH * run.ΔBarSeq k + cUbj * c) * run.νTr k nStep := by
  obtain ⟨cUbj, hcUbj_pos, hcUbj⟩ := bounded_model_gradients run hcb hfl
  exact ⟨cUbj, hcUbj_pos, fun k _ hn ↦ bound_on_constraint_violation1 run hnorms hfl hcUbj_pos.le
    (fun i ↦ ((hcUbj k).2.2 i).1) (fun j ↦ ((hcUbj k).2.1 j).1) hn⟩

end RunBound1

end ConstraintViolationBound1

/-! ### 4. Second Bound on Constraint Violation -/

section ConstraintViolationBound2

variable {n K M P : ℕ}

/-- Uniform constant `c_{ub,θ}` for the refined constraint-violation bound:
`max (C.cDelta * (accConst c edotG edotH + cUbj * c * C.cMu))
     (accConst c edotG edotH + (1 / 2) * c ^ 2 * max Lg Lh)`. -/
noncomputable def cUbθConst (C : AlgorithmConstants) (c Lg Lh edotG edotH cUbj : ℝ) : ℝ :=
  max (C.cDelta * (accConst c edotG edotH + cUbj * c * C.cMu))
    (accConst c edotG edotH + (1 / 2) * c ^ 2 * max Lg Lh)

/-- Definitional unfolding of `cUbθConst`. -/
lemma cUbθConst_def (C : AlgorithmConstants) (c Lg Lh edotG edotH cUbj : ℝ) :
    cUbθConst C c Lg Lh edotG edotH cUbj =
      max (C.cDelta * (accConst c edotG edotH + cUbj * c * C.cMu))
        (accConst c edotG edotH + (1 / 2) * c ^ 2 * max Lg Lh) := by rfl

/-- Evaluation rule for `cUbθConst`. -/
@[simp, grind =] lemma cUbθConst_apply (C : AlgorithmConstants) (c Lg Lh edotG edotH cUbj : ℝ) :
    cUbθConst C c Lg Lh edotG edotH cUbj =
      max (C.cDelta * (accConst c edotG edotH + cUbj * c * C.cMu))
        (accConst c edotG edotH + (1 / 2) * c ^ 2 * max Lg Lh) := by rfl

/-- Positivity of `cUbθConst` when `0 < c`, `0 < max edotG edotH`, and `0 ≤ cUbj`. -/
theorem cUbθConst_pos {C : AlgorithmConstants} {c Lg Lh edotG edotH cUbj : ℝ}
    (hc : 0 < c) (hedot : 0 < max edotG edotH) (hcUbj : 0 ≤ cUbj) :
    0 < cUbθConst C c Lg Lh edotG edotH cUbj := by
  rw [cUbθConst_apply]
  exact lt_of_lt_of_le (mul_pos C.hcDelta_pos (add_pos_of_pos_of_nonneg (accConst_pos hc hedot)
    (mul_nonneg (mul_nonneg hcUbj hc.le) C.hcMu_pos.le))) (le_max_left _ _)

/-- Pointwise refined constraint-violation bound: combining the first violation bound with
normal-step compatibility yields
`prob.infeasibility x ≤ cUbθConst C c Lg Lh edotG edotH cUbj * max (Δ ^ (1 + C.μ)) (Δ ^ 2)`. -/
theorem infeasibility_le_cUbθ_max_pow {prob : MultiobjectiveProblem n K M P}
    {C : AlgorithmConstants} {x nStep : EuclideanSpace ℝ (Fin n)}
    {νTr : Seminorm ℝ (EuclideanSpace ℝ (Fin n))} {c Lg Lh edotG edotH cUbj Δ : ℝ}
    (hc : 0 ≤ c) (hedot : 0 ≤ max edotG edotH) (hcUbj : 0 ≤ cUbj) (hΔ : 0 < Δ)
    (hcomp : IsCompatibleNormalStep C.cDelta C.cMu C.μ νTr Δ nStep)
    (hθ : prob.infeasibility x ≤ (accConst c edotG edotH * Δ + cUbj * c) * νTr nStep) :
    prob.infeasibility x ≤
      cUbθConst C c Lg Lh edotG edotH cUbj * max (Δ ^ (1 + C.μ)) (Δ ^ 2) := by
  have hacc_nn := accConst_nonneg hc hedot
  have hn1 : νTr nStep ≤ C.cDelta * Δ := hcomp.le_mul C.hcDelta_pos.le hΔ.le
  have hn2 : νTr nStep ≤ C.cDelta * Δ * (C.cMu * Δ ^ C.μ) :=
    ((isCompatibleNormalStep_iff ..).mp hcomp).trans
      (mul_le_mul_of_nonneg_left (min_le_right 1 _) (mul_nonneg C.hcDelta_pos.le hΔ.le))
  have hpow : Δ * Δ ^ C.μ = Δ ^ (1 + C.μ) := by rw [Real.rpow_add hΔ, Real.rpow_one]
  have hterm1 : accConst c edotG edotH * Δ * νTr nStep ≤
      C.cDelta * accConst c edotG edotH * max (Δ ^ (1 + C.μ)) (Δ ^ 2) :=
    ((mul_le_mul_of_nonneg_left hn1 (mul_nonneg hacc_nn hΔ.le)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg C.hcDelta_pos.le hacc_nn))
  have hterm2 : cUbj * c * νTr nStep ≤
      C.cDelta * (cUbj * c * C.cMu) * max (Δ ^ (1 + C.μ)) (Δ ^ 2) := by
    calc cUbj * c * νTr nStep
        ≤ cUbj * c * (C.cDelta * Δ * (C.cMu * Δ ^ C.μ)) :=
          mul_le_mul_of_nonneg_left hn2 (mul_nonneg hcUbj hc)
      _ = C.cDelta * (cUbj * c * C.cMu) * Δ ^ (1 + C.μ) := by rw [← hpow]; ring
      _ ≤ C.cDelta * (cUbj * c * C.cMu) * max (Δ ^ (1 + C.μ)) (Δ ^ 2) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _)
            (mul_nonneg C.hcDelta_pos.le (mul_nonneg (mul_nonneg hcUbj hc) C.hcMu_pos.le))
  have hmax_nn : 0 ≤ max (Δ ^ (1 + C.μ)) (Δ ^ 2) := le_max_of_le_right (sq_nonneg Δ)
  calc prob.infeasibility x
      ≤ C.cDelta * (accConst c edotG edotH + cUbj * c * C.cMu) *
          max (Δ ^ (1 + C.μ)) (Δ ^ 2) := by linarith
    _ ≤ cUbθConst C c Lg Lh edotG edotH cUbj * max (Δ ^ (1 + C.μ)) (Δ ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hmax_nn

/-- Pointwise trial-point bound: using `abs_sub_sub_inner_gradient_le` on the convex
trust-region ball `trustRegionBall νTr x Δ ⊆ S`, every step `s` with `νTr s ≤ Δ` and
`linConViolation prob x s ≤ accConst c edotG edotH * Δ ^ 2` satisfies
`prob.infeasibility (x + s) ≤ cUbθConst C c Lg Lh edotG edotH cUbj * Δ ^ 2`. -/
theorem infeasibility_add_step_le_cUbθ_sq {prob : MultiobjectiveProblem n K M P}
    {C : AlgorithmConstants} {S : Set (EuclideanSpace ℝ (Fin n))}
    {x s : EuclideanSpace ℝ (Fin n)} {νTr : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {c Lf Lg Lh edotG edotH cUbj Δ : ℝ}
    (hsmooth : IsProblemSmoothOn prob.obj prob.ineqCon prob.eqCon S Lf Lg Lh)
    (hν : IsEquivNorm c νTr) (hΔ : 0 < Δ)
    (hsub : trustRegionBall νTr x Δ ⊆ S) (hs : νTr s ≤ Δ)
    (hacc : linConViolation prob x s ≤ accConst c edotG edotH * Δ ^ 2) :
    prob.infeasibility (x + s) ≤ cUbθConst C c Lg Lh edotG edotH cUbj * Δ ^ 2 := by
  rw [isProblemSmoothOn_def, isSmoothLipGradFamilyOn_def, isSmoothLipGradFamilyOn_def,
    isSmoothLipGradFamilyOn_def] at hsmooth
  have hconv := convex_trustRegionBall νTr x Δ
  have hxB : x ∈ trustRegionBall νTr x Δ := self_mem_trustRegionBall νTr x hΔ.le
  have hxsB : x + s ∈ trustRegionBall νTr x Δ := by simpa [mem_trustRegionBall_iff] using hs
  have hs_norm : ‖s‖ ≤ c * Δ :=
    (hν.norm_le_mul s).trans (mul_le_mul_of_nonneg_left hs hν.pos.le)
  have hs_sq : ‖s‖ ^ 2 ≤ c ^ 2 * Δ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg s) hs_norm 2).trans_eq (mul_pow c Δ 2)
  have hacc_nn : 0 ≤ accConst c edotG edotH :=
    nonneg_of_mul_nonneg_left ((linConViolation_nonneg prob x s).trans hacc) (sq_pos_of_pos hΔ)
  have hconst_le : accConst c edotG edotH + (1 / 2) * c ^ 2 * max Lg Lh ≤
      cUbθConst C c Lg Lh edotG edotH cUbj := le_max_right _ _
  have hconst_nn : 0 ≤ accConst c edotG edotH + (1 / 2) * c ^ 2 * max Lg Lh :=
    add_nonneg hacc_nn (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg c))
      (le_max_of_le_left hsmooth.2.1.1.le))
  rw [prob.infeasibility_le_iff]
  refine ⟨mul_nonneg (hconst_nn.trans hconst_le) (sq_nonneg Δ), fun i ↦ ?_, fun j ↦ ?_⟩
  · have htay := ((hsmooth.2.2.2 i).mono hsub).abs_sub_sub_inner_gradient_le hconv hxB hxsB
    rw [add_sub_cancel_left] at htay
    calc |prob.eqCon i (x + s)|
        = |(prob.eqCon i (x + s) - prob.eqCon i x - ⟪gradient (prob.eqCon i) x, s⟫_ℝ) +
            (prob.eqCon i x + ⟪gradient (prob.eqCon i) x, s⟫_ℝ)| := by ring_nf
      _ ≤ |prob.eqCon i (x + s) - prob.eqCon i x - ⟪gradient (prob.eqCon i) x, s⟫_ℝ| +
            |prob.eqCon i x + ⟪gradient (prob.eqCon i) x, s⟫_ℝ| := abs_add_le _ _
      _ ≤ (Lh / 2) * ‖s‖ ^ 2 + linConViolation prob x s :=
          add_le_add htay (abs_eqCon_add_inner_le_linConViolation prob x s i)
      _ ≤ (max Lg Lh / 2) * (c ^ 2 * Δ ^ 2) + accConst c edotG edotH * Δ ^ 2 := by
          refine add_le_add ((mul_le_mul_of_nonneg_left hs_sq (by linarith [hsmooth.2.2.1])).trans
            ?_) hacc
          gcongr; exact le_max_right Lg Lh
      _ = (accConst c edotG edotH + (1 / 2) * c ^ 2 * max Lg Lh) * Δ ^ 2 := by ring
      _ ≤ cUbθConst C c Lg Lh edotG edotH cUbj * Δ ^ 2 :=
          mul_le_mul_of_nonneg_right hconst_le (sq_nonneg Δ)
  · have htay := ((hsmooth.2.1.2 j).mono hsub).abs_sub_sub_inner_gradient_le hconv hxB hxsB
    rw [add_sub_cancel_left] at htay
    calc prob.ineqCon j (x + s)
        = (prob.ineqCon j (x + s) - prob.ineqCon j x - ⟪gradient (prob.ineqCon j) x, s⟫_ℝ) +
            (prob.ineqCon j x + ⟪gradient (prob.ineqCon j) x, s⟫_ℝ) := by ring
      _ ≤ |prob.ineqCon j (x + s) - prob.ineqCon j x - ⟪gradient (prob.ineqCon j) x, s⟫_ℝ| +
            linConViolation prob x s :=
          add_le_add (le_abs_self _) (ineqCon_add_inner_le_linConViolation prob x s j)
      _ ≤ (max Lg Lh / 2) * (c ^ 2 * Δ ^ 2) + accConst c edotG edotH * Δ ^ 2 := by
          refine add_le_add ((htay.trans (mul_le_mul_of_nonneg_left hs_sq
            (by linarith [hsmooth.2.1.1]))).trans ?_) hacc
          gcongr; exact le_max_left Lg Lh
      _ = (accConst c edotG edotH + (1 / 2) * c ^ 2 * max Lg Lh) * Δ ^ 2 := by ring
      _ ≤ cUbθConst C c Lg Lh edotG edotH cUbj * Δ ^ 2 :=
          mul_le_mul_of_nonneg_right hconst_le (sq_nonneg Δ)

section RunBound2

variable [NeZero K] {prob : MultiobjectiveProblem n K M P} {C : AlgorithmConstants}
  (run : TrustRegionFilterRun n K M P prob C)
  {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH : ℝ}

/-- **Second bound on constraint violation**: on every non-restoration iteration
`k ∉ run.restoreIndices`, both the current iterate `run.xSeq k` and the trial point `run.xTrial k`
satisfy the refined constraint-violation bounds with constant `cUbθConst`. -/
theorem bound_on_constraint_violation2 {cUbj : ℝ}
    (hsmooth : IsProblemSmoothOn prob.obj prob.ineqCon prob.eqCon run.covering Lf Lg Lh)
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    (hcUbj : 0 ≤ cUbj) {k : ℕ} (hkR : k ∉ run.restoreIndices)
    (hgrad_h : ∀ i : Fin M, ‖gradient (prob.eqCon i) (run.xSeq k)‖ ≤ cUbj)
    (hgrad_g : ∀ j : Fin P, ‖gradient (prob.ineqCon j) (run.xSeq k)‖ ≤ cUbj) :
    run.θ k ≤ cUbθConst C c Lg Lh edotG edotH cUbj *
        max ((run.ΔBarSeq k) ^ (1 + C.μ)) ((run.ΔBarSeq k) ^ 2) ∧
      prob.infeasibility (run.xTrial k) ≤
        cUbθConst C c Lg Lh edotG edotH cUbj * (run.ΔSeq k) ^ 2 := by
  have hn : run.xSeq k + run.nSeq k ∈ run.linFeas k := by
    rw [run.linFeas_def]; exact (run.hnonrestore_normal k hkR).1.mem
  have hbd1 := (bound_on_constraint_violation1 run hnorms hfl hcUbj hgrad_h hgrad_g hn).2
  rw [run.θ_def k] at hbd1 ⊢
  have hedG : 0 < edotG :=
    ((isFullyLinearVecOn_def ..).mp
      (((isFullyLinearProblemModels_def ..).mp hfl).2.2.2 k).2.1).2.1
  have hedot_nn : 0 ≤ max edotG edotH := le_max_of_le_left hedG.le
  have hs_le : run.νTr k (run.sSeq k) ≤ run.ΔSeq k := by
    simpa [mem_trustRegionBall_iff, run.sSeq_def] using (run.hnonrestore_step_mem k hkR).2.2
  refine ⟨infeasibility_le_cUbθ_max_pow (hnorms.tr k).pos.le hedot_nn hcUbj (run.ΔBar_pos k)
      (run.normalStep_compatible_ΔBar hkR) hbd1, ?_⟩
  rw [run.xTrial_def k]
  exact infeasibility_add_step_le_cUbθ_sq hsmooth (hnorms.tr k) (run.hΔ_pos k)
    (run.trustRegionBall_subset_covering k) hs_le (accuracy_requirements_step_sq run hnorms hfl hkR)

/-- Existential **second bound on constraint violation**: under `AssClosedBoundedSmooth`,
`IsUniformlyEquivNorms`, and `IsFullyLinearProblemModels`, there is a uniform constant `cUbθ > 0`
independent of `k` yielding Eq. `(4.5)` (`.tex:1885`). -/
theorem exists_bound_on_constraint_violation2
    (hcb : AssClosedBoundedSmooth prob run.covering Lf Lg Lh)
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH) :
    ∃ cUbθ : ℝ, 0 < cUbθ ∧ ∀ k ∉ run.restoreIndices,
      run.θ k ≤ cUbθ * max ((run.ΔBarSeq k) ^ (1 + C.μ)) ((run.ΔBarSeq k) ^ 2) ∧
        prob.infeasibility (run.xTrial k) ≤ cUbθ * (run.ΔSeq k) ^ 2 := by
  obtain ⟨cUbj, hcUbj_pos, hcUbj⟩ := bounded_model_gradients run hcb hfl
  have hedG : 0 < edotG :=
    ((isFullyLinearVecOn_def ..).mp
      (((isFullyLinearProblemModels_def ..).mp hfl).2.2.2 0).2.1).2.1
  have hedot_pos : 0 < max edotG edotH := lt_of_lt_of_le hedG (le_max_left _ _)
  exact ⟨cUbθConst C c Lg Lh edotG edotH cUbj,
    cUbθConst_pos (hnorms.tr 0).pos hedot_pos hcUbj_pos.le, fun k hkR ↦
      bound_on_constraint_violation2 run hcb.isProblemSmoothOn hnorms hfl hcUbj_pos.le hkR
        (fun i ↦ ((hcUbj k).2.2 i).1) (fun j ↦ ((hcUbj k).2.1 j).1)⟩

end RunBound2

end ConstraintViolationBound2

/-! ### 5. Bounds Inside and After the Criticality Routine -/

section CriticalityRoutineBounds

variable {n K M P : ℕ} [NeZero K] {prob : MultiobjectiveProblem n K M P} {C : AlgorithmConstants}

/-- **In-loop constraint-violation bounds**
for an infinite Criticality Routine execution: at every sub-iteration `j`, both the linearized
constraint violation and the true constraint violation obey the `δ_j ^ 2` bounds. -/
theorem critRoutine_inloop_bounds {x : EuclideanSpace ℝ (Fin n)} {ΔBar : ℝ}
    {νTr νProb : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    (crit : CriticalityRoutineInfinite n K M P C x ΔBar νTr νProb)
    {S : Set (EuclideanSpace ℝ (Fin n))} {c eg edotG LhatG eh edotH LhatH cUbj : ℝ}
    (hν : IsEquivNorm c νTr) (hxS : x ∈ S) {j : ℕ}
    (hfl_g : IsFullyLinearVecOn prob.ineqCon (crit.mg j) S x (crit.δ j) νTr eg edotG LhatG)
    (hfl_h : IsFullyLinearVecOn prob.eqCon (crit.mh j) S x (crit.δ j) νTr eh edotH LhatH)
    (hint_g : IsInterpolatingVecAt prob.ineqCon (crit.mg j) x)
    (hint_h : IsInterpolatingVecAt prob.eqCon (crit.mh j) x)
    (hcUbj : 0 ≤ cUbj)
    (hgrad_h : ∀ i : Fin M, ‖gradient (prob.eqCon i) x‖ ≤ cUbj)
    (hgrad_g : ∀ i : Fin P, ‖gradient (prob.ineqCon i) x‖ ≤ cUbj) :
    linConViolation prob x (crit.nStep j) ≤ accConst c edotG edotH * (crit.δ j) ^ 2 ∧
      prob.infeasibility x ≤
        accConst c edotG edotH * (crit.δ j) ^ 2 + cUbj * ‖crit.nStep j‖ := by
  have hacc := linConViolation_le_accConst_sq hν hfl_g hfl_h hint_g hint_h hxS
    (crit.hnorm j).mem
    ((crit.hcomp j).le_radius C.hcDelta_pos.le C.hcDelta_lt_one.le (crit.δ_pos j).le)
  exact ⟨hacc, (infeasibility_le_linConViolation_add_grad hcUbj hgrad_h hgrad_g).trans
    (add_le_add hacc le_rfl)⟩

/-- **In-loop constraint-violation bounds**
for a finite Criticality Routine execution: at every sub-iteration `j : Fin (crit.J + 1)`, both the
linearized constraint violation and the true constraint violation obey the `δ_j ^ 2` bounds. -/
theorem critRoutineFinite_inloop_bounds {x : EuclideanSpace ℝ (Fin n)} {ΔBar : ℝ}
    {νTr νProb : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    (crit : CriticalityRoutineFinite n K M P prob C x ΔBar νTr νProb)
    {S : Set (EuclideanSpace ℝ (Fin n))} {c eg edotG LhatG eh edotH LhatH cUbj : ℝ}
    (hν : IsEquivNorm c νTr) (hxS : x ∈ S) {j : Fin (crit.J + 1)}
    (hfl_g : IsFullyLinearVecOn prob.ineqCon (crit.mg j) S x (crit.δ j) νTr eg edotG LhatG)
    (hfl_h : IsFullyLinearVecOn prob.eqCon (crit.mh j) S x (crit.δ j) νTr eh edotH LhatH)
    (hint_g : IsInterpolatingVecAt prob.ineqCon (crit.mg j) x)
    (hint_h : IsInterpolatingVecAt prob.eqCon (crit.mh j) x)
    (hcUbj : 0 ≤ cUbj)
    (hgrad_h : ∀ i : Fin M, ‖gradient (prob.eqCon i) x‖ ≤ cUbj)
    (hgrad_g : ∀ i : Fin P, ‖gradient (prob.ineqCon i) x‖ ≤ cUbj) :
    linConViolation prob x (crit.nStep j) ≤ accConst c edotG edotH * (crit.δ j) ^ 2 ∧
      prob.infeasibility x ≤
        accConst c edotG edotH * (crit.δ j) ^ 2 + cUbj * ‖crit.nStep j‖ := by
  have hacc := linConViolation_le_accConst_sq hν hfl_g hfl_h hint_g hint_h hxS
    (crit.hnorm j).mem
    ((crit.hcomp j).le_radius C.hcDelta_pos.le C.hcDelta_lt_one.le (crit.δ_pos j).le)
  exact ⟨hacc, (infeasibility_le_linConViolation_add_grad hcUbj hgrad_h hgrad_g).trans
    (add_le_add hacc le_rfl)⟩

/-- **Post-Criticality-Routine first bound**:
on every non-restoration iteration `k ∉ run.restoreIndices`, after finite completion of the
Criticality Routine,
`run.θ k ≤ accConst c edotG edotH * (run.ΔSeq k) ^ 2 + cUbj * ‖run.nSeq k‖`. -/
theorem bound_on_constraint_violation1_finCrit (run : TrustRegionFilterRun n K M P prob C)
    {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH cUbj : ℝ}
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    (hcUbj : 0 ≤ cUbj) {k : ℕ} (hkR : k ∉ run.restoreIndices)
    (hgrad_h : ∀ i : Fin M, ‖gradient (prob.eqCon i) (run.xSeq k)‖ ≤ cUbj)
    (hgrad_g : ∀ j : Fin P, ‖gradient (prob.ineqCon j) (run.xSeq k)‖ ≤ cUbj) :
    run.θ k ≤ accConst c edotG edotH * (run.ΔSeq k) ^ 2 + cUbj * ‖run.nSeq k‖ := by
  rcases ((isFullyLinearProblemModels_def ..).mp hfl).2.2.2 k with
    ⟨-, hmg, hmh, -, hint_g, hint_h⟩
  have hacc := linConViolation_le_accConst_sq (hnorms.tr k) hmg hmh hint_g hint_h
    (run.iterate_mem_covering k) (run.hnonrestore_normal k hkR).1.mem
    ((run.normalStep_compatible_Δ hkR).le_radius C.hcDelta_pos.le C.hcDelta_lt_one.le
      (run.hΔ_pos k).le)
  rw [run.θ_def k]
  exact (infeasibility_le_linConViolation_add_grad hcUbj hgrad_h hgrad_g).trans
    (add_le_add hacc le_rfl)

/-- **Post-Criticality-Routine second bound**: on every non-restoration iteration
`k ∉ run.restoreIndices`, after finite completion of the Criticality Routine,
`run.θ k ≤ cUbθConst C c Lg Lh edotG edotH cUbj * max ((run.ΔSeq k) ^ (1 + C.μ)) ((run.ΔSeq k) ^ 2)`
holds. -/
theorem bound_on_constraint_violation2_finCrit (run : TrustRegionFilterRun n K M P prob C)
    {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH cUbj : ℝ}
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    (hcUbj : 0 ≤ cUbj) {k : ℕ} (hkR : k ∉ run.restoreIndices)
    (hgrad_h : ∀ i : Fin M, ‖gradient (prob.eqCon i) (run.xSeq k)‖ ≤ cUbj)
    (hgrad_g : ∀ j : Fin P, ‖gradient (prob.ineqCon j) (run.xSeq k)‖ ≤ cUbj) :
    run.θ k ≤ cUbθConst C c Lg Lh edotG edotH cUbj *
      max ((run.ΔSeq k) ^ (1 + C.μ)) ((run.ΔSeq k) ^ 2) := by
  have hn : run.xSeq k + run.nSeq k ∈ run.linFeas k := by
    rw [run.linFeas_def]; exact (run.hnonrestore_normal k hkR).1.mem
  have hbd1 := (bound_on_constraint_violation1 run hnorms hfl hcUbj hgrad_h hgrad_g hn).1
  rw [run.θ_def k] at hbd1 ⊢
  have hedG : 0 < edotG :=
    ((isFullyLinearVecOn_def ..).mp
      (((isFullyLinearProblemModels_def ..).mp hfl).2.2.2 k).2.1).2.1
  have hedot_nn : 0 ≤ max edotG edotH := le_max_of_le_left hedG.le
  exact infeasibility_le_cUbθ_max_pow (hnorms.tr k).pos.le hedot_nn hcUbj (run.hΔ_pos k)
    (run.normalStep_compatible_Δ hkR) hbd1

end CriticalityRoutineBounds

/-! ### 6. Infinite Criticality Routine and KKT Limit -/

section InfiniteCriticalityRoutine

variable {n K M P : ℕ} [NeZero K] {prob : MultiobjectiveProblem n K M P} {C : AlgorithmConstants}
  {x : EuclideanSpace ℝ (Fin n)} {ΔBar : ℝ}
  {νTr νProb : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
  {S : Set (EuclideanSpace ℝ (Fin n))}

/-- **Infinite Criticality Routine convergence**: if the
Criticality Routine loops infinitely at `x` with fully linear, interpolating constraint models
`(crit.mg j, crit.mh j)` at `(x, δ_j)` and equivalent seminorms `νTr`, `νProb`, then `x` is
feasible (`prob.infeasibility x = 0`), `δ_j → 0`, and `χ_j → 0`. -/
theorem infinite_crit_routine {c cProb eg edotG LhatG eh edotH LhatH : ℝ}
    (crit : CriticalityRoutineInfinite n K M P C x ΔBar νTr νProb)
    (hνTr : IsEquivNorm c νTr) (hνProb : IsEquivNorm cProb νProb) (hxS : x ∈ S)
    (hfl_g : ∀ j : ℕ, IsFullyLinearVecOn prob.ineqCon (crit.mg j) S x (crit.δ j) νTr
      eg edotG LhatG)
    (hfl_h : ∀ j : ℕ, IsFullyLinearVecOn prob.eqCon (crit.mh j) S x (crit.δ j) νTr
      eh edotH LhatH)
    (hint_g : ∀ j : ℕ, IsInterpolatingVecAt prob.ineqCon (crit.mg j) x)
    (hint_h : ∀ j : ℕ, IsInterpolatingVecAt prob.eqCon (crit.mh j) x) :
    prob.infeasibility x = 0 ∧ Tendsto crit.δ atTop (𝓝 0) ∧ Tendsto crit.chi atTop (𝓝 0) := by
  let cUbj : ℝ := 1 + finMaxZero (fun i ↦ ‖gradient (prob.eqCon i) x‖) +
    finMaxZero (fun j ↦ ‖gradient (prob.ineqCon j) x‖)
  have hcUbj : 0 ≤ cUbj := by
    linarith [zero_le_finMaxZero (fun i ↦ ‖gradient (prob.eqCon i) x‖),
      zero_le_finMaxZero (fun j ↦ ‖gradient (prob.ineqCon j) x‖)]
  have hgrad_h : ∀ i : Fin M, ‖gradient (prob.eqCon i) x‖ ≤ cUbj := fun i ↦ by
    linarith [le_finMaxZero (fun l ↦ ‖gradient (prob.eqCon l) x‖) i,
      zero_le_finMaxZero (fun j ↦ ‖gradient (prob.ineqCon j) x‖)]
  have hgrad_g : ∀ j : Fin P, ‖gradient (prob.ineqCon j) x‖ ≤ cUbj := fun j ↦ by
    linarith [zero_le_finMaxZero (fun i ↦ ‖gradient (prob.eqCon i) x‖),
      le_finMaxZero (fun l ↦ ‖gradient (prob.ineqCon l) x‖) j]
  have hbound : ∀ j : ℕ, prob.infeasibility x ≤
      accConst c edotG edotH * (crit.δ j) ^ 2 + cUbj * ‖crit.nStep j‖ := fun j ↦
    (critRoutine_inloop_bounds crit hνTr hxS (hfl_g j) (hfl_h j) (hint_g j) (hint_h j)
      hcUbj hgrad_h hgrad_g).2
  have hrhs_lim : Tendsto
      (fun j ↦ accConst c edotG edotH * (crit.δ j) ^ 2 + cUbj * ‖crit.nStep j‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j ↦ accConst c edotG edotH * (crit.δ j) ^ 2) atTop (𝓝 0) := by
      simpa using (crit.tendsto_δ_zero.pow 2).const_mul (accConst c edotG edotH)
    have h2 : Tendsto (fun j ↦ cUbj * ‖crit.nStep j‖) atTop (𝓝 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp
        (crit.tendsto_nStep_zero hνTr)).const_mul cUbj
    simpa using h1.add h2
  exact ⟨le_antisymm (ge_of_tendsto hrhs_lim (Eventually.of_forall hbound))
      (prob.infeasibility_nonneg x),
    crit.tendsto_δ_zero, crit.tendsto_chi_zero hνProb⟩

/-- **KKT limit of an infinite Criticality Routine**: if the Criticality Routine runs infinitely
at `x` where `prob` is `C^2` on an open neighborhood of `x` and satisfies MFCQ, the initial
trust-region ball `trustRegionBall νTr x ΔBar` lies in `S`, all objective and constraint surrogates
are fully linear (with constraint interpolation), and `νTr`, `νProb` are equivalent to the Euclidean
norm, then `x` is a multi-objective KKT point of `prob`. -/
theorem infinite_crit_routine_isMultiobjectiveKKT
    {c cProb ef edotF LhatF eg edotG LhatG eh edotH LhatH : ℝ}
    (crit : CriticalityRoutineInfinite n K M P C x ΔBar νTr νProb)
    (hSmooth : ∃ U, IsOpen U ∧ x ∈ U ∧
      (∀ l, ContDiffOn ℝ 2 (prob.obj l) U) ∧
      (∀ i, ContDiffOn ℝ 2 (prob.eqCon i) U) ∧
      (∀ j, ContDiffOn ℝ 2 (prob.ineqCon j) U))
    (hball : trustRegionBall νTr x ΔBar ⊆ S)
    (hνTr : IsEquivNorm c νTr) (hνProb : IsEquivNorm cProb νProb)
    (hfl_f : ∀ j : ℕ, IsFullyLinearVecOn prob.obj (crit.mf j) S x (crit.δ j) νTr
      ef edotF LhatF)
    (hfl_g : ∀ j : ℕ, IsFullyLinearVecOn prob.ineqCon (crit.mg j) S x (crit.δ j) νTr
      eg edotG LhatG)
    (hfl_h : ∀ j : ℕ, IsFullyLinearVecOn prob.eqCon (crit.mh j) S x (crit.δ j) νTr
      eh edotH LhatH)
    (hint_g : ∀ j : ℕ, IsInterpolatingVecAt prob.ineqCon (crit.mg j) x)
    (hint_h : ∀ j : ℕ, IsInterpolatingVecAt prob.eqCon (crit.mh j) x)
    (hmfcq : prob.HasMFCQ x) :
    prob.IsMultiobjectiveKKT x := by
  have hxS : x ∈ S := hball (self_mem_trustRegionBall νTr x crit.hΔBar_pos.le)
  have hinf := infinite_crit_routine crit hνTr hνProb hxS hfl_g hfl_h hint_g hint_h
  have hfeas : prob.IsFeasible x := (prob.infeasibility_eq_zero_iff x).mp hinf.1
  have hxN_ball : ∀ j : ℕ, x + crit.nStep j ∈ trustRegionBall νTr x (crit.δ j) ∩ S := fun j ↦ by
    have hmem : x + crit.nStep j ∈ trustRegionBall νTr x (crit.δ j) := by
      simpa [mem_trustRegionBall_iff] using
        (crit.hcomp j).le_radius C.hcDelta_pos.le C.hcDelta_lt_one.le (crit.δ_pos j).le
    exact ⟨hmem, hball (trustRegionBall_mono νTr x (crit.δ_le_ΔBar j) hmem)⟩
  have hωProb_lim : Tendsto (fun j ↦ critVal (crit.mf j) (x + crit.nStep j)
      (approxLinearizedFeasibleSet (crit.mh j) (crit.mg j) x) νProb) atTop (𝓝 0) :=
    (tendsto_modCrit_zero_iff _).mpr (hinf.2.2.congr crit.chi_def)
  have hωTwo_lim : Tendsto (fun j ↦ critVal (crit.mf j) (x + crit.nStep j)
      (approxLinearizedFeasibleSet (crit.mh j) (crit.mg j) x) (normTwoSeminorm n))
      atTop (𝓝 0) :=
    squeeze_zero (fun j ↦ critVal_nonneg (crit.hnorm j).mem (isEquivNorm_normTwoSeminorm n))
      (fun j ↦ (critVal_equiv_normTwo_sharp (crit.hnorm j).mem
        (convex_approxLinearizedFeasibleSet (crit.mh j) (crit.mg j) x) hνProb).2)
      (by simpa using hωProb_lim.const_mul cProb)
  exact kkt_of_inexact_quasiStationary_limit hSmooth (fun _ ↦ hxS) hxN_ball
    hfl_f hfl_g hfl_h (fun j ↦ (crit.hnorm j).mem) tendsto_const_nhds
    (crit.tendsto_nStep_zero hνTr) hinf.2.1 hfeas hωTwo_lim hmfcq

end InfiniteCriticalityRoutine

end Papers.arxiv_2208_12094
