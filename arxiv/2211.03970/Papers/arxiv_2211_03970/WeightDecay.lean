module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Nguyen, Hai Pham, Sashank J. Reddi,
   Barnabás Póczos, "On the Algorithmic Stability and Generalization of Adaptive Optimization
   Methods", arXiv:2211.03970 (v1), https://arxiv.org/abs/2211.03970. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Papers.arxiv_2211_03970.StepRecurrence

/-!
# Decoupled Weight Decay (AdamW) Contraction, Iteration-Independent Stability, and Generalization

Second-moment enclosure for decoupled weight decay (`adamwTraj`), coupled parameter and
second-moment stability recurrences, Frobenius-norm matrix contraction, admissible hyperparameter
selection `(β, η, lam)`, iteration-independent algorithmic uniform stability and generalization
bounds, and an explicit non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for `arXiv:2211.03970v1`
(*On the Algorithmic Stability and Generalization of Adaptive Optimization Methods*, Nguyen, Pham,
Reddi, and Póczos), proved under standard Lean axioms.

## Main declarations

- **Second-moment invariance & constants**: `adamwTraj_second_nonneg`,
  `hasAdamWSecondMomentBounds_zero`, `adamwConstUt`, `adamwConstUt_def`, `adamwConstUt_nonneg`,
  `adamwMatrix`, `adamwMatrix_def`, `adamwMatrix_00`, `adamwMatrix_01`, `adamwMatrix_10`,
  `adamwMatrix_11`.
- **Coupled AdamW stability recurrences**: `cond_paramDist_adamwTraj_succ_le_abs`,
  `cond_paramDist_adamwTraj_succ_le`, `condParamDist_adamwTraj_succ_le_abs`,
  `condParamDist_adamwTraj_succ_le`, `condParamDist_adamwTraj_succ_le_constUt`,
  `stateCondParamDist_adamwTraj_succ_le`, `noHitCondParamDist_adamwTraj_succ_le`,
  `condDist_adamwTraj_succ_le_adamwMatrix_mulVec`,
  `stateCondDist_adamwTraj_succ_le_adamwMatrix_mulVec`,
  `noHitCondDist_adamwTraj_succ_le_adamwMatrix_mulVec`,
  `stateCondDist_adamwTraj_succ_le_adamwMatrix_mulVec_constYZ`.
- **Frobenius contraction & parameter selection**: `frobenius_norm_sq_adamwMatrix`,
  `norm_adamwMatrix_mulVec_le_frobenius`, `one_sub_sq_mul_add_sq_eq_one_iff`,
  `one_sub_sq_mul_add_sq_lt_one`, `adamw_lam_lower_lt_inv_eta`,
  `frobenius_norm_adamwMatrix_lt_one_of_mem_interval`, `exists_adamw_contraction_params`.
- **Iteration-independent stability, generalization, and non-vacuity**:
  `stateCondParamDist_adamwTraj_le_of_contraction`,
  `noHitCondParamDist_adamwTraj_le_of_contraction`,
  `integral_paramDist_adamwTraj_le_of_contraction`,
  `integral_paramDist_adamwTraj_le_of_contraction_constYZ`,
  `isUniformlyStableInExpectation_adamwTraj`, `isUniformlyStableInExpectation_adamwTraj_zero`,
  `abs_expectedGenError_adamwTraj_le`, `abs_expectedGenError_adamwTraj_le_of_isBoundedLoss`,
  `exists_adamw_stability_witness`.

## Source correspondence

Read against `main.tex` (`arXiv:2211.03970v1`):
- Section 5 Theorem 5 (`\label{theorem5}`, lines 942–959): `condParamDist_adamwTraj_succ_le_abs`,
  `condParamDist_adamwTraj_succ_le`, `stateCondParamDist_adamwTraj_succ_le`,
  `noHitCondParamDist_adamwTraj_succ_le`.
- Section 5 coupled matrix recurrence (lines 960–1010): `adamwConstUt`, `adamwMatrix`,
  `condDist_adamwTraj_succ_le_adamwMatrix_mulVec`,
  `stateCondDist_adamwTraj_succ_le_adamwMatrix_mulVec`,
  `stateCondDist_adamwTraj_succ_le_adamwMatrix_mulVec_constYZ`.
- Section 5 Frobenius contraction, quadratic root analysis, and iteration-independent stability
  (lines 1011–1045): `frobenius_norm_sq_adamwMatrix`, `norm_adamwMatrix_mulVec_le_frobenius`,
  `one_sub_sq_mul_add_sq_eq_one_iff`, `one_sub_sq_mul_add_sq_lt_one`,
  `frobenius_norm_adamwMatrix_lt_one_of_mem_interval`, `exists_adamw_contraction_params`,
  `integral_paramDist_adamwTraj_le_of_contraction`, `isUniformlyStableInExpectation_adamwTraj`,
  `abs_expectedGenError_adamwTraj_le`.

## Formalization Notes

- In Theorem 5 (`main.tex` line 945), `‖(1 - η_t λ)(x_t - x'_t)‖ = |1 - η_t λ| ‖x_t - x'_t‖`
  equals `(1 - η_t λ) ‖x_t - x'_t‖` when `η_t λ ≤ 1`; likewise in the parameter selection on
  lines 1026–1034, restricting to `λ ≤ 1 / η` (a nonempty subinterval of `(lhs, U + 1 / η)`) ensures
  both `η λ ≤ 1` and `‖R‖_F < 1`. Both the unconditional `|1 - η_t λ|` recurrence and the
  `η_t λ ≤ 1` form are formalized here; see `README.md#formalization-notes` and
  `Counterexamples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2211_03970

open MeasureTheory ProbabilityTheory Finset Set BigOperators InnerProductSpace
open scoped Matrix Matrix.Norms.Frobenius

/-! ### AdamW second-moment invariance and transition matrix -/

section AdamWInvarianceAndConstants

variable {Z : Type*} {d : ℕ}

/-- Whenever `init.2` is coordinatewise nonnegative and `β t ∈ [0, 1]` for all `t ≥ 1`, every
second-moment iterate `(adamwTraj η β lam ε f init S₀ ω t).2` remains coordinatewise nonnegative
for all `t ≥ 0`. -/
theorem adamwTraj_second_nonneg {n : ℕ} (η β : ℕ → ℝ) (lam ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hinit0 : ∀ j : Fin d, 0 ≤ init.2.ofLp j) (hβ : ∀ t, 1 ≤ t → 0 ≤ β t ∧ β t ≤ 1)
    (S₀ : Fin n → Z) (ω : ℕ → Fin n) (t : ℕ) (j : Fin d) :
    0 ≤ ((adamwTraj η β lam ε f init S₀ ω t).2).ofLp j := by
  induction t with
  | zero => exact hinit0 j
  | succ t ih =>
    obtain ⟨hβ0, hβ1⟩ := hβ (t + 1) (Nat.succ_le_succ (Nat.zero_le t))
    simp only [adamwTraj_succ, adamwStep_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      vecSq_ofLp]
    exact add_nonneg (mul_nonneg hβ0 ih) (mul_nonneg (sub_nonneg.mpr hβ1) (sq_nonneg _))

/-- Whenever `init.2` has coordinates in `[0, B]` and `β t ∈ [0, 1]` for all `t ≥ 1`, `adamwTraj`
automatically maintains second-moment iterates inside `[0, max B (μ ^ 2)]` under a `μ`-Lipschitz
differentiable loss. -/
theorem hasAdamWSecondMomentBounds_zero {n : ℕ} (η β : ℕ → ℝ) (lam ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L B : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    (hB : 0 ≤ B) {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hinit0 : ∀ j : Fin d, 0 ≤ init.2.ofLp j) (hinitB : ∀ j : Fin d, init.2.ofLp j ≤ B)
    (hβ : ∀ t, 1 ≤ t → 0 ≤ β t ∧ β t ≤ 1) (S S' : Fin n → Z) :
    HasAdamWSecondMomentBounds η β lam ε f init S S' 0 (max B (μ ^ 2)) := by
  have hall : ∀ (S₀ : Fin n → Z) (ω : ℕ → Fin n) (t : ℕ) (j : Fin d),
      ((adamwTraj η β lam ε f init S₀ ω t).2).ofLp j ≤ max B (μ ^ 2) := by
    intro S₀ ω t
    induction t with
    | zero => exact fun j ↦ (hinitB j).trans (le_max_left _ _)
    | succ t ih =>
      intro j
      obtain ⟨hβ0, hβ1⟩ := hβ (t + 1) (Nat.succ_le_succ (Nat.zero_le t))
      have hcoord_le : |(gradient (fun y ↦ f y (S₀ (ω t)))
          (adamwTraj η β lam ε f init S₀ ω t).1).ofLp j| ≤ μ :=
        (PiLp.norm_apply_le _ j).trans (hf.norm_gradient_le _ _)
      have hsq_le : ((gradient (fun y ↦ f y (S₀ (ω t)))
          (adamwTraj η β lam ε f init S₀ ω t).1).ofLp j) ^ 2 ≤ max B (μ ^ 2) :=
        (sq_le_sq.mpr (by rwa [abs_of_nonneg hf.1])).trans (le_max_right _ _)
      simp only [adamwTraj_succ, adamwStep_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        vecSq_ofLp]
      calc β (t + 1) * ((adamwTraj η β lam ε f init S₀ ω t).2).ofLp j +
            (1 - β (t + 1)) * ((gradient (fun y ↦ f y (S₀ (ω t)))
              (adamwTraj η β lam ε f init S₀ ω t).1).ofLp j) ^ 2
        _ ≤ β (t + 1) * max B (μ ^ 2) + (1 - β (t + 1)) * max B (μ ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left (ih j) hβ0)
              (mul_le_mul_of_nonneg_left hsq_le (sub_nonneg.mpr hβ1))
        _ = max B (μ ^ 2) := by ring
  refine ⟨le_rfl, le_max_of_le_left hB, fun ω t j _ ↦ ⟨?_, hall S ω t j, ?_, hall S' ω t j⟩⟩
  · exact adamwTraj_second_nonneg η β lam ε f hinit0 hβ S ω t j
  · exact adamwTraj_second_nonneg η β lam ε f hinit0 hβ S' ω t j

/-- Decoupled weight-decay parameter-drift coefficient
$U_t = (1 - 1/n)\frac{L}{\sqrt{\mathrm{lam1} + \epsilon}}
  \left(1 + \frac{\mu L(1 - \beta_t)}{\mathrm{lam1} + \epsilon}\right)$. -/
noncomputable def adamwConstUt (n : ℕ) (L μ lam1 ε βt : ℝ) : ℝ :=
  (1 - 1 / (n : ℝ)) * (L / Real.sqrt (lam1 + ε)) * (1 + μ * L * (1 - βt) / (lam1 + ε))

/-- Unfolding identity for `adamwConstUt`. -/
theorem adamwConstUt_def (n : ℕ) (L μ lam1 ε βt : ℝ) :
    adamwConstUt n L μ lam1 ε βt =
      (1 - 1 / (n : ℝ)) * (L / Real.sqrt (lam1 + ε)) *
        (1 + μ * L * (1 - βt) / (lam1 + ε)) := rfl

/-- Nonnegativity of `adamwConstUt` under `0 < n`, `0 ≤ L`, `0 ≤ μ`, `0 < lam1 + ε`, and
`βt ≤ 1`. -/
theorem adamwConstUt_nonneg {n : ℕ} (hn : 0 < n) {L μ lam1 ε βt : ℝ}
    (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hlam : 0 < lam1 + ε) (hβ1 : βt ≤ 1) :
    0 ≤ adamwConstUt n L μ lam1 ε βt := by
  have hn_coeff : 0 ≤ 1 - 1 / (n : ℝ) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast hn))
  have h1 : 0 ≤ 1 - βt := sub_nonneg.mpr hβ1
  rw [adamwConstUt_def]; positivity

/-- Constant-parameter two-by-two transition matrix for AdamW:
$R = \begin{bmatrix} 1 - \eta(\mathrm{lam} - U) & \eta V \\ (1 - \beta) W & \beta \end{bmatrix}$.
-/
noncomputable def adamwMatrix (n : ℕ) (L μ lam1 ε η β lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 - η * (lam - adamwConstUt n L μ lam1 ε β)
    | 0, 1 => η * constVt n μ lam1 ε β
    | 1, 0 => (1 - β) * constW n L μ
    | 1, 1 => β

/-- Unfolding identity for `adamwMatrix`. -/
theorem adamwMatrix_def (n : ℕ) (L μ lam1 ε η β lam : ℝ) :
    adamwMatrix n L μ lam1 ε η β lam =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1 - η * (lam - adamwConstUt n L μ lam1 ε β)
        | 0, 1 => η * constVt n μ lam1 ε β
        | 1, 0 => (1 - β) * constW n L μ
        | 1, 1 => β := rfl

/-- Entry `(0, 0)` of `adamwMatrix`. -/
@[simp, grind =]
theorem adamwMatrix_00 (n : ℕ) (L μ lam1 ε η β lam : ℝ) :
    adamwMatrix n L μ lam1 ε η β lam 0 0 = 1 - η * (lam - adamwConstUt n L μ lam1 ε β) := rfl

/-- Entry `(0, 1)` of `adamwMatrix`. -/
@[simp, grind =]
theorem adamwMatrix_01 (n : ℕ) (L μ lam1 ε η β lam : ℝ) :
    adamwMatrix n L μ lam1 ε η β lam 0 1 = η * constVt n μ lam1 ε β := rfl

/-- Entry `(1, 0)` of `adamwMatrix`. -/
@[simp, grind =]
theorem adamwMatrix_10 (n : ℕ) (L μ lam1 ε η β lam : ℝ) :
    adamwMatrix n L μ lam1 ε η β lam 1 0 = (1 - β) * constW n L μ := rfl

/-- Entry `(1, 1)` of `adamwMatrix`. -/
@[simp, grind =]
theorem adamwMatrix_11 (n : ℕ) (L μ lam1 ε η β lam : ℝ) :
    adamwMatrix n L μ lam1 ε η β lam 1 1 = β := rfl

end AdamWInvarianceAndConstants

/-! ### Coupled one-step stability recurrences with decoupled weight decay -/

section AdamWStepRecurrences

variable {Z : Type*} {d : ℕ}

private lemma norm_adamw_smul_sub_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) {c : ℝ} (hc : 0 ≤ c) (x x' d₁ d₂ : E) :
    ‖(a • x - c • d₁) - (a • x' - c • d₂)‖ ≤ |a| * ‖x - x'‖ + c * ‖d₁ - d₂‖ := by
  rw [show (a • x - c • d₁) - (a • x' - c • d₂) = a • (x - x') - c • (d₁ - d₂) by
    rw [smul_sub, smul_sub]; abel]
  exact (norm_sub_le _ _).trans_eq
    (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hc])

private lemma cond_paramDist_adamwTraj_succ_le_aux {n : ℕ} (hn : 0 < n) (η β : ℕ → ℝ) (lam ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 A : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} {S S' : Fin n → Z} {iStar : Fin n}
    (hS : DifferAtOne S S' iStar)
    (hbnd : HasAdamWSecondMomentBounds η β lam ε f init S S' lam1 lam2)
    (hlam : 0 < lam1 + ε) {t₀ t : ℕ} (ht : t₀ ≤ t) {E : Set (ℕ → Fin n)}
    (hE : DependsOnPrefix t₀ (fun ω ↦ ω ∈ E)) (hη : 0 ≤ η (t + 1))
    (hsame : ∀ (ω : ℕ → Fin n) (k : Fin n), k ≠ iStar →
      let traj := adamwTraj η β lam ε f init S; let traj' := adamwTraj η β lam ε f init S'
      let vStep := β (t + 1) • (traj ω t).2 +
        (1 - β (t + 1)) • vecSq (gradient (fun y ↦ f y (S k)) (traj ω t).1)
      let vStep' := β (t + 1) • (traj' ω t).2 +
        (1 - β (t + 1)) • vecSq (gradient (fun y ↦ f y (S k)) (traj' ω t).1)
      (∀ j : Fin d, lam1 ≤ (vStep).ofLp j) → (∀ j : Fin d, lam1 ≤ (vStep').ofLp j) →
      ‖vecAdaptiveDir ε (gradient (fun y ↦ f y (S k)) (traj ω t).1) vStep -
          vecAdaptiveDir ε (gradient (fun y ↦ f y (S k)) (traj' ω t).1) vStep'‖ ≤
        A * ‖(traj ω t).1 - (traj' ω t).1‖ +
          (μ * β (t + 1) / (2 * Real.sqrt (lam1 + ε) * (lam1 + ε))) *
            ‖(traj ω t).2 - (traj' ω t).2‖) :
    let traj := adamwTraj η β lam ε f init S; let traj' := adamwTraj η β lam ε f init S'
    (∫ ω, paramDist traj traj' ω (t + 1) ∂(aomIndexMeasure n)[|E]) ≤
      (|1 - η (t + 1) * lam| + η (t + 1) * ((1 - 1 / (n : ℝ)) * A)) *
          (∫ ω, paramDist traj traj' ω t ∂(aomIndexMeasure n)[|E]) +
        η (t + 1) * constVt n μ lam1 ε (β (t + 1)) *
          (∫ ω, secondMomentDist traj traj' ω t ∂(aomIndexMeasure n)[|E]) +
        (1 / (n : ℝ)) * (η (t + 1) * constY μ lam1 ε) := by
  intro traj traj'
  have : NeZero n := ⟨hn.ne'⟩
  have hdep1 : DependsOnPrefix t (fun ω ↦ traj ω t) :=
    dependsOnPrefix_adamwTraj η β lam ε f init S t
  have hdep2 : DependsOnPrefix t (fun ω ↦ traj' ω t) :=
    dependsOnPrefix_adamwTraj η β lam ε f init S' t
  let vStep : (ℕ → Fin n) → Fin n → EuclideanSpace ℝ (Fin d) := fun ω k ↦
    β (t + 1) • (traj ω t).2 + (1 - β (t + 1)) • vecSq (gradient (fun y ↦ f y (S k)) (traj ω t).1)
  let vStep' : (ℕ → Fin n) → Fin n → EuclideanSpace ℝ (Fin d) := fun ω k ↦
    β (t + 1) • (traj' ω t).2 +
      (1 - β (t + 1)) • vecSq (gradient (fun y ↦ f y (S' k)) (traj' ω t).1)
  let R : (ℕ → Fin n) → Fin n → ℝ := fun ω k ↦
    ‖vecAdaptiveDir ε (gradient (fun y ↦ f y (S k)) (traj ω t).1) (vStep ω k) -
      vecAdaptiveDir ε (gradient (fun y ↦ f y (S' k)) (traj' ω t).1) (vStep' ω k)‖
  have hv_bnd : ∀ ω k j, lam1 ≤ (vStep ω k).ofLp j ∧ lam1 ≤ (vStep' ω k).ofLp j := fun ω k j ↦ by
    have h := hasSecondMomentBounds_step_of_dependsOnPrefix hbnd hdep1 hdep2
      (stepS := vStep) (stepS' := vStep')
      (fun ω₀ k₀ heq ↦ by simp [traj, adamwTraj_succ, adamwStep_def, heq, vStep])
      (fun ω₀ k₀ heq ↦ by simp [traj', adamwTraj_succ, adamwStep_def, heq, vStep']) ω k j
    exact ⟨h.1, h.2.2.1⟩
  have hR_dep : ∀ k : Fin n, DependsOnPrefix t (fun ω ↦ R ω k) := fun k ω ω' hω ↦ by
    have e1 : traj ω t = traj ω' t := hdep1 ω ω' hω
    have e2 : traj' ω t = traj' ω' t := hdep2 ω ω' hω
    dsimp only [R, vStep, vStep']; rw [e1, e2]
  have hpt : ∀ ω, paramDist traj traj' ω (t + 1) ≤
      |1 - η (t + 1) * lam| * paramDist traj traj' ω t + η (t + 1) * R ω (ω t) := fun ω ↦ by
    simp only [paramDist_def, traj, traj', adamwTraj_succ, adamwStep_def]
    exact norm_adamw_smul_sub_le (1 - η (t + 1) * lam) hη _ _ _ _
  let B := μ * β (t + 1) / (2 * Real.sqrt (lam1 + ε) * (lam1 + ε))
  let C := 2 * μ / Real.sqrt (lam1 + ε)
  have hR_int_bound := cond_integral_step_le_of_differAtOne hn iStar ht hE hR_dep
    (hdep1.paramDist hdep2) (hdep1.secondMomentDist hdep2)
    (div_nonneg (mul_nonneg zero_le_two hf.1) (Real.sqrt_nonneg _) : 0 ≤ C) (A := A) (B := B)
    (fun ω k hk ↦ by
      have hSk : S' k = S k := (hS k hk).symm
      dsimp only [R, vStep, vStep', B]; rw [hSk, paramDist_def, secondMomentDist_def]
      exact hsame ω k hk (fun j ↦ (hv_bnd ω k j).1) (fun j ↦ by rw [← hSk]; exact (hv_bnd ω k j).2))
    (fun ω ↦ norm_vecAdaptiveDir_sub_le_diff hf hlam (S iStar) (S' iStar)
      (traj ω t).1 (traj' ω t).1 (vStep ω iStar) (vStep' ω iStar)
      (fun j ↦ (hv_bnd ω iStar j).1) (fun j ↦ (hv_bnd ω iStar j).2))
  have hR_eval_dep : DependsOnPrefix (t + 1) (fun ω ↦ R ω (ω t)) := fun ω ω' hω ↦ by
    dsimp only; rw [hω t (Nat.lt_succ_self t)]
    exact hR_dep (ω' t) ω ω' fun s hs ↦ hω s (Nat.lt_succ_of_lt hs)
  have hδ_int : Integrable (fun ω ↦ paramDist traj traj' ω t) (aomIndexMeasure n)[|E] :=
    (hdep1.paramDist hdep2).integrable _
  have hR_int : Integrable (fun ω ↦ R ω (ω t)) (aomIndexMeasure n)[|E] := hR_eval_dep.integrable _
  have h1 : (∫ ω, paramDist traj traj' ω (t + 1) ∂(aomIndexMeasure n)[|E]) ≤
      |1 - η (t + 1) * lam| * (∫ ω, paramDist traj traj' ω t ∂(aomIndexMeasure n)[|E]) +
        η (t + 1) * ∫ ω, R ω (ω t) ∂(aomIndexMeasure n)[|E] := by
    refine (integral_mono
      (((dependsOnPrefix_adamwTraj η β lam ε f init S (t + 1)).paramDist
        (dependsOnPrefix_adamwTraj η β lam ε f init S' (t + 1))).integrable _)
      (Integrable.add (hδ_int.const_mul _) (hR_int.const_mul _)) hpt).trans_eq ?_
    change (∫ ω, (|1 - η (t + 1) * lam| * paramDist traj traj' ω t + η (t + 1) * R ω (ω t))
      ∂(aomIndexMeasure n)[|E]) = _
    rw [integral_add (hδ_int.const_mul _) (hR_int.const_mul _), integral_const_mul,
      integral_const_mul]
  have h2 := mul_le_mul_of_nonneg_left hR_int_bound hη
  have hVt : (1 - 1 / (n : ℝ)) * B = constVt n μ lam1 ε (β (t + 1)) := rfl
  have hY : C = constY μ lam1 ε := rfl
  linarith [h1, h2, show η (t + 1) * ((1 - 1 / (n : ℝ)) *
      (A * ∫ ω, paramDist traj traj' ω t ∂(aomIndexMeasure n)[|E] +
        B * ∫ ω, secondMomentDist traj traj' ω t ∂(aomIndexMeasure n)[|E]) + (1 / (n : ℝ)) * C) =
    η (t + 1) * ((1 - 1 / (n : ℝ)) * A) *
      (∫ ω, paramDist traj traj' ω t ∂(aomIndexMeasure n)[|E]) +
    η (t + 1) * constVt n μ lam1 ε (β (t + 1)) *
      (∫ ω, secondMomentDist traj traj' ω t ∂(aomIndexMeasure n)[|E]) +
    (1 / (n : ℝ)) * (η (t + 1) * constY μ lam1 ε) by rw [← hVt, ← hY]; ring]

private lemma adamwTraj_second_nonneg_of_bounds {n : ℕ} {η β : ℕ → ℝ} {lam ε : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} {S S' : Fin n → Z} {lam1 lam2 : ℝ}
    (hinit : ∀ j : Fin d, 0 ≤ init.2.ofLp j)
    (hbnd : HasAdamWSecondMomentBounds η β lam ε f init S S' lam1 lam2)
    (ω : ℕ → Fin n) (t : ℕ) (j : Fin d) :
    0 ≤ ((adamwTraj η β lam ε f init S ω t).2).ofLp j ∧
      0 ≤ ((adamwTraj η β lam ε f init S' ω t).2).ofLp j := by
  cases t with
  | zero => exact ⟨hinit j, hinit j⟩
  | succ s =>
    have hs := hbnd.2.2 ω (s + 1) j (Nat.succ_le_succ (Nat.zero_le s))
    exact ⟨hbnd.1.trans hs.1, hbnd.1.trans hs.2.2.1⟩

/-- General modulus form of the conditional AdamW parameter-distance recurrence given any
prefix-`t₀` event `E` (`t₀ ≤ t`), valid for all `lam : ℝ` without restricting `η (t + 1) * lam`. -/
theorem cond_paramDist_adamwTraj_succ_le_abs {n : ℕ} (hn : 0 < n) (η β : ℕ → ℝ) (lam ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ j : Fin d, 0 ≤ init.2.ofLp j) (hε : 0 ≤ ε) {S S' : Fin n → Z} {iStar : Fin n}
    (hS : DifferAtOne S S' iStar)
    (hbnd : HasAdamWSecondMomentBounds η β lam ε f init S S' lam1 lam2)
    (hlam : 0 < lam1 + ε) {t₀ t : ℕ} (ht : t₀ ≤ t) {E : Set (ℕ → Fin n)}
    (hE : DependsOnPrefix t₀ (fun ω ↦ ω ∈ E)) (hη : 0 ≤ η (t + 1)) (hβ0 : 0 ≤ β (t + 1))
    (hβ1 : β (t + 1) ≤ 1) :
    let traj := adamwTraj η β lam ε f init S; let traj' := adamwTraj η β lam ε f init S'
    (∫ ω, paramDist traj traj' ω (t + 1) ∂(aomIndexMeasure n)[|E]) ≤
      (|1 - η (t + 1) * lam| + η (t + 1) * adamwConstUt n L μ lam1 ε (β (t + 1))) *
          (∫ ω, paramDist traj traj' ω t ∂(aomIndexMeasure n)[|E]) +
        η (t + 1) * constVt n μ lam1 ε (β (t + 1)) *
          (∫ ω, secondMomentDist traj traj' ω t ∂(aomIndexMeasure n)[|E]) +
        (1 / (n : ℝ)) * (η (t + 1) * constY μ lam1 ε) := by
  intro traj traj'
  let A := (L / Real.sqrt (lam1 + ε)) * (1 + μ * L * (1 - β (t + 1)) / (lam1 + ε))
  have hUt : (1 - 1 / (n : ℝ)) * A = adamwConstUt n L μ lam1 ε (β (t + 1)) := by
    rw [adamwConstUt_def]; dsimp only [A]; ring
  rw [← hUt]
  refine cond_paramDist_adamwTraj_succ_le_aux hn η β lam ε hf hS hbnd hlam ht hE hη
    fun ω k _ hv1 hv2 ↦ ?_
  have hv_nn := fun j ↦ adamwTraj_second_nonneg_of_bounds hinit hbnd ω t j
  have hsharp := norm_vecAdaptiveDir_sub_le_same_sharp hf hlam hβ0 hβ1 (S k)
    (traj ω t).1 (traj' ω t).1 (traj ω t).2 (traj' ω t).2
    (fun j ↦ add_nonneg (mul_nonneg hβ0 (hv_nn j).1) hε)
    (fun j ↦ add_nonneg (mul_nonneg hβ0 (hv_nn j).2) hε) hv1 hv2
  have hextra : 0 ≤ μ * L * (1 - β (t + 1)) / (lam1 + ε) :=
    div_nonneg (mul_nonneg (mul_nonneg hf.1 hf.2.1) (sub_nonneg.mpr hβ1)) hlam.le
  have hL_le : L / Real.sqrt (lam1 + ε) ≤ A :=
    le_mul_of_one_le_right (div_nonneg hf.2.1 (Real.sqrt_nonneg _)) (by linarith)
  exact hsharp.trans (add_le_add (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _)) le_rfl)

/-- Conditional AdamW parameter-distance recurrence given any prefix-`t₀` event `E` (`t₀ ≤ t`)
under the step-size weight-decay bound `η (t + 1) * lam ≤ 1`. -/
theorem cond_paramDist_adamwTraj_succ_le {n : ℕ} (hn : 0 < n) (η β : ℕ → ℝ) (lam ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ j : Fin d, 0 ≤ init.2.ofLp j) (hε : 0 ≤ ε) {S S' : Fin n → Z} {iStar : Fin n}
    (hS : DifferAtOne S S' iStar)
    (hbnd : HasAdamWSecondMomentBounds η β lam ε f init S S' lam1 lam2)
    (hlam : 0 < lam1 + ε) {t₀ t : ℕ} (ht : t₀ ≤ t) {E : Set (ℕ → Fin n)}
    (hE : DependsOnPrefix t₀ (fun ω ↦ ω ∈ E)) (hη : 0 ≤ η (t + 1)) (hβ0 : 0 ≤ β (t + 1))
    (hβ1 : β (t + 1) ≤ 1) (hηlam : η (t + 1) * lam ≤ 1) :
    let traj := adamwTraj η β lam ε f init S; let traj' := adamwTraj η β lam ε f init S'
    (∫ ω, paramDist traj traj' ω (t + 1) ∂(aomIndexMeasure n)[|E]) ≤
      (1 - η (t + 1) * lam + η (t + 1) * adamwConstUt n L μ lam1 ε (β (t + 1))) *
          (∫ ω, paramDist traj traj' ω t ∂(aomIndexMeasure n)[|E]) +
        η (t + 1) * constVt n μ lam1 ε (β (t + 1)) *
          (∫ ω, secondMomentDist traj traj' ω t ∂(aomIndexMeasure n)[|E]) +
        (1 / (n : ℝ)) * (η (t + 1) * constY μ lam1 ε) := by
  simpa only [abs_of_nonneg (sub_nonneg.mpr hηlam)] using
    cond_paramDist_adamwTraj_succ_le_abs hn η β lam ε hf hinit hε hS hbnd hlam ht hE hη hβ0 hβ1

/-- Modulus-form parameter-distance recurrence for `adamwTraj` specialized to `condParamDist`,
valid for all `lam : ℝ`. -/
theorem condParamDist_adamwTraj_succ_le_abs {n : ℕ} (hn : 0 < n) (η β : ℕ → ℝ) (lam ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ j : Fin d, 0 ≤ init.2.ofLp j) (hε : 0 ≤ ε) {S S' : Fin n → Z} {iStar : Fin n}
    (hS : DifferAtOne S S' iStar)
    (hbnd : HasAdamWSecondMomentBounds η β lam ε f init S S' lam1 lam2)
    (hlam : 0 < lam1 + ε) {t₀ t : ℕ} (ht : t₀ ≤ t) (hη : 0 ≤ η (t + 1)) (hβ0 : 0 ≤ β (t + 1))
    (hβ1 : β (t + 1) ≤ 1) :
    let traj := adamwTraj η β lam ε f init S; let traj' := adamwTraj η β lam ε f init S'
    condParamDist traj traj' t₀ (t + 1) ≤
      (|1 - η (t + 1) * lam| + η (t + 1) * adamwConstUt n L μ lam1 ε (β (t + 1))) *
          condParamDist traj traj' t₀ t +
        η (t + 1) * constVt n μ lam1 ε (β (t + 1)) * condSecondMomentDist traj traj' t₀ t +
        (1 / (n : ℝ)) * (η (t + 1) * constY μ lam1 ε) := by
  intro traj traj'
  rw [condParamDist_def, condParamDist_def, condSecondMomentDist_def]
  exact cond_paramDist_adamwTraj_succ_le_abs hn η β lam ε hf hinit hε hS hbnd hlam ht
    ((dependsOnPrefix_adamwTraj η β lam ε f init S t₀).mem_zeroParamDistEvent
      (dependsOnPrefix_adamwTraj η β lam ε f init S' t₀)) hη hβ0 hβ1

/-- Parameter-distance recurrence for `adamwTraj` specialized to `condParamDist` under
`η (t + 1) * lam ≤ 1`. -/
theorem condParamDist_adamwTraj_succ_le {n : ℕ} (hn : 0 < n) (η β : ℕ → ℝ) (lam ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ j : Fin d, 0 ≤ init.2.ofLp j) (hε : 0 ≤ ε) {S S' : Fin n → Z} {iStar : Fin n}
    (hS : DifferAtOne S S' iStar)
    (hbnd : HasAdamWSecondMomentBounds η β lam ε f init S S' lam1 lam2)
    (hlam : 0 < lam1 + ε) {t₀ t : ℕ} (ht : t₀ ≤ t) (hη : 0 ≤ η (t + 1)) (hβ0 : 0 ≤ β (t + 1))
    (hβ1 : β (t + 1) ≤ 1) (hηlam : η (t + 1) * lam ≤ 1) :
    let traj := adamwTraj η β lam ε f init S; let traj' := adamwTraj η β lam ε f init S'
    condParamDist traj traj' t₀ (t + 1) ≤
      (1 - η (t + 1) * lam + η (t + 1) * adamwConstUt n L μ lam1 ε (β (t + 1))) *
          condParamDist traj traj' t₀ t +
        η (t + 1) * constVt n μ lam1 ε (β (t + 1)) * condSecondMomentDist traj traj' t₀ t +
        (1 / (n : ℝ)) * (η (t + 1) * constY μ lam1 ε) := by
  simpa only [abs_of_nonneg (sub_nonneg.mpr hηlam)] using
    condParamDist_adamwTraj_succ_le_abs hn η β lam ε hf hinit hε hS hbnd hlam ht hη hβ0 hβ1

/-- Parameter-distance recurrence for `adamwTraj` specialized to `condParamDist` with drift
constant `constUt` (`μ ^ 2` factor) under `η (t + 1) * lam ≤ 1`, requiring no sign condition on
`init.2` or `ε`. -/
theorem condParamDist_adamwTraj_succ_le_constUt {n : ℕ} (hn : 0 < n) (η β : ℕ → ℝ) (lam ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) {S S' : Fin n → Z} {iStar : Fin n}
    (hS : DifferAtOne S S' iStar)
    (hbnd : HasAdamWSecondMomentBounds η β lam ε f init S S' lam1 lam2)
    (hlam : 0 < lam1 + ε) {t₀ t : ℕ} (ht : t₀ ≤ t) (hη : 0 ≤ η (t + 1)) (hβ0 : 0 ≤ β (t + 1))
    (hβ1 : β (t + 1) ≤ 1) (hηlam : η (t + 1) * lam ≤ 1) :
    let traj := adamwTraj η β lam ε f init S; let traj' := adamwTraj η β lam ε f init S'
    condParamDist traj traj' t₀ (t + 1) ≤
      (1 - η (t + 1) * lam + η (t + 1) * constUt n L μ lam1 ε (β (t + 1))) *
          condParamDist traj traj' t₀ t +
        η (t + 1) * constVt n μ lam1 ε (β (t + 1)) * condSecondMomentDist traj traj' t₀ t +
        (1 / (n : ℝ)) * (η (t + 1) * constY μ lam1 ε) := by
  intro traj traj'
  rw [condParamDist_def, condParamDist_def, condSecondMomentDist_def]
  let A := (L / Real.sqrt (lam1 + ε)) * (1 + μ ^ 2 * (1 - β (t + 1)) / (lam1 + ε))
  have hUt : (1 - 1 / (n : ℝ)) * A = constUt n L μ lam1 ε (β (t + 1)) := by
    change (1 - 1 / (n : ℝ)) * A =
      (1 - 1 / (n : ℝ)) * (L / Real.sqrt (lam1 + ε)) * (1 + μ ^ 2 * (1 - β (t + 1)) / (lam1 + ε))
    dsimp only [A]; ring
  have habs : |1 - η (t + 1) * lam| = 1 - η (t + 1) * lam := abs_of_nonneg (sub_nonneg.mpr hηlam)
  rw [← hUt, ← habs]
  exact cond_paramDist_adamwTraj_succ_le_aux hn η β lam ε hf hS hbnd hlam ht
    ((dependsOnPrefix_adamwTraj η β lam ε f init S t₀).mem_zeroParamDistEvent
      (dependsOnPrefix_adamwTraj η β lam ε f init S' t₀)) hη fun ω k _ hv1 hv2 ↦
    norm_vecAdaptiveDir_sub_le_same hf hlam hβ0 hβ1 (S k)
      (traj ω t).1 (traj' ω t).1 (traj ω t).2 (traj' ω t).2 hv1 hv2

/-- Parameter-distance recurrence for `adamwTraj` specialized to `stateCondParamDist` conditioned
on `zeroStateDistEvent` under `η (t + 1) * lam ≤ 1`. -/
theorem stateCondParamDist_adamwTraj_succ_le {n : ℕ} (hn : 0 < n) (η β : ℕ → ℝ) (lam ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ j : Fin d, 0 ≤ init.2.ofLp j) (hε : 0 ≤ ε) {S S' : Fin n → Z} {iStar : Fin n}
    (hS : DifferAtOne S S' iStar)
    (hbnd : HasAdamWSecondMomentBounds η β lam ε f init S S' lam1 lam2)
    (hlam : 0 < lam1 + ε) {t₀ t : ℕ} (ht : t₀ ≤ t) (hη : 0 ≤ η (t + 1)) (hβ0 : 0 ≤ β (t + 1))
    (hβ1 : β (t + 1) ≤ 1) (hηlam : η (t + 1) * lam ≤ 1) :
    let traj := adamwTraj η β lam ε f init S; let traj' := adamwTraj η β lam ε f init S'
    stateCondParamDist traj traj' t₀ (t + 1) ≤
      (1 - η (t + 1) * lam + η (t + 1) * adamwConstUt n L μ lam1 ε (β (t + 1))) *
          stateCondParamDist traj traj' t₀ t +
        η (t + 1) * constVt n μ lam1 ε (β (t + 1)) * stateCondSecondMomentDist traj traj' t₀ t +
        (1 / (n : ℝ)) * (η (t + 1) * constY μ lam1 ε) := by
  intro traj traj'
  rw [stateCondParamDist_def, stateCondParamDist_def, stateCondSecondMomentDist_def]
  exact cond_paramDist_adamwTraj_succ_le hn η β lam ε hf hinit hε hS hbnd hlam ht
    ((dependsOnPrefix_adamwTraj η β lam ε f init S t₀).mem_zeroStateDistEvent
      (dependsOnPrefix_adamwTraj η β lam ε f init S' t₀)) hη hβ0 hβ1 hηlam

/-- Parameter-distance recurrence for `adamwTraj` specialized to `noHitCondParamDist` conditioned
on `noHitEvent iStar t₀` under `η (t + 1) * lam ≤ 1`. -/
theorem noHitCondParamDist_adamwTraj_succ_le {n : ℕ} (hn : 0 < n) (η β : ℕ → ℝ) (lam ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ j : Fin d, 0 ≤ init.2.ofLp j) (hε : 0 ≤ ε) {S S' : Fin n → Z} {iStar : Fin n}
    (hS : DifferAtOne S S' iStar)
    (hbnd : HasAdamWSecondMomentBounds η β lam ε f init S S' lam1 lam2)
    (hlam : 0 < lam1 + ε) {t₀ t : ℕ} (ht : t₀ ≤ t) (hη : 0 ≤ η (t + 1)) (hβ0 : 0 ≤ β (t + 1))
    (hβ1 : β (t + 1) ≤ 1) (hηlam : η (t + 1) * lam ≤ 1) :
    let traj := adamwTraj η β lam ε f init S; let traj' := adamwTraj η β lam ε f init S'
    noHitCondParamDist traj traj' iStar t₀ (t + 1) ≤
      (1 - η (t + 1) * lam + η (t + 1) * adamwConstUt n L μ lam1 ε (β (t + 1))) *
          noHitCondParamDist traj traj' iStar t₀ t +
        η (t + 1) * constVt n μ lam1 ε (β (t + 1)) *
          noHitCondSecondMomentDist traj traj' iStar t₀ t +
        (1 / (n : ℝ)) * (η (t + 1) * constY μ lam1 ε) := by
  intro traj traj'
  rw [noHitCondParamDist_def, noHitCondParamDist_def, noHitCondSecondMomentDist_def]
  exact cond_paramDist_adamwTraj_succ_le hn η β lam ε hf hinit hε hS hbnd hlam ht
    (dependsOnPrefix_mem_noHitEvent iStar t₀) hη hβ0 hβ1 hηlam

private lemma cond_twoVec_adamwTraj_succ_le {n : ℕ} (hn : 0 < n) (η β lam ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ j : Fin d, 0 ≤ init.2.ofLp j) (hε : 0 ≤ ε) {S S' : Fin n → Z} {iStar : Fin n}
    (hS : DifferAtOne S S' iStar)
    (hbnd : HasAdamWSecondMomentBounds (fun _ ↦ η) (fun _ ↦ β) lam ε f init S S' lam1 lam2)
    (hlam : 0 < lam1 + ε) {t₀ t : ℕ} (ht : t₀ ≤ t) {E : Set (ℕ → Fin n)}
    (hE : DependsOnPrefix t₀ (fun ω ↦ ω ∈ E))
    (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hηlam : η * lam ≤ 1) (i : Fin 2) :
    let traj := adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S
    let traj' := adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S'
    ![∫ ω, paramDist traj traj' ω (t + 1) ∂(aomIndexMeasure n)[|E],
        ∫ ω, secondMomentDist traj traj' ω (t + 1) ∂(aomIndexMeasure n)[|E]] i ≤
      (adamwMatrix n L μ lam1 ε η β lam *ᵥ
          ![∫ ω, paramDist traj traj' ω t ∂(aomIndexMeasure n)[|E],
            ∫ ω, secondMomentDist traj traj' ω t ∂(aomIndexMeasure n)[|E]]) i +
        (1 / (n : ℝ)) * ![η * constY μ lam1 ε, (1 - β) * constZ μ] i := by
  intro traj traj'
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, adamwMatrix_00, adamwMatrix_01]
    linarith [cond_paramDist_adamwTraj_succ_le hn (fun _ ↦ η) (fun _ ↦ β) lam ε hf hinit hε hS
      hbnd hlam ht hE hη hβ0 hβ1 hηlam]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, adamwMatrix_10, adamwMatrix_11]
    linarith [cond_secondMomentDist_succ_le_of_step hn (fun _ ↦ β) hf hS ht hE
      (dependsOnPrefix_adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S t)
      (dependsOnPrefix_adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S' t)
      (dependsOnPrefix_adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S (t + 1))
      (dependsOnPrefix_adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S' (t + 1))
      (fun ω ↦ by simp [adamwTraj_succ, adamwStep_def])
      (fun ω ↦ by simp [adamwTraj_succ, adamwStep_def]) hβ0 hβ1]

/-- Combined 2-vector matrix dynamical inequality for constant-schedule `adamwTraj` on
`(condParamDist, condSecondMomentDist)` with inhomogeneous term $(1 / n)[\eta Y, (1 - \beta) Z]^T$.
-/
theorem condDist_adamwTraj_succ_le_adamwMatrix_mulVec {n : ℕ} (hn : 0 < n) (η β lam ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ j : Fin d, 0 ≤ init.2.ofLp j) (hε : 0 ≤ ε) {S S' : Fin n → Z} {iStar : Fin n}
    (hS : DifferAtOne S S' iStar)
    (hbnd : HasAdamWSecondMomentBounds (fun _ ↦ η) (fun _ ↦ β) lam ε f init S S' lam1 lam2)
    (hlam : 0 < lam1 + ε) {t₀ t : ℕ} (ht : t₀ ≤ t)
    (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hηlam : η * lam ≤ 1) (i : Fin 2) :
    let traj := adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S
    let traj' := adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S'
    ![condParamDist traj traj' t₀ (t + 1), condSecondMomentDist traj traj' t₀ (t + 1)] i ≤
      (adamwMatrix n L μ lam1 ε η β lam *ᵥ
          ![condParamDist traj traj' t₀ t, condSecondMomentDist traj traj' t₀ t]) i +
        (1 / (n : ℝ)) * ![η * constY μ lam1 ε, (1 - β) * constZ μ] i :=
  cond_twoVec_adamwTraj_succ_le hn η β lam ε hf hinit hε hS hbnd hlam ht
    ((dependsOnPrefix_adamwTraj _ _ lam ε f init S t₀).mem_zeroParamDistEvent
      (dependsOnPrefix_adamwTraj _ _ lam ε f init S' t₀)) hη hβ0 hβ1 hηlam i

/-- Combined 2-vector matrix dynamical inequality for constant-schedule `adamwTraj` on
`(stateCondParamDist, stateCondSecondMomentDist)`. -/
theorem stateCondDist_adamwTraj_succ_le_adamwMatrix_mulVec {n : ℕ} (hn : 0 < n) (η β lam ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ j : Fin d, 0 ≤ init.2.ofLp j) (hε : 0 ≤ ε) {S S' : Fin n → Z} {iStar : Fin n}
    (hS : DifferAtOne S S' iStar)
    (hbnd : HasAdamWSecondMomentBounds (fun _ ↦ η) (fun _ ↦ β) lam ε f init S S' lam1 lam2)
    (hlam : 0 < lam1 + ε) {t₀ t : ℕ} (ht : t₀ ≤ t)
    (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hηlam : η * lam ≤ 1) (i : Fin 2) :
    let traj := adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S
    let traj' := adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S'
    ![stateCondParamDist traj traj' t₀ (t + 1),
        stateCondSecondMomentDist traj traj' t₀ (t + 1)] i ≤
      (adamwMatrix n L μ lam1 ε η β lam *ᵥ
          ![stateCondParamDist traj traj' t₀ t, stateCondSecondMomentDist traj traj' t₀ t]) i +
        (1 / (n : ℝ)) * ![η * constY μ lam1 ε, (1 - β) * constZ μ] i :=
  cond_twoVec_adamwTraj_succ_le hn η β lam ε hf hinit hε hS hbnd hlam ht
    ((dependsOnPrefix_adamwTraj _ _ lam ε f init S t₀).mem_zeroStateDistEvent
      (dependsOnPrefix_adamwTraj _ _ lam ε f init S' t₀)) hη hβ0 hβ1 hηlam i

/-- Combined 2-vector matrix dynamical inequality for constant-schedule `adamwTraj` on
`(noHitCondParamDist, noHitCondSecondMomentDist)`. -/
theorem noHitCondDist_adamwTraj_succ_le_adamwMatrix_mulVec {n : ℕ} (hn : 0 < n) (η β lam ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ j : Fin d, 0 ≤ init.2.ofLp j) (hε : 0 ≤ ε) {S S' : Fin n → Z} {iStar : Fin n}
    (hS : DifferAtOne S S' iStar)
    (hbnd : HasAdamWSecondMomentBounds (fun _ ↦ η) (fun _ ↦ β) lam ε f init S S' lam1 lam2)
    (hlam : 0 < lam1 + ε) {t₀ t : ℕ} (ht : t₀ ≤ t)
    (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hηlam : η * lam ≤ 1) (i : Fin 2) :
    let traj := adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S
    let traj' := adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S'
    ![noHitCondParamDist traj traj' iStar t₀ (t + 1),
        noHitCondSecondMomentDist traj traj' iStar t₀ (t + 1)] i ≤
      (adamwMatrix n L μ lam1 ε η β lam *ᵥ
          ![noHitCondParamDist traj traj' iStar t₀ t,
            noHitCondSecondMomentDist traj traj' iStar t₀ t]) i +
        (1 / (n : ℝ)) * ![η * constY μ lam1 ε, (1 - β) * constZ μ] i :=
  cond_twoVec_adamwTraj_succ_le hn η β lam ε hf hinit hε hS hbnd hlam ht
    (dependsOnPrefix_mem_noHitEvent iStar t₀) hη hβ0 hβ1 hηlam i

/-- Combined 2-vector matrix dynamical inequality for constant-schedule `adamwTraj` with the
schedule-free inhomogeneous vector $(1 / n)[Y, Z]^T$ when $\eta \le 1$ and $0 \le \beta \le 1$. -/
theorem stateCondDist_adamwTraj_succ_le_adamwMatrix_mulVec_constYZ {n : ℕ} (hn : 0 < n)
    (η β lam ε : ℝ) {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ}
    (hf : IsSmoothLipschitzLoss f μ L) {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ j : Fin d, 0 ≤ init.2.ofLp j) (hε : 0 ≤ ε) {S S' : Fin n → Z} {iStar : Fin n}
    (hS : DifferAtOne S S' iStar)
    (hbnd : HasAdamWSecondMomentBounds (fun _ ↦ η) (fun _ ↦ β) lam ε f init S S' lam1 lam2)
    (hlam : 0 < lam1 + ε) {t₀ t : ℕ} (ht : t₀ ≤ t)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hηlam : η * lam ≤ 1) (i : Fin 2) :
    let traj := adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S
    let traj' := adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S'
    ![stateCondParamDist traj traj' t₀ (t + 1),
        stateCondSecondMomentDist traj traj' t₀ (t + 1)] i ≤
      (adamwMatrix n L μ lam1 ε η β lam *ᵥ
          ![stateCondParamDist traj traj' t₀ t, stateCondSecondMomentDist traj traj' t₀ t]) i +
        (1 / (n : ℝ)) * ![constY μ lam1 ε, constZ μ] i := by
  refine (stateCondDist_adamwTraj_succ_le_adamwMatrix_mulVec hn η β lam ε hf hinit hε hS hbnd
    hlam ht hη0 hβ0 hβ1 hηlam i).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
      (by positivity)))
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    have hY_nn : 0 ≤ constY μ lam1 ε :=
      div_nonneg (mul_nonneg zero_le_two hf.1) (Real.sqrt_nonneg _)
    nlinarith
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hZ_nn : 0 ≤ constZ μ := mul_nonneg zero_le_two (sq_nonneg μ)
    nlinarith

end AdamWStepRecurrences

/-! ### Frobenius contraction, admissible parameters, and iteration-independent stability -/

section FrobeniusContractionAndStability

variable {Z : Type*} {d : ℕ}

private lemma frobenius_norm_sq_fin2 (R : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖R‖ ^ 2 = (R 0 0) ^ 2 + (R 0 1) ^ 2 + (R 1 0) ^ 2 + (R 1 1) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity)]
  simp only [Fin.sum_univ_two, Real.rpow_two, Real.norm_eq_abs, sq_abs]; ring

/-- Exact squared Frobenius norm identity for `adamwMatrix`:
$\|R\|_F^2 = (1 - \eta(\mathrm{lam} - U))^2 + (\eta V)^2 + ((1 - \beta)W)^2 + \beta^2$. -/
theorem frobenius_norm_sq_adamwMatrix (n : ℕ) (L μ lam1 ε η β lam : ℝ) :
    ‖adamwMatrix n L μ lam1 ε η β lam‖ ^ 2 =
      (1 - η * (lam - adamwConstUt n L μ lam1 ε β)) ^ 2 + (η * constVt n μ lam1 ε β) ^ 2 +
        ((1 - β) * constW n L μ) ^ 2 + β ^ 2 := by simp [frobenius_norm_sq_fin2]

/-- Cauchy–Schwarz bound $\|R u\|_2 \le \|R\|_F \|u\|_2$ for any $2 \times 2$ real matrix `R` and
`u : EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_adamwMatrix_mulVec_le_frobenius (R : Matrix (Fin 2) (Fin 2) ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) R u‖ ≤ ‖R‖ * ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg R) (norm_nonneg u))).mp ?_
  rw [mul_pow, frobenius_norm_sq_fin2, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  nlinarith [sq_nonneg (R 0 0 * u.ofLp 1 - R 0 1 * u.ofLp 0),
    sq_nonneg (R 1 0 * u.ofLp 1 - R 1 1 * u.ofLp 0)]

/-- Exact roots of the quadratic equation $(1 - \beta)^2 W^2 + \beta^2 = 1$. -/
theorem one_sub_sq_mul_add_sq_eq_one_iff (β W : ℝ) :
    (1 - β) ^ 2 * W ^ 2 + β ^ 2 = 1 ↔ β = 1 ∨ β = (W ^ 2 - 1) / (W ^ 2 + 1) := by
  have hden : 0 < W ^ 2 + 1 := by positivity
  have hfac : (1 - β) ^ 2 * W ^ 2 + β ^ 2 - 1 = (β - 1) * ((W ^ 2 + 1) * β - (W ^ 2 - 1)) := by ring
  rw [← sub_eq_zero, hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_div_iff hden.ne', mul_comm]

/-- For every $\beta \in (\max(0, (W^2 - 1) / (W^2 + 1)), 1)$, $(1 - \beta)^2 W^2 + \beta^2 < 1$. -/
theorem one_sub_sq_mul_add_sq_lt_one {β W : ℝ}
    (hβ_gt : max 0 ((W ^ 2 - 1) / (W ^ 2 + 1)) < β) (hβ_lt : β < 1) :
    (1 - β) ^ 2 * W ^ 2 + β ^ 2 < 1 := by
  have hden : 0 < W ^ 2 + 1 := by positivity
  have hpos1 : 0 < (W ^ 2 + 1) * β - (W ^ 2 - 1) := by
    linarith [(div_lt_iff₀ hden).mp ((le_max_right 0 _).trans_lt hβ_gt)]
  nlinarith [mul_pos (sub_pos.mpr hβ_lt) hpos1]

/-- Whenever $0 < \eta$ and $\eta^2 (U^2 + V^2) + (1 - \beta)^2 W^2 + \beta^2 < 1$, the lower
weight-decay threshold $U + (1 - \sqrt{1 - \eta^2 V^2 - (1 - \beta)^2 W^2 - \beta^2}) / \eta$ is
strictly smaller than $1 / \eta$. -/
theorem adamw_lam_lower_lt_inv_eta {U V W η β : ℝ} (hη : 0 < η)
    (hsmall : η ^ 2 * (U ^ 2 + V ^ 2) + (1 - β) ^ 2 * W ^ 2 + β ^ 2 < 1) :
    U + (1 - Real.sqrt (1 - η ^ 2 * V ^ 2 - (1 - β) ^ 2 * W ^ 2 - β ^ 2)) / η < 1 / η := by
  set Q := 1 - η ^ 2 * V ^ 2 - (1 - β) ^ 2 * W ^ 2 - β ^ 2
  have hsq_lt : (η * U) ^ 2 < Q := by dsimp [Q]; nlinarith
  have hQ_pos : 0 < Q := lt_of_le_of_lt (sq_nonneg _) hsq_lt
  have habs : |η * U| < Real.sqrt Q := (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg Q)).mp
    (by rw [sq_abs, Real.sq_sqrt hQ_pos.le]; exact hsq_lt)
  linarith [(div_lt_div_iff_of_pos_right hη).mpr ((le_abs_self _).trans_lt habs),
    mul_div_cancel_left₀ U hη.ne', sub_div 1 (Real.sqrt Q) η]

/-- Any weight-decay parameter `lam` in the nonempty interval
$(U + (1 - \sqrt{1 - \eta^2 V^2 - (1 - \beta)^2 W^2 - \beta^2}) / \eta, 1 / \eta]$ satisfies
$\eta \cdot \mathrm{lam} \le 1$ and $\|R\|_F < 1$, and when $0 \le U$ also satisfies
$0 < \mathrm{lam}$ and $0 \le 1 - \eta(\mathrm{lam} - U)$. -/
theorem frobenius_norm_adamwMatrix_lt_one_of_mem_interval (n : ℕ) (L μ lam1 ε η β lam : ℝ)
    (hη : 0 < η)
    (hsmall : η ^ 2 * ((adamwConstUt n L μ lam1 ε β) ^ 2 + (constVt n μ lam1 ε β) ^ 2) +
      (1 - β) ^ 2 * (constW n L μ) ^ 2 + β ^ 2 < 1)
    (hlam_gt : adamwConstUt n L μ lam1 ε β +
      (1 - Real.sqrt (1 - η ^ 2 * (constVt n μ lam1 ε β) ^ 2 -
        (1 - β) ^ 2 * (constW n L μ) ^ 2 - β ^ 2)) / η < lam)
    (hlam_le : lam ≤ 1 / η) :
    η * lam ≤ 1 ∧ ‖adamwMatrix n L μ lam1 ε η β lam‖ < 1 ∧
      (0 ≤ adamwConstUt n L μ lam1 ε β →
        0 < lam ∧ 0 ≤ 1 - η * (lam - adamwConstUt n L μ lam1 ε β)) := by
  set U := adamwConstUt n L μ lam1 ε β; set V := constVt n μ lam1 ε β; set W := constW n L μ
  set Q := 1 - η ^ 2 * V ^ 2 - (1 - β) ^ 2 * W ^ 2 - β ^ 2
  have hηlam : η * lam ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hlam_le hη.le; rwa [mul_one_div_cancel hη.ne'] at this
  have hsq_U : (η * U) ^ 2 < Q := by dsimp [Q]; nlinarith
  have hQ_pos : 0 < Q := lt_of_le_of_lt (sq_nonneg _) hsq_U
  have habs_U : |η * U| < Real.sqrt Q := (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg Q)).mp
    (by rw [sq_abs, Real.sq_sqrt hQ_pos.le]; exact hsq_U)
  have hupper : 1 - η * (lam - U) < Real.sqrt Q := by
    linarith [mul_lt_mul_of_pos_left hlam_gt hη, mul_div_cancel₀ (1 - Real.sqrt Q) hη.ne']
  have hlower : -Real.sqrt Q < 1 - η * (lam - U) := by linarith [neg_lt_of_abs_lt habs_U]
  have hsq_term : (1 - η * (lam - U)) ^ 2 < Q := by
    simpa [sq_abs, Real.sq_sqrt hQ_pos.le] using
      (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg Q)).mpr (abs_lt.mpr ⟨hlower, hupper⟩)
  have hnorm_lt : ‖adamwMatrix n L μ lam1 ε η β lam‖ < 1 := (sq_lt_one_iff₀ (norm_nonneg _)).mp
    (by rw [frobenius_norm_sq_adamwMatrix]; dsimp only [U, V, W, Q] at hsq_term; nlinarith)
  refine ⟨hηlam, hnorm_lt, fun hU ↦ ⟨?_, by nlinarith⟩⟩
  have hQ_le : Q ≤ 1 := by
    dsimp only [Q]; nlinarith [sq_nonneg (η * V), sq_nonneg ((1 - β) * W), sq_nonneg β]
  have hdiv_nn : 0 ≤ (1 - Real.sqrt Q) / η :=
    div_nonneg (by linarith [show Real.sqrt Q ≤ 1 by simpa using Real.sqrt_le_sqrt hQ_le]) hη.le
  linarith

/-- Existence of admissible AdamW hyperparameters `(β, η, lam)` achieving strict Frobenius
contraction `‖adamwMatrix n L μ lam1 ε η β lam‖ < 1` with `β ∈ Set.Ioo 0 1`, `0 < η`, `0 < lam`,
and `η * lam ≤ 1`. -/
theorem exists_adamw_contraction_params {n : ℕ} (hn : 0 < n) {L μ lam1 ε : ℝ}
    (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hlam : 0 < lam1 + ε) :
    ∃ β ∈ Set.Ioo (0 : ℝ) 1, ∃ η > 0, ∃ lam > 0,
      η * lam ≤ 1 ∧ ‖adamwMatrix n L μ lam1 ε η β lam‖ < 1 := by
  let W := constW n L μ
  let r := max (0 : ℝ) ((W ^ 2 - 1) / (W ^ 2 + 1))
  have hr_nn : 0 ≤ r := le_max_left 0 _
  have hr_lt : r < 1 :=
    max_lt zero_lt_one ((div_lt_one (by positivity : 0 < W ^ 2 + 1)).mpr (by linarith))
  let β := (r + 1) / 2
  have hβ_mem : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [β]; linarith, by dsimp [β]; linarith⟩
  have hβ_quad : (1 - β) ^ 2 * W ^ 2 + β ^ 2 < 1 :=
    one_sub_sq_mul_add_sq_lt_one (by dsimp [β, r] at *; linarith) hβ_mem.2
  let U := adamwConstUt n L μ lam1 ε β; let V := constVt n μ lam1 ε β
  let c := (1 - β) ^ 2 * W ^ 2 + β ^ 2
  have hden_pos : 0 < 2 * (U ^ 2 + V ^ 2 + 1) := by positivity
  have hfrac_pos : 0 < (1 - c) / (2 * (U ^ 2 + V ^ 2 + 1)) :=
    div_pos (sub_pos.mpr hβ_quad) hden_pos
  let η := Real.sqrt ((1 - c) / (2 * (U ^ 2 + V ^ 2 + 1)))
  have hη_pos : 0 < η := Real.sqrt_pos.mpr hfrac_pos
  have hsmall : η ^ 2 * (U ^ 2 + V ^ 2) + (1 - β) ^ 2 * W ^ 2 + β ^ 2 < 1 := by
    have hprod_le : η ^ 2 * (U ^ 2 + V ^ 2) ≤ (1 - c) / 2 := by
      rw [Real.sq_sqrt hfrac_pos.le, div_mul_eq_mul_div]
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith : U ^ 2 + V ^ 2 ≤ U ^ 2 + V ^ 2 + 1)
          (sub_pos.mpr hβ_quad).le) hden_pos.le).trans_eq ?_
      have hne : U ^ 2 + V ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hne]; rfl
    dsimp only [c] at hprod_le; linarith
  let lhs := U + (1 - Real.sqrt (1 - η ^ 2 * V ^ 2 - (1 - β) ^ 2 * W ^ 2 - β ^ 2)) / η
  have hlhs_lt : lhs < 1 / η := adamw_lam_lower_lt_inv_eta hη_pos hsmall
  let lam := (lhs + 1 / η) / 2
  obtain ⟨hηlam, hnorm, hpos_fn⟩ := frobenius_norm_adamwMatrix_lt_one_of_mem_interval
    n L μ lam1 ε η β lam hη_pos hsmall (by dsimp [lam, lhs]; linarith)
    (by dsimp [lam, lhs]; linarith)
  exact ⟨β, hβ_mem, η, hη_pos, lam,
    (hpos_fn (adamwConstUt_nonneg hn hL hμ hlam hβ_mem.2.le)).1, hηlam, hnorm⟩

private lemma contractive_twoVec_norm_le {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : ‖R‖ < 1)
    {A : ℕ → EuclideanSpace ℝ (Fin 2)} {b : EuclideanSpace ℝ (Fin 2)} {t₀ : ℕ}
    (hA0 : A t₀ = 0) (hA_nn : ∀ t (i : Fin 2), 0 ≤ (A t).ofLp i)
    (hstep : ∀ t, t₀ ≤ t → ∀ i : Fin 2, (A (t + 1)).ofLp i ≤ (R *ᵥ (A t).ofLp) i + b.ofLp i) :
    ∀ T, t₀ ≤ T → ‖A T‖ ≤ ‖b‖ / (1 - ‖R‖) := by
  have h1m : 0 < 1 - ‖R‖ := sub_pos.mpr hR
  intro T hT; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hT
  induction k with
  | zero => simpa only [Nat.add_zero, hA0, norm_zero] using div_nonneg (norm_nonneg b) h1m.le
  | succ k ih =>
    have hk_le : t₀ ≤ t₀ + k := Nat.le_add_right t₀ k
    let w : EuclideanSpace ℝ (Fin 2) :=
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) R (A (t₀ + k)) + b
    have hcoord : ∀ i : Fin 2, (A (t₀ + k + 1)).ofLp i ≤ w.ofLp i := fun i ↦ by
      simpa [w, PiLp.add_apply, Matrix.ofLp_toEuclideanCLM] using hstep (t₀ + k) hk_le i
    have hnorm_le_w : ‖A (t₀ + k + 1)‖ ≤ ‖w‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_le_sum fun i _ ↦
        (sq_le_sq₀ (hA_nn _ i) ((hA_nn _ i).trans (hcoord i))).mpr (hcoord i)
    calc ‖A (t₀ + k + 1)‖
      _ ≤ ‖R‖ * ‖A (t₀ + k)‖ + ‖b‖ := hnorm_le_w.trans ((norm_add_le _ _).trans
          (add_le_add (norm_adamwMatrix_mulVec_le_frobenius R (A (t₀ + k))) le_rfl))
      _ ≤ ‖R‖ * (‖b‖ / (1 - ‖R‖)) + ‖b‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (ih hk_le) (norm_nonneg R)) le_rfl
      _ = ‖b‖ / (1 - ‖R‖) := by field_simp [h1m.ne']; ring

private lemma cond_integral_paramDist_adamwTraj_le_of_contraction {n : ℕ} (hn : 0 < n)
    (η β lam ε : ℝ) {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ}
    (hf : IsSmoothLipschitzLoss f μ L) {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ j : Fin d, 0 ≤ init.2.ofLp j) (hε : 0 ≤ ε) {S S' : Fin n → Z} {iStar : Fin n}
    (hS : DifferAtOne S S' iStar)
    (hbnd : HasAdamWSecondMomentBounds (fun _ ↦ η) (fun _ ↦ β) lam ε f init S S' lam1 lam2)
    (hlam : 0 < lam1 + ε) (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hηlam : η * lam ≤ 1)
    (hR : ‖adamwMatrix n L μ lam1 ε η β lam‖ < 1) {t₀ T : ℕ} (hT : t₀ ≤ T)
    {E : Set (ℕ → Fin n)} (hE : DependsOnPrefix t₀ (fun ω ↦ ω ∈ E))
    (h0_p : (∫ ω, paramDist (adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S)
      (adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S') ω t₀ ∂(aomIndexMeasure n)[|E]) = 0)
    (h0_s : (∫ ω, secondMomentDist (adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S)
      (adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S') ω t₀ ∂(aomIndexMeasure n)[|E]) = 0) :
    (∫ ω, paramDist (adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S)
      (adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S') ω T ∂(aomIndexMeasure n)[|E]) ≤
      (1 / (n : ℝ)) * Real.sqrt ((η * constY μ lam1 ε) ^ 2 + ((1 - β) * constZ μ) ^ 2) /
        (1 - ‖adamwMatrix n L μ lam1 ε η β lam‖) := by
  let traj := adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S
  let traj' := adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S'
  let A : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2
    ![∫ ω, paramDist traj traj' ω t ∂(aomIndexMeasure n)[|E],
      ∫ ω, secondMomentDist traj traj' ω t ∂(aomIndexMeasure n)[|E]]
  let b : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![(1 / (n : ℝ)) * (η * constY μ lam1 ε), (1 / (n : ℝ)) * ((1 - β) * constZ μ)]
  have hA0 : A t₀ = 0 := by ext i; fin_cases i <;> [simpa [A] using h0_p; simpa [A] using h0_s]
  have hA_nn : ∀ t (i : Fin 2), 0 ≤ (A t).ofLp i := fun t i ↦ by
    fin_cases i
    · exact integral_nonneg fun ω ↦ paramDist_def traj traj' ω t ▸ norm_nonneg _
    · exact integral_nonneg fun ω ↦ secondMomentDist_def traj traj' ω t ▸ norm_nonneg _
  have hstep : ∀ t, t₀ ≤ t → ∀ i : Fin 2,
      (A (t + 1)).ofLp i ≤ (adamwMatrix n L μ lam1 ε η β lam *ᵥ (A t).ofLp) i + b.ofLp i := by
    intro t ht i
    have hrec := cond_twoVec_adamwTraj_succ_le hn η β lam ε hf hinit hε hS hbnd hlam ht hE
      hη hβ0 hβ1 hηlam i
    fin_cases i <;> simpa [A, b, mul_add] using hrec
  have hb_norm : ‖b‖ =
      (1 / (n : ℝ)) * Real.sqrt ((η * constY μ lam1 ε) ^ 2 + ((1 - β) * constZ μ) ^ 2) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mul_pow, Real.sq_sqrt (by positivity)]
    simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hnorm := contractive_twoVec_norm_le hR hA0 hA_nn hstep T hT
  rw [hb_norm] at hnorm
  exact ((le_abs_self _).trans (PiLp.norm_apply_le (A T) 0)).trans hnorm

/-- Iteration-independent bound on `stateCondParamDist` for contractive constant-schedule
`adamwTraj` across all horizons `T ≥ t₀`. -/
theorem stateCondParamDist_adamwTraj_le_of_contraction {n : ℕ} (hn : 0 < n) (η β lam ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ j : Fin d, 0 ≤ init.2.ofLp j) (hε : 0 ≤ ε) {S S' : Fin n → Z} {iStar : Fin n}
    (hS : DifferAtOne S S' iStar)
    (hbnd : HasAdamWSecondMomentBounds (fun _ ↦ η) (fun _ ↦ β) lam ε f init S S' lam1 lam2)
    (hlam : 0 < lam1 + ε) (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hηlam : η * lam ≤ 1)
    (hR : ‖adamwMatrix n L μ lam1 ε η β lam‖ < 1) {t₀ T : ℕ} (hT : t₀ ≤ T) :
    let traj := adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S
    let traj' := adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S'
    stateCondParamDist traj traj' t₀ T ≤
      (1 / (n : ℝ)) * Real.sqrt ((η * constY μ lam1 ε) ^ 2 + ((1 - β) * constZ μ) ^ 2) /
        (1 - ‖adamwMatrix n L μ lam1 ε η β lam‖) := by
  have hdep1 := dependsOnPrefix_adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S t₀
  have hdep2 := dependsOnPrefix_adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S' t₀
  exact cond_integral_paramDist_adamwTraj_le_of_contraction hn η β lam ε hf hinit hε hS hbnd
    hlam hη hβ0 hβ1 hηlam hR hT (hdep1.mem_zeroStateDistEvent hdep2)
    (stateCondParamDist_self hdep1 hdep2) (stateCondSecondMomentDist_self hdep1 hdep2)

/-- Iteration-independent bound on `noHitCondParamDist` for contractive constant-schedule
`adamwTraj` across all horizons `T ≥ t₀`. -/
theorem noHitCondParamDist_adamwTraj_le_of_contraction {n : ℕ} (hn : 0 < n) (η β lam ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ j : Fin d, 0 ≤ init.2.ofLp j) (hε : 0 ≤ ε) {S S' : Fin n → Z} {iStar : Fin n}
    (hS : DifferAtOne S S' iStar)
    (hbnd : HasAdamWSecondMomentBounds (fun _ ↦ η) (fun _ ↦ β) lam ε f init S S' lam1 lam2)
    (hlam : 0 < lam1 + ε) (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hηlam : η * lam ≤ 1)
    (hR : ‖adamwMatrix n L μ lam1 ε η β lam‖ < 1) {t₀ T : ℕ} (hT : t₀ ≤ T) :
    let traj := adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S
    let traj' := adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S'
    noHitCondParamDist traj traj' iStar t₀ T ≤
      (1 / (n : ℝ)) * Real.sqrt ((η * constY μ lam1 ε) ^ 2 + ((1 - β) * constZ μ) ^ 2) /
        (1 - ‖adamwMatrix n L μ lam1 ε η β lam‖) := by
  have heq : ∀ ω ∈ noHitEvent iStar t₀, adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S ω t₀ =
      adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S' ω t₀ :=
    fun _ hω ↦ adamwTraj_eq_of_mem_noHitEvent _ _ lam ε f init hS hω t₀ le_rfl
  exact cond_integral_paramDist_adamwTraj_le_of_contraction hn η β lam ε hf hinit hε hS hbnd
    hlam hη hβ0 hβ1 hηlam hR hT (dependsOnPrefix_mem_noHitEvent iStar t₀)
    (noHitCondParamDist_self heq) (noHitCondSecondMomentDist_self heq)

private lemma stateCondParamDist_adamwTraj_zero_eq_integral {n : ℕ} (hn : 0 < n)
    (η β : ℕ → ℝ) (lam ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (S S' : Fin n → Z) (T : ℕ) :
    stateCondParamDist (adamwTraj η β lam ε f init S) (adamwTraj η β lam ε f init S') 0 T =
      ∫ ω, paramDist (adamwTraj η β lam ε f init S) (adamwTraj η β lam ε f init S') ω T
        ∂aomIndexMeasure n := by
  have : NeZero n := ⟨hn.ne'⟩
  have huniv : zeroStateDistEvent (adamwTraj η β lam ε f init S)
      (adamwTraj η β lam ε f init S') 0 = Set.univ := by
    ext ω; simp [mem_zeroStateDistEvent, paramDist_def, secondMomentDist_def]
  rw [stateCondParamDist_def, huniv, cond_univ]

/-- Unconditional iteration-independent expected parameter-distance bound for contractive
constant-schedule `adamwTraj` starting from a common initialization `init`, valid for all
horizons `T : ℕ`. -/
theorem integral_paramDist_adamwTraj_le_of_contraction {n : ℕ} (hn : 0 < n) (η β lam ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ j : Fin d, 0 ≤ init.2.ofLp j) (hε : 0 ≤ ε) {S S' : Fin n → Z} {iStar : Fin n}
    (hS : DifferAtOne S S' iStar)
    (hbnd : HasAdamWSecondMomentBounds (fun _ ↦ η) (fun _ ↦ β) lam ε f init S S' lam1 lam2)
    (hlam : 0 < lam1 + ε) (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hηlam : η * lam ≤ 1)
    (hR : ‖adamwMatrix n L μ lam1 ε η β lam‖ < 1) (T : ℕ) :
    let traj := adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S
    let traj' := adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S'
    (∫ ω, paramDist traj traj' ω T ∂aomIndexMeasure n) ≤
      (1 / (n : ℝ)) * Real.sqrt ((η * constY μ lam1 ε) ^ 2 + ((1 - β) * constZ μ) ^ 2) /
        (1 - ‖adamwMatrix n L μ lam1 ε η β lam‖) := by
  intro traj traj'; dsimp only [traj, traj']
  rw [← stateCondParamDist_adamwTraj_zero_eq_integral hn]
  exact stateCondParamDist_adamwTraj_le_of_contraction hn η β lam ε hf hinit hε hS hbnd hlam hη
    hβ0 hβ1 hηlam hR (Nat.zero_le T)

/-- Unconditional iteration-independent expected parameter-distance bound with the schedule-free
numerator $\sqrt{Y^2 + Z^2}$ when $\eta \le 1$. -/
theorem integral_paramDist_adamwTraj_le_of_contraction_constYZ {n : ℕ} (hn : 0 < n)
    (η β lam ε : ℝ) {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ}
    (hf : IsSmoothLipschitzLoss f μ L) {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ j : Fin d, 0 ≤ init.2.ofLp j) (hε : 0 ≤ ε) {S S' : Fin n → Z} {iStar : Fin n}
    (hS : DifferAtOne S S' iStar)
    (hbnd : HasAdamWSecondMomentBounds (fun _ ↦ η) (fun _ ↦ β) lam ε f init S S' lam1 lam2)
    (hlam : 0 < lam1 + ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hηlam : η * lam ≤ 1) (hR : ‖adamwMatrix n L μ lam1 ε η β lam‖ < 1) (T : ℕ) :
    let traj := adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S
    let traj' := adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S'
    (∫ ω, paramDist traj traj' ω T ∂aomIndexMeasure n) ≤
      (1 / (n : ℝ)) * Real.sqrt ((constY μ lam1 ε) ^ 2 + (constZ μ) ^ 2) /
        (1 - ‖adamwMatrix n L μ lam1 ε η β lam‖) := by
  refine (integral_paramDist_adamwTraj_le_of_contraction hn η β lam ε hf hinit hε hS hbnd hlam
    hη0 hβ0 hβ1 hηlam hR T).trans ?_
  have hY_nn : 0 ≤ constY μ lam1 ε := div_nonneg (mul_nonneg zero_le_two hf.1) (Real.sqrt_nonneg _)
  have hZ_nn : 0 ≤ constZ μ := mul_nonneg zero_le_two (sq_nonneg μ)
  have hsq1 : (η * constY μ lam1 ε) ^ 2 ≤ (constY μ lam1 ε) ^ 2 :=
    (sq_le_sq₀ (mul_nonneg hη0 hY_nn) hY_nn).mpr (by nlinarith)
  have hsq2 : ((1 - β) * constZ μ) ^ 2 ≤ (constZ μ) ^ 2 :=
    (sq_le_sq₀ (mul_nonneg (sub_nonneg.mpr hβ1) hZ_nn) hZ_nn).mpr (by nlinarith)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add hsq1 hsq2)) (by positivity))
    (sub_pos.mpr hR).le

/-- Iteration-independent uniform stability in expectation for contractive constant-schedule
`adamwTraj`, requiring only `IsSmoothLipschitzLoss` (no uniform loss-boundedness needed). -/
theorem isUniformlyStableInExpectation_adamwTraj {n : ℕ} (hn : 0 < n) (η β lam ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ j : Fin d, 0 ≤ init.2.ofLp j) (hε : 0 ≤ ε)
    (hbnd : ∀ S S' : Fin n → Z,
      HasAdamWSecondMomentBounds (fun _ ↦ η) (fun _ ↦ β) lam ε f init S S' lam1 lam2)
    (hlam : 0 < lam1 + ε) (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hηlam : η * lam ≤ 1)
    (hR : ‖adamwMatrix n L μ lam1 ε η β lam‖ < 1) (T : ℕ) :
    IsUniformlyStableInExpectation (aomIndexMeasure n) f
      (μ * ((1 / (n : ℝ)) * Real.sqrt ((η * constY μ lam1 ε) ^ 2 + ((1 - β) * constZ μ) ^ 2) /
        (1 - ‖adamwMatrix n L μ lam1 ε η β lam‖)))
      (fun ω S ↦ (adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S ω T).1) := by
  have : NeZero n := ⟨hn.ne'⟩
  intro S k z' z
  let S' := Function.update S k z'
  have hS : DifferAtOne S S' k := fun j hjk ↦ (Function.update_of_ne hjk z' S).symm
  let traj := adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S
  let traj' := adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S'
  have hdep1 := dependsOnPrefix_adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S T
  have hdep2 := dependsOnPrefix_adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S' T
  have hloss_dep : DependsOnPrefix T (fun ω ↦ |f (traj ω T).1 z - f (traj' ω T).1 z|) :=
    hdep1.comp₂ (fun a b ↦ |f a.1 z - f b.1 z|) hdep2
  have hδ_int : Integrable (fun ω ↦ paramDist traj traj' ω T) (aomIndexMeasure n) :=
    (hdep1.paramDist hdep2).integrable _
  calc (∫ ω, |f (traj ω T).1 z - f (traj' ω T).1 z| ∂aomIndexMeasure n)
    _ ≤ ∫ ω, (μ * paramDist traj traj' ω T) ∂aomIndexMeasure n :=
        integral_mono (hloss_dep.integrable _) (hδ_int.const_mul μ) fun ω ↦
          paramDist_def traj traj' ω T ▸ hf.2.2.2.1 z _ _
    _ = μ * ∫ ω, paramDist traj traj' ω T ∂aomIndexMeasure n := integral_const_mul _ _
    _ ≤ μ * ((1 / (n : ℝ)) * Real.sqrt ((η * constY μ lam1 ε) ^ 2 + ((1 - β) * constZ μ) ^ 2) /
          (1 - ‖adamwMatrix n L μ lam1 ε η β lam‖)) :=
        mul_le_mul_of_nonneg_left (integral_paramDist_adamwTraj_le_of_contraction hn η β lam ε hf
          hinit hε hS (hbnd S S') hlam hη hβ0 hβ1 hηlam hR T) hf.1

/-- Assumption-free second-moment specialization of `isUniformlyStableInExpectation_adamwTraj` at
`lam1 = 0` when `0 < ε` and `0 ≤ init.2`. -/
theorem isUniformlyStableInExpectation_adamwTraj_zero {n : ℕ} (hn : 0 < n) (η β lam ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ j : Fin d, 0 ≤ init.2.ofLp j) (hε : 0 < ε)
    (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hηlam : η * lam ≤ 1)
    (hR : ‖adamwMatrix n L μ 0 ε η β lam‖ < 1) (T : ℕ) :
    IsUniformlyStableInExpectation (aomIndexMeasure n) f
      (μ * ((1 / (n : ℝ)) * Real.sqrt ((η * constY μ 0 ε) ^ 2 + ((1 - β) * constZ μ) ^ 2) /
        (1 - ‖adamwMatrix n L μ 0 ε η β lam‖)))
      (fun ω S ↦ (adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S ω T).1) :=
  isUniformlyStableInExpectation_adamwTraj hn η β lam ε hf hinit hε.le
    (fun S S' ↦ hasAdamWSecondMomentBounds_zero (fun _ ↦ η) (fun _ ↦ β) lam ε hf
      (norm_nonneg init.2) hinit (fun j ↦ (le_abs_self _).trans (PiLp.norm_apply_le init.2 j))
      (fun _ _ ↦ ⟨hβ0, hβ1⟩) S S')
    (by linarith) hη hβ0 hβ1 hηlam hR T

/-- End-to-end iteration-independent expected generalization error bound for contractive
constant-schedule `adamwTraj`. -/
theorem abs_expectedGenError_adamwTraj_le [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (η β lam ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L lam1 lam2 : ℝ} (hf : IsSmoothLipschitzLoss f μ L)
    {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ j : Fin d, 0 ≤ init.2.ofLp j) (hε : 0 ≤ ε)
    (hbnd : ∀ S S' : Fin n → Z,
      HasAdamWSecondMomentBounds (fun _ ↦ η) (fun _ ↦ β) lam ε f init S S' lam1 lam2)
    (hlam : 0 < lam1 + ε) (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hηlam : η * lam ≤ 1)
    (hR : ‖adamwMatrix n L μ lam1 ε η β lam‖ < 1) (T : ℕ)
    (hf_joint : Integrable (fun q : (ℕ → Fin n) × ((Fin n → Z) × Z) ↦
      f (adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init q.2.1 q.1 T).1 q.2.2)
      ((aomIndexMeasure n).prod ((sampleMeasure P n).prod P)))
    (hf_emp_joint : ∀ k : Fin n, Integrable (fun q : (ℕ → Fin n) × (Fin n → Z) ↦
      f (adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init q.2 q.1 T).1 (q.2 k))
      ((aomIndexMeasure n).prod (sampleMeasure P n))) :
    |∫ ω, expectedGenError P f (fun S ↦ (adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S ω T).1)
      ∂aomIndexMeasure n| ≤
      μ * ((1 / (n : ℝ)) * Real.sqrt ((η * constY μ lam1 ε) ^ 2 + ((1 - β) * constZ μ) ^ 2) /
        (1 - ‖adamwMatrix n L μ lam1 ε η β lam‖)) := by
  have : NeZero n := ⟨hn.ne'⟩
  exact abs_expectedGenError_le_of_isUniformlyStableInExpectation (aomIndexMeasure n) P hn
    (isUniformlyStableInExpectation_adamwTraj hn η β lam ε hf hinit hε hbnd hlam hη hβ0 hβ1 hηlam
      hR T) hf_joint hf_emp_joint

private lemma measurable_adamwStep [MeasurableSpace Z] (ηt βt lam ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hg_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Z ↦ gradient (fun y ↦ f y p.2) p.1)) :
    Measurable (fun p : Z × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      adamwStep ηt βt lam ε f p.1 p.2) := by
  let gfn := fun p : Z × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
    gradient (fun y ↦ f y p.1) p.2.1
  have hg : Measurable gfn :=
    hg_meas.comp (Measurable.prodMk (measurable_fst.comp measurable_snd) measurable_fst)
  let vfn := fun p : Z × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
    βt • p.2.2 + (1 - βt) • vecSq (gfn p)
  have hvNext : Measurable vfn := by
    have heq : vfn = fun p ↦ WithLp.toLp 2 (fun j : Fin d ↦
        βt * p.2.2.ofLp j + (1 - βt) * ((gfn p).ofLp j) ^ 2) := by
      funext p; ext j; simp [vfn, vecSq_ofLp]
    rw [heq]; exact (WithLp.measurable_toLp 2 _).comp (by fun_prop)
  have hxNext : Measurable (fun p : Z × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      (1 - ηt * lam) • p.2.1 - ηt • vecAdaptiveDir ε (gfn p) (vfn p)) := by
    have heq : (fun p : Z × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (1 - ηt * lam) • p.2.1 - ηt • vecAdaptiveDir ε (gfn p) (vfn p)) =
      fun p ↦ WithLp.toLp 2 (fun j : Fin d ↦ (1 - ηt * lam) * p.2.1.ofLp j -
        ηt * ((gfn p).ofLp j / Real.sqrt ((vfn p).ofLp j + ε))) := by
      funext p; ext j; simp [vecAdaptiveDir_ofLp]
    rw [heq]; exact (WithLp.measurable_toLp 2 _).comp (by fun_prop)
  exact Measurable.prodMk hxNext hvNext

private lemma measurable_adamwTraj [MeasurableSpace Z] {n : ℕ} (η β : ℕ → ℝ) (lam ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hg_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Z ↦ gradient (fun y ↦ f y p.2) p.1))
    (init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measurable (fun q : (ℕ → Fin n) × (Fin n → Z) ↦ adamwTraj η β lam ε f init q.2 q.1 t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have heval : Measurable (fun p : Fin n × (Fin n → Z) ↦ p.2 p.1) :=
      measurable_from_prod_countable_right fun i : Fin n ↦ measurable_pi_apply i
    have hidx : Measurable (fun q : (ℕ → Fin n) × (Fin n → Z) ↦ q.2 (q.1 t)) :=
      heval.comp (Measurable.prodMk ((measurable_pi_apply t).comp measurable_fst) measurable_snd)
    exact (measurable_adamwStep (η (t + 1)) (β (t + 1)) lam ε hg_meas).comp
      (Measurable.prodMk hidx ih)

/-- End-to-end iteration-independent expected generalization error bound for contractive
constant-schedule `adamwTraj` under bounded measurable loss and measurable gradient. -/
theorem abs_expectedGenError_adamwTraj_le_of_isBoundedLoss [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (η β lam ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ L M lam1 lam2 : ℝ}
    (hf : IsSmoothLipschitzLoss f μ L) (hf_bdd : IsBoundedLoss f M)
    (hf_meas : Measurable (Function.uncurry f))
    (hg_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Z ↦ gradient (fun y ↦ f y p.2) p.1))
    {init : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ j : Fin d, 0 ≤ init.2.ofLp j) (hε : 0 ≤ ε)
    (hbnd : ∀ S S' : Fin n → Z,
      HasAdamWSecondMomentBounds (fun _ ↦ η) (fun _ ↦ β) lam ε f init S S' lam1 lam2)
    (hlam : 0 < lam1 + ε) (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hηlam : η * lam ≤ 1)
    (hR : ‖adamwMatrix n L μ lam1 ε η β lam‖ < 1) (T : ℕ) :
    |∫ ω, expectedGenError P f (fun S ↦ (adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init S ω T).1)
      ∂aomIndexMeasure n| ≤
      μ * ((1 / (n : ℝ)) * Real.sqrt ((η * constY μ lam1 ε) ^ 2 + ((1 - β) * constZ μ) ^ 2) /
        (1 - ‖adamwMatrix n L μ lam1 ε η β lam‖)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have htraj_meas : Measurable (fun q : (ℕ → Fin n) × (Fin n → Z) ↦
      (adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init q.2 q.1 T).1) :=
    measurable_fst.comp (measurable_adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε hg_meas init T)
  have hf_joint_meas : Measurable (fun q : (ℕ → Fin n) × ((Fin n → Z) × Z) ↦
      f (adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init q.2.1 q.1 T).1 q.2.2) :=
    hf_meas.comp (Measurable.prodMk
      (htraj_meas.comp (Measurable.prodMk measurable_fst (measurable_fst.comp measurable_snd)))
      (measurable_snd.comp measurable_snd))
  have hf_emp_meas : ∀ k : Fin n, Measurable (fun q : (ℕ → Fin n) × (Fin n → Z) ↦
      f (adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam ε f init q.2 q.1 T).1 (q.2 k)) := fun k ↦
    hf_meas.comp (Measurable.prodMk htraj_meas ((measurable_pi_apply k).comp measurable_snd))
  refine abs_expectedGenError_adamwTraj_le P hn η β lam ε hf hinit hε hbnd hlam hη hβ0 hβ1 hηlam
    hR T ⟨hf_joint_meas.aestronglyMeasurable, HasFiniteIntegral.of_bounded
      (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hf_bdd.2 _ _)⟩
    fun k ↦ ⟨(hf_emp_meas k).aestronglyMeasurable, HasFiniteIntegral.of_bounded
      (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hf_bdd.2 _ _)⟩

end FrobeniusContractionAndStability

/-! ### Non-vacuity witness on two-dimensional sinusoidal loss -/

section NonVacuityWitness

private noncomputable def eZero2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private lemma norm_eZero2 : ‖eZero2‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [eZero2]

private lemma hasGradientAt_sin_coord0 (z : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (y.ofLp 0 + z))
      (Real.cos (x.ofLp 0 + z) • eZero2) x := by
  have hlin : ∀ y : EuclideanSpace ℝ (Fin 2),
      y.ofLp 0 = (toDual ℝ (EuclideanSpace ℝ (Fin 2)) eZero2) y := fun y ↦ by
    simp [toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, eZero2]
  have hfderiv_coord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0 + z)
      (toDual ℝ (EuclideanSpace ℝ (Fin 2)) eZero2) x := by
    simp_rw [hlin]; exact ((toDual ℝ (EuclideanSpace ℝ (Fin 2)) eZero2).hasFDerivAt).add_const z
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact (Real.hasDerivAt_sin (x.ofLp 0 + z)).comp_hasFDerivAt x hfderiv_coord

private lemma isSmoothLipschitzLoss_sin_coord0 :
    IsSmoothLipschitzLoss
      (fun (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) ↦ Real.sin (x.ofLp 0 + z)) 1 1 := by
  refine ⟨zero_le_one, zero_le_one, fun z x ↦ (hasGradientAt_sin_coord0 z x).differentiableAt,
    fun z x y ↦ ?_, fun z x y ↦ ?_⟩
  · rw [one_mul]
    exact (Real.abs_sin_sub_sin_le _ _).trans
      ((by simp [PiLp.sub_apply] : |(x.ofLp 0 + z) - (y.ofLp 0 + z)| = |(x - y).ofLp 0|).trans_le
        (PiLp.norm_apply_le (x - y) 0))
  · rw [(hasGradientAt_sin_coord0 z x).gradient, (hasGradientAt_sin_coord0 z y).gradient,
      ← sub_smul, norm_smul, norm_eZero2, mul_one, Real.norm_eq_abs, one_mul]
    exact (Real.abs_cos_sub_cos_le _ _).trans
      ((by simp [PiLp.sub_apply] : |(x.ofLp 0 + z) - (y.ofLp 0 + z)| = |(x - y).ofLp 0|).trans_le
        (PiLp.norm_apply_le (x - y) 0))

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` (`d = 2`, `n = 2`) with the non-constant
smooth bounded loss $f(x, z) = \sin(x_0 + z)$, exhibiting explicit parameters
$(\beta, \eta, \mathrm{lam}) = (1/2, 1/2, 3/2)$ that simultaneously satisfy all hypotheses and
certify an iteration-independent uniform stability and expected generalization bound across all
$T \in \mathbb{N}$ and all probability measures $P$ on $\mathbb{R}$. -/
theorem exists_adamw_stability_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x z ↦ Real.sin (x.ofLp 0 + z)
    (∃ x y z, f x z ≠ f y z) ∧ IsSmoothLipschitzLoss f 1 1 ∧ IsBoundedLoss f 1 ∧
      ∃ β ∈ Set.Ioo (0 : ℝ) 1, ∃ η > 0, ∃ lam > 0, ∃ τ > 0,
        0 < 1 - η * lam ∧ ‖adamwMatrix 2 1 1 0 1 η β lam‖ < 1 ∧
        (∀ S S' : Fin 2 → ℝ,
          HasAdamWSecondMomentBounds (fun _ ↦ η) (fun _ ↦ β) lam 1 f (0, 0) S S' 0 1) ∧
        (∀ T : ℕ,
          IsUniformlyStableInExpectation (aomIndexMeasure 2) f τ
            (fun ω S ↦ (adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam 1 f (0, 0) S ω T).1) ∧
          ∀ (P : Measure ℝ) [IsProbabilityMeasure P],
            |∫ ω, expectedGenError P f
                (fun S ↦ (adamwTraj (fun _ ↦ η) (fun _ ↦ β) lam 1 f (0, 0) S ω T).1)
              ∂aomIndexMeasure 2| ≤ τ) := by
  intro f
  have hnonconst : ∃ x y z, f x z ≠ f y z := ⟨0, WithLp.toLp 2 ![Real.pi / 2, 0], 0, by simp [f]⟩
  have hf_lip : IsSmoothLipschitzLoss f 1 1 := isSmoothLipschitzLoss_sin_coord0
  have hf_bdd : IsBoundedLoss f 1 := ⟨zero_lt_one, fun _ _ ↦ Real.abs_sin_le_one _⟩
  let β : ℝ := 1 / 2
  let η : ℝ := 1 / 2
  let lam : ℝ := 3 / 2
  have hVt : constVt 2 1 0 1 β = 1 / 8 := by
    change (1 - 1 / (2 : ℝ)) * (1 * β / (2 * Real.sqrt (0 + 1) * (0 + 1))) = 1 / 8; norm_num [β]
  have hW : constW 2 1 1 = 1 := by change 2 * (1 - 1 / (2 : ℝ)) * 1 * 1 = 1; norm_num
  have hY : constY 1 0 1 = 2 := by change 2 * (1 : ℝ) / Real.sqrt (0 + 1) = 2; norm_num
  have hZ : constZ 1 = 2 := by change 2 * (1 : ℝ) ^ 2 = 2; norm_num
  have hR_lt : ‖adamwMatrix 2 1 1 0 1 η β lam‖ < 1 := by
    refine (sq_lt_one_iff₀ (norm_nonneg _)).mp ?_
    rw [frobenius_norm_sq_adamwMatrix, adamwConstUt_def, hVt, hW]; norm_num [β, η, lam]
  have hbnd : ∀ S S' : Fin 2 → ℝ,
      HasAdamWSecondMomentBounds (fun _ ↦ η) (fun _ ↦ β) lam 1 f (0, 0) S S' 0 1 := fun S S' ↦ by
    simpa using hasAdamWSecondMomentBounds_zero (fun _ ↦ η) (fun _ ↦ β) lam 1 hf_lip (B := 0)
      le_rfl (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ _ ↦ ⟨by norm_num [β], by norm_num [β]⟩) S S'
  let τ : ℝ := 1 * ((1 / (2 : ℝ)) * Real.sqrt ((η * constY 1 0 1) ^ 2 + ((1 - β) * constZ 1) ^ 2) /
    (1 - ‖adamwMatrix 2 1 1 0 1 η β lam‖))
  have hτ_pos : 0 < τ := by
    have h1m : 0 < 1 - ‖adamwMatrix 2 1 1 0 1 η β lam‖ := sub_pos.mpr hR_lt
    have hsq : 0 < Real.sqrt ((η * constY 1 0 1) ^ 2 + ((1 - β) * constZ 1) ^ 2) :=
      Real.sqrt_pos.mpr (by rw [hY, hZ]; norm_num [β, η])
    dsimp only [τ]; positivity
  have hx0_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1.ofLp 0 + p.2) :=
    (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp continuous_fst).add continuous_snd
  have hf_meas : Measurable (Function.uncurry f) := (Real.continuous_sin.comp hx0_cont).measurable
  have hg_meas : Measurable
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ gradient (fun y ↦ f y p.2) p.1) := by
    rw [show (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ gradient (fun y ↦ f y p.2) p.1) =
        fun p ↦ Real.cos (p.1.ofLp 0 + p.2) • eZero2 from
      funext fun p ↦ (hasGradientAt_sin_coord0 p.2 p.1).gradient]
    exact ((Real.continuous_cos.comp hx0_cont).smul continuous_const).measurable
  refine ⟨hnonconst, hf_lip, hf_bdd, β, ⟨by norm_num [β], by norm_num [β]⟩, η, by norm_num [η],
    lam, by norm_num [lam], τ, hτ_pos, by norm_num [η, lam], hR_lt, hbnd, fun T ↦ ⟨?_, ?_⟩⟩
  · exact isUniformlyStableInExpectation_adamwTraj (by decide : 0 < 2) η β lam 1 hf_lip
      (fun _ ↦ le_rfl) zero_le_one hbnd (by norm_num) (by norm_num [η]) (by norm_num [β])
      (by norm_num [β]) (by norm_num [η, lam]) hR_lt T
  · intro P _
    exact abs_expectedGenError_adamwTraj_le_of_isBoundedLoss P (by decide : 0 < 2) η β lam 1
      hf_lip hf_bdd hf_meas hg_meas (fun _ ↦ le_rfl) zero_le_one hbnd (by norm_num)
      (by norm_num [η]) (by norm_num [β]) (by norm_num [β]) (by norm_num [η, lam]) hR_lt T

end NonVacuityWitness

end Papers.arxiv_2211_03970
