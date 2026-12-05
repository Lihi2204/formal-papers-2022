module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grand-Clément, Christian Kroer,
   "Solving Optimization Problems with Blackwell Approachability", arXiv:2202.12277,
   https://arxiv.org/abs/2202.12277, DOI: https://doi.org/10.1287/moor.2023.1376. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2202_12277.BallProjections

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2202_12277.SimplexProjection

/-!
# Proximal Updates and Applications to Matrix Games, DRO Logistic Regression, and MDPs

Formalization of Sections 5.1, 5.3, 5.4 and Appendices F.2, F.3, G of Grand-Clément and Kroer,
*Solving optimization problems with Blackwell approachability* (`arXiv:2202.12277`):

1. **OMD/FTRL proximal updates (`app:OMD-implementation`)**: closed-form $\ell_2$-ball update
   `proxBallUpdate` on any real inner product space `E`, plus the simplex confidence-region
   Lagrangian relaxation `droProxTarget`, `droDualArgmin`, `droDualFun`, and `droDualUpperBound`.
2. **Distributionally robust logistic regression (`sec:simu-dro`, `app:simu-dro-step-size`)**:
   `logisticLoss`, `droObjective`, `droGradX`, `droGradY`, convexity/concavity, `HasGradientAt`,
   `norm_droGradX_le`, and Erratum-6-repaired `abs_logisticLoss_le`, `norm_droGradY_le`, and
   `norm_droGradY_le_of_zero_center`.
3. **Markov decision processes (`sec:simu-mdp`, `app:constant-mdp`)**: `mdpObjective`, `mdpGradV`,
   `mdpGradMu`, convexity/concavity, `HasGradientAt`, `norm_mdpGradV_le_two`, `norm_mdpGradMu_le`,
   and `norm_le_sqrt_mul_div_of_nonneg_le`.
4. **Matrix games (`sec:simu-bspp`)**: `matrixGameObjective`, `matrixGameObjective_eq_sum`,
   convexity/concavity, and `exists_eq_inner_matrixGameObjective_x`.
5. **Concrete `[Nontrivial]` witnesses**: active evaluations on `EuclideanSpace ℝ (Fin 2)` (and
   `EuclideanSpace ℝ (Fin 2 × Fin 1)`).

## Main declarations

- `Papers.«arxiv-2202.12277».proxBallUpdate`, `proxBallUpdate_def`, `proxBallUpdate_apply`,
  `proxBallUpdate_mem`, `proxBallUpdate_isMinOn`, `eq_proxBallUpdate_of_obj_eq`,
  `eq_proxBallUpdate_of_isMinOn`.
- `Papers.«arxiv-2202.12277».droProxTarget`, `droProxTarget_def`, `droProxTarget_apply`,
  `droDualArgmin`,
  `droDualArgmin_def`, `droDualArgmin_apply`, `droDualArgmin_mem`, `droDualArgmin_isMinOn`,
  `droDualFun`, `droDualFun_def`, `droDualFun_apply`, `droDualFun_eq_sInf`, `concaveOn_droDualFun`,
  `droDualFun_le_at_center`, `droDualUpperBound`, `droDualUpperBound_def`,
  `droDualUpperBound_apply`, `droDualUpperBound_spec`.
- `Papers.«arxiv-2202.12277».logisticLoss`, `logisticLoss_def`, `logisticLoss_apply`,
  `logisticLoss_nonneg`,
  `convexOn_logisticLoss`, `droObjective`, `droObjective_def`, `droObjective_apply`, `droGradX`,
  `droGradX_def`, `droGradX_apply`, `droGradX_apply_of_sum_eq_one`, `droGradY`, `droGradY_def`,
  `droGradY_apply`, `convexOn_droObjective_x`, `concaveOn_droObjective_y`,
  `hasGradientAt_droObjective_x`, `hasGradientAt_droObjective_y`, `norm_droGradX_le`,
  `abs_logisticLoss_le`, `norm_droGradY_le`, `norm_droGradY_le_of_zero_center`.
- `Papers.«arxiv-2202.12277».mdpObjective`, `mdpObjective_def`, `mdpObjective_apply`, `mdpGradV`,
  `mdpGradV_def`, `mdpGradV_apply`, `mdpGradMu`, `mdpGradMu_def`, `mdpGradMu_apply`,
  `convexOn_mdpObjective_v`, `concaveOn_mdpObjective_mu`, `hasGradientAt_mdpObjective_v`,
  `hasGradientAt_mdpObjective_mu`, `norm_mdpGradV_le_two`, `norm_mdpGradMu_le`,
  `norm_le_sqrt_mul_div_of_nonneg_le`.
- `Papers.«arxiv-2202.12277».matrixGameObjective`, `matrixGameObjective_def`,
  `matrixGameObjective_apply`,
  `matrixGameObjective_eq_sum`, `convexOn_matrixGameObjective_x`, `concaveOn_matrixGameObjective_y`,
  `exists_eq_inner_matrixGameObjective_x`.
- `Papers.«arxiv-2202.12277».proxBallUpdate_fin2_witness`, `droDualFun_fin2_witness`,
  `droGrad_fin2_witness`,
  `mdpGrad_fin2_witness`, `matrixGameObjective_fin2_witness`.

## Source correspondence

Anchored to `arXiv:2202.12277`:
- `\label{app:OMD-implementation}`, `\label{eq:prox-update-y-player}`, `\label{eq:q-mu}`,
  `\label{eq:intermediary-q-mu}` (`appendices.tex:352-382`): `proxBallUpdate*`, `droProxTarget`,
  `droDualArgmin*`, `droDualFun*`, `concaveOn_droDualFun`, `droDualUpperBound*`.
- `\label{sec:simu-dro}`, `\label{eq:dro}`, `\label{app:simu-dro-step-size}`
  (`numerical-experiments.tex:118-124`, `appendices.tex:386-398`): `logisticLoss*`, `droObjective`,
  `droGradX`, `droGradY`, `convexOn_droObjective_x`, `concaveOn_droObjective_y`,
  `hasGradientAt_droObjective_*`, `norm_droGradX_le`, `abs_logisticLoss_le`, `norm_droGradY_le*`.
- `\label{sec:simu-mdp}`, `\label{eq:mdp-saddle-point}`, `\label{app:constant-mdp}`
  (`numerical-experiments.tex:251-258`, `appendices.tex:400-422`): `mdpObjective`, `mdpGradV`,
  `mdpGradMu`, `convexOn_mdpObjective_v`, `concaveOn_mdpObjective_mu`,
  `hasGradientAt_mdpObjective_*`, `norm_mdpGradV_le_two`, `norm_mdpGradMu_le`,
  `norm_le_sqrt_mul_div_of_nonneg_le`.
- `\label{sec:simu-bspp}`, `\label{eq:matrix-games}` (`numerical-experiments.tex:9-14`):
  `matrixGameObjective*`, `convexOn_matrixGameObjective_x`, `concaveOn_matrixGameObjective_y`,
  `exists_eq_inner_matrixGameObjective_x`.
-/

@[expose] public section

namespace Papers.arxiv_2202_12277

/-! ### 1. Appendix F.2: Proximal updates for OMD/FTRL -/

section ProxBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closed-form $\ell_2$-ball proximal update for OMD/FTRL on `Metric.closedBall x₀ ε`:
`x₀ + (ε / max ε ‖x' - η • c - x₀‖) • (x' - η • c - x₀)`. -/
noncomputable def proxBallUpdate (x₀ x' c : E) (ε η : ℝ) : E :=
  x₀ + (ε / max ε ‖x' - η • c - x₀‖) • (x' - η • c - x₀)
theorem proxBallUpdate_def (x₀ x' c : E) (ε η : ℝ) :
    proxBallUpdate x₀ x' c ε η = x₀ + (ε / max ε ‖x' - η • c - x₀‖) • (x' - η • c - x₀) := rfl
@[simp, grind =] theorem proxBallUpdate_apply (x₀ x' c : E) (ε η : ℝ) :
    proxBallUpdate x₀ x' c ε η = x₀ + (ε / max ε ‖x' - η • c - x₀‖) • (x' - η • c - x₀) := rfl

/-- For `0 < ε`, `proxBallUpdate x₀ x' c ε η` lies in `Metric.closedBall x₀ ε`. -/
theorem proxBallUpdate_mem {x₀ x' c : E} {ε η : ℝ} (hε : 0 < ε) :
    proxBallUpdate x₀ x' c ε η ∈ Metric.closedBall x₀ ε := by
  rw [Metric.mem_closedBall, dist_eq_norm, proxBallUpdate_apply, add_sub_cancel_left]
  set d : E := x' - η • c - x₀
  have hden : 0 < max ε ‖d‖ := lt_max_of_lt_left hε
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hε.le hden.le), div_mul_comm]
  exact mul_le_of_le_one_left hε.le ((div_le_one hden).mpr (le_max_right ε ‖d‖))

private lemma proxBallUpdate_quad_growth {x₀ x' c : E} {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    {x : E} (hx : x ∈ Metric.closedBall x₀ ε) :
    (1 / (2 * η)) * ‖x - proxBallUpdate x₀ x' c ε η‖ ^ 2 ≤
      (inner ℝ c x + (1 / (2 * η)) * ‖x - x'‖ ^ 2) -
        (inner ℝ c (proxBallUpdate x₀ x' c ε η) +
          (1 / (2 * η)) * ‖proxBallUpdate x₀ x' c ε η - x'‖ ^ 2) := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  set z : E := x' - η • c; set p : E := proxBallUpdate x₀ x' c ε η
  have hvi : inner ℝ (z - p) (x - p) ≤ 0 := by
    by_cases hle : ‖z - x₀‖ ≤ ε
    · rw [show p = z by simp [p, proxBallUpdate_apply, z, max_eq_left hle, div_self hε.ne'],
        sub_self, inner_zero_left]
    · have hlt : ε < ‖z - x₀‖ := not_le.mp hle
      have hnorm_pos : 0 < ‖z - x₀‖ := hε.trans hlt
      have hp : p = x₀ + (ε / ‖z - x₀‖) • (z - x₀) := by
        simp only [p, proxBallUpdate_apply, z, max_eq_right hlt.le]
      have hzp : z - p = (1 - ε / ‖z - x₀‖) • (z - x₀) := by rw [hp, sub_smul, one_smul]; abel
      have hxp : x - p = (x - x₀) - (ε / ‖z - x₀‖) • (z - x₀) := by rw [hp]; abel
      have hcs : inner ℝ (z - x₀) (x - p) ≤ 0 := by
        rw [hxp, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
          ← mul_assoc, div_mul_cancel₀ _ hnorm_pos.ne']
        linarith [(real_inner_le_norm (z - x₀) (x - x₀)).trans
          (mul_le_mul_of_nonneg_left hx (norm_nonneg (z - x₀)))]
      rw [hzp, real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ((div_le_one hnorm_pos).mpr hlt.le)) hcs
  have hsq_diff : ‖x - z‖ ^ 2 - ‖p - z‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * inner ℝ (z - p) (x - p) := by
    have h := norm_sub_sq_real (x - p) (z - p)
    have hcomm : inner ℝ (x - p) (z - p) = inner ℝ (z - p) (x - p) := real_inner_comm _ _
    rw [show (x - p) - (z - p) = x - z by abel, hcomm, norm_sub_rev z p] at h; linarith
  have hexp (u : E) :
      ‖u - z‖ ^ 2 = ‖u - x'‖ ^ 2 + 2 * η * inner ℝ c (u - x') + η ^ 2 * ‖c‖ ^ 2 := by
    rw [show u - z = (u - x') + η • c by dsimp [z]; abel, norm_add_sq_real,
      real_inner_smul_right, real_inner_comm (u - x') c, norm_smul, Real.norm_of_nonneg hη.le,
      mul_pow]; ring
  have hobj_diff : ‖x - z‖ ^ 2 - ‖p - z‖ ^ 2 = 2 * η * ((inner ℝ c x +
      (1 / (2 * η)) * ‖x - x'‖ ^ 2) - (inner ℝ c p + (1 / (2 * η)) * ‖p - x'‖ ^ 2)) := by
    rw [hexp x, hexp p, inner_sub_right, inner_sub_right]; field_simp [hη.ne']; ring
  have hmul := mul_le_mul_of_nonneg_left (show ‖x - p‖ ^ 2 ≤ ‖x - z‖ ^ 2 - ‖p - z‖ ^ 2 by
    linarith) (by positivity : 0 ≤ 1 / (2 * η))
  rwa [hobj_diff, ← mul_assoc, one_div_mul_cancel (by positivity), one_mul] at hmul

/-- Optimality of `proxBallUpdate`: for `0 < ε` and `0 < η`, `proxBallUpdate x₀ x' c ε η`
minimizes `x ↦ inner ℝ c x + (1 / (2 * η)) * ‖x - x'‖ ^ 2` over `Metric.closedBall x₀ ε`. -/
theorem proxBallUpdate_isMinOn {x₀ x' c : E} {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    IsMinOn (fun x : E ↦ inner ℝ c x + (1 / (2 * η)) * ‖x - x'‖ ^ 2)
      (Metric.closedBall x₀ ε) (proxBallUpdate x₀ x' c ε η) := by
  rw [isMinOn_iff]; intro x hx
  have hg := proxBallUpdate_quad_growth (x' := x') (c := c) hε hη hx
  have hnn : 0 ≤ (1 / (2 * η)) * ‖x - proxBallUpdate x₀ x' c ε η‖ ^ 2 := by positivity
  linarith

/-- Uniqueness of `proxBallUpdate` by objective value on `Metric.closedBall x₀ ε`. -/
theorem eq_proxBallUpdate_of_obj_eq {x₀ x' c : E} {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    {x : E} (hx : x ∈ Metric.closedBall x₀ ε)
    (heq : inner ℝ c x + (1 / (2 * η)) * ‖x - x'‖ ^ 2 =
      inner ℝ c (proxBallUpdate x₀ x' c ε η) +
        (1 / (2 * η)) * ‖proxBallUpdate x₀ x' c ε η - x'‖ ^ 2) :
    x = proxBallUpdate x₀ x' c ε η := by
  have hg := proxBallUpdate_quad_growth (x' := x') (c := c) hε hη hx; rw [heq, sub_self] at hg
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hg (by positivity)) (sq_nonneg _))))

/-- Uniqueness of `proxBallUpdate` among minimizers on `Metric.closedBall x₀ ε`. -/
theorem eq_proxBallUpdate_of_isMinOn {x₀ x' c : E} {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    {x : E} (hx : x ∈ Metric.closedBall x₀ ε)
    (hmin : IsMinOn (fun z : E ↦ inner ℝ c z + (1 / (2 * η)) * ‖z - x'‖ ^ 2)
      (Metric.closedBall x₀ ε) x) : x = proxBallUpdate x₀ x' c ε η :=
  eq_proxBallUpdate_of_obj_eq hε hη hx
    (le_antisymm (hmin (proxBallUpdate_mem hε)) (proxBallUpdate_isMinOn hε hη hx))

end ProxBall

section DroSecondPlayer

variable {ι : Type*}

/-- Target point `(η / (η * μ + 1)) • ((1 / η) • y' + μ • y₀ - c)` whose simplex projection
solves the inner minimization in `q(μ)`. -/
noncomputable def droProxTarget (c y' y₀ : EuclideanSpace ℝ ι) (η μ : ℝ) : EuclideanSpace ℝ ι :=
  (η / (η * μ + 1)) • ((1 / η) • y' + μ • y₀ - c)
theorem droProxTarget_def (c y' y₀ : EuclideanSpace ℝ ι) (η μ : ℝ) :
    droProxTarget c y' y₀ η μ = (η / (η * μ + 1)) • ((1 / η) • y' + μ • y₀ - c) := rfl
@[simp, grind =] theorem droProxTarget_apply (c y' y₀ : EuclideanSpace ℝ ι) (η μ : ℝ) :
    droProxTarget c y' y₀ η μ = (η / (η * μ + 1)) • ((1 / η) • y' + μ • y₀ - c) := rfl

variable [Fintype ι]

/-- Optimal primal response `y(μ) = Optimization.projSimplex (droProxTarget c y' y₀ η μ)`. -/
noncomputable def droDualArgmin (c y' y₀ : EuclideanSpace ℝ ι) (η μ : ℝ) : EuclideanSpace ℝ ι :=
  Optimization.projSimplex (droProxTarget c y' y₀ η μ)
theorem droDualArgmin_def (c y' y₀ : EuclideanSpace ℝ ι) (η μ : ℝ) :
    droDualArgmin c y' y₀ η μ = Optimization.projSimplex (droProxTarget c y' y₀ η μ) := rfl
@[simp, grind =] theorem droDualArgmin_apply (c y' y₀ : EuclideanSpace ℝ ι) (η μ : ℝ) :
    droDualArgmin c y' y₀ η μ = Optimization.projSimplex (droProxTarget c y' y₀ η μ) := rfl

/-- Lagrangian dual function `q(μ)` for the second player's proximal subproblem. -/
noncomputable def droDualFun (c y' y₀ : EuclideanSpace ℝ ι) (ε_y η μ : ℝ) : ℝ :=
  -(1 / 2) * ε_y ^ 2 * μ + inner ℝ c (droDualArgmin c y' y₀ η μ) +
    (1 / (2 * η)) * ‖droDualArgmin c y' y₀ η μ - y'‖ ^ 2 +
    (μ / 2) * ‖droDualArgmin c y' y₀ η μ - y₀‖ ^ 2
theorem droDualFun_def (c y' y₀ : EuclideanSpace ℝ ι) (ε_y η μ : ℝ) :
    droDualFun c y' y₀ ε_y η μ = -(1 / 2) * ε_y ^ 2 * μ + inner ℝ c (droDualArgmin c y' y₀ η μ) +
      (1 / (2 * η)) * ‖droDualArgmin c y' y₀ η μ - y'‖ ^ 2 +
      (μ / 2) * ‖droDualArgmin c y' y₀ η μ - y₀‖ ^ 2 := rfl
@[simp, grind =] theorem droDualFun_apply (c y' y₀ : EuclideanSpace ℝ ι) (ε_y η μ : ℝ) :
    droDualFun c y' y₀ ε_y η μ = -(1 / 2) * ε_y ^ 2 * μ + inner ℝ c (droDualArgmin c y' y₀ η μ) +
      (1 / (2 * η)) * ‖droDualArgmin c y' y₀ η μ - y'‖ ^ 2 +
      (μ / 2) * ‖droDualArgmin c y' y₀ η μ - y₀‖ ^ 2 := rfl

/-- Upper bound `μBar` on the dual multiplier for binary searching `q(μ)`:
`(2 / ε_y ^ 2) * (inner ℝ c y₀ + (1 / (2 * η)) * ‖y₀ - y'‖ ^ 2 - droDualFun c y' y₀ ε_y η 0)`. -/
noncomputable def droDualUpperBound (c y' y₀ : EuclideanSpace ℝ ι) (ε_y η : ℝ) : ℝ :=
  (2 / ε_y ^ 2) * (inner ℝ c y₀ + (1 / (2 * η)) * ‖y₀ - y'‖ ^ 2 - droDualFun c y' y₀ ε_y η 0)
theorem droDualUpperBound_def (c y' y₀ : EuclideanSpace ℝ ι) (ε_y η : ℝ) :
    droDualUpperBound c y' y₀ ε_y η = (2 / ε_y ^ 2) *
      (inner ℝ c y₀ + (1 / (2 * η)) * ‖y₀ - y'‖ ^ 2 - droDualFun c y' y₀ ε_y η 0) := rfl
@[simp, grind =] theorem droDualUpperBound_apply (c y' y₀ : EuclideanSpace ℝ ι) (ε_y η : ℝ) :
    droDualUpperBound c y' y₀ ε_y η = (2 / ε_y ^ 2) *
      (inner ℝ c y₀ + (1 / (2 * η)) * ‖y₀ - y'‖ ^ 2 - droDualFun c y' y₀ ε_y η 0) := rfl

variable [Nonempty ι]

/-- `droDualArgmin c y' y₀ η μ` belongs to `Optimization.stdSimplex ι`. -/
theorem droDualArgmin_mem (c y' y₀ : EuclideanSpace ℝ ι) (η μ : ℝ) :
    droDualArgmin c y' y₀ η μ ∈ Optimization.stdSimplex ι := Optimization.projSimplex_mem _

/-- Completing-the-square optimality of `droDualArgmin`: for `0 < η` and `0 ≤ μ`,
`droDualArgmin c y' y₀ η μ` minimizes
`y ↦ inner ℝ c y + (1 / (2 * η)) * ‖y - y'‖ ^ 2 + (μ / 2) * ‖y - y₀‖ ^ 2`
over `Optimization.stdSimplex ι`. -/
theorem droDualArgmin_isMinOn (c y' y₀ : EuclideanSpace ℝ ι) {η μ : ℝ}
    (hη : 0 < η) (hμ : 0 ≤ μ) :
    IsMinOn (fun y ↦ inner ℝ c y + (1 / (2 * η)) * ‖y - y'‖ ^ 2 + (μ / 2) * ‖y - y₀‖ ^ 2)
      (Optimization.stdSimplex ι) (droDualArgmin c y' y₀ η μ) := by
  rw [isMinOn_iff]; intro y hy
  set u : EuclideanSpace ℝ ι := droProxTarget c y' y₀ η μ
  set p : EuclideanSpace ℝ ι := droDualArgmin c y' y₀ η μ
  have hden : 0 < η * μ + 1 := by positivity
  have hvi : inner ℝ (u - p) (y - p) ≤ 0 := Optimization.inner_sub_projSimplex_nonpos u hy
  have hdist_le : ‖p - u‖ ^ 2 ≤ ‖y - u‖ ^ 2 := by
    have h := norm_sub_sq_real (y - p) (u - p)
    have hcomm : inner ℝ (y - p) (u - p) = inner ℝ (u - p) (y - p) := real_inner_comm _ _
    rw [show (y - p) - (u - p) = y - u by abel, hcomm, norm_sub_rev u p] at h
    linarith [sq_nonneg ‖y - p‖]
  have hsq_norm (w z : EuclideanSpace ℝ ι) : ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * inner ℝ w z + ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm z w]
  have hsq_id (z : EuclideanSpace ℝ ι) :
      inner ℝ c z + (1 / (2 * η)) * ‖z - y'‖ ^ 2 + (μ / 2) * ‖z - y₀‖ ^ 2 =
        ((η * μ + 1) / (2 * η)) * ‖z - u‖ ^ 2 + ((1 / (2 * η)) * ‖y'‖ ^ 2 +
          (μ / 2) * ‖y₀‖ ^ 2 - ((η * μ + 1) / (2 * η)) * ‖u‖ ^ 2) := by
    have hu_inner : ((η * μ + 1) / η) * inner ℝ u z =
        (1 / η) * inner ℝ y' z + μ * inner ℝ y₀ z - inner ℝ c z := by
      dsimp only [u, droProxTarget_apply]
      rw [real_inner_smul_left, inner_sub_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left]; field_simp [hη.ne', hden.ne']
    have hmul : ((η * μ + 1) / (2 * η)) * (-2 * inner ℝ u z) =
        -((1 / η) * inner ℝ y' z + μ * inner ℝ y₀ z - inner ℝ c z) := by
      rw [← hu_inner]; field_simp [hη.ne']
    rw [hsq_norm u z, hsq_norm y' z, hsq_norm y₀ z]
    calc inner ℝ c z + (1 / (2 * η)) * (‖z‖ ^ 2 - 2 * inner ℝ y' z + ‖y'‖ ^ 2) +
          (μ / 2) * (‖z‖ ^ 2 - 2 * inner ℝ y₀ z + ‖y₀‖ ^ 2)
        = ((η * μ + 1) / (2 * η)) * ‖z‖ ^ 2 +
            (-((1 / η) * inner ℝ y' z + μ * inner ℝ y₀ z - inner ℝ c z)) +
            ((1 / (2 * η)) * ‖y'‖ ^ 2 + (μ / 2) * ‖y₀‖ ^ 2) := by field_simp [hη.ne']; ring
      _ = _ := by rw [← hmul]; ring
  rw [hsq_id p, hsq_id y]
  linarith [mul_le_mul_of_nonneg_left hdist_le (by positivity : 0 ≤ (η * μ + 1) / (2 * η))]

/-- Variational infimum representation of `droDualFun` over `Optimization.stdSimplex ι`. -/
theorem droDualFun_eq_sInf (c y' y₀ : EuclideanSpace ℝ ι) (ε_y : ℝ) {η μ : ℝ}
    (hη : 0 < η) (hμ : 0 ≤ μ) :
    droDualFun c y' y₀ ε_y η μ = -(1 / 2) * ε_y ^ 2 * μ +
      sInf ((fun y ↦ inner ℝ c y + (1 / (2 * η)) * ‖y - y'‖ ^ 2 + (μ / 2) * ‖y - y₀‖ ^ 2) ''
        Optimization.stdSimplex ι) := by
  have hmin := isMinOn_iff.mp (droDualArgmin_isMinOn c y' y₀ hη hμ)
  have hleast : IsLeast ((fun y ↦ inner ℝ c y + (1 / (2 * η)) * ‖y - y'‖ ^ 2 +
        (μ / 2) * ‖y - y₀‖ ^ 2) '' Optimization.stdSimplex ι)
      (inner ℝ c (droDualArgmin c y' y₀ η μ) + (1 / (2 * η)) * ‖droDualArgmin c y' y₀ η μ - y'‖ ^ 2
        + (μ / 2) * ‖droDualArgmin c y' y₀ η μ - y₀‖ ^ 2) :=
    ⟨⟨droDualArgmin c y' y₀ η μ, droDualArgmin_mem c y' y₀ η μ, rfl⟩,
      fun _ ⟨y, hy, hy'⟩ ↦ hy' ▸ hmin y hy⟩
  rw [hleast.csInf_eq, droDualFun_apply]; ring

/-- Concavity of `μ ↦ droDualFun c y' y₀ ε_y η μ` on `[0, ∞)` for `0 < η`. -/
theorem concaveOn_droDualFun (c y' y₀ : EuclideanSpace ℝ ι) (ε_y : ℝ) {η : ℝ} (hη : 0 < η) :
    ConcaveOn ℝ (Set.Ici 0) (droDualFun c y' y₀ ε_y η) := by
  refine ⟨convex_Ici 0, fun μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab ↦ ?_⟩
  set μ : ℝ := a • μ₁ + b • μ₂; set y : EuclideanSpace ℝ ι := droDualArgmin c y' y₀ η μ
  have hy : y ∈ Optimization.stdSimplex ι := droDualArgmin_mem c y' y₀ η μ
  have h1 := isMinOn_iff.mp (droDualArgmin_isMinOn c y' y₀ hη hμ₁) y hy
  have h2 := isMinOn_iff.mp (droDualArgmin_isMinOn c y' y₀ hη hμ₂) y hy
  have hq1 : droDualFun c y' y₀ ε_y η μ₁ ≤ -(1 / 2) * ε_y ^ 2 * μ₁ + inner ℝ c y +
      (1 / (2 * η)) * ‖y - y'‖ ^ 2 + (μ₁ / 2) * ‖y - y₀‖ ^ 2 := by rw [droDualFun_apply]; linarith
  have hq2 : droDualFun c y' y₀ ε_y η μ₂ ≤ -(1 / 2) * ε_y ^ 2 * μ₂ + inner ℝ c y +
      (1 / (2 * η)) * ‖y - y'‖ ^ 2 + (μ₂ / 2) * ‖y - y₀‖ ^ 2 := by rw [droDualFun_apply]; linarith
  have hmul1 := mul_le_mul_of_nonneg_left hq1 ha; have hmul2 := mul_le_mul_of_nonneg_left hq2 hb
  have hqμ : droDualFun c y' y₀ ε_y η μ = -(1 / 2) * ε_y ^ 2 * μ +
      inner ℝ c y + (1 / (2 * η)) * ‖y - y'‖ ^ 2 + (μ / 2) * ‖y - y₀‖ ^ 2 := rfl
  have haff : a * (-(1 / 2) * ε_y ^ 2 * μ₁ + inner ℝ c y + (1 / (2 * η)) * ‖y - y'‖ ^ 2 +
        (μ₁ / 2) * ‖y - y₀‖ ^ 2) + b * (-(1 / 2) * ε_y ^ 2 * μ₂ + inner ℝ c y +
        (1 / (2 * η)) * ‖y - y'‖ ^ 2 + (μ₂ / 2) * ‖y - y₀‖ ^ 2) = -(1 / 2) * ε_y ^ 2 * μ +
      inner ℝ c y + (1 / (2 * η)) * ‖y - y'‖ ^ 2 + (μ / 2) * ‖y - y₀‖ ^ 2 := by
    have ha' : a * μ₁ + b * μ₂ = μ := by simp [μ, smul_eq_mul]
    calc _ = -(1 / 2) * ε_y ^ 2 * (a * μ₁ + b * μ₂) +
          (a + b) * (inner ℝ c y + (1 / (2 * η)) * ‖y - y'‖ ^ 2) +
          ((a * μ₁ + b * μ₂) / 2) * ‖y - y₀‖ ^ 2 := by ring
      _ = _ := by rw [hab, one_mul, ha']; ring
  rw [smul_eq_mul, smul_eq_mul, hqμ]; linarith

/-- Center upper bound on `droDualFun`: evaluating at `y₀ ∈ Optimization.stdSimplex ι` gives
`droDualFun c y' y₀ ε_y η μ ≤ -(1 / 2) * ε_y ^ 2 * μ + inner ℝ c y₀ +
(1 / (2 * η)) * ‖y₀ - y'‖ ^ 2`. -/
theorem droDualFun_le_at_center (c y' y₀ : EuclideanSpace ℝ ι) (ε_y : ℝ) {η μ : ℝ}
    (hy₀ : y₀ ∈ Optimization.stdSimplex ι) (hη : 0 < η) (hμ : 0 ≤ μ) :
    droDualFun c y' y₀ ε_y η μ ≤
      -(1 / 2) * ε_y ^ 2 * μ + inner ℝ c y₀ + (1 / (2 * η)) * ‖y₀ - y'‖ ^ 2 := by
  have hmin := isMinOn_iff.mp (droDualArgmin_isMinOn c y' y₀ hη hμ) y₀ hy₀
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero] at hmin
  rw [droDualFun_apply]; linarith

/-- Properties of `droDualUpperBound`: for `0 < ε_y`, `0 < η`, and `y₀ ∈ Optimization.stdSimplex ι`,
`μBar = droDualUpperBound c y' y₀ ε_y η` satisfies `0 ≤ μBar`, `q(μBar) ≤ q(0)`, and
`q(μ) ≤ q(0)` for every `μ ≥ μBar`. -/
theorem droDualUpperBound_spec (c y' y₀ : EuclideanSpace ℝ ι) {ε_y η : ℝ}
    (hε : 0 < ε_y) (hη : 0 < η) (hy₀ : y₀ ∈ Optimization.stdSimplex ι) :
    let μBar := droDualUpperBound c y' y₀ ε_y η
    0 ≤ μBar ∧ droDualFun c y' y₀ ε_y η μBar ≤ droDualFun c y' y₀ ε_y η 0 ∧
      ∀ μ, μBar ≤ μ → droDualFun c y' y₀ ε_y η μ ≤ droDualFun c y' y₀ ε_y η 0 := by
  intro μBar
  have h0 := droDualFun_le_at_center c y' y₀ ε_y hy₀ hη le_rfl; simp only [mul_zero, zero_add] at h0
  have hμBar_nn : 0 ≤ μBar := mul_nonneg (by positivity) (sub_nonneg.mpr h0)
  have htail (μ : ℝ) (hμ : μBar ≤ μ) :
      droDualFun c y' y₀ ε_y η μ ≤ droDualFun c y' y₀ ε_y η 0 := by
    have hcenter := droDualFun_le_at_center c y' y₀ ε_y hy₀ hη (hμBar_nn.trans hμ)
    have hmono : -(1 / 2) * ε_y ^ 2 * μ ≤ -(1 / 2) * ε_y ^ 2 * μBar := by
      linarith [mul_le_mul_of_nonneg_left hμ (by positivity : 0 ≤ (1 / 2) * ε_y ^ 2)]
    have heq : -(1 / 2) * ε_y ^ 2 * μBar + inner ℝ c y₀ + (1 / (2 * η)) * ‖y₀ - y'‖ ^ 2 =
        droDualFun c y' y₀ ε_y η 0 := by
      dsimp only [μBar, droDualUpperBound_apply]; field_simp [hε.ne']; ring
    linarith
  exact ⟨hμBar_nn, htail μBar le_rfl, htail⟩

end DroSecondPlayer

/-! ### 2. Section 5.3 & Appendix F.3: Distributionally robust logistic regression -/

section DroLogistic

private lemma norm_le_lpNorm_one {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ lpNorm 1 x := by
  refine (sq_le_sq₀ (norm_nonneg x) (lpNorm_nonneg 1 x)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, lpNorm_one_eq_sum_abs]
  calc ∑ i : ι, ‖x i‖ ^ 2 = ∑ i : ι, |x i| * |x i| :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq]
    _ ≤ ∑ i : ι, |x i| * (∑ j : ι, |x j|) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)) (abs_nonneg _)
    _ = (∑ i : ι, |x i|) ^ 2 := by rw [← Finset.sum_mul, sq]

private lemma hasGradientAt_inner_add_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g : E} (c : ℝ) {x : E}
    (hf : ∀ z : E, f z = inner ℝ g z + c) : HasGradientAt f g x := by
  rw [show f = fun z ↦ inner ℝ g z + c from funext hf, hasGradientAt_iff_hasFDerivAt]
  exact ((innerSL ℝ g).hasFDerivAt.add_const c).congr_fderiv (by ext w; simp)

private lemma hasGradientAt_add_fun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun z ↦ f z + g z) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢; rw [map_add]; exact hf.add hg

private lemma hasGradientAt_const_mul_fun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {f' x : E} (c : ℝ) (hf : HasGradientAt f f' x) :
    HasGradientAt (fun z ↦ c * f z) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢; rw [map_smul]; exact hf.const_smul c

private lemma hasGradientAt_half_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (μ : ℝ) (x : E) :
    HasGradientAt (fun z : E ↦ (μ / 2) * ‖z‖ ^ 2) (μ • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (μ / 2)).congr_fderiv ?_; ext v
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left]; ring

/-- Logistic loss `ℓ(x) = log (1 + exp (-(b * ⟨a, x⟩)))` for feature vector `a` and label `b`. -/
noncomputable def logisticLoss {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := Real.log (1 + Real.exp (-(b * inner ℝ a x)))
theorem logisticLoss_def {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    logisticLoss a b = fun x ↦ Real.log (1 + Real.exp (-(b * inner ℝ a x))) := rfl
@[simp, grind =] theorem logisticLoss_apply {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    logisticLoss a b x = Real.log (1 + Real.exp (-(b * inner ℝ a x))) := rfl

/-- Every logistic loss value is nonnegative. -/
theorem logisticLoss_nonneg {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ logisticLoss a b x :=
  Real.log_nonneg (by linarith [Real.exp_pos (-(b * inner ℝ a x))])

private lemma convexOn_log_one_add_exp :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.log (1 + Real.exp t)) := by
  have hderiv (t : ℝ) : HasDerivAt (fun u : ℝ ↦ Real.log (1 + Real.exp u))
      ((1 + Real.exp (-t))⁻¹) t := by
    convert ((Real.hasDerivAt_exp t).const_add 1).log (by positivity) using 1
    rw [Real.exp_neg]; field_simp; ring
  refine Monotone.convexOn_univ_of_deriv (fun t ↦ (hderiv t).differentiableAt) ?_
  intro t₁ t₂ hle; rw [(hderiv t₁).deriv, (hderiv t₂).deriv]
  exact inv_anti₀ (by positivity) (add_le_add_right (Real.exp_le_exp.mpr (neg_le_neg hle)) 1)

/-- Global convexity of `x ↦ logisticLoss a b x` on `EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_logisticLoss {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    ConvexOn ℝ Set.univ (logisticLoss a b) := by
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ -(b * inner ℝ a x)
      map_add' := fun x₁ x₂ ↦ by rw [inner_add_right]; ring
      map_smul' := fun r x ↦ by
        simp only [real_inner_smul_right, smul_eq_mul, RingHom.id_apply]; ring }
  simpa only [Set.preimage_univ, Function.comp_def, logisticLoss_def, L, LinearMap.coe_mk,
    AddHom.coe_mk] using convexOn_log_one_add_exp.comp_linearMap L

/-- Saddle-point objective for distributionally robust logistic regression:
`(∑ i, y i * logisticLoss (a i) (b i) x) + (μ / 2) * ‖x‖ ^ 2`. -/
noncomputable def droObjective {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∑ i, y i * logisticLoss (a i) (b i) x) + (μ / 2) * ‖x‖ ^ 2
theorem droObjective_def {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (μ : ℝ) : droObjective a b μ =
      fun x y ↦ (∑ i, y i * logisticLoss (a i) (b i) x) + (μ / 2) * ‖x‖ ^ 2 := rfl
@[simp, grind =] theorem droObjective_apply {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    droObjective a b μ x y = (∑ i, y i * logisticLoss (a i) (b i) x) + (μ / 2) * ‖x‖ ^ 2 := rfl

/-- Primal gradient `∇_x droObjective a b μ x y` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def droGradX {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  (∑ i, (y i * (-(b i * Real.exp (-(b i * inner ℝ (a i) x))) /
    (1 + Real.exp (-(b i * inner ℝ (a i) x))))) • a i) + μ • x
theorem droGradX_def {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) (μ : ℝ) :
    droGradX a b μ = fun x y ↦ (∑ i, (y i * (-(b i * Real.exp (-(b i * inner ℝ (a i) x))) /
      (1 + Real.exp (-(b i * inner ℝ (a i) x))))) • a i) + μ • x := rfl
@[simp, grind =] theorem droGradX_apply {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    droGradX a b μ x y = (∑ i, (y i * (-(b i * Real.exp (-(b i * inner ℝ (a i) x))) /
      (1 + Real.exp (-(b i * inner ℝ (a i) x))))) • a i) + μ • x := rfl

/-- Matrix-transpose representation of `droGradX` when `∑ i, y i = 1`:
`droGradX a b μ x y j = ∑ i, y i * ((-b i * a i j * exp(...)) / (1 + exp(...)) + μ * x j)`. -/
theorem droGradX_apply_of_sum_eq_one {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin m)}
    (hy : ∑ i, y i = 1) (j : Fin n) :
    droGradX a b μ x y j =
      ∑ i : Fin m, y i *
        ((-(b i * a i j) * Real.exp (-(b i * inner ℝ (a i) x))) /
          (1 + Real.exp (-(b i * inner ℝ (a i) x))) + μ * x j) := by
  rw [droGradX_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsum_coord :
      (∑ i : Fin m, (y i * (-(b i * Real.exp (-(b i * inner ℝ (a i) x))) /
        (1 + Real.exp (-(b i * inner ℝ (a i) x))))) • a i) j =
        ∑ i : Fin m, y i * (-(b i * a i j) * Real.exp (-(b i * inner ℝ (a i) x))) /
          (1 + Real.exp (-(b i * inner ℝ (a i) x))) := by
    change (EuclideanSpace.proj j) (∑ i : Fin m, _) = _; rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (y i * (-(b i * Real.exp (-(b i * inner ℝ (a i) x))) /
      (1 + Real.exp (-(b i * inner ℝ (a i) x))))) * a i j = _; ring
  have hreg : μ * x j = ∑ i : Fin m, y i * (μ * x j) := by
    calc μ * x j = (∑ i : Fin m, y i) * (μ * x j) := by rw [hy, one_mul]
      _ = ∑ i : Fin m, y i * (μ * x j) := Finset.sum_mul _ _ _
  conv_lhs => rw [hsum_coord, hreg, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Dual gradient `∇_y droObjective a b μ x y` in `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def droGradY {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ logisticLoss (a i) (b i) x)
theorem droGradY_def {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) :
    droGradY a b = fun x ↦ WithLp.toLp 2 (fun i ↦ logisticLoss (a i) (b i) x) := rfl
@[simp, grind =] theorem droGradY_apply {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    droGradY a b x i = logisticLoss (a i) (b i) x := rfl

/-- Global convexity of `x ↦ droObjective a b μ x y` when `∀ i, 0 ≤ y i` and `0 ≤ μ`. -/
theorem convexOn_droObjective_x {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ) {y : EuclideanSpace ℝ (Fin m)} (hy : ∀ i, 0 ≤ y i) :
    ConvexOn ℝ Set.univ (fun x ↦ droObjective a b μ x y) := by
  have hsum : ∀ s : Finset (Fin m),
      ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, y i * logisticLoss (a i) (b i) x) := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) convex_univ
    | insert i t hi ih =>
      have heq : (fun x ↦ ∑ j ∈ insert i t, y j * logisticLoss (a j) (b j) x) =
          (fun x ↦ y i * logisticLoss (a i) (b i) x) +
            fun x ↦ ∑ j ∈ t, y j * logisticLoss (a j) (b j) x := by
        ext x; simp [Finset.sum_insert hi]
      rw [heq]; exact ((convexOn_logisticLoss (a i) (b i)).smul (hy i)).add ih
  have hquad : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ (μ / 2) * ‖x‖ ^ 2) := by
    refine ⟨convex_univ, fun x₁ _ x₂ _ u v hu hv huv ↦ ?_⟩
    have hnorm : ‖u • x₁ + v • x₂‖ ≤ u * ‖x₁‖ + v * ‖x₂‖ := (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv])
    have hsq_le : (u * ‖x₁‖ + v * ‖x₂‖) ^ 2 ≤ u * ‖x₁‖ ^ 2 + v * ‖x₂‖ ^ 2 := by
      have hdiff : u * ‖x₁‖ ^ 2 + v * ‖x₂‖ ^ 2 - (u * ‖x₁‖ + v * ‖x₂‖) ^ 2 =
          u * v * (‖x₁‖ - ‖x₂‖) ^ 2 := by
        calc _ = (u + v) * (u * ‖x₁‖ ^ 2 + v * ‖x₂‖ ^ 2) - (u * ‖x₁‖ + v * ‖x₂‖) ^ 2 := by
              rw [huv, one_mul]
          _ = _ := by ring
      nlinarith [mul_nonneg (mul_nonneg hu hv) (sq_nonneg (‖x₁‖ - ‖x₂‖))]
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hsq_le
    simp only [smul_eq_mul]; nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ μ / 2)]
  exact (hsum Finset.univ).add hquad

/-- Global concavity of `y ↦ droObjective a b μ x y` on `EuclideanSpace ℝ (Fin m)`. -/
theorem concaveOn_droObjective_y {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ConcaveOn ℝ Set.univ (fun y ↦ droObjective a b μ x y) := by
  let L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ ∑ i, y i * logisticLoss (a i) (b i) x
      map_add' := fun y₁ y₂ ↦ by simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r y ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  exact (L.concaveOn convex_univ).add_const ((μ / 2) * ‖x‖ ^ 2)

/-- Fréchet gradient of `x' ↦ droObjective a b μ x' y` at `x` equals `droGradX a b μ x y`. -/
theorem hasGradientAt_droObjective_x {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun x' ↦ droObjective a b μ x' y) (droGradX a b μ x y) x := by
  have hloss (i : Fin m) : HasGradientAt (fun x' ↦ logisticLoss (a i) (b i) x')
      ((-(b i * Real.exp (-(b i * inner ℝ (a i) x))) /
        (1 + Real.exp (-(b i * inner ℝ (a i) x)))) • a i) x := by
    have hd_log :=
      ((Real.hasDerivAt_exp (-(b i * inner ℝ (a i) x))).const_add 1).log (by positivity)
    have hg : HasGradientAt (fun x' ↦ -(b i * inner ℝ (a i) x')) ((-b i) • a i) x :=
      hasGradientAt_inner_add_const 0 fun x' ↦ by rw [real_inner_smul_left]; ring
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hd_log.comp_hasFDerivAt x hg.hasFDerivAt).congr_fderiv ?_; ext v
    simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    ring
  have hsum : ∀ s : Finset (Fin m),
      HasGradientAt (fun x' ↦ ∑ i ∈ s, y i * logisticLoss (a i) (b i) x')
        (∑ i ∈ s, (y i * (-(b i * Real.exp (-(b i * inner ℝ (a i) x))) /
          (1 + Real.exp (-(b i * inner ℝ (a i) x))))) • a i) x := by
    intro s; classical
    induction s using Finset.induction with
    | empty =>
      rw [hasGradientAt_iff_hasFDerivAt]
      simpa only [Finset.sum_empty, map_zero] using hasFDerivAt_const (0 : ℝ) x
    | insert i t hi ih =>
      have hterm := hasGradientAt_const_mul_fun (y i) (hloss i); rw [smul_smul] at hterm
      rw [show (fun x' ↦ ∑ j ∈ insert i t, y j * logisticLoss (a j) (b j) x') = fun x' ↦
          y i * logisticLoss (a i) (b i) x' + ∑ j ∈ t, y j * logisticLoss (a j) (b j) x' from
          funext fun x' ↦ by simp [Finset.sum_insert hi], Finset.sum_insert hi]
      exact hasGradientAt_add_fun hterm ih
  simpa only [droObjective_def, droGradX_def] using
    hasGradientAt_add_fun (hsum Finset.univ) (hasGradientAt_half_norm_sq μ x)

/-- Fréchet gradient of `y' ↦ droObjective a b μ x y'` at `y` equals `droGradY a b x`. -/
theorem hasGradientAt_droObjective_y {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun y' ↦ droObjective a b μ x y') (droGradY a b x) y :=
  hasGradientAt_inner_add_const ((μ / 2) * ‖x‖ ^ 2) fun y' ↦ by
    simp [droObjective_apply, PiLp.inner_apply, RCLike.inner_apply, droGradY_apply]

/-- Primal gradient norm bound for distributionally robust logistic regression:
when `y ∈ Optimization.stdSimplex (Fin m)`, `‖x - x₀‖ ≤ ε_x`, and `0 ≤ μ`,
`‖droGradX a b μ x y‖ ≤ (∑ i, ∑ j, |b i * a i j|) + μ * m * (lpNorm 1 x₀ + √n * ε_x)`. -/
theorem norm_droGradX_le {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ) {x x₀ : EuclideanSpace ℝ (Fin n)} {ε_x : ℝ} (hx : ‖x - x₀‖ ≤ ε_x)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ Optimization.stdSimplex (Fin m)) :
    ‖droGradX a b μ x y‖ ≤
      (∑ i : Fin m, ∑ j : Fin n, |b i * a i j|) +
        μ * (m : ℝ) * (lpNorm 1 x₀ + Real.sqrt n * ε_x) := by
  have hε : 0 ≤ ε_x := (norm_nonneg _).trans hx
  have hm : 1 ≤ (m : ℝ) := by
    have hm_ne : m ≠ 0 := by rintro rfl; have h0 := hy.2; simp at h0
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hm_ne)
  have hy_le_one (i : Fin m) : y i ≤ 1 :=
    hy.2 ▸ Finset.single_le_sum (fun j _ ↦ hy.1 j) (Finset.mem_univ i)
  have hterm (i : Fin m) :
      ‖(y i * (-(b i * Real.exp (-(b i * inner ℝ (a i) x))) /
        (1 + Real.exp (-(b i * inner ℝ (a i) x))))) • a i‖ ≤ ∑ j : Fin n, |b i * a i j| := by
    set e : ℝ := Real.exp (-(b i * inner ℝ (a i) x))
    have he_pos : 0 < e := Real.exp_pos _
    have hfrac : |e / (1 + e)| ≤ 1 := by
      rw [abs_of_pos (div_pos he_pos (by linarith))]
      exact (div_le_one (by linarith)).mpr (by linarith)
    have hcoef_eq : y i * (-(b i * e) / (1 + e)) = -(y i * b i * (e / (1 + e))) := by ring
    rw [norm_smul, Real.norm_eq_abs, hcoef_eq, abs_neg, abs_mul, abs_mul, abs_of_nonneg (hy.1 i)]
    have hnorm_a : ‖a i‖ ≤ ∑ j : Fin n, |a i j| := by
      simpa only [lpNorm_one_eq_sum_abs] using norm_le_lpNorm_one (a i)
    calc y i * |b i| * |e / (1 + e)| * ‖a i‖ ≤ 1 * |b i| * 1 * (∑ j : Fin n, |a i j|) := by
          gcongr; exact hy_le_one i
      _ = ∑ j : Fin n, |b i * a i j| := by
          rw [one_mul, mul_one, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ (abs_mul _ _).symm
  have hx_bound : ‖x‖ ≤ lpNorm 1 x₀ + Real.sqrt n * ε_x := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Subsingleton.elim x 0, Subsingleton.elim x₀ 0]
    · have h1n : (1 : ℝ) ≤ Real.sqrt n := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
      have hx_tri : ‖x‖ ≤ ‖x₀‖ + ε_x := by
        have h := norm_add_le x₀ (x - x₀); rw [add_sub_cancel] at h; linarith
      linarith [norm_le_lpNorm_one x₀, le_mul_of_one_le_left hε h1n]
  have hsum_norm : ‖∑ i : Fin m, (y i * (-(b i * Real.exp (-(b i * inner ℝ (a i) x))) /
      (1 + Real.exp (-(b i * inner ℝ (a i) x))))) • a i‖ ≤
      ∑ i : Fin m, ∑ j : Fin n, |b i * a i j| :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)
  have hreg_norm : ‖μ • x‖ ≤ μ * (m : ℝ) * (lpNorm 1 x₀ + Real.sqrt n * ε_x) := by
    rw [norm_smul, Real.norm_of_nonneg hμ]
    have hx_nn : 0 ≤ lpNorm 1 x₀ + Real.sqrt n * ε_x := by have := lpNorm_nonneg 1 x₀; positivity
    calc μ * ‖x‖ ≤ μ * (lpNorm 1 x₀ + Real.sqrt n * ε_x) := mul_le_mul_of_nonneg_left hx_bound hμ
      _ ≤ μ * ((m : ℝ) * (lpNorm 1 x₀ + Real.sqrt n * ε_x)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hx_nn hm) hμ
      _ = _ := by ring
  rw [droGradX_apply]; exact (norm_add_le _ _).trans (add_le_add hsum_norm hreg_norm)

/-- Repaired logistic-loss magnitude bound (addressing Erratum 6): if `‖x - x₀‖ ≤ ε_x`, then
`|logisticLoss a b x| ≤ Real.log (1 + Real.exp (|b| * (‖x₀‖ + ε_x) * ‖a‖))`. -/
theorem abs_logisticLoss_le {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    {x x₀ : EuclideanSpace ℝ (Fin n)} {ε_x : ℝ} (hx : ‖x - x₀‖ ≤ ε_x) :
    |logisticLoss a b x| ≤ Real.log (1 + Real.exp (|b| * (‖x₀‖ + ε_x) * ‖a‖)) := by
  rw [abs_of_nonneg (logisticLoss_nonneg a b x), logisticLoss_apply]
  have hx_norm : ‖x‖ ≤ ‖x₀‖ + ε_x := by
    have h := norm_add_le x₀ (x - x₀); rw [add_sub_cancel] at h; linarith
  have harg : -(b * inner ℝ a x) ≤ |b| * (‖x₀‖ + ε_x) * ‖a‖ := by
    calc -(b * inner ℝ a x) ≤ |-(b * inner ℝ a x)| := le_abs_self _
      _ = |b| * |inner ℝ a x| := by rw [abs_neg, abs_mul]
      _ ≤ |b| * (‖a‖ * ‖x‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm a x) (abs_nonneg b)
      _ ≤ |b| * (‖a‖ * (‖x₀‖ + ε_x)) := by gcongr
      _ = _ := by ring
  exact Real.log_le_log (by positivity) (add_le_add_right (Real.exp_le_exp.mpr harg) 1)

/-- Repaired dual gradient norm bound for DRO logistic regression (Erratum 6):
if `‖x - x₀‖ ≤ ε_x`, then `‖droGradY a b x‖` is at most
`Real.sqrt (∑ i, (Real.log (1 + Real.exp (|b i| * (‖x₀‖ + ε_x) * ‖a i‖))) ^ 2)`. -/
theorem norm_droGradY_le {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    {x x₀ : EuclideanSpace ℝ (Fin n)} {ε_x : ℝ} (hx : ‖x - x₀‖ ≤ ε_x) :
    ‖droGradY a b x‖ ≤
      Real.sqrt (∑ i : Fin m, (Real.log (1 + Real.exp (|b i| * (‖x₀‖ + ε_x) * ‖a i‖))) ^ 2) := by
  rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [droGradY_apply, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_logisticLoss_le (a i) (b i) hx) 2

/-- Zero-center specialization of `norm_droGradY_le`: when `x₀ = 0` (`‖x‖ ≤ ε_x`), this recovers
`‖droGradY a b x‖ ≤ Real.sqrt (∑ i, (Real.log (1 + Real.exp (|b i| * ε_x * ‖a i‖))) ^ 2)`. -/
theorem norm_droGradY_le_of_zero_center {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) {x : EuclideanSpace ℝ (Fin n)} {ε_x : ℝ} (hx : ‖x‖ ≤ ε_x) :
    ‖droGradY a b x‖ ≤
      Real.sqrt (∑ i : Fin m, (Real.log (1 + Real.exp (|b i| * ε_x * ‖a i‖))) ^ 2) := by
  simpa only [sub_zero, norm_zero, zero_add] using norm_droGradY_le a b (x₀ := 0) (by simpa)

end DroLogistic

/-! ### 3. Section 5.4 & Appendix G: Markov decision processes saddle-point formulation -/

section MdpSaddlePoint

private lemma sqrt_nat_cast_le (k : ℕ) : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
  refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg k, ?_⟩
  have hk : k ≤ k * k := by cases k with | zero => simp | succ m => exact Nat.le_mul_self (m + 1)
  simpa only [sq] using (by exact_mod_cast hk : (k : ℝ) ≤ (k : ℝ) * (k : ℝ))

/-- Saddle-point objective for infinite-horizon discounted MDPs:
`(1 - lam) * ⟨p₀, v⟩ + ∑ p : Fin n × Fin A, μ p * (r p + lam * ⟨P p, v⟩ - v p.1)`. -/
noncomputable def mdpObjective {n A : ℕ} (lam : ℝ) (p₀ : EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n × Fin A)) (P : Fin n × Fin A → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin n × Fin A)) : ℝ :=
  (1 - lam) * inner ℝ p₀ v + ∑ p : Fin n × Fin A, μ p * (r p + lam * inner ℝ (P p) v - v p.1)
theorem mdpObjective_def {n A : ℕ} (lam : ℝ) (p₀ : EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n × Fin A)) (P : Fin n × Fin A → EuclideanSpace ℝ (Fin n)) :
    mdpObjective lam p₀ r P = fun v μ ↦ (1 - lam) * inner ℝ p₀ v +
      ∑ p : Fin n × Fin A, μ p * (r p + lam * inner ℝ (P p) v - v p.1) := rfl
@[simp, grind =] theorem mdpObjective_apply {n A : ℕ} (lam : ℝ) (p₀ : EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n × Fin A)) (P : Fin n × Fin A → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin n × Fin A)) :
    mdpObjective lam p₀ r P v μ = (1 - lam) * inner ℝ p₀ v +
      ∑ p : Fin n × Fin A, μ p * (r p + lam * inner ℝ (P p) v - v p.1) := rfl

/-- Gradient `∇_v mdpObjective lam p₀ r P v μ` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def mdpGradV {n A : ℕ} (lam : ℝ) (p₀ : EuclideanSpace ℝ (Fin n))
    (P : Fin n × Fin A → EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin n × Fin A)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun s' : Fin n ↦
    (1 - lam) * p₀ s' + lam * ∑ p : Fin n × Fin A, μ p * P p s' - ∑ a : Fin A, μ (s', a)
theorem mdpGradV_def {n A : ℕ} (lam : ℝ) (p₀ : EuclideanSpace ℝ (Fin n))
    (P : Fin n × Fin A → EuclideanSpace ℝ (Fin n)) :
    mdpGradV lam p₀ P = fun μ ↦ WithLp.toLp 2 fun s' : Fin n ↦
      (1 - lam) * p₀ s' + lam * ∑ p : Fin n × Fin A, μ p * P p s' - ∑ a : Fin A, μ (s', a) := rfl
@[simp, grind =] theorem mdpGradV_apply {n A : ℕ} (lam : ℝ) (p₀ : EuclideanSpace ℝ (Fin n))
    (P : Fin n × Fin A → EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin n × Fin A))
    (s' : Fin n) : mdpGradV lam p₀ P μ s' =
      (1 - lam) * p₀ s' + lam * ∑ p : Fin n × Fin A, μ p * P p s' - ∑ a : Fin A, μ (s', a) := rfl

/-- Gradient `∇_μ mdpObjective lam p₀ r P v μ` in `EuclideanSpace ℝ (Fin n × Fin A)`. -/
noncomputable def mdpGradMu {n A : ℕ} (lam : ℝ) (r : EuclideanSpace ℝ (Fin n × Fin A))
    (P : Fin n × Fin A → EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n × Fin A) :=
  WithLp.toLp 2 fun p : Fin n × Fin A ↦ r p + lam * inner ℝ (P p) v - v p.1
theorem mdpGradMu_def {n A : ℕ} (lam : ℝ) (r : EuclideanSpace ℝ (Fin n × Fin A))
    (P : Fin n × Fin A → EuclideanSpace ℝ (Fin n)) : mdpGradMu lam r P = fun v ↦
      WithLp.toLp 2 fun p : Fin n × Fin A ↦ r p + lam * inner ℝ (P p) v - v p.1 := rfl
@[simp, grind =] theorem mdpGradMu_apply {n A : ℕ} (lam : ℝ)
    (r : EuclideanSpace ℝ (Fin n × Fin A)) (P : Fin n × Fin A → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (p : Fin n × Fin A) :
    mdpGradMu lam r P v p = r p + lam * inner ℝ (P p) v - v p.1 := rfl

private lemma mdpObjective_eq_inner_gradV {n A : ℕ} (lam : ℝ) (p₀ : EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n × Fin A)) (P : Fin n × Fin A → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin n × Fin A)) :
    mdpObjective lam p₀ r P v μ =
      (∑ p : Fin n × Fin A, μ p * r p) + inner ℝ (mdpGradV lam p₀ P μ) v := by
  have h1 : ∑ s' : Fin n, v s' * ((1 - lam) * p₀ s') = (1 - lam) * inner ℝ p₀ v := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ ↦ by rw [RCLike.inner_apply, RCLike.conj_to_real]; ring
  have h2 : ∑ s' : Fin n, v s' * (lam * ∑ p : Fin n × Fin A, μ p * P p s') =
      lam * ∑ p : Fin n × Fin A, μ p * inner ℝ (P p) v := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [PiLp.inner_apply, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ ↦ by rw [RCLike.inner_apply, RCLike.conj_to_real]; ring
  have h3 : ∑ s' : Fin n, v s' * ∑ a : Fin A, μ (s', a) = ∑ p : Fin n × Fin A, μ p * v p.1 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun s' _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hinner_grad : inner ℝ (mdpGradV lam p₀ P μ) v = (1 - lam) * inner ℝ p₀ v +
      lam * ∑ p : Fin n × Fin A, μ p * inner ℝ (P p) v - ∑ p : Fin n × Fin A, μ p * v p.1 := by
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, RCLike.conj_to_real, mdpGradV_apply,
      mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, h3]
  have hrhs : ∑ p : Fin n × Fin A, μ p * (r p + lam * inner ℝ (P p) v - v p.1) =
      (∑ p : Fin n × Fin A, μ p * r p) + lam * (∑ p : Fin n × Fin A, μ p * inner ℝ (P p) v) -
        ∑ p : Fin n × Fin A, μ p * v p.1 := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_left_comm,
      ← Finset.mul_sum]
  rw [mdpObjective_apply, hinner_grad, hrhs]; ring

private lemma mdpObjective_eq_inner_gradMu {n A : ℕ} (lam : ℝ) (p₀ : EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n × Fin A)) (P : Fin n × Fin A → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin n × Fin A)) :
    mdpObjective lam p₀ r P v μ = (1 - lam) * inner ℝ p₀ v + inner ℝ (mdpGradMu lam r P v) μ := by
  rw [mdpObjective_apply, PiLp.inner_apply]; congr 1

private lemma convexOn_inner_add_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E) (c : ℝ) : ConvexOn ℝ Set.univ (fun z : E ↦ inner ℝ g z + c) := by
  simpa only [Pi.add_def, ContinuousLinearMap.coe_coe, innerSL_apply_apply] using
    ((innerSL ℝ g).toLinearMap.convexOn convex_univ).add_const c

private lemma concaveOn_inner_add_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E) (c : ℝ) : ConcaveOn ℝ Set.univ (fun z : E ↦ inner ℝ g z + c) := by
  simpa only [Pi.add_def, ContinuousLinearMap.coe_coe, innerSL_apply_apply] using
    ((innerSL ℝ g).toLinearMap.concaveOn convex_univ).add_const c

/-- Convexity (affinity) of `v ↦ mdpObjective lam p₀ r P v μ` on `EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_mdpObjective_v {n A : ℕ} (lam : ℝ) (p₀ : EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n × Fin A)) (P : Fin n × Fin A → EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin n × Fin A)) :
    ConvexOn ℝ Set.univ (fun v ↦ mdpObjective lam p₀ r P v μ) := by
  simpa only [mdpObjective_eq_inner_gradV, add_comm] using
    convexOn_inner_add_const (mdpGradV lam p₀ P μ) (∑ p : Fin n × Fin A, μ p * r p)

/-- Concavity (affinity) of `μ ↦ mdpObjective lam p₀ r P v μ` on
`EuclideanSpace ℝ (Fin n × Fin A)`. -/
theorem concaveOn_mdpObjective_mu {n A : ℕ} (lam : ℝ) (p₀ : EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n × Fin A)) (P : Fin n × Fin A → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    ConcaveOn ℝ Set.univ (fun μ ↦ mdpObjective lam p₀ r P v μ) := by
  simpa only [mdpObjective_eq_inner_gradMu, add_comm] using
    concaveOn_inner_add_const (mdpGradMu lam r P v) ((1 - lam) * inner ℝ p₀ v)

/-- Fréchet gradient of `v' ↦ mdpObjective lam p₀ r P v' μ` at `v` equals `mdpGradV lam p₀ P μ`.
-/
theorem hasGradientAt_mdpObjective_v {n A : ℕ} (lam : ℝ) (p₀ : EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n × Fin A)) (P : Fin n × Fin A → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin n × Fin A)) :
    HasGradientAt (fun v' ↦ mdpObjective lam p₀ r P v' μ) (mdpGradV lam p₀ P μ) v :=
  hasGradientAt_inner_add_const (∑ p : Fin n × Fin A, μ p * r p) fun v' ↦ by
    rw [mdpObjective_eq_inner_gradV]; ring

/-- Fréchet gradient of `μ' ↦ mdpObjective lam p₀ r P v μ'` at `μ` equals `mdpGradMu lam r P v`.
-/
theorem hasGradientAt_mdpObjective_mu {n A : ℕ} (lam : ℝ) (p₀ : EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n × Fin A)) (P : Fin n × Fin A → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin n × Fin A)) :
    HasGradientAt (fun μ' ↦ mdpObjective lam p₀ r P v μ') (mdpGradMu lam r P v) μ :=
  hasGradientAt_inner_add_const ((1 - lam) * inner ℝ p₀ v) fun μ' ↦ by
    rw [mdpObjective_eq_inner_gradMu]; ring

/-- Primal gradient norm bound `‖∇_v F(v, μ)‖ ≤ 2` for MDPs when `0 ≤ lam ≤ 1` and
`p₀`, `P p`, `μ` lie in the respective probability simplices. -/
theorem norm_mdpGradV_le_two {n A : ℕ} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {p₀ : EuclideanSpace ℝ (Fin n)} (hp₀ : p₀ ∈ Optimization.stdSimplex (Fin n))
    {P : Fin n × Fin A → EuclideanSpace ℝ (Fin n)}
    (hP : ∀ p, P p ∈ Optimization.stdSimplex (Fin n))
    {μ : EuclideanSpace ℝ (Fin n × Fin A)} (hμ : μ ∈ Optimization.stdSimplex (Fin n × Fin A)) :
    ‖mdpGradV lam p₀ P μ‖ ≤ 2 := by
  refine (norm_le_lpNorm_one _).trans ?_; rw [lpNorm_one_eq_sum_abs]
  have hcoord (s' : Fin n) : |mdpGradV lam p₀ P μ s'| ≤
      (1 - lam) * p₀ s' + lam * ∑ p : Fin n × Fin A, μ p * P p s' + ∑ a : Fin A, μ (s', a) := by
    rw [mdpGradV_apply]
    have h1 : 0 ≤ (1 - lam) * p₀ s' + lam * ∑ p : Fin n × Fin A, μ p * P p s' :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hlam1) (hp₀.1 s'))
        (mul_nonneg hlam0 (Finset.sum_nonneg fun p _ ↦ mul_nonneg (hμ.1 p) ((hP p).1 s')))
    have h2 : 0 ≤ ∑ a : Fin A, μ (s', a) := Finset.sum_nonneg fun a _ ↦ hμ.1 (s', a)
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
  have hswap : ∑ s' : Fin n, ∑ p : Fin n × Fin A, μ p * P p s' = ∑ p : Fin n × Fin A, μ p := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [← Finset.mul_sum, (hP p).2, mul_one]
  calc ∑ s' : Fin n, |mdpGradV lam p₀ P μ s'|
      ≤ ∑ s' : Fin n, ((1 - lam) * p₀ s' + lam * ∑ p : Fin n × Fin A, μ p * P p s' +
          ∑ a : Fin A, μ (s', a)) := Finset.sum_le_sum fun s' _ ↦ hcoord s'
    _ = (1 - lam) * (∑ s' : Fin n, p₀ s') +
          lam * (∑ s' : Fin n, ∑ p : Fin n × Fin A, μ p * P p s') + ∑ p : Fin n × Fin A, μ p := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_prod_type]
    _ = (1 - lam) * 1 + lam * 1 + 1 := by rw [hp₀.2, hswap, hμ.2]
    _ = 2 := by ring

/-- Dual gradient norm bound for MDPs: for `0 ≤ lam < 1`, `‖v‖ ≤ Real.sqrt n * r_inf / (1 - lam)`,
and `∀ p, P p ∈ Optimization.stdSimplex (Fin n)`,
`‖mdpGradMu lam r P v‖ ≤ ‖r‖ + (Real.sqrt n * r_inf / (1 - lam)) * (A * (lam * n + 1))`. -/
theorem norm_mdpGradMu_le {n A : ℕ} {lam r_inf : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    {r : EuclideanSpace ℝ (Fin n × Fin A)} {P : Fin n × Fin A → EuclideanSpace ℝ (Fin n)}
    (hP : ∀ p, P p ∈ Optimization.stdSimplex (Fin n)) {v : EuclideanSpace ℝ (Fin n)}
    (hv : ‖v‖ ≤ Real.sqrt n * r_inf / (1 - lam)) :
    ‖mdpGradMu lam r P v‖ ≤
      ‖r‖ + (Real.sqrt n * r_inf / (1 - lam)) * ((A : ℝ) * (lam * (n : ℝ) + 1)) := by
  let uPv : EuclideanSpace ℝ (Fin n × Fin A) := WithLp.toLp 2 (fun p ↦ inner ℝ (P p) v)
  let uv : EuclideanSpace ℝ (Fin n × Fin A) := WithLp.toLp 2 (fun p ↦ v p.1)
  have hsplit : mdpGradMu lam r P v = r + lam • uPv - uv := by ext p; simp [uPv, uv]
  have huPv_norm : ‖uPv‖ ≤ (A : ℝ) * (n : ℝ) * ‖v‖ := by
    have hsq : ‖uPv‖ ^ 2 ≤ ((n * A : ℕ) : ℝ) * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ p : Fin n × Fin A, ‖uPv p‖ ^ 2
          ≤ ∑ _p : Fin n × Fin A, ‖v‖ ^ 2 := Finset.sum_le_sum fun p _ ↦ by
            dsimp only [uPv]; rw [Real.norm_eq_abs, sq_abs]
            have hcs : |inner ℝ (P p) v| ≤ ‖v‖ := (abs_real_inner_le_norm (P p) v).trans
              (mul_le_of_le_one_left (norm_nonneg v) (norm_le_one_of_mem_stdSimplex (hP p)))
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
        _ = ((n * A : ℕ) : ℝ) * ‖v‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul]
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] at h1
    have hsqrt_le : Real.sqrt ((n * A : ℕ) : ℝ) ≤ (A : ℝ) * (n : ℝ) :=
      (sqrt_nat_cast_le (n * A)).trans (by push_cast; ring_nf; rfl)
    exact h1.trans (mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg v))
  have huv_norm : ‖uv‖ ≤ (A : ℝ) * ‖v‖ := by
    have hsq : ‖uv‖ ^ 2 = (A : ℝ) * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp only [uv, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hle_sqrt : ‖uv‖ = Real.sqrt (A : ℝ) * ‖v‖ := by
      rw [← Real.sqrt_sq (norm_nonneg uv), hsq, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (norm_nonneg _)]
    rw [hle_sqrt]; exact mul_le_mul_of_nonneg_right (sqrt_nat_cast_le A) (norm_nonneg v)
  have htri : ‖mdpGradMu lam r P v‖ ≤ ‖r‖ + lam * ‖uPv‖ + ‖uv‖ := by
    rw [hsplit]
    calc ‖r + lam • uPv - uv‖ ≤ ‖r + lam • uPv‖ + ‖uv‖ := norm_sub_le _ _
      _ ≤ (‖r‖ + ‖lam • uPv‖) + ‖uv‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = ‖r‖ + lam * ‖uPv‖ + ‖uv‖ := by rw [norm_smul, Real.norm_of_nonneg hlam0]
  have hcomb : lam * ‖uPv‖ + ‖uv‖ ≤ ‖v‖ * ((A : ℝ) * (lam * (n : ℝ) + 1)) := by
    linarith [mul_le_mul_of_nonneg_left huPv_norm hlam0]
  have hv' : ‖v‖ ≤ Real.sqrt n * r_inf / (1 - lam) :=
    (le_div_iff₀' (sub_pos.mpr hlam1)).mpr ((le_div_iff₀' (sub_pos.mpr hlam1)).mp hv)
  linarith [mul_le_mul_of_nonneg_right hv' (by positivity : 0 ≤ (A : ℝ) * (lam * (n : ℝ) + 1))]

/-- Feasible $\ell_2$-ball inclusion for MDP value vectors: if
`∀ s, 0 ≤ v s ∧ v s ≤ r_inf / (1 - lam)`, then `‖v‖ ≤ Real.sqrt n * r_inf / (1 - lam)`. -/
theorem norm_le_sqrt_mul_div_of_nonneg_le {n : ℕ} {lam r_inf : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : ∀ s : Fin n, 0 ≤ v s ∧ v s ≤ r_inf / (1 - lam)) :
    ‖v‖ ≤ Real.sqrt n * r_inf / (1 - lam) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim v 0]
  · have hdiv_nn : 0 ≤ r_inf / (1 - lam) := (hv ⟨0, hn⟩).1.trans (hv ⟨0, hn⟩).2
    have hsq : ‖v‖ ^ 2 ≤ (n : ℝ) * (r_inf / (1 - lam)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ s : Fin n, ‖v s‖ ^ 2
          ≤ ∑ _s : Fin n, (r_inf / (1 - lam)) ^ 2 := Finset.sum_le_sum fun s _ ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hv s).1]
            exact pow_le_pow_left₀ (hv s).1 (hv s).2 2
        _ = (n : ℝ) * (r_inf / (1 - lam)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg v), Real.sqrt_mul (Nat.cast_nonneg n),
      Real.sqrt_sq hdiv_nn, mul_div_assoc'] at h1

end MdpSaddlePoint

/-! ### 4. Section 5.1: Matrix games -/

section MatrixGames

/-- Bilinear matrix game objective `⟨x, A y⟩ = ∑ i, ∑ j, x i * A i j * y j`. -/
noncomputable def matrixGameObjective {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  inner ℝ x (WithLp.toLp 2 (A.mulVec (WithLp.ofLp y)))
theorem matrixGameObjective_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    matrixGameObjective A = fun x y ↦ inner ℝ x (WithLp.toLp 2 (A.mulVec (WithLp.ofLp y))) := rfl
@[simp, grind =] theorem matrixGameObjective_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    matrixGameObjective A x y = inner ℝ x (WithLp.toLp 2 (A.mulVec (WithLp.ofLp y))) := rfl

/-- Coordinate double-sum expansion `matrixGameObjective A x y = ∑ i, ∑ j, x i * A i j * y j`. -/
theorem matrixGameObjective_eq_sum {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    matrixGameObjective A x y = ∑ i : Fin n, ∑ j : Fin m, x i * A i j * y j := by
  rw [matrixGameObjective_apply, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, RCLike.conj_to_real]
  change (A.mulVec (WithLp.ofLp y) i) * x i = ∑ j : Fin m, x i * A i j * y j
  rw [Matrix.mulVec, dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Convexity (linearity) of `x ↦ matrixGameObjective A x y` on `EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_matrixGameObjective_x {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : ConvexOn ℝ Set.univ (fun x ↦ matrixGameObjective A x y) := by
  have heq : (fun x ↦ matrixGameObjective A x y) =
      fun x ↦ inner ℝ (WithLp.toLp 2 (A.mulVec (WithLp.ofLp y))) x + 0 := by
    ext x; rw [matrixGameObjective_apply, real_inner_comm, add_zero]
  rw [heq]; exact convexOn_inner_add_const _ 0

/-- Concavity (linearity) of `y ↦ matrixGameObjective A x y` on `EuclideanSpace ℝ (Fin m)`. -/
theorem concaveOn_matrixGameObjective_y {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ConcaveOn ℝ Set.univ (fun y ↦ matrixGameObjective A x y) := by
  let L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ matrixGameObjective A x y
      map_add' := fun y₁ y₂ ↦ by
        simp only [matrixGameObjective_eq_sum, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r y ↦ by
        simp only [matrixGameObjective_eq_sum, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring }
  exact L.concaveOn convex_univ

/-- Riesz linear representation in `x`: there exists `f : EuclideanSpace ℝ (Fin n)` such that
`matrixGameObjective A x y = inner ℝ f x` for all `x`. -/
theorem exists_eq_inner_matrixGameObjective_x {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    ∃ f : EuclideanSpace ℝ (Fin n), ∀ x : EuclideanSpace ℝ (Fin n),
      matrixGameObjective A x y = inner ℝ f x :=
  ⟨WithLp.toLp 2 (A.mulVec (WithLp.ofLp y)), fun x ↦ by
    rw [matrixGameObjective_apply, real_inner_comm]⟩

end MatrixGames

/-! ### 5. Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma stdSimplex_fin2_of_nonneg_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ∈ Optimization.stdSimplex (Fin 2) := by
  rw [Optimization.mem_stdSimplex_iff, Fin.sum_univ_two]
  exact ⟨fun i ↦ by fin_cases i <;> assumption, h⟩

private lemma stdSimplex_half_half :
    (!₂[1 / 2, 1 / 2] : EuclideanSpace ℝ (Fin 2)) ∈ Optimization.stdSimplex (Fin 2) :=
  stdSimplex_fin2_of_nonneg_sum (by norm_num) (by norm_num) (by norm_num)

private lemma stdSimplex_one_zero :
    (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ Optimization.stdSimplex (Fin 2) :=
  stdSimplex_fin2_of_nonneg_sum (by norm_num) (by norm_num) (by norm_num)

/-- Active non-vacuity witness for `proxBallUpdate_mem` and `proxBallUpdate_isMinOn` on
`EuclideanSpace ℝ (Fin 2)`: `x₀ = 0`, `x' = !₂[2, 4]`, `c = !₂[-1, 0]`, `ε = 1`, `η = 1`. -/
theorem proxBallUpdate_fin2_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0; let x' : EuclideanSpace ℝ (Fin 2) := !₂[2, 4]
    let c : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]; let p := proxBallUpdate x₀ x' c 1 1
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ p = !₂[3 / 5, 4 / 5] ∧ p ∈ Metric.closedBall x₀ 1 ∧
      IsMinOn (fun x ↦ inner ℝ c x + (1 / (2 * 1)) * ‖x - x'‖ ^ 2) (Metric.closedBall x₀ 1) p ∧
      inner ℝ c p + (1 / (2 * 1)) * ‖p - x'‖ ^ 2 = 11 / 2 ∧
      inner ℝ c x₀ + (1 / (2 * 1)) * ‖x₀ - x'‖ ^ 2 = 10 := by
  intro x₀ x' c p
  have hdiff : ‖x' - (1 : ℝ) • c - x₀‖ = 5 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [x', c, x₀, one_smul, sub_zero, PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [show (2 - -1 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp_eq : p = !₂[3 / 5, 4 / 5] := by
    simp only [p, proxBallUpdate_apply, hdiff, show max (1 : ℝ) 5 = 5 by norm_num]
    ext i; fin_cases i <;> simp [x₀, x', c] <;> norm_num
  have hobj_p : inner ℝ c p + (1 / (2 * 1)) * ‖p - x'‖ ^ 2 = 11 / 2 := by
    rw [hp_eq, PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [c, x', RCLike.inner_apply, Real.norm_eq_abs, sq_abs]; norm_num
  have hobj_0 : inner ℝ c x₀ + (1 / (2 * 1)) * ‖x₀ - x'‖ ^ 2 = 10 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x₀, x']; norm_num
  exact ⟨inferInstance, hp_eq, proxBallUpdate_mem zero_lt_one,
    proxBallUpdate_isMinOn zero_lt_one zero_lt_one, hobj_p, hobj_0⟩

/-- Active non-vacuity witness for `droDualFun_le_at_center` and `droDualUpperBound_spec` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem droDualFun_fin2_witness :
    let c : EuclideanSpace ℝ (Fin 2) := 0; let y' : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let y₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
    let μBar := droDualUpperBound c y' y₀ (1 / 2) 1
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ y₀ ∈ Optimization.stdSimplex (Fin 2) ∧
      droDualArgmin c y' y₀ 1 0 = !₂[1, 0] ∧ droDualFun c y' y₀ (1 / 2) 1 0 = 0 ∧
      droDualFun c y' y₀ (1 / 2) 1 0 <
        -(1 / 2) * (1 / 2) ^ 2 * 0 + inner ℝ c y₀ + (1 / (2 * 1)) * ‖y₀ - y'‖ ^ 2 ∧
      μBar = 2 ∧ droDualFun c y' y₀ (1 / 2) 1 μBar = -1 / 12 ∧
      droDualFun c y' y₀ (1 / 2) 1 μBar ≤ droDualFun c y' y₀ (1 / 2) 1 0 := by
  intro c y' y₀ μBar
  have harg0 : droDualArgmin c y' y₀ 1 0 = !₂[1, 0] := by
    have htarg : droProxTarget c y' y₀ 1 0 = !₂[1, 0] := by
      ext i; fin_cases i <;> simp [droProxTarget_apply, c, y', y₀]
    rw [droDualArgmin_apply, htarg]; exact Optimization.projSimplex_eq_self stdSimplex_one_zero
  have hq0 : droDualFun c y' y₀ (1 / 2) 1 0 = 0 := by rw [droDualFun_apply, harg0]; simp [c, y']
  have hnorm : ‖y₀ - y'‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [y₀, y', Real.norm_eq_abs, sq_abs]; norm_num
  have hcenter_rhs : -(1 / 2) * (1 / 2) ^ 2 * 0 + inner ℝ c y₀ +
      (1 / (2 * 1)) * ‖y₀ - y'‖ ^ 2 = 1 / 4 := by rw [hnorm]; simp [c]; norm_num
  have hμBar : μBar = 2 := by
    dsimp only [μBar]; rw [droDualUpperBound_apply, hq0, hnorm]; simp [c]; norm_num
  have harg2 : droDualArgmin c y' y₀ 1 2 = !₂[2 / 3, 1 / 3] := by
    have htarg : droProxTarget c y' y₀ 1 2 = !₂[2 / 3, 1 / 3] := by
      ext i; fin_cases i <;> simp [droProxTarget_apply, c, y', y₀] <;> norm_num
    rw [droDualArgmin_apply, htarg]
    exact Optimization.projSimplex_eq_self
      (stdSimplex_fin2_of_nonneg_sum (by norm_num) (by norm_num) (by norm_num))
  have hq2 : droDualFun c y' y₀ (1 / 2) 1 μBar = -1 / 12 := by
    rw [hμBar, droDualFun_apply, harg2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]; simp [c, y', y₀, Real.norm_eq_abs, sq_abs]; norm_num
  exact ⟨inferInstance, stdSimplex_half_half, harg0, hq0, by linarith, hμBar, hq2, by linarith⟩

/-- Active non-vacuity witness for `norm_droGradX_le`, `abs_logisticLoss_le`, and
`norm_droGradY_le` on `EuclideanSpace ℝ (Fin 2)` with nonzero center `x₀ = !₂[1, 0]`. -/
theorem droGrad_fin2_witness :
    let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then !₂[1, 0] else !₂[0, 1]
    let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]; let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let y : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ y ∈ Optimization.stdSimplex (Fin 2) ∧ ‖x - x₀‖ ≤ 1 ∧
      droGradY a b x = !₂[Real.log (1 + Real.exp (-1)), Real.log (1 + Real.exp 1)] ∧
      |logisticLoss (a 1) (b 1) x| ≤ Real.log (1 + Real.exp (|b 1| * (‖x₀‖ + 1) * ‖a 1‖)) ∧
      ‖droGradX a b 1 x y‖ ≤ (∑ i, ∑ j, |b i * a i j|) +
        (1 : ℝ) * (2 : ℝ) * (lpNorm 1 x₀ + Real.sqrt 2 * 1) ∧
      ‖droGradY a b x‖ ≤
        Real.sqrt (∑ i, (Real.log (1 + Real.exp (|b i| * (‖x₀‖ + 1) * ‖a i‖))) ^ 2) := by
  intro a b x₀ x y
  have hx : ‖x - x₀‖ ≤ 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [x, x₀]
  have hy_grad : droGradY a b x = !₂[Real.log (1 + Real.exp (-1)), Real.log (1 + Real.exp 1)] := by
    have hi (i : Fin 2) : inner ℝ (a i) x = 1 := by
      fin_cases i <;> (rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [a, x, RCLike.inner_apply])
    ext i; fin_cases i <;> simp [droGradY_apply, logisticLoss_apply, b, hi]
  exact ⟨inferInstance, stdSimplex_half_half, hx, hy_grad, abs_logisticLoss_le (a 1) (b 1) hx,
    norm_droGradX_le a b zero_le_one hx stdSimplex_half_half, norm_droGradY_le a b hx⟩

/-- Active non-vacuity witness for `norm_mdpGradV_le_two`, `norm_mdpGradMu_le`, and
`norm_le_sqrt_mul_div_of_nonneg_le` on `EuclideanSpace ℝ (Fin 2)` and
`EuclideanSpace ℝ (Fin 2 × Fin 1)`. -/
theorem mdpGrad_fin2_witness :
    let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]; let v : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let P : Fin 2 × Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1 / 2, 1 / 2]
    let r : EuclideanSpace ℝ (Fin 2 × Fin 1) :=
      WithLp.toLp 2 (fun p : Fin 2 × Fin 1 ↦ if p.1 = 0 then (1 : ℝ) else 0)
    let μ : EuclideanSpace ℝ (Fin 2 × Fin 1) :=
      WithLp.toLp 2 (fun p : Fin 2 × Fin 1 ↦ if p.1 = 0 then (1 : ℝ) else 0)
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ Nontrivial (EuclideanSpace ℝ (Fin 2 × Fin 1)) ∧
      (∀ s : Fin 2, 0 ≤ v s ∧ v s ≤ 1 / (1 - (1 / 2 : ℝ))) ∧
      ‖v‖ ≤ Real.sqrt 2 * 1 / (1 - (1 / 2 : ℝ)) ∧
      mdpGradV (1 / 2) p₀ P μ ≠ 0 ∧ mdpGradMu (1 / 2) r P v ≠ 0 ∧
      ‖mdpGradV (1 / 2) p₀ P μ‖ ≤ 2 ∧
      ‖mdpGradMu (1 / 2) r P v‖ ≤
        ‖r‖ + (Real.sqrt 2 * 1 / (1 - (1 / 2 : ℝ))) * ((1 : ℝ) * ((1 / 2) * (2 : ℝ) + 1)) := by
  intro p₀ v P r μ
  have hv_box (s : Fin 2) : 0 ≤ v s ∧ v s ≤ 1 / (1 - (1 / 2 : ℝ)) := by
    fin_cases s <;> simp [v] <;> norm_num
  have hv_norm := norm_le_sqrt_mul_div_of_nonneg_le hv_box
  have hμ_mem : μ ∈ Optimization.stdSimplex (Fin 2 × Fin 1) := by
    rw [Optimization.mem_stdSimplex_iff, Fintype.sum_prod_type, Fin.sum_univ_two]
    exact ⟨fun p ↦ by fin_cases p <;> simp [μ], by simp [μ]⟩
  have hgradV_ne : mdpGradV (1 / 2) p₀ P μ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    rw [mdpGradV_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h0
    simp [p₀, P, μ] at h0; norm_num at h0
  have hgradMu_ne : mdpGradMu (1 / 2) r P v ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2 × Fin 1) ↦ z (0, 0)) h
    rw [mdpGradMu_apply, PiLp.inner_apply, Fin.sum_univ_two] at h0
    simp [r, P, v, RCLike.inner_apply] at h0
  refine ⟨inferInstance, inferInstance, hv_box, hv_norm, hgradV_ne, hgradMu_ne, ?_, ?_⟩
  · exact norm_mdpGradV_le_two (by norm_num) (by norm_num) stdSimplex_one_zero
      (fun _ ↦ stdSimplex_half_half) hμ_mem
  · simpa only [Nat.cast_one, Nat.cast_ofNat] using norm_mdpGradMu_le (lam := (1 / 2 : ℝ))
      (r_inf := 1) (r := r) (P := P) (by norm_num) (by norm_num)
      (fun _ ↦ stdSimplex_half_half) hv_norm

/-- Active non-vacuity witness for `matrixGameObjective` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem matrixGameObjective_fin2_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0
    let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let y : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ matrixGameObjective A x y = 1 / 2 ∧
      ConvexOn ℝ Set.univ (fun x' ↦ matrixGameObjective A x' y) ∧
      ConcaveOn ℝ Set.univ (fun y' ↦ matrixGameObjective A x y') := by
  intro A x y
  have heval : matrixGameObjective A x y = 1 / 2 := by
    rw [matrixGameObjective_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [A, x, y]
  exact ⟨inferInstance, heval, convexOn_matrixGameObjective_x A y,
    concaveOn_matrixGameObjective_y A x⟩

end Witnesses

end Papers.arxiv_2202_12277
