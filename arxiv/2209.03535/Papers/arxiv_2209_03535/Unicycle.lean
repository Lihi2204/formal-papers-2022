module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Taewan Kim, Purnanand Elango, and Behcet Acikmese, "Joint Synthesis of Trajectory and Controlled
Invariant Funnel for Discrete-time Systems with Locally Lipschitz Nonlinearities",
arXiv:2209.03535v3, https://arxiv.org/abs/2209.03535v3.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2209_03535.Algorithm

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Unicycle Model, Intended-Domain Joint Witnesses, and Sharpness (`arXiv:2209.03535v3`)

Formalization of the Section 4 unicycle benchmark (using `root.tex` `v1/v2` parameters as
documented in `README.md`) and intended-domain joint non-vacuity and sharpness witnesses for
Taewan Kim, Purnanand Elango, and Behcet Acikmese, *Joint Synthesis of Trajectory and Controlled
Invariant Funnel for Discrete-time Systems with Locally Lipschitz Nonlinearities*
(`arXiv:2209.03535v3`).

## Main declarations

- **Section 4 unicycle model and constraints** (`eq:unicycle_model`, lines 56–81):
  `unicycleRHS`, `unicycleRHS_def`, `unicycleRHS_apply`, `contDiff_unicycleRHS`,
  `differentiable_unicycleRHS`, `locallyLipschitz_unicycleRHS`, `unicycleXi`, `unicycleXi_def`,
  `unicycleXf`, `unicycleXf_def`, `unicycleQi`, `unicycleQi_def`, `unicycleQf`, `unicycleQf_def`,
  `unicycleInitSet`, `unicycleInitSet_def`, `unicycleFinalSet`, `unicycleFinalSet_def`,
  `unicycleInputSet`, `unicycleInputSet_def`, `unicycleStageCost`, `unicycleStageCost_def`,
  `unicycleQi_posDef`, `unicycleQf_posDef`, `unicycleQi_le_unicycleQf`,
  `convex_unicycleInputSet`, `convexOn_unicycleStageCost`.
- **Joint intended-domain non-vacuity witnesses**:
  - `exists_joint_lmi_dual_cif_witness`: concrete 3-state, 2-input, 2-disturbance system (`N = 2`)
    simultaneously inhabiting Theorem 1 (`funnelLMIMatrix.PosSemidef`), dual support-value
    feasibility (`IsSupportDualFeasible`), and Theorem 2 (`supportValueSeq` invariance).
  - `exists_nonlinear_closedLoop_cif_witness`: end-to-end nonlinear closed-loop CIF witness with
    $\phi(q) = \tfrac{1}{2}(\sin q_1, \sin q_2)$, `IsConvertedModel`, `(K Q Kᵀ).PosDef`, proper
    bounded nonconvex state constraint set `X ≠ Set.univ`, `unicycleInputSet` feasibility, and
    closed-loop trajectory safety (`∀ k, x k ∈ X`, `∀ k, u k ∈ unicycleInputSet`,
    `x 2 ∈ stateEllipsoid 1`).
  - `exists_funnelSDP_mainSynthesis_trajUpdate_witness`: joint witness inhabiting
    `IsFunnelSDPFeasible`, `IsMainSynthesisFeasible` (with proper `X ≠ Set.univ`,
    `U = unicycleInputSet`, `Qi = (1/2) • 1`, `Qf = 2 • 1`, `Q k = 1`, `ν k = 1`, `μ k = 1/16`),
    and `IsTrajUpdateFeasible` (with `mx = 1`, `mu = 1`, nonzero normals `ax, au`).
  - `exists_diffClosedLoop_lmi_witness`: nonzero `IsDiffClosedLoopTrajectory` witness (`η 0 ≠ 0`,
    `δp k ≠ 0`, `w k ≠ 0`) satisfying Theorem 1's LMI and Theorem 2 invariance.
  - `exists_algorithm1_fixedPoint_witness`: joint `IsAlgorithm1Step`, `IsAlgorithm1Converged`,
    and `IsMainSynthesisFeasible` fixed-point witness.
- **Sharpness witnesses** (Sections 3.2.2 and 3.2.4, lines 342–508):
  `exists_supportValue_strictly_gt_one_witness` and `exists_lmi_gamma_zero_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_03535

open scoped Matrix MatrixOrder InnerProductSpace

section UnicycleBenchmark

/-- Continuous-time unicycle vector field with additive position disturbances
(`eq:unicycle_model`, Section 4):
$$(\dot{r}_x, \dot{r}_y, \dot{\theta}) =
  (u_v \cos\theta + 0.1 w_1,\ u_v \sin\theta + 0.1 w_2,\ u_\theta).$$ -/
def unicycleRHS (x : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u.ofLp 0 * Real.cos (x.ofLp 2) + (1 / 10 : ℝ) * w.ofLp 0,
    u.ofLp 0 * Real.sin (x.ofLp 2) + (1 / 10 : ℝ) * w.ofLp 1,
    u.ofLp 1]

/-- Definitional expansion of `unicycleRHS`. -/
lemma unicycleRHS_def (x : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin 2)) :
    unicycleRHS x u w =
      WithLp.toLp 2 ![u.ofLp 0 * Real.cos (x.ofLp 2) + (1 / 10 : ℝ) * w.ofLp 0,
        u.ofLp 0 * Real.sin (x.ofLp 2) + (1 / 10 : ℝ) * w.ofLp 1,
        u.ofLp 1] := by rfl

/-- Coordinate evaluation of `unicycleRHS`. -/
lemma unicycleRHS_apply (x : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin 2)) :
    (unicycleRHS x u w).ofLp 0 = u.ofLp 0 * Real.cos (x.ofLp 2) + (1 / 10 : ℝ) * w.ofLp 0 ∧
    (unicycleRHS x u w).ofLp 1 = u.ofLp 0 * Real.sin (x.ofLp 2) + (1 / 10 : ℝ) * w.ofLp 1 ∧
    (unicycleRHS x u w).ofLp 2 = u.ofLp 1 := by
  exact ⟨rfl, rfl, rfl⟩

/-- The joint unicycle vector field is $C^\infty$ on the product space
`(x, u, w) : ℝ³ × ℝ² × ℝ²`. -/
theorem contDiff_unicycleRHS {n : WithTop ℕ∞} :
    ContDiff ℝ n
      (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ×
          EuclideanSpace ℝ (Fin 2) ↦
        unicycleRHS z.1 z.2.1 z.2.2) := by
  simp_rw [unicycleRHS_def]
  refine contDiff_piLp' (p := 2) fun i ↦ ?_
  let Z := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  have hx2 : ContDiff ℝ n (fun z : Z ↦ z.1.ofLp 2) :=
    (contDiff_piLp_apply (p := 2) (i := (2 : Fin 3))).comp contDiff_fst
  have hu0 : ContDiff ℝ n (fun z : Z ↦ z.2.1.ofLp 0) :=
    (contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))).comp (contDiff_fst.comp contDiff_snd)
  have hu1 : ContDiff ℝ n (fun z : Z ↦ z.2.1.ofLp 1) :=
    (contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))).comp (contDiff_fst.comp contDiff_snd)
  have hw0 : ContDiff ℝ n (fun z : Z ↦ z.2.2.ofLp 0) :=
    (contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))).comp (contDiff_snd.comp contDiff_snd)
  have hw1 : ContDiff ℝ n (fun z : Z ↦ z.2.2.ofLp 1) :=
    (contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))).comp (contDiff_snd.comp contDiff_snd)
  fin_cases i
  · simpa [Matrix.cons_val_zero] using
      (hu0.mul (Real.contDiff_cos.comp hx2)).add (contDiff_const.mul hw0)
  · simpa [Matrix.cons_val_one] using
      (hu0.mul (Real.contDiff_sin.comp hx2)).add (contDiff_const.mul hw1)
  · simpa using hu1

/-- The joint unicycle vector field is everywhere differentiable on `ℝ³ × ℝ² × ℝ²`. -/
theorem differentiable_unicycleRHS :
    Differentiable ℝ
      (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ×
          EuclideanSpace ℝ (Fin 2) ↦
        unicycleRHS z.1 z.2.1 z.2.2) :=
  (contDiff_unicycleRHS (n := 1)).differentiable one_ne_zero

/-- The joint unicycle vector field is locally Lipschitz on `ℝ³ × ℝ² × ℝ²`, verifying the
standing Section 2 regularity assumption (`eq:nonlinear`) on the Section 4 model. -/
theorem locallyLipschitz_unicycleRHS :
    LocallyLipschitz
      (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ×
          EuclideanSpace ℝ (Fin 2) ↦
        unicycleRHS z.1 z.2.1 z.2.2) :=
  (contDiff_unicycleRHS (n := 1)).locallyLipschitz

/-- Nominal initial state $x_i = [0, 0, 0]^\top$ of the Section 4 unicycle problem. -/
def unicycleXi : EuclideanSpace ℝ (Fin 3) := 0

/-- Definitional expansion of `unicycleXi`. -/
lemma unicycleXi_def : unicycleXi = (0 : EuclideanSpace ℝ (Fin 3)) := by rfl

/-- Nominal final state $x_f = [5, 5, 0]^\top$ of the Section 4 unicycle problem. -/
def unicycleXf : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![5, 5, 0]

/-- Definitional expansion of `unicycleXf`. -/
lemma unicycleXf_def :
    unicycleXf = (WithLp.toLp 2 ![5, 5, 0] : EuclideanSpace ℝ (Fin 3)) := by rfl

/-- Initial boundary ellipsoid shape matrix $Q_i = \mathrm{diag}(0.4^2, 0.4^2, (20\pi/180)^2)$
(Section 4). -/
def unicycleQi : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![(2 / 5 : ℝ) ^ 2, (2 / 5 : ℝ) ^ 2, (Real.pi / 9) ^ 2]

/-- Definitional expansion of `unicycleQi`. -/
lemma unicycleQi_def :
    unicycleQi =
      Matrix.diagonal ![(2 / 5 : ℝ) ^ 2, (2 / 5 : ℝ) ^ 2, (Real.pi / 9) ^ 2] := by rfl

/-- Final boundary ellipsoid shape matrix $Q_f = \mathrm{diag}(0.5^2, 0.5^2, (20\pi/180)^2)$
(Section 4). -/
def unicycleQf : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![(1 / 2 : ℝ) ^ 2, (1 / 2 : ℝ) ^ 2, (Real.pi / 9) ^ 2]

/-- Definitional expansion of `unicycleQf`. -/
lemma unicycleQf_def :
    unicycleQf =
      Matrix.diagonal ![(1 / 2 : ℝ) ^ 2, (1 / 2 : ℝ) ^ 2, (Real.pi / 9) ^ 2] := by rfl

/-- Initial boundary ellipsoid $\mathcal{X}_0 = \{x_i\} \oplus \mathcal{E}_{Q_i}$
(Section 4, `eq:boundary_details`). -/
def unicycleInitSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  shiftedEllipsoid unicycleXi unicycleQi

/-- Definitional expansion of `unicycleInitSet`. -/
lemma unicycleInitSet_def : unicycleInitSet = shiftedEllipsoid unicycleXi unicycleQi := by rfl

/-- Final boundary ellipsoid $\mathcal{X}_N = \{x_f\} \oplus \mathcal{E}_{Q_f}$
(Section 4, `eq:boundary_details`). -/
def unicycleFinalSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  shiftedEllipsoid unicycleXf unicycleQf

/-- Definitional expansion of `unicycleFinalSet`. -/
lemma unicycleFinalSet_def : unicycleFinalSet = shiftedEllipsoid unicycleXf unicycleQf := by rfl

/-- Input constraint set $\mathcal{U} = \{(u_v, u_\theta) \mid |u_v| \le 4,\ |u_\theta| \le 2.5\}$
(Section 4). -/
def unicycleInputSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | |u.ofLp 0| ≤ 4 ∧ |u.ofLp 1| ≤ 5 / 2}

/-- Definitional expansion of `unicycleInputSet`. -/
lemma unicycleInputSet_def :
    unicycleInputSet = {u : EuclideanSpace ℝ (Fin 2) | |u.ofLp 0| ≤ 4 ∧ |u.ofLp 1| ≤ 5 / 2} := by
  rfl

/-- Quadratic trajectory stage cost $J_t(u_v, u_\theta) = u_v^2 + u_\theta^2$ (Section 4). -/
def unicycleStageCost (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2

/-- Definitional expansion of `unicycleStageCost`. -/
lemma unicycleStageCost_def (u : EuclideanSpace ℝ (Fin 2)) :
    unicycleStageCost u = (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 := by rfl

/-- The initial boundary shape matrix `unicycleQi` is positive definite. -/
theorem unicycleQi_posDef : unicycleQi.PosDef := by
  rw [unicycleQi_def]
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i <;> [norm_num; norm_num; exact sq_pos_of_pos (div_pos Real.pi_pos (by norm_num))]

/-- The final boundary shape matrix `unicycleQf` is positive definite. -/
theorem unicycleQf_posDef : unicycleQf.PosDef := by
  rw [unicycleQf_def]
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i <;> [norm_num; norm_num; exact sq_pos_of_pos (div_pos Real.pi_pos (by norm_num))]

/-- The boundary matrices satisfy $Q_i \preceq Q_f$. -/
theorem unicycleQi_le_unicycleQf : unicycleQi ≤ unicycleQf := by
  rw [Matrix.le_iff]
  have hdiff : unicycleQf - unicycleQi =
      Matrix.diagonal ![(9 / 100 : ℝ), (9 / 100 : ℝ), 0] := by
    rw [unicycleQi_def, unicycleQf_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> norm_num
  rw [hdiff]
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  fin_cases i <;> norm_num

/-- The input constraint box `unicycleInputSet` is convex. -/
theorem convex_unicycleInputSet : Convex ℝ unicycleInputSet := by
  rw [unicycleInputSet_def]
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hu₁ hu₂ ⊢
  constructor
  · calc |(a • u₁ + b • u₂).ofLp 0|
        = |a * u₁.ofLp 0 + b * u₂.ofLp 0| := rfl
      _ ≤ a * |u₁.ofLp 0| + b * |u₂.ofLp 0| := by
            simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
              abs_add_le (a * u₁.ofLp 0) (b * u₂.ofLp 0)
      _ ≤ 4 := by nlinarith [hu₁.1, hu₂.1]
  · calc |(a • u₁ + b • u₂).ofLp 1|
        = |a * u₁.ofLp 1 + b * u₂.ofLp 1| := rfl
      _ ≤ a * |u₁.ofLp 1| + b * |u₂.ofLp 1| := by
            simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
              abs_add_le (a * u₁.ofLp 1) (b * u₂.ofLp 1)
      _ ≤ 5 / 2 := by nlinarith [hu₁.2, hu₂.2]

/-- The stage cost `unicycleStageCost u = ‖u‖²` is convex on `ℝ²`. -/
theorem convexOn_unicycleStageCost : ConvexOn ℝ Set.univ unicycleStageCost := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  simp only [unicycleStageCost_def, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  have h0 :
      (a * u₁.ofLp 0 + b * u₂.ofLp 0) ^ 2 ≤ a * (u₁.ofLp 0) ^ 2 + b * (u₂.ofLp 0) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u₁.ofLp 0 - u₂.ofLp 0))]
  have h1 :
      (a * u₁.ofLp 1 + b * u₂.ofLp 1) ^ 2 ≤ a * (u₁.ofLp 1) ^ 2 + b * (u₂.ofLp 1) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u₁.ofLp 1 - u₂.ofLp 1))]
  linarith

end UnicycleBenchmark

/-! ### Joint Intended-Domain Non-Vacuity Witnesses (3-State, 2-Input, 2-Disturbance System) -/

section JointWitness

private def witnessA0 : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

private def witnessB0 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 1) then (1 / 2 : ℝ) else 0

private def witnessE0 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then (1 / 10 : ℝ) else 0

private def witnessF0 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then (1 / 10 : ℝ) else 0

private def witnessC0 : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then (1 / 4 : ℝ) else 0

private def witnessY0 : Matrix (Fin 2) (Fin 3) ℝ :=
  -(1 / 2 : ℝ) • witnessB0ᵀ

private def witnessPhi : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun q ↦ WithLp.toLp 2 ![Real.sin (q.ofLp 0) / 2, Real.sin (q.ofLp 1) / 2]

private def witnessF : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
  fun x u w ↦
    witnessA0.toEuclideanLin x + witnessB0.toEuclideanLin u + witnessF0.toEuclideanLin w +
      witnessE0.toEuclideanLin (witnessPhi (witnessC0.toEuclideanLin x))

private def witnessStateSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ‖x‖ ≤ 2 ∧ 1 ≤ (x.ofLp 0 - 3) ^ 2 + (x.ofLp 1 - 3) ^ 2}

private lemma witnessStateSet_ne_univ : witnessStateSet ≠ Set.univ := by
  intro hX
  have hmem : (WithLp.toLp 2 ![3, 3, 0] : EuclideanSpace ℝ (Fin 3)) ∈ witnessStateSet :=
    hX ▸ Set.mem_univ _
  have hobs := hmem.2
  simp at hobs
  norm_num at hobs

private lemma unitEllipsoid_subset_witnessStateSet :
    shiftedEllipsoid (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ witnessStateSet := by
  intro x hx
  rw [mem_shiftedEllipsoid_iff, sub_zero, inv_one, Matrix.inner_toEuclideanLin_eq_dotProduct,
    Matrix.one_mulVec, ← euclidean_norm_sq_eq_dotProduct] at hx
  have hnorm : ‖x‖ ≤ 2 := by
    have h1 : ‖x‖ ≤ 1 := le_of_sq_le_sq (by simpa using hx) (by norm_num)
    linarith
  have hcoords : (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2 ≤ 1 := by
    rw [euclidean_norm_sq_eq_dotProduct, dotProduct, Fin.sum_univ_three] at hx
    linarith
  have hx0_le : x.ofLp 0 ≤ 1 :=
    (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 2)])
      (by norm_num)).2
  have hobs0 : (4 : ℝ) ≤ (x.ofLp 0 - 3) ^ 2 := by nlinarith
  exact ⟨hnorm, by linarith [sq_nonneg (x.ofLp 1 - 3)]⟩

private lemma witness_mat_ne_zero :
    witnessA0 ≠ 0 ∧ witnessB0 ≠ 0 ∧ witnessE0 ≠ 0 ∧
      witnessF0 ≠ 0 ∧ witnessC0 ≠ 0 ∧ witnessY0 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · intro h; have h0 := congrFun (congrFun h 0) 0
      simp [witnessA0, witnessB0, witnessE0, witnessF0, witnessC0, witnessY0] at h0

private lemma witness_acl_eq :
    witnessA0 + witnessB0 * (witnessY0 * (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹) =
      Matrix.diagonal ![(3 / 8 : ℝ), (1 / 2 : ℝ), (3 / 8 : ℝ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessA0, witnessB0, witnessY0, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma witness_sproc_le_zero :
    lyapunovSProcedureMatrix witnessA0 witnessB0 witnessE0 witnessF0 witnessC0 0 0 1 1
      (witnessY0 * (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹) (9 / 10 : ℝ) (1 / 2 : ℝ) (1 : ℝ)⁻¹
      (1 / 5 : ℝ) ≤ 0 := by
  rw [Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
  constructor
  · rw [Matrix.IsSymm, lyapunovSProcedureMatrix_def]
    ext (i | i | i) (j | j | j) <;>
      (fin_cases i <;> fin_cases j <;>
        simp [witnessA0, witnessB0, witnessE0, witnessF0, witnessC0, witnessY0,
          Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;>
        norm_num)
  · intro z
    let η : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (z ∘ Sum.inl)
    let δp : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ z (Sum.inr (Sum.inl i)))
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ z (Sum.inr (Sum.inr i)))
    have hz : z = Sum.elim η.ofLp (Sum.elim δp.ofLp w.ofLp) := by
      ext (i | i | i) <;> rfl
    rw [hz, lyapunovSProcedureMatrix_def, witness_acl_eq]
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, inv_one, Matrix.mul_one,
      Matrix.zero_mul, add_zero, one_mul]
    set x0 := η.ofLp 0
    set x1 := η.ofLp 1
    set x2 := η.ofLp 2
    set p0 := δp.ofLp 0
    set p1 := δp.ofLp 1
    set w0 := w.ofLp 0
    set w1 := w.ofLp 1
    let y : StateNonlinDistIndex 3 2 2 → ℝ := Sum.elim η.ofLp (Sum.elim δp.ofLp w.ofLp)
    let M1 : Matrix (Fin 3) (StateNonlinDistIndex 3 2 2) ℝ :=
      Matrix.fromCols (Matrix.diagonal ![(3 / 8 : ℝ), (1 / 2 : ℝ), (3 / 8 : ℝ)])
        (Matrix.fromCols witnessE0 witnessF0)
    let M2 : Matrix (Fin 2) (StateNonlinDistIndex 3 2 2) ℝ :=
      Matrix.fromCols witnessC0
        (Matrix.fromCols (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ))
    let Mdiag : Matrix (StateNonlinDistIndex 3 2 2) (StateNonlinDistIndex 3 2 2) ℝ :=
      Matrix.fromBlocks ((9 / 10 - 1 / 5 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
        (Matrix.fromBlocks ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
          ((1 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
    have hexp :
        y ⬝ᵥ (M1ᵀ * M1) *ᵥ y + (1 / 2 : ℝ) ^ 2 * (y ⬝ᵥ (M2ᵀ * M2) *ᵥ y) -
          y ⬝ᵥ Mdiag *ᵥ y =
          (3 / 8 * x0 + 1 / 10 * p0 + 1 / 10 * w0) ^ 2 +
          (1 / 2 * x1 + 1 / 10 * p1 + 1 / 10 * w1) ^ 2 +
          (3 / 8 * x2) ^ 2 +
          (1 / 4) * ((1 / 4 * x0) ^ 2 + (1 / 4 * x1) ^ 2) -
          ((7 / 10) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) + (p0 ^ 2 + p1 ^ 2) +
            (1 / 5) * (w0 ^ 2 + w1 ^ 2)) := by
      simp only [y, M1, M2, Mdiag, dotProduct, Matrix.mulVec, Matrix.mul_apply,
        Fintype.sum_sum_type,
        Fin.sum_univ_two, Fin.sum_univ_three, witnessE0, witnessF0, witnessC0, Matrix.of_apply,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.zero_apply, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, x0, x1, x2, p0, p1, w0, w1]
      norm_num
      ring
    change y ⬝ᵥ (M1ᵀ * M1) *ᵥ y + (1 / 2 : ℝ) ^ 2 * (y ⬝ᵥ (M2ᵀ * M2) *ᵥ y) -
        y ⬝ᵥ Mdiag *ᵥ y ≤ 0
    rw [hexp]
    have hq0 :
        (3 / 8 * x0 + 1 / 10 * p0 + 1 / 10 * w0) ^ 2 ≤
          3 / 5 * x0 ^ 2 + 1 / 2 * p0 ^ 2 + 1 / 5 * w0 ^ 2 := by
      nlinarith [sq_nonneg (x0 / 2 - p0 / 10 - w0 / 10), sq_nonneg (p0 - w0),
        sq_nonneg x0, sq_nonneg p0, sq_nonneg w0]
    have hq1 :
        (1 / 2 * x1 + 1 / 10 * p1 + 1 / 10 * w1) ^ 2 ≤
          3 / 5 * x1 ^ 2 + 1 / 2 * p1 ^ 2 + 1 / 5 * w1 ^ 2 := by
      nlinarith [sq_nonneg (x1 / 2 - p1 / 10 - w1 / 10), sq_nonneg (p1 - w1),
        sq_nonneg x1, sq_nonneg p1, sq_nonneg w1]
    nlinarith [sq_nonneg x0, sq_nonneg x1, sq_nonneg x2, sq_nonneg p0, sq_nonneg p1,
      sq_nonneg w0, sq_nonneg w1]

private lemma witness_lmi_posSemidef :
    (funnelLMIMatrix witnessA0 witnessB0 witnessE0 witnessF0 witnessC0 0 0 1 1 witnessY0
      (9 / 10 : ℝ) (1 / 2 : ℝ) 1 (1 / 5 : ℝ)).PosSemidef :=
  (funnelLMIMatrix_posSemidef_iff_sProcedure witnessA0 witnessB0 witnessE0 witnessF0 witnessC0 0 0
    Matrix.PosDef.one Matrix.PosDef.one witnessY0 (by norm_num) (by norm_num)).mpr
    witness_sproc_le_zero

private lemma witness_KQK_eq :
    witnessY0 * witnessY0ᵀ = (1 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessY0, witnessB0, Matrix.mul_apply, Fin.sum_univ_three, Function.swap] <;>
    norm_num

private lemma witness_KQK_posDef : (witnessY0 * witnessY0ᵀ).PosDef := by
  rw [witness_KQK_eq]
  exact Matrix.PosDef.one.smul (by norm_num)

private lemma witness_isConvertedModel :
    IsConvertedModel 2 (fun _ ↦ witnessF) (fun _ ↦ witnessA0) (fun _ ↦ witnessB0)
      (fun _ ↦ witnessE0) (fun _ ↦ witnessF0) (fun _ ↦ witnessC0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ witnessPhi) := by
  rw [isConvertedModel_def]
  intro _ x u w
  simp [witnessF]

private lemma witness_isNominalTrajectory :
    IsNominalTrajectory 2 (fun _ ↦ witnessF) 0 0 := by
  rw [isNominalTrajectory_def]
  intro _
  have hφ0 : witnessPhi 0 = 0 := by
    ext i
    fin_cases i <;> simp [witnessPhi]
  simp [witnessF, hφ0]

private lemma witness_phi_lipschitz (q q' : EuclideanSpace ℝ (Fin 2)) :
    ‖witnessPhi q - witnessPhi q'‖ ≤ (1 / 2 : ℝ) * ‖q - q'‖ := by
  have hsq : ‖witnessPhi q - witnessPhi q'‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖q - q'‖) ^ 2 := by
    rw [euclidean_norm_sq_eq_dotProduct, mul_pow, euclidean_norm_sq_eq_dotProduct]
    simp only [dotProduct, Fin.sum_univ_two, PiLp.sub_apply, witnessPhi, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hsq0 := sq_le_sq.mpr (Real.abs_sin_sub_sin_le (q.ofLp 0) (q'.ofLp 0))
    have hsq1 := sq_le_sq.mpr (Real.abs_sin_sub_sin_le (q.ofLp 1) (q'.ofLp 1))
    nlinarith
  nlinarith [norm_nonneg (witnessPhi q - witnessPhi q'), norm_nonneg (q - q')]

private lemma witness_isSupportDualFeasible :
    IsSupportDualFeasible
      (witnessA0 + witnessB0 * (witnessY0 * (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹))
      witnessE0 witnessF0
      (witnessC0 + (0 : Matrix (Fin 2) (Fin 2) ℝ) *
        (witnessY0 * (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹)) 0 1 1
      (1 / 2 : ℝ) (7 / 10 : ℝ) 1 (1 / 5 : ℝ) := by
  rw [isSupportDualFeasible_def]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have heq :
      supportMatrixS0 (witnessA0 + witnessB0 * (witnessY0 * (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹))
          witnessE0 witnessF0 1 -
        (7 / 10 : ℝ) • supportMatrixS1 (np := 2) (nw := 2) 1 -
        (1 : ℝ) • supportMatrixS2 (np := 2)
          (witnessC0 + (0 : Matrix (Fin 2) (Fin 2) ℝ) *
            (witnessY0 * (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹)) 0 (1 / 2 : ℝ) -
        (1 / 5 : ℝ) • supportMatrixS3 (nx := 3) (np := 2) (nw := 2) =
      lyapunovSProcedureMatrix witnessA0 witnessB0 witnessE0 witnessF0 witnessC0 0 0 1 1
        (witnessY0 * (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹) (9 / 10 : ℝ) (1 / 2 : ℝ) (1 : ℝ)⁻¹
        (1 / 5 : ℝ) := by
    ext (i | i | i) (j | j | j) <;>
      (simp only [supportMatrixS0_def, supportMatrixS1_def, supportMatrixS2_def,
        supportMatrixS3_def, lyapunovSProcedureMatrix_def, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        smul_eq_mul, inv_one, Matrix.mul_one]; ring)
  rw [heq]
  exact witness_sproc_le_zero

private lemma witness_isQuadraticCIF :
    IsQuadraticCIF 2 (fun _ ↦ witnessF) 0 0 (fun _ ↦ 1)
      (fun _ ↦ witnessY0 * (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹)
      witnessStateSet unicycleInputSet := by
  have hfeas : IsQuadraticCIFFeasible 2 0 0 (fun _ ↦ 1)
      (fun _ ↦ witnessY0 * (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹)
      witnessStateSet unicycleInputSet := by
    rw [isQuadraticCIFFeasible_def]
    refine ⟨fun _ ↦ unitEllipsoid_subset_witnessStateSet, fun _ ξ hξ ↦ ?_⟩
    rw [mem_shiftedEllipsoid_iff, Pi.zero_apply, sub_zero,
      Matrix.inner_toEuclideanLin_eq_dotProduct] at hξ
    dsimp only at hξ
    simp only [inv_one, Matrix.mul_one, witness_KQK_eq] at hξ
    have hinv : ((1 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
        (16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      let _ : Invertible (1 / 16 : ℝ) := invertibleOfNonzero (by norm_num)
      rw [Matrix.inv_smul _ (1 / 16 : ℝ) (by simp), inv_one, invOf_eq_inv]
      norm_num
    rw [hinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      ← euclidean_norm_sq_eq_dotProduct, euclidean_norm_sq_eq_dotProduct, dotProduct,
      Fin.sum_univ_two] at hξ
    have h0sq : (ξ.ofLp 0) ^ 2 ≤ 1 / 16 := by nlinarith [sq_nonneg (ξ.ofLp 1)]
    have h1sq : (ξ.ofLp 1) ^ 2 ≤ 1 / 16 := by nlinarith [sq_nonneg (ξ.ofLp 0)]
    rw [unicycleInputSet_def]
    refine ⟨le_of_sq_le_sq (by rw [sq_abs]; linarith) (by norm_num),
      le_of_sq_le_sq (by rw [sq_abs]; linarith) (by norm_num)⟩
  exact isQuadraticCIF_of_converted_lmi (nx := 3) (by norm_num) witness_isConvertedModel
    witness_isNominalTrajectory (α := 9 / 10) (by norm_num) (by norm_num)
    (fun _ ↦ Matrix.PosDef.one)
    (fun _ ↦ by simpa only [inv_one, Matrix.mul_one] using witness_KQK_posDef)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ witness_lmi_posSemidef)
    (fun k q _ ↦ by
      simpa only [Pi.zero_apply, map_zero, add_zero] using witness_phi_lipschitz q 0)
    hfeas

/-- **Joint intended-domain non-vacuity witness** on the exact unicycle dimensions
(`nx = 3, nu = 2, nw = 2, np = 2, nq = 2`, horizon `N = 2`):
there exist non-zero linearized dynamics matrices `A, B, E, F, C, D, G`, positive definite funnel
matrices `Q k`, non-zero feedback gains `Y k` (with `K k = Y k * (Q k)⁻¹` non-zero), contraction
rate `α = 9/10 ∈ (0, 1]`, positive Lipschitz constant `γ = 1/2`, positive multipliers
`νp, λw`, and dual-feasible support multipliers `λ₁, λ₂, λ₃` that **simultaneously** satisfy:
1. the 5-block LMI `\eqref{eq:LMI}` of Theorem 1 (`funnelLMIMatrix.PosSemidef`),
2. the dual support-value SDP `\eqref{eq:dual_problem}` (`IsSupportDualFeasible`) with
   `λ₁ + λ₃ ≤ 1`,
3. the resulting quadratic stability condition `\eqref{eq:Lyapunov_condition}` and rescaled
   unit-ellipsoid invariance of Theorem 2. -/
theorem exists_joint_lmi_dual_cif_witness :
    ∃ (A : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
      (B E F : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ)
      (C : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ)
      (D G : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (Q : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
      (Y : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ)
      (α : ℝ) (γ νp lamW lam1 lam2 lam3 : Fin 2 → ℝ),
      0 < α ∧ α ≤ 1 ∧
      (∀ k : Fin 3, (Q k).PosDef) ∧
      (∀ k : Fin 2, 0 < γ k ∧ 0 < νp k ∧ 0 < lamW k) ∧
      (∀ k : Fin 2, A k ≠ 0 ∧ B k ≠ 0 ∧ E k ≠ 0 ∧ F k ≠ 0 ∧ C k ≠ 0 ∧ Y k ≠ 0) ∧
      (∀ k : Fin 2,
        (funnelLMIMatrix (A k) (B k) (E k) (F k) (C k) (D k) (G k)
          (Q k.castSucc) (Q k.succ) (Y k) α (γ k) (νp k) (lamW k)).PosSemidef) ∧
      (∀ k : Fin 2,
        IsSupportDualFeasible (A k + B k * (Y k * (Q k.castSucc)⁻¹)) (E k) (F k)
          (C k + D k * (Y k * (Q k.castSucc)⁻¹)) (G k)
          (Q k.castSucc) (Q k.succ) (γ k) (lam1 k) (lam2 k) (lam3 k)) ∧
      (∀ k : Fin 2, lam1 k + lam3 k ≤ 1) := by
  exact ⟨fun _ ↦ witnessA0, fun _ ↦ witnessB0, fun _ ↦ witnessE0, fun _ ↦ witnessF0,
    fun _ ↦ witnessC0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ witnessY0, (9 / 10 : ℝ),
    fun _ ↦ (1 / 2 : ℝ), fun _ ↦ 1, fun _ ↦ (1 / 5 : ℝ),
    fun _ ↦ (7 / 10 : ℝ), fun _ ↦ 1, fun _ ↦ (1 / 5 : ℝ),
    by norm_num, by norm_num, fun _ ↦ Matrix.PosDef.one,
    fun _ ↦ ⟨by norm_num, by norm_num, by norm_num⟩,
    fun _ ↦ witness_mat_ne_zero,
    fun _ ↦ witness_lmi_posSemidef, fun _ ↦ witness_isSupportDualFeasible, fun _ ↦ by norm_num⟩

/-- **Nonlinear closed-loop CIF witness** on the exact 3-state, 2-input, 2-disturbance unicycle
dimensions (`N = 2`): with genuine non-polynomial Lipschitz nonlinearity
`φ q = (sin q₀ / 2, sin q₁ / 2)`, converted nonlinear dynamics
`f(x, u, w) = A x + B u + F w + E φ(C x)`, nominal trajectory `xBar = 0, uBar = 0`, positive
definite funnel `Q_k = I`, feedback gain `K_k = Y_0`, and proper bounded nonconvex obstacle-avoiding
state constraint set `X = {x | ‖x‖ ≤ 2 ∧ 1 ≤ (x₀ - 3)² + (x₁ - 3)²} ≠ Set.univ`, **all** of the
following hold:
1. `f` satisfies `IsConvertedModel` with `‖φ q - φ q'‖ ≤ (1 / 2) * ‖q - q'‖`,
2. `(K_k Q_k K_kᵀ).PosDef` (`K_0 Q_0 K_0ᵀ = (1/16) I ≻ 0`),
3. `(Q, K)` is a genuine `IsQuadraticCIF` on `(X, unicycleInputSet)`,
4. every disturbed nonlinear closed-loop trajectory initialized in `stateEllipsoid 1` satisfies
   `∀ k : Fin 3, x k ∈ X`, `∀ k : Fin 2, u k ∈ unicycleInputSet`, and `x 2 ∈ stateEllipsoid 1`
   by `closedLoop_feasible_and_terminal_of_isQuadraticCIF`. -/
theorem exists_nonlinear_closedLoop_cif_witness :
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
      (A : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (B E F : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ)
      (C : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ) (D G : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (φ : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xBar : Fin 3 → EuclideanSpace ℝ (Fin 3)) (uBar : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (Q : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (K : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ)
      (X : Set (EuclideanSpace ℝ (Fin 3))),
      X ≠ Set.univ ∧
      IsConvertedModel 2 f A B E F C D G φ ∧
      IsNominalTrajectory 2 f xBar uBar ∧
      (∀ k : Fin 2, (K k * Q k.castSucc * (K k)ᵀ).PosDef) ∧
      IsQuadraticCIF 2 f xBar uBar Q K X unicycleInputSet ∧
      ∀ (w : Fin 2 → EuclideanSpace ℝ (Fin 2)) (x : Fin 3 → EuclideanSpace ℝ (Fin 3))
        (u : Fin 2 → EuclideanSpace ℝ (Fin 2)),
        IsClosedLoopTrajectory 2 f xBar uBar K w x u →
        x 0 ∈ stateEllipsoid 1 →
        (∀ k : Fin 3, x k ∈ X) ∧
        (∀ k : Fin 2, u k ∈ unicycleInputSet) ∧
        x (Fin.last 2) ∈ stateEllipsoid 1 := by
  refine ⟨fun _ ↦ witnessF, fun _ ↦ witnessA0, fun _ ↦ witnessB0, fun _ ↦ witnessE0,
    fun _ ↦ witnessF0, fun _ ↦ witnessC0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ witnessPhi,
    0, 0, fun _ ↦ 1, fun _ ↦ witnessY0 * (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹, witnessStateSet,
    witnessStateSet_ne_univ, witness_isConvertedModel, witness_isNominalTrajectory,
    fun _ ↦ by simpa only [inv_one, Matrix.mul_one] using witness_KQK_posDef,
    witness_isQuadraticCIF, fun w x u hcl hx0 ↦ ?_⟩
  have hinit :
      stateEllipsoid (1 : Matrix (Fin 3) (Fin 3) ℝ) ⊆
        shiftedEllipsoid (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun z hz ↦ by simpa [mem_shiftedEllipsoid_iff, mem_stateEllipsoid_iff] using hz
  have hfin :
      shiftedEllipsoid (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆
        stateEllipsoid (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    fun z hz ↦ by simpa [mem_shiftedEllipsoid_iff, mem_stateEllipsoid_iff] using hz
  exact closedLoop_feasible_and_terminal_of_isQuadraticCIF witness_isQuadraticCIF
    hinit hfin hcl hx0

/-- **Joint Funnel SDP, Main Synthesis, and Trajectory-Update SOCP witness** on the exact 3-state,
2-input, 2-disturbance system (`N = 2`, `mx = 1`, `mu = 1`): `IsFunnelSDPFeasible`,
`IsMainSynthesisFeasible` (with proper nonconvex `X ≠ Set.univ`, `U = unicycleInputSet`,
`Qi = (1/2) • 1`, `Qf = 2 • 1`, `Q k = 1`, `ν k = 1`, `μ k = 1/16`), and
`IsTrajUpdateFeasible` (with nonzero halfspace normals `ax, au`) are all jointly inhabited. -/
theorem exists_funnelSDP_mainSynthesis_trajUpdate_witness :
    let Qi : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • 1
    let Qf : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • 1
    let Q : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
    let ν : Fin 3 → ℝ := fun _ ↦ 1
    let μ : Fin 2 → ℝ := fun _ ↦ 1 / 16
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
      (A : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (B E F : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ)
      (C : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ) (D G : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (φ : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Y : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ) (α : ℝ) (γ νp lamW : Fin 2 → ℝ)
      (X X₀ XN : Set (EuclideanSpace ℝ (Fin 3)))
      (xBar : Fin 3 → EuclideanSpace ℝ (Fin 3)) (uBar : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (zbar : Fin 2 → EuclideanSpace ℝ (Fin 3))
      (ax : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 3)) (bx : Fin 2 → Fin 1 → ℝ)
      (au : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2)) (bu : Fin 2 → Fin 1 → ℝ)
      (xi xf : EuclideanSpace ℝ (Fin 3))
      (x : Fin 3 → EuclideanSpace ℝ (Fin 3)) (u : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (v : Fin 2 → EuclideanSpace ℝ (Fin 3)),
      X ≠ Set.univ ∧ X₀.Nonempty ∧ 0 < α ∧ α ≤ 1 ∧
      (∀ k : Fin 2, 0 < γ k ∧ 0 < νp k ∧ 0 < lamW k) ∧
      (∀ k : Fin 2, A k ≠ 0 ∧ B k ≠ 0 ∧ E k ≠ 0 ∧ F k ≠ 0 ∧ C k ≠ 0 ∧ Y k ≠ 0) ∧
      (∀ (k : Fin 2) (i : Fin 1), ax k i ≠ 0) ∧ (∀ (k : Fin 2) (j : Fin 1), au k j ≠ 0) ∧
      IsConvertedModel 2 f A B E F C D G φ ∧
      IsFunnelSDPFeasible 2 A B E F C D G Qi Qf Q Y α γ νp lamW μ ν ∧
      IsMainSynthesisFeasible 2 f X X₀ XN unicycleInputSet xBar uBar Q
        (fun k ↦ Y k * (Q k.castSucc)⁻¹) ν μ ∧
      IsTrajUpdateFeasible 2 1 1 A B zbar Q (fun k ↦ Y k * (Q k.castSucc)⁻¹)
        ax bx au bu xi xf x u v := by
  intro Qi Qf Q ν μ
  have hQi : Qi.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hQi_le : Qi ≤ Q 0 := by
    rw [Matrix.le_iff]
    have hsub : Q 0 - Qi = (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j; simp [Q, Qi]; ring
    exact hsub ▸ Matrix.PosSemidef.one.smul (by norm_num)
  have hQf_ge : Q (Fin.last 2) ≤ Qf := by
    rw [Matrix.le_iff]
    have hsub : Qf - Q (Fin.last 2) = (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j; simp [Q, Qf]; ring
    exact hsub ▸ Matrix.PosSemidef.one.smul (by norm_num)
  have hminK :
      (Matrix.fromBlocks ((1 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        witnessY0 witnessY0ᵀ (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef := by
    have hQ1 : (1 : Matrix (Fin 3) (Fin 3) ℝ).PosDef := Matrix.PosDef.one
    simpa only [Matrix.mul_one] using
      (schur_inputBound_iff hQ1 witnessY0 (1 / 16)).mpr (by simpa only [Matrix.mul_one,
        witness_KQK_eq] using le_rfl)
  have hsdp :
      IsFunnelSDPFeasible 2 (fun _ ↦ witnessA0) (fun _ ↦ witnessB0) (fun _ ↦ witnessE0)
        (fun _ ↦ witnessF0) (fun _ ↦ witnessC0) (fun _ ↦ 0) (fun _ ↦ 0) Qi Qf Q
        (fun _ ↦ witnessY0) (9 / 10 : ℝ) (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 1 / 5) μ ν := by
    rw [isFunnelSDPFeasible_def]
    exact ⟨fun _ ↦ Matrix.PosDef.one, fun _ ↦ ⟨by norm_num, by norm_num⟩,
      fun _ ↦ by simp [Q, ν], fun _ ↦ hminK, fun _ ↦ witness_lmi_posSemidef, hQi_le, hQf_ge⟩
  have hsdp_cons := hsdp.satisfiesLyapunovAndInputAndBoundary hQi (fun _ ↦ by norm_num) 0 0
  have hmain :
      IsMainSynthesisFeasible 2 (fun _ ↦ witnessF) witnessStateSet
        (shiftedEllipsoid 0 Qi) (shiftedEllipsoid 0 Qf) unicycleInputSet 0 0 Q
        (fun k ↦ witnessY0 * (Q k.castSucc)⁻¹) ν μ := by
    rw [isMainSynthesisFeasible_def]
    exact ⟨witness_isNominalTrajectory, fun _ ↦ by simp [Q, ν], hsdp_cons.2.1,
      witness_isQuadraticCIF, hsdp_cons.2.2.1, hsdp_cons.2.2.2⟩
  let ax₀ : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ WithLp.toLp 2 ![1, 0, 0]
  let au₀ : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ WithLp.toLp 2 ![1, 0]
  have htraj :
      IsTrajUpdateFeasible 2 1 1 (fun _ ↦ witnessA0) (fun _ ↦ witnessB0) 0 Q
        (fun k ↦ witnessY0 * (Q k.castSucc)⁻¹) ax₀ (fun _ _ ↦ 2) au₀ (fun _ _ ↦ 4)
        0 0 0 0 0 := by
    rw [isTrajUpdateFeasible_def]
    refine ⟨fun _ ↦ by simp, fun k i ↦ ?_, fun k j ↦ ?_, rfl, rfl⟩
    · have h1 : ⟪ax₀ k i, (Q k.castSucc).toEuclideanLin (ax₀ k i)⟫_ℝ = 1 := by
        rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
        simp [ax₀, Q, dotProduct, Fin.sum_univ_three]
      rw [h1]; simp only [Pi.zero_apply, inner_zero_right]; norm_num
    · have h1 :
          ⟪au₀ k j, ((witnessY0 * (Q k.castSucc)⁻¹) * Q k.castSucc *
            (witnessY0 * (Q k.castSucc)⁻¹)ᵀ).toEuclideanLin (au₀ k j)⟫_ℝ = 1 / 16 := by
        simp only [Q, inv_one, Matrix.mul_one, witness_KQK_eq]
        rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
        simp [au₀, dotProduct, Fin.sum_univ_two, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [h1, show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp only [Pi.zero_apply, inner_zero_right]; norm_num
  have hax : ∀ (k : Fin 2) (i : Fin 1), ax₀ k i ≠ 0 := fun _ _ h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 0) h; simp [ax₀] at h0
  have hau : ∀ (k : Fin 2) (j : Fin 1), au₀ k j ≠ 0 := fun _ _ h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h; simp [au₀] at h0
  exact ⟨fun _ ↦ witnessF, fun _ ↦ witnessA0, fun _ ↦ witnessB0, fun _ ↦ witnessE0,
    fun _ ↦ witnessF0, fun _ ↦ witnessC0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ witnessPhi,
    fun _ ↦ witnessY0, (9 / 10 : ℝ), fun _ ↦ 1 / 2, fun _ ↦ 1, fun _ ↦ 1 / 5,
    witnessStateSet, shiftedEllipsoid 0 Qi, shiftedEllipsoid 0 Qf, 0, 0, 0,
    ax₀, fun _ _ ↦ 2, au₀, fun _ _ ↦ 4, 0, 0, 0, 0, 0,
    witnessStateSet_ne_univ, ⟨0, by simp⟩, by norm_num, by norm_num,
    fun _ ↦ ⟨by norm_num, by norm_num, by norm_num⟩,
    fun _ ↦ witness_mat_ne_zero, hax, hau, witness_isConvertedModel, hsdp, hmain, htraj⟩

/-- **Joint `IsDiffClosedLoopTrajectory` + Theorem 1 + Theorem 2 invariance witness**:
on the concrete 3-state, 2-input, 2-disturbance system (`N = 2`), there exists a nonzero
closed-loop difference trajectory `(η, δp, w)` satisfying `IsDiffClosedLoopTrajectory` with
`η 0 ∈ stateEllipsoid (Q 0)`, `δp k ≠ 0`, `w k ≠ 0`, `funnelLMIMatrix.PosSemidef`, and
`stateEllipsoid (Q k)` invariance via `stateEllipsoid_invariant_of_lmi`. -/
theorem exists_diffClosedLoop_lmi_witness :
    ∃ (A : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (B E F : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ)
      (C : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ) (D G : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (Q : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (Y : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ)
      (α : ℝ) (γ νp lamW : Fin 2 → ℝ)
      (η : Fin 3 → EuclideanSpace ℝ (Fin 3)) (δp : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (w : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      0 ≤ α ∧ α ≤ 1 ∧ (∀ k : Fin 3, (Q k).PosDef) ∧
      (∀ k : Fin 2, 0 < γ k ∧ 0 < νp k ∧ 0 < lamW k) ∧
      (∀ k : Fin 2,
        (funnelLMIMatrix (A k) (B k) (E k) (F k) (C k) (D k) (G k)
          (Q k.castSucc) (Q k.succ) (Y k) α (γ k) (νp k) (lamW k)).PosSemidef) ∧
      IsDiffClosedLoopTrajectory 2 A B E F C D G (fun k ↦ Y k * (Q k.castSucc)⁻¹) γ η δp w ∧
      η 0 ∈ stateEllipsoid (Q 0) ∧ η 0 ≠ 0 ∧ (∀ k : Fin 2, δp k ≠ 0 ∧ w k ≠ 0) ∧
      (∀ k : Fin 3, η k ∈ stateEllipsoid (Q k)) := by
  let K : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ := fun _ ↦ witnessY0 * (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹
  let η0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let w0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let δp0 : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1 / 8, 0], WithLp.toLp 2 ![1 / 20, 0]]
  let η1 : EuclideanSpace ℝ (Fin 3) :=
    (witnessA0 + witnessB0 * K 0).toEuclideanLin η0 + witnessF0.toEuclideanLin w0 +
      witnessE0.toEuclideanLin (δp0 0)
  let η2 : EuclideanSpace ℝ (Fin 3) :=
    (witnessA0 + witnessB0 * K 1).toEuclideanLin η1 + witnessF0.toEuclideanLin w0 +
      witnessE0.toEuclideanLin (δp0 1)
  let η : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![η0, η1, η2]
  have hη1_eq : η1 = WithLp.toLp 2 ![39 / 80, 0, 0] := by
    ext i
    simp only [η1, K, witness_acl_eq, η0, w0, δp0, Matrix.cons_val_zero, PiLp.add_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_two, witnessF0, witnessE0, Matrix.diagonal_apply, Matrix.of_apply]
    fin_cases i <;> norm_num
  have hw0_norm : ‖w0‖ = 1 := by
    have hsq : ‖w0‖ ^ 2 = 1 := by
      rw [euclidean_norm_sq_eq_dotProduct]; simp [w0, dotProduct, Fin.sum_univ_two]
    exact le_antisymm (le_of_sq_le_sq (by simpa using hsq.le) (by norm_num))
      (le_of_sq_le_sq (by simpa using hsq.ge) (norm_nonneg _))
  have htraj : IsDiffClosedLoopTrajectory 2 (fun _ ↦ witnessA0) (fun _ ↦ witnessB0)
      (fun _ ↦ witnessE0) (fun _ ↦ witnessF0) (fun _ ↦ witnessC0) (fun _ ↦ 0) (fun _ ↦ 0) K
      (fun _ ↦ 1 / 2) η δp0 (fun _ ↦ w0) := by
    rw [isDiffClosedLoopTrajectory_def]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun _ ↦ by rw [hw0_norm]⟩
    · fin_cases k <;> rfl
    · fin_cases k
      · change ‖δp0 0‖ ≤ (1 / 2 : ℝ) *
            ‖(witnessC0 + (0 : Matrix (Fin 2) (Fin 2) ℝ) * K 0).toEuclideanLin (η 0) +
              (0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin w0‖
        have hL : ‖δp0 0‖ ≤ (1 / 8 : ℝ) := le_of_sq_le_sq (by
            rw [euclidean_norm_sq_eq_dotProduct]
            simp [δp0, dotProduct, Fin.sum_univ_two]; norm_num) (by norm_num)
        have hC : (witnessC0 + (0 : Matrix (Fin 2) (Fin 2) ℝ) * K 0).toEuclideanLin (η 0) +
            (0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin w0 = WithLp.toLp 2 ![1 / 4, 0] := by
          rw [Matrix.zero_mul, add_zero, map_zero, LinearMap.zero_apply, add_zero]
          ext i
          change (witnessC0 *ᵥ η0.ofLp) i = (![1 / 4, 0] : Fin 2 → ℝ) i
          fin_cases i <;>
            (simp only [witnessC0, η0, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
              Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two];
              norm_num)
        have hR : ‖(witnessC0 + (0 : Matrix (Fin 2) (Fin 2) ℝ) * K 0).toEuclideanLin (η 0) +
            (0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin w0‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
          rw [hC, euclidean_norm_sq_eq_dotProduct]
          simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          norm_num
        have hR' : (1 / 4 : ℝ) ≤
            ‖(witnessC0 + (0 : Matrix (Fin 2) (Fin 2) ℝ) * K 0).toEuclideanLin (η 0) +
              (0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin w0‖ :=
          le_of_sq_le_sq (by linarith) (norm_nonneg _)
        linarith
      · change ‖δp0 1‖ ≤ (1 / 2 : ℝ) *
            ‖(witnessC0 + (0 : Matrix (Fin 2) (Fin 2) ℝ) * K 1).toEuclideanLin (η 1) +
              (0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin w0‖
        have hL : ‖δp0 1‖ ≤ (1 / 20 : ℝ) := le_of_sq_le_sq (by
            rw [euclidean_norm_sq_eq_dotProduct]
            simp [δp0, dotProduct, Fin.sum_univ_two]; norm_num) (by norm_num)
        have hC : (witnessC0 + (0 : Matrix (Fin 2) (Fin 2) ℝ) * K 1).toEuclideanLin (η 1) +
            (0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin w0 =
            WithLp.toLp 2 ![39 / 320, 0] := by
          rw [Matrix.zero_mul, add_zero, map_zero, LinearMap.zero_apply, add_zero]
          change witnessC0.toEuclideanLin η1 = WithLp.toLp 2 ![39 / 320, 0]
          rw [hη1_eq]
          ext i
          change (witnessC0 *ᵥ (![39 / 80, 0, 0] : Fin 3 → ℝ)) i =
            (![39 / 320, 0] : Fin 2 → ℝ) i
          fin_cases i <;>
            (simp only [witnessC0, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
              Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two];
              norm_num)
        have hR : ‖(witnessC0 + (0 : Matrix (Fin 2) (Fin 2) ℝ) * K 1).toEuclideanLin (η 1) +
            (0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin w0‖ ^ 2 = (39 / 320 : ℝ) ^ 2 := by
          rw [hC, euclidean_norm_sq_eq_dotProduct]
          simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          norm_num
        have hR' : (39 / 320 : ℝ) ≤
            ‖(witnessC0 + (0 : Matrix (Fin 2) (Fin 2) ℝ) * K 1).toEuclideanLin (η 1) +
              (0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin w0‖ :=
          le_of_sq_le_sq (by linarith) (norm_nonneg _)
        linarith
  have hη0_mem : η 0 ∈ stateEllipsoid (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [mem_stateEllipsoid_iff_dotProduct, inv_one, Matrix.one_mulVec,
      ← euclidean_norm_sq_eq_dotProduct, euclidean_norm_sq_eq_dotProduct]
    simp [η, η0, dotProduct, Fin.sum_univ_three]
  have hinv := stateEllipsoid_invariant_of_lmi (nx := 3) (by norm_num) (α := 9 / 10) (by norm_num)
    (by norm_num) (fun _ ↦ Matrix.PosDef.one) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (fun _ ↦ witness_lmi_posSemidef) htraj hη0_mem
  have hη0_ne : η 0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 0) h
    simp [η, η0] at h0
  have hδpw_ne : ∀ k : Fin 2, δp0 k ≠ 0 ∧ w0 ≠ 0 := fun k ↦ ⟨by
    fin_cases k <;> intro h <;> have h0 :=
      congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h <;>
      simp [δp0] at h0, fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h; simp [w0] at h0⟩
  exact ⟨fun _ ↦ witnessA0, fun _ ↦ witnessB0, fun _ ↦ witnessE0, fun _ ↦ witnessF0,
    fun _ ↦ witnessC0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ witnessY0, 9 / 10,
    fun _ ↦ 1 / 2, fun _ ↦ 1, fun _ ↦ 1 / 5, η, δp0, fun _ ↦ w0,
    by norm_num, by norm_num, fun _ ↦ Matrix.PosDef.one,
    fun _ ↦ ⟨by norm_num, by norm_num, by norm_num⟩, fun _ ↦ witness_lmi_posSemidef,
    htraj, hη0_mem, hη0_ne, hδpw_ne, hinv⟩

/-- **Joint Algorithm 1 iteration, convergence, and fixed-point witness**: on the 3-state,
2-input, 2-disturbance system (`N = 2`, `mx = 1`, `mu = 1`), `IsAlgorithm1Step` and
`IsAlgorithm1Converged` (with Section 4 tolerances `10⁻³` and `10⁻⁴`) are jointly inhabited
together with all hypotheses of `algorithm1_zero_residual_fixedPoint_isMainSynthesisFeasible`. -/
theorem exists_algorithm1_fixedPoint_witness :
    let Qi : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • 1
    let Qf : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • 1
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
      (X : Set (EuclideanSpace ℝ (Fin 3)))
      (A : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (B E F : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ)
      (C : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ) (D G : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (Q Q_rescaled : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
      (Y K : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ)
      (ax : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 3)) (bx : Fin 2 → Fin 1 → ℝ)
      (au : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2)) (bu : Fin 2 → Fin 1 → ℝ)
      (xBar : Fin 3 → EuclideanSpace ℝ (Fin 3)) (uBar : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (zbar v : Fin 2 → EuclideanSpace ℝ (Fin 3)) (xi xf : EuclideanSpace ℝ (Fin 3))
      (α : ℝ) (γ νp lamW μ betaHat : Fin 2 → ℝ) (ν : Fin 3 → ℝ),
      X ≠ Set.univ ∧ 0 < α ∧ α ≤ 1 ∧
      (∀ k : Fin 2, A k ≠ 0 ∧ B k ≠ 0 ∧ E k ≠ 0 ∧ F k ≠ 0 ∧ C k ≠ 0 ∧ Y k ≠ 0) ∧
      (∀ (k : Fin 2) (i : Fin 1), ax k i ≠ 0) ∧ (∀ (k : Fin 2) (j : Fin 1), au k j ≠ 0) ∧
      IsAlgorithm1Step 2 1 1 A B zbar Q K ax bx au bu xi xf A B E F C D G Qi Qf α
        xBar uBar v γ νp lamW μ ν betaHat Q Q_rescaled Y K ∧
      IsAlgorithm1Converged 2 xBar xBar uBar uBar Q Q Y Y (1 / 1000) (1 / 10000) ∧
      IsMainSynthesisFeasible 2 f X (shiftedEllipsoid xi Qi) (shiftedEllipsoid xf Qf)
        unicycleInputSet xBar uBar Q_rescaled K ν μ := by
  intro Qi Qf
  let Q : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
  let K : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ := fun k ↦ witnessY0 * (Q k.castSucc)⁻¹
  let betaHat : Fin 2 → ℝ := fun _ ↦ 9 / 10
  let Q_rescaled : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun k ↦ supportValueSeq 2 (9 / 10 : ℝ) betaHat k • Q k
  let ax : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ WithLp.toLp 2 ![1, 0, 0]
  let au : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ WithLp.toLp 2 ![1, 0]
  have hQi : Qi.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hQi_le : Qi ≤ Q 0 := by
    rw [Matrix.le_iff]
    have hsub : Q 0 - Qi = (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j; simp [Q, Qi]; ring
    exact hsub ▸ Matrix.PosSemidef.one.smul (by norm_num)
  have hQf_ge : Q (Fin.last 2) ≤ Qf := by
    rw [Matrix.le_iff]
    have hsub : Qf - Q (Fin.last 2) = (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j; simp [Q, Qf]; ring
    exact hsub ▸ Matrix.PosSemidef.one.smul (by norm_num)
  have hminK :
      (Matrix.fromBlocks ((1 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        witnessY0 witnessY0ᵀ (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef := by
    simpa only [Matrix.mul_one] using
      (schur_inputBound_iff Matrix.PosDef.one witnessY0 (1 / 16)).mpr
        (by simpa only [Matrix.mul_one, witness_KQK_eq] using le_rfl)
  have hsdp : IsFunnelSDPFeasible 2 (fun _ ↦ witnessA0) (fun _ ↦ witnessB0)
      (fun _ ↦ witnessE0) (fun _ ↦ witnessF0) (fun _ ↦ witnessC0) (fun _ ↦ 0) (fun _ ↦ 0)
      Qi Qf Q (fun _ ↦ witnessY0) (9 / 10 : ℝ) (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 1 / 5)
      (fun _ ↦ 1 / 16) (fun _ ↦ 1) := by
    rw [isFunnelSDPFeasible_def]
    exact ⟨fun _ ↦ Matrix.PosDef.one, fun _ ↦ ⟨by norm_num, by norm_num⟩,
      fun _ ↦ by simp [Q], fun _ ↦ hminK, fun _ ↦ witness_lmi_posSemidef, hQi_le, hQf_ge⟩
  have htraj : IsTrajUpdateFeasible 2 1 1 (fun _ ↦ witnessA0) (fun _ ↦ witnessB0) 0 Q K ax
      (fun _ _ ↦ 2) au (fun _ _ ↦ 4) 0 0 0 0 0 := by
    rw [isTrajUpdateFeasible_def]
    refine ⟨fun _ ↦ by simp, fun k i ↦ ?_, fun k j ↦ ?_, rfl, rfl⟩
    · have h1 : ⟪ax k i, (Q k.castSucc).toEuclideanLin (ax k i)⟫_ℝ = 1 := by
        rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
        simp [ax, Q, dotProduct, Fin.sum_univ_three]
      rw [h1]; simp only [Pi.zero_apply, inner_zero_right]; norm_num
    · have h1 : ⟪au k j, (K k * Q k.castSucc * (K k)ᵀ).toEuclideanLin (au k j)⟫_ℝ = 1 / 16 := by
        simp only [K, Q, inv_one, Matrix.mul_one]
        rw [witness_KQK_eq, Matrix.inner_toEuclideanLin_eq_dotProduct]
        simp [au, dotProduct, Fin.sum_univ_two, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [h1, show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp only [Pi.zero_apply, inner_zero_right]; norm_num
  have hstep : IsAlgorithm1Step 2 1 1 (fun _ ↦ witnessA0) (fun _ ↦ witnessB0) 0 Q K ax
      (fun _ _ ↦ 2) au (fun _ _ ↦ 4) 0 0 (fun _ ↦ witnessA0) (fun _ ↦ witnessB0)
      (fun _ ↦ witnessE0) (fun _ ↦ witnessF0) (fun _ ↦ witnessC0) (fun _ ↦ 0) (fun _ ↦ 0) Qi Qf
      (9 / 10) 0 0 0 (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 1 / 5) (fun _ ↦ 1 / 16) (fun _ ↦ 1)
      betaHat Q Q_rescaled (fun _ ↦ witnessY0) K :=
    (isAlgorithm1Step_def ..).mpr ⟨htraj, fun _ ↦ by norm_num, hsdp, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hconv_alg : IsAlgorithm1Converged 2 0 0 0 0 Q Q (fun _ ↦ witnessY0) (fun _ ↦ witnessY0)
      (1 / 1000) (1 / 10000) := by
    rw [isAlgorithm1Converged_def, (trajectoryStopMetric_eq_zero_iff 2 0 0 0 0).mpr ⟨rfl, rfl⟩,
      (funnelStopMetric_eq_zero_iff 2 Q Q (fun _ ↦ witnessY0) (fun _ ↦ witnessY0)).mpr ⟨rfl, rfl⟩]
    constructor <;> norm_num
  have hKQK_res : ∀ k : Fin 2, (K k * Q_rescaled k.castSucc * (K k)ᵀ).PosDef := fun k ↦ by
    have hβ : 0 < supportValueSeq 2 (9 / 10 : ℝ) betaHat k.castSucc :=
      supportValueSeq_pos (9 / 10) (fun _ ↦ by norm_num) k.castSucc
    have hEq : K k * Q_rescaled k.castSucc * (K k)ᵀ =
        supportValueSeq 2 (9 / 10 : ℝ) betaHat k.castSucc • (witnessY0 * witnessY0ᵀ) := by
      simp only [Q_rescaled, K, Q, inv_one, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
    exact hEq ▸ witness_KQK_posDef.smul hβ
  have hcif_w := (isQuadraticCIF_def ..).mp witness_isQuadraticCIF
  have hmain := (algorithm1_zero_residual_fixedPoint_isMainSynthesisFeasible hstep
    witness_isConvertedModel (by norm_num) (by norm_num) hQi
    (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    (fun k η δp w hη hlip hw ↦ by
      have hd := lyapunovValue_next_le_of_supportDualFeasible
        witness_isSupportDualFeasible hη hlip hw
      simpa only [show (7 / 10 : ℝ) + (1 / 5 : ℝ) = betaHat k by norm_num] using hd)
    (fun k q _ ↦ by
      simpa only [Pi.zero_apply, map_zero, add_zero] using witness_phi_lipschitz q 0)
    ((trajectoryStopMetric_eq_zero_iff 2 0 0 0 0).mpr ⟨rfl, rfl⟩)
    ((funnelStopMetric_eq_zero_iff 2 Q Q (fun _ ↦ witnessY0) (fun _ ↦ witnessY0)).mpr ⟨rfl, rfl⟩)
    (fun _ ↦ rfl)
    (fun _ ↦ by
      have hφ0 : witnessPhi 0 = 0 := by ext i; fin_cases i <;> simp [witnessPhi]
      simp [witnessF, hφ0])
    hKQK_res hcif_w.2.2.2).2.1
  have hax : ∀ (k : Fin 2) (i : Fin 1), ax k i ≠ 0 := fun _ _ h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 0) h; simp [ax] at h0
  have hau : ∀ (k : Fin 2) (j : Fin 1), au k j ≠ 0 := fun _ _ h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h; simp [au] at h0
  exact ⟨fun _ ↦ witnessF, witnessStateSet, fun _ ↦ witnessA0, fun _ ↦ witnessB0,
    fun _ ↦ witnessE0, fun _ ↦ witnessF0, fun _ ↦ witnessC0, fun _ ↦ 0, fun _ ↦ 0, Q, Q_rescaled,
    fun _ ↦ witnessY0, K, ax, fun _ _ ↦ 2, au, fun _ _ ↦ 4, 0, 0, 0, 0, 0, 0, (9 / 10 : ℝ),
    fun _ ↦ 1 / 2, fun _ ↦ 1, fun _ ↦ 1 / 5, fun _ ↦ 1 / 16, betaHat, fun _ ↦ 1,
    witnessStateSet_ne_univ, by norm_num, by norm_num, fun _ ↦ witness_mat_ne_zero, hax, hau,
    hstep, hconv_alg, hmain⟩

end JointWitness

/-! ### Sharpness and Counterexample Witnesses -/

section Sharpness

/-- **Support-value recurrence strictly-greater-than-one regime witness** (Theorem 2, eq.
`\eqref{eq:beta_update}`): with `α = 1/2` and one-step dual bounds `betaHat = ![4, 1, 1/2]`,
the recurrence `supportValueSeq` produces `β₀ = 1`, `β₁ = 4 > 1`, `β₂ = max(2, 1) = 2 > 1`,
`β₃ = max(1, 1/2) = 1`, exercising both branches of the Theorem 2 induction (`β_k > 1` with
contraction `α β_k` and `β_k ≤ 1` with `betaHat k`). -/
theorem exists_supportValue_strictly_gt_one_witness :
    let betaHat : Fin 3 → ℝ := ![4, 1, 1 / 2]
    let β := supportValueSeq 3 (1 / 2 : ℝ) betaHat
    β 0 = 1 ∧ β 1 = 4 ∧ β 2 = 2 ∧ β 3 = 1 := by
  intro betaHat β
  have h0 : β 0 = 1 := supportValueSeq_zero 3 (1 / 2) betaHat
  have h1 : β 1 = 4 := by
    have h := supportValueSeq_succ_zero (N := 3) (by norm_num) (1 / 2) betaHat
    change β 1 = betaHat ⟨0, by norm_num⟩ at h
    rw [h]; norm_num [betaHat]
  have h2 : β 2 = 2 := by
    have h := supportValueSeq_succ_of_pos (N := 3) (1 / 2) betaHat (k := ⟨1, by norm_num⟩)
      (by norm_num)
    change β 2 = max (1 / 2 * β 1) (betaHat ⟨1, by norm_num⟩) at h
    rw [h, h1]; norm_num [betaHat]
  have h3 : β 3 = 1 := by
    have h := supportValueSeq_succ_of_pos (N := 3) (1 / 2) betaHat (k := ⟨2, by norm_num⟩)
      (by norm_num)
    change β 3 = max (1 / 2 * β 2) (betaHat ⟨2, by norm_num⟩) at h
    rw [h, h2]; norm_num [betaHat]
  exact ⟨h0, h1, h2, h3⟩

/-- **Sharpness of `γ > 0` in Theorem 1 under totalized real division**:
in Lean, `νp / 0^2 = 0`, so the (5,5) block of `funnelLMIMatrix` becomes `0` when `γ = 0`.
Taking `nx = nu = nw = np = nq = 1` with `A = 0, B = 0, E = 0, F = 0, C = 1, D = 0, G = 0`,
`Q = 1, Qnext = 1, Y = 0, α = 1, νp = 1, lamW = 1/2, γ = 0`, the S-procedure inequality
`lyapunovSProcedureMatrix ... ≤ 0` holds, while the totalized `funnelLMIMatrix` is NOT positive
semidefinite. This confirms that `funnelLMIMatrix_posSemidef_iff_sProcedure` genuinely requires
`γ > 0`. -/
theorem exists_lmi_gamma_zero_counterexample :
    ∃ (A B E F C D G Q Qnext Y : Matrix (Fin 1) (Fin 1) ℝ) (α νp lamW : ℝ),
      Q.PosDef ∧ Qnext.PosDef ∧ 0 < α ∧ α ≤ 1 ∧ 0 < νp ∧ 0 < lamW ∧
      lyapunovSProcedureMatrix A B E F C D G Q Qnext (Y * Q⁻¹) α 0 νp⁻¹ lamW ≤ 0 ∧
      ¬ (funnelLMIMatrix A B E F C D G Q Qnext Y α 0 νp lamW).PosSemidef := by
  refine ⟨0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1 / 2,
    Matrix.PosDef.one, Matrix.PosDef.one, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_⟩
  · rw [Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
    refine ⟨?_, fun z ↦ ?_⟩
    · rw [Matrix.IsSymm, lyapunovSProcedureMatrix_def]
      ext (i | i | i) (j | j | j) <;> (fin_cases i; fin_cases j; simp)
    · rw [lyapunovSProcedureMatrix_def]
      simp only [Matrix.zero_mul, add_zero, inv_one, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, zero_smul, Matrix.sub_mulVec, dotProduct_sub]
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.mul_apply]
      nlinarith [sq_nonneg (z (Sum.inl 0)), sq_nonneg (z (Sum.inr (Sum.inl 0))),
        sq_nonneg (z (Sum.inr (Sum.inr 0)))]
  · intro hpsd
    let v : LMIIndex 1 1 1 1 → ℝ :=
      Sum.elim (Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0)))
        (Sum.elim (fun _ ↦ 0) (fun _ ↦ -2))
    have hnn : 0 ≤ star v ⬝ᵥ funnelLMIMatrix (nu := 1) (0 : Matrix (Fin 1) (Fin 1) ℝ)
        0 0 0 1 0 0 1 1 0 1 0 1 (1 / 2) *ᵥ v := hpsd.dotProduct_mulVec_nonneg v
    have hval :
        star v ⬝ᵥ funnelLMIMatrix (nu := 1) (0 : Matrix (Fin 1) (Fin 1) ℝ)
          0 0 0 1 0 0 1 1 0 1 0 1 (1 / 2) *ᵥ v = -(7 / 2 : ℝ) := by
      rw [star_trivial, funnelLMIMatrix_dotProduct_mulVec]
      simp [dotProduct]
      norm_num
    linarith

end Sharpness

end Papers.arxiv_2209_03535
