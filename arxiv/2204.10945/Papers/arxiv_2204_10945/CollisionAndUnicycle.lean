module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaskaran Grover, Nishant Mohanty, Wenhao
   Luo, Changliu Liu, Katia Sycara, "Noncooperative Herding With Control Barrier Functions:
   Theory and Experiments", arXiv:2204.10945 (v1), https://arxiv.org/abs/2204.10945. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10945.HerdingCBF
import PaperLib.Analysis.ODE.ControlBarrier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Pairwise Collision-Avoidance CBF Constraints and Unicycle Feedback Linearization

Formalization of the pairwise dog–sheep collision avoidance control barrier functions
(Section IV-A, `\eqref{collisioncon1}`–`\eqref{dog_control_with_col}`) and the
unicycle-to-single-integrator feedback linearization (`\eqref{omega}`, Section V-C) from Grover,
Mohanty, Luo, Liu, and Sycara, *Noncooperative Herding With Control Barrier Functions: Theory and
Experiments* (`arXiv:2204.10945v1`).

## Main declarations

* `Papers.arxiv_2204_10945.collisionBarrier`: pairwise sheep–dog safety index
  $b^{ik}(\boldsymbol{x}_{S_i}, \boldsymbol{x}_{D_k}) =
  \|\boldsymbol{x}_{S_i} - \boldsymbol{x}_{D_k}\|^2 - R_S^2$.
* `Papers.arxiv_2204_10945.collisionConstraint_iff_firstOrderCBF`: equivalence between the
  affine collision constraint
  $A^C_{ik} \boldsymbol{u}_D^{all} \le b^C_{ik}$ (`\eqref{collisioncon1}`)
  and the first-order CBF inequality $\dot{b}^{ik} + \gamma b^{ik} \ge 0$.
* `Papers.arxiv_2204_10945.collision_avoidance_invariant`: forward invariance of the pairwise
  collision-free set $\|\boldsymbol{x}_{S_i}(t) - \boldsymbol{x}_{D_k}(t)\| \ge R_S$.
* `Papers.arxiv_2204_10945.combinedFeasibleSet`, `existsUnique_minNorm_combinedControl`, and
  `closedLoop_herding_and_collision_invariant`: joint quadratic program
  (`\eqref{dog_control_with_col}`) and simultaneous forward invariance of protected zones and
  collision avoidance.
* `Papers.arxiv_2204_10945.unicycleOffsetPoint`, `unicycleDecouplingMatrix`,
  `unicycleDecouplingInv`, `hasDerivWithinAt_unicycleOffsetPoint`, and
  `unicycle_feedbackLinearization_velocity`: body-frame offset kinematics and feedback linearization
  $\dot{\boldsymbol{x}} = M(\theta, d)(v, \omega)^T = \tilde{\boldsymbol{u}}$ (`\eqref{omega}`).
* `Papers.arxiv_2204_10945.closedLoop_herding_and_collision_nonvacuity` and
  `unicycle_feedbackLinearization_nonvacuity`: unconditional non-degenerate joint-hypothesis
  non-vacuity witnesses for the combined herding/collision-avoidance controller and unicycle
  feedback linearization.

## Source correspondence

* `root.tex`, Section IV-A
  (`\eqref{collisioncon1}`–`\eqref{dog_control_with_col}`, `root.tex:323-367`) and Section V-C
  (`\eqref{omega}`, `root.tex:547-582`).
-/

@[expose] public section

namespace Papers.arxiv_2204_10945

open Filter Set Topology
open scoped RealInnerProductSpace

/-- Pairwise sheep–dog collision safety index
$b^{ik}(\boldsymbol{x}_{S_i}, \boldsymbol{x}_{D_k}) =
\|\boldsymbol{x}_{S_i} - \boldsymbol{x}_{D_k}\|^2 - R_S^2$ (`root.tex:326`). -/
noncomputable def collisionBarrier (rS : ℝ) (xSi xDk : Vec2) : ℝ :=
  ‖xSi - xDk‖ ^ 2 - rS ^ 2

theorem collisionBarrier_def (rS : ℝ) (xSi xDk : Vec2) :
    collisionBarrier rS xSi xDk = ‖xSi - xDk‖ ^ 2 - rS ^ 2 := rfl

/-- For $R_S \ge 0$, $b^{ik}(\boldsymbol{x}_{S_i}, \boldsymbol{x}_{D_k}) \ge 0$ iff
$\|\boldsymbol{x}_{S_i} - \boldsymbol{x}_{D_k}\| \ge R_S$. -/
theorem collisionBarrier_nonneg_iff {rS : ℝ} (hrS : 0 ≤ rS) {xSi xDk : Vec2} :
    0 ≤ collisionBarrier rS xSi xDk ↔ rS ≤ ‖xSi - xDk‖ := by
  rw [collisionBarrier_def, sub_nonneg]
  exact sq_le_sq₀ hrS (norm_nonneg _)

/-- For $R_S \ge 0$, $b^{ik}(\boldsymbol{x}_{S_i}, \boldsymbol{x}_{D_k}) > 0$ iff
$\|\boldsymbol{x}_{S_i} - \boldsymbol{x}_{D_k}\| > R_S$. -/
theorem collisionBarrier_pos_iff {rS : ℝ} (hrS : 0 ≤ rS) {xSi xDk : Vec2} :
    0 < collisionBarrier rS xSi xDk ↔ rS < ‖xSi - xDk‖ := by
  rw [collisionBarrier_def, sub_pos]
  exact sq_lt_sq₀ hrS (norm_nonneg _)

/-- Time derivative $\dot{b}^{ik}(\boldsymbol{x}_S, \boldsymbol{x}_D, \boldsymbol{u}_D) =
2\langle \boldsymbol{x}_{S_i} - \boldsymbol{x}_{D_k},
\boldsymbol{f}_i(\boldsymbol{x}_S, \boldsymbol{x}_D) - \boldsymbol{u}_{D_k} \rangle$
of the pairwise collision barrier. -/
noncomputable def collisionBarrierDot {n m : ℕ} (kS kG kD rS : ℝ) (xG : Vec2)
    (i : Fin n) (k : Fin m) (xS : Fin n → Vec2) (xD : Fin m → Vec2) (uD : DogVelSpace m) : ℝ :=
  2 * ⟪xS i - xD k, sheepField kS kG kD rS xG i xS xD - uD k⟫

theorem collisionBarrierDot_def {n m : ℕ} (kS kG kD rS : ℝ) (xG : Vec2)
    (i : Fin n) (k : Fin m) (xS : Fin n → Vec2) (xD : Fin m → Vec2) (uD : DogVelSpace m) :
    collisionBarrierDot kS kG kD rS xG i k xS xD uD =
      2 * ⟪xS i - xD k, sheepField kS kG kD rS xG i xS xD - uD k⟫ := rfl

/-- Along any trajectory solving $\dot{\boldsymbol{x}}_{S_i} = \boldsymbol{f}_i$ and
$\dot{\boldsymbol{x}}_{D_k} = \boldsymbol{u}_{D_k}$, $b^{ik}(t)$ has right derivative
`collisionBarrierDot`. -/
theorem hasDerivWithinAt_collisionBarrier_comp {n m : ℕ} (kS kG kD rS : ℝ) (xG : Vec2)
    (i : Fin n) (k : Fin m) {xS : ℝ → Fin n → Vec2} {xD : ℝ → Fin m → Vec2}
    {uD : ℝ → DogVelSpace m}
    (hxS : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xS s i)
      (sheepField kS kG kD rS xG i (xS t) (xD t)) (Ici 0) t)
    (hxD : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xD s k) (uD t k) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ collisionBarrier rS (xS s i) (xD s k))
      (collisionBarrierDot kS kG kD rS xG i k (xS t) (xD t) (uD t)) (Ici 0) t := by
  have heq : (fun s ↦ collisionBarrier rS (xS s i) (xD s k)) =
      fun s ↦ ‖(xS s i - xD s k) - (0 : Vec2)‖ ^ 2 - rS ^ 2 := by
    ext s
    simp only [collisionBarrier_def, sub_zero]
  rw [heq]
  have hdiff : HasDerivWithinAt (fun s ↦ xS s i - xD s k)
      (sheepField kS kG kD rS xG i (xS t) (xD t) - uD t k) (Ici 0) t :=
    (hxS t ht).sub (hxD t ht)
  have hd := ((TauCeti.hasFDerivAt_norm_sq_sub (0 : Vec2) (xS t i - xD t k)).comp_hasDerivWithinAt
    t hdiff).sub_const (rS ^ 2)
  refine hd.congr_deriv ?_
  simp only [sub_zero, FunLike.coe_smul, Pi.smul_apply, coe_innerSL_apply,
    collisionBarrierDot_def, nsmul_eq_mul, Nat.cast_ofNat]

/-- Left-hand side $A^C_{ik} \boldsymbol{u}_D^{all} =
\langle \boldsymbol{x}_{S_i} - \boldsymbol{x}_{D_k}, \boldsymbol{u}_{D_k} \rangle$
of the affine collision avoidance constraint (`\eqref{collisioncon1}`). -/
noncomputable def collisionConstraintLHS {n m : ℕ} (i : Fin n) (k : Fin m)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2) (uD : DogVelSpace m) : ℝ :=
  ⟪xS i - xD k, uD k⟫

theorem collisionConstraintLHS_def {n m : ℕ} (i : Fin n) (k : Fin m)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2) (uD : DogVelSpace m) :
    collisionConstraintLHS i k xS xD uD = ⟪xS i - xD k, uD k⟫ := rfl

/-- Right-hand side $b^C_{ik} = \frac{\gamma}{2} b^{ik} +
\langle \boldsymbol{x}_{S_i} - \boldsymbol{x}_{D_k}, \boldsymbol{f}_i \rangle$
of the affine collision avoidance constraint (`\eqref{collisioncon1}`). -/
noncomputable def collisionConstraintRHS {n m : ℕ} (kS kG kD rS : ℝ) (xG : Vec2) (γ : ℝ)
    (i : Fin n) (k : Fin m) (xS : Fin n → Vec2) (xD : Fin m → Vec2) : ℝ :=
  γ / 2 * collisionBarrier rS (xS i) (xD k) +
    ⟪xS i - xD k, sheepField kS kG kD rS xG i xS xD⟫

theorem collisionConstraintRHS_def {n m : ℕ} (kS kG kD rS : ℝ) (xG : Vec2) (γ : ℝ)
    (i : Fin n) (k : Fin m) (xS : Fin n → Vec2) (xD : Fin m → Vec2) :
    collisionConstraintRHS kS kG kD rS xG γ i k xS xD =
      γ / 2 * collisionBarrier rS (xS i) (xD k) +
        ⟪xS i - xD k, sheepField kS kG kD rS xG i xS xD⟫ := rfl

/-- Equivalence between the affine collision constraint
$A^C_{ik} \boldsymbol{u}_D^{all} \le b^C_{ik}$ (`\eqref{collisioncon1}`) and the first-order CBF
inequality $\dot{b}^{ik} + \gamma b^{ik} \ge 0$ (`root.tex:331`). -/
theorem collisionConstraint_iff_firstOrderCBF {n m : ℕ} (kS kG kD rS : ℝ) (xG : Vec2) (γ : ℝ)
    (i : Fin n) (k : Fin m) (xS : Fin n → Vec2) (xD : Fin m → Vec2) (uD : DogVelSpace m) :
    collisionConstraintLHS i k xS xD uD ≤
      collisionConstraintRHS kS kG kD rS xG γ i k xS xD ↔
      0 ≤ collisionBarrierDot kS kG kD rS xG i k xS xD uD +
        γ * collisionBarrier rS (xS i) (xD k) := by
  rw [collisionConstraintLHS_def, collisionConstraintRHS_def, collisionBarrierDot_def,
    inner_sub_right]
  constructor <;> intro h <;> linarith

/-- **Pairwise sheep–dog collision avoidance invariance** (`root.tex:329-332`): if $R_S \ge 0$,
every sheep–dog pair $(i, k)$ starts at distance $\ge R_S$, and $\dot{b}^{ik} + \gamma b^{ik} \ge 0$
for all $t \ge 0$, then $\|\boldsymbol{x}_{S_i}(t) - \boldsymbol{x}_{D_k}(t)\| \ge R_S$ for all
$t \ge 0$ and all $(i, k)$. -/
theorem collision_avoidance_invariant {n m : ℕ} (kS kG kD rS : ℝ) (xG : Vec2) (γ : ℝ)
    (hrS : 0 ≤ rS) {xS : ℝ → Fin n → Vec2} {xD : ℝ → Fin m → Vec2} {uD : ℝ → DogVelSpace m}
    (hxS : ∀ i, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xS s i)
      (sheepField kS kG kD rS xG i (xS t) (xD t)) (Ici 0) t)
    (hxD : ∀ k, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xD s k) (uD t k) (Ici 0) t)
    (hinit : ∀ i : Fin n, ∀ k : Fin m, rS ≤ ‖xS 0 i - xD 0 k‖)
    (hcbf : ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin n, ∀ k : Fin m,
      0 ≤ collisionBarrierDot kS kG kD rS xG i k (xS t) (xD t) (uD t) +
        γ * collisionBarrier rS (xS t i) (xD t k)) :
    ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin n, ∀ k : Fin m, rS ≤ ‖xS t i - xD t k‖ := by
  intro t ht i k
  let b : ℝ → ℝ := fun s ↦ collisionBarrier rS (xS s i) (xD s k)
  have hb_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt b
      (collisionBarrierDot kS kG kD rS xG i k (xS s) (xD s) (uD s)) (Ici 0) s := fun s hs ↦
    hasDerivWithinAt_collisionBarrier_comp kS kG kD rS xG i k (hxS i) (hxD k) hs
  have hnegb := ODE.barrier_le_mul_exp_of_hasDerivWithinAt (g := fun s ↦ -b s)
    (g' := fun s ↦ -collisionBarrierDot kS kG kD rS xG i k (xS s) (xD s) (uD s)) (α := γ)
    (fun s hs ↦ (hb_deriv s hs).neg.continuousWithinAt)
    (fun s hs ↦ ((hb_deriv s hs).neg).mono (Ici_subset_Ici.mpr hs))
    (fun s hs ↦ by
      have h1 := hcbf s hs i k
      linarith)
    ht
  have hb₀ : 0 ≤ b 0 := (collisionBarrier_nonneg_iff hrS).mpr (hinit i k)
  have hb_nonneg : 0 ≤ b t := by
    have h0 : b 0 * Real.exp (-γ * t) ≤ b t := by linarith [hnegb.1]
    exact (mul_nonneg hb₀ (Real.exp_pos _).le).trans h0
  exact (collisionBarrier_nonneg_iff hrS).mp hb_nonneg

/-- Polyhedral feasible velocity set $\{\boldsymbol{u}_D^{all} \in \mathbb{R}^{2m} \mid
\mathcal{A}^C \boldsymbol{u}_D^{all} \le \boldsymbol{b}^C\}$ (`\eqref{allcol}`) for pairwise
dog–sheep collision avoidance. -/
noncomputable def collisionFeasibleSet {n m : ℕ} (kS kG kD rS : ℝ) (xG : Vec2) (γ : ℝ)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2) : Set (DogVelSpace m) :=
  {uD : DogVelSpace m | ∀ (i : Fin n) (k : Fin m),
    collisionConstraintLHS i k xS xD uD ≤
      collisionConstraintRHS kS kG kD rS xG γ i k xS xD}

theorem collisionFeasibleSet_def {n m : ℕ} (kS kG kD rS : ℝ) (xG : Vec2) (γ : ℝ)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2) :
    collisionFeasibleSet kS kG kD rS xG γ xS xD =
      {uD : DogVelSpace m | ∀ (i : Fin n) (k : Fin m),
        collisionConstraintLHS i k xS xD uD ≤
          collisionConstraintRHS kS kG kD rS xG γ i k xS xD} := rfl

@[simp]
theorem mem_collisionFeasibleSet_iff {n m : ℕ} {kS kG kD rS : ℝ} {xG : Vec2} {γ : ℝ}
    {xS : Fin n → Vec2} {xD : Fin m → Vec2} {uD : DogVelSpace m} :
    uD ∈ collisionFeasibleSet kS kG kD rS xG γ xS xD ↔
      ∀ (i : Fin n) (k : Fin m), collisionConstraintLHS i k xS xD uD ≤
        collisionConstraintRHS kS kG kD rS xG γ i k xS xD := Iff.rfl

/-- `collisionConstraintLHS` is an ℝ-linear functional on `DogVelSpace m`. -/
noncomputable def collisionConstraintLinearMap {n m : ℕ} (i : Fin n) (k : Fin m)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2) : DogVelSpace m →ₗ[ℝ] ℝ where
  toFun uD := collisionConstraintLHS i k xS xD uD
  map_add' u₁ u₂ := by
    simp only [collisionConstraintLHS_def, PiLp.add_apply, inner_add_right]
  map_smul' c u := by
    simp only [collisionConstraintLHS_def, PiLp.smul_apply, inner_smul_right, smul_eq_mul,
      RingHom.id_apply]

theorem collisionConstraintLinearMap_apply {n m : ℕ} (i : Fin n) (k : Fin m)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2) (uD : DogVelSpace m) :
    collisionConstraintLinearMap i k xS xD uD = collisionConstraintLHS i k xS xD uD := rfl

/-- The collision avoidance feasible velocity set `collisionFeasibleSet` is closed. -/
theorem isClosed_collisionFeasibleSet {n m : ℕ} (kS kG kD rS : ℝ) (xG : Vec2) (γ : ℝ)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2) :
    IsClosed (collisionFeasibleSet kS kG kD rS xG γ xS xD) := by
  have heq : collisionFeasibleSet kS kG kD rS xG γ xS xD =
      ⋂ (i : Fin n) (k : Fin m), {uD : DogVelSpace m |
        collisionConstraintLHS i k xS xD uD ≤
          collisionConstraintRHS kS kG kD rS xG γ i k xS xD} := by
    ext uD
    simp
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun k ↦ isClosed_le ?_ continuous_const
  unfold collisionConstraintLHS
  have hproj : Continuous (fun uD : DogVelSpace m ↦ uD k) :=
    LipschitzWith.continuous (K := 1) fun u v ↦ by
      simpa only [edist_dist, dist_eq_norm, ENNReal.coe_one, one_mul, PiLp.sub_apply] using
        ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (u - v) k)
  exact Continuous.inner continuous_const hproj

/-- The collision avoidance feasible velocity set `collisionFeasibleSet` is convex. -/
theorem convex_collisionFeasibleSet {n m : ℕ} (kS kG kD rS : ℝ) (xG : Vec2) (γ : ℝ)
    (xS : Fin n → Vec2) (xD : Fin m → Vec2) :
    Convex ℝ (collisionFeasibleSet kS kG kD rS xG γ xS xD) := by
  have heq : collisionFeasibleSet kS kG kD rS xG γ xS xD =
      ⋂ (i : Fin n) (k : Fin m), {uD : DogVelSpace m |
        collisionConstraintLinearMap i k xS xD uD ≤
          collisionConstraintRHS kS kG kD rS xG γ i k xS xD} := by
    ext uD
    simp [collisionConstraintLinearMap_apply]
  rw [heq]
  exact convex_iInter fun i ↦ convex_iInter fun k ↦ convex_halfSpace_le
    (collisionConstraintLinearMap i k xS xD).isLinear
    (collisionConstraintRHS kS kG kD rS xG γ i k xS xD)

/-- Combined polyhedral feasible velocity set $\{\boldsymbol{u}_D^{all} \in \mathbb{R}^{2m} \mid
\mathcal{A}^H \boldsymbol{u}_D^{all} \le \boldsymbol{b}^H \wedge
\mathcal{A}^C \boldsymbol{u}_D^{all} \le \boldsymbol{b}^C\}$ (`\eqref{dog_control_with_col}`). -/
noncomputable def combinedFeasibleSet {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2)
    (rP α β γ : ℝ) (xS : Fin n → Vec2) (xD : Fin m → Vec2) : Set (DogVelSpace m) :=
  herdingFeasibleSet kS kG kD rS xG xP rP α β xS xD ∩
    collisionFeasibleSet kS kG kD rS xG γ xS xD

theorem combinedFeasibleSet_def {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2)
    (rP α β γ : ℝ) (xS : Fin n → Vec2) (xD : Fin m → Vec2) :
    combinedFeasibleSet kS kG kD rS xG xP rP α β γ xS xD =
      herdingFeasibleSet kS kG kD rS xG xP rP α β xS xD ∩
        collisionFeasibleSet kS kG kD rS xG γ xS xD := rfl

theorem isClosed_combinedFeasibleSet {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2)
    (rP α β γ : ℝ) (xS : Fin n → Vec2) (xD : Fin m → Vec2) :
    IsClosed (combinedFeasibleSet kS kG kD rS xG xP rP α β γ xS xD) :=
  (isClosed_herdingFeasibleSet kS kG kD rS xG xP rP α β xS xD).inter
    (isClosed_collisionFeasibleSet kS kG kD rS xG γ xS xD)

theorem convex_combinedFeasibleSet {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2)
    (rP α β γ : ℝ) (xS : Fin n → Vec2) (xD : Fin m → Vec2) :
    Convex ℝ (combinedFeasibleSet kS kG kD rS xG xP rP α β γ xS xD) :=
  (convex_herdingFeasibleSet kS kG kD rS xG xP rP α β xS xD).inter
    (convex_collisionFeasibleSet kS kG kD rS xG γ xS xD)

/-- **Existence and uniqueness of the combined herding + collision-avoidance QP controller**
(`\eqref{dog_control_with_col}`): whenever `combinedFeasibleSet` is nonempty, there exists a unique
minimum-norm velocity vector $\boldsymbol{u}_D^{*all}$. -/
theorem existsUnique_minNorm_combinedControl {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2)
    (rP α β γ : ℝ) (xS : Fin n → Vec2) (xD : Fin m → Vec2)
    (hne : (combinedFeasibleSet kS kG kD rS xG xP rP α β γ xS xD).Nonempty) :
    ∃! uStar : DogVelSpace m,
      uStar ∈ combinedFeasibleSet kS kG kD rS xG xP rP α β γ xS xD ∧
      ∀ u ∈ combinedFeasibleSet kS kG kD rS xG xP rP α β γ xS xD, ‖uStar‖ ^ 2 ≤ ‖u‖ ^ 2 :=
  existsUnique_minNorm_of_isClosed_convex hne
    (isClosed_combinedFeasibleSet kS kG kD rS xG xP rP α β γ xS xD)
    (convex_combinedFeasibleSet kS kG kD rS xG xP rP α β γ xS xD)

/-- **Simultaneous protected-zone invariance and collision avoidance**
(`\eqref{dog_control_with_col}`): when $R_p \ge 0$, $R_S > 0$, all sheep start in $\mathcal{P}^c$
with $p_1 > -\dot{h}_i(0)/h_i(0)$, all sheep–dog pairs start at distance $\ge R_S$, and the dog
velocity controller remains in `combinedFeasibleSet`, both protected-zone invariance and
collision-free separation hold for all $t \ge 0$. -/
theorem closedLoop_herding_and_collision_invariant {n m : ℕ} (kS kG kD rS : ℝ) (xG xP : Vec2)
    (rP p₁ p₂ γ : ℝ) (hrP : 0 ≤ rP) (hrS : 0 < rS)
    {xS : ℝ → Fin n → Vec2} {xD : ℝ → Fin m → Vec2} {uD : ℝ → DogVelSpace m}
    (hxS : ∀ j, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xS s j)
      (sheepField kS kG kD rS xG j (xS t) (xD t)) (Ici 0) t)
    (hxD : ∀ k, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xD s k) (uD t k) (Ici 0) t)
    (hSS : ∀ t ∈ Ici (0 : ℝ), ∀ a b : Fin n, a ≠ b → xS t a ≠ xS t b)
    (hp₁ : ∀ i : Fin n,
      -zoneBarrierDot kS kG kD rS xG xP i (xS 0) (xD 0) / zoneBarrier xP rP (xS 0 i) < p₁)
    (hinitCol : ∀ i : Fin n, ∀ k : Fin m, rS ≤ ‖xS 0 i - xD 0 k‖)
    (hfeas : ∀ t ∈ Ici (0 : ℝ),
      uD t ∈ combinedFeasibleSet kS kG kD rS xG xP rP (p₁ + p₂) (p₁ * p₂) γ (xS t) (xD t)) :
    IsProtectedZoneInvariant xP rP xS ∧
      ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin n, ∀ k : Fin m, rS ≤ ‖xS t i - xD t k‖ := by
  have hcol : ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin n, ∀ k : Fin m, rS ≤ ‖xS t i - xD t k‖ :=
    collision_avoidance_invariant kS kG kD rS xG γ hrS.le hxS hxD hinitCol fun t ht i k ↦
      (collisionConstraint_iff_firstOrderCBF kS kG kD rS xG γ i k (xS t) (xD t) (uD t)).mp
        (mem_collisionFeasibleSet_iff.mp (hfeas t ht).2 i k)
  refine ⟨?_, hcol⟩
  refine secondOrderCBF_protectedZone_invariant kS kG kD rS xG xP rP p₁ p₂ hrP hxS hxD hSS
    ?_ hp₁ ?_
  · intro t ht j k heq
    have hge := hcol t ht j k
    rw [heq, sub_self, norm_zero] at hge
    linarith
  · intro t ht i
    exact (herdingConstraint_iff_secondOrderCBF kS kG kD rS xG xP rP (p₁ + p₂) (p₁ * p₂)
      i (xS t) (xD t) (uD t)).mp (mem_herdingFeasibleSet_iff.mp (hfeas t ht).1 i)

/-- Body-frame offset point $\boldsymbol{x}_{\text{off}}(x, y, \theta, d) =
(x + d\cos\theta,\; y + d\sin\theta)^T \in \mathbb{R}^2$ at distance $d$ along the body $x_b$-axis
of a unicycle robot (`\eqref{omega}`, `root.tex:563-566`). -/
noncomputable def unicycleOffsetPoint (d x y θ : ℝ) : Vec2 :=
  WithLp.toLp 2 ![x + d * Real.cos θ, y + d * Real.sin θ]

theorem unicycleOffsetPoint_def (d x y θ : ℝ) :
    unicycleOffsetPoint d x y θ = WithLp.toLp 2 ![x + d * Real.cos θ, y + d * Real.sin θ] := rfl

/-- Feedback-linearization decoupling matrix
$M(\theta, d) = \begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta \end{pmatrix}
\begin{pmatrix} 1 & 0 \\ 0 & d \end{pmatrix}$ (`\eqref{omega}`, `root.tex:567-573`). -/
noncomputable def unicycleDecouplingMatrix (θ d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] * !![1, 0; 0, d]

theorem unicycleDecouplingMatrix_def (θ d : ℝ) :
    unicycleDecouplingMatrix θ d =
      !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] * !![1, 0; 0, d] := rfl

/-- Explicit inverse $M(\theta, d)^{-1} = \begin{pmatrix} \cos\theta & \sin\theta \\
-\frac{\sin\theta}{d} & \frac{\cos\theta}{d} \end{pmatrix}$ for $d \neq 0$
(`\eqref{omega}`, `root.tex:580`). -/
noncomputable def unicycleDecouplingInv (θ d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, Real.sin θ; -Real.sin θ / d, Real.cos θ / d]

theorem unicycleDecouplingInv_def (θ d : ℝ) :
    unicycleDecouplingInv θ d = !![Real.cos θ, Real.sin θ; -Real.sin θ / d, Real.cos θ / d] := rfl

/-- Determinant $\det M(\theta, d) = d$ of the unicycle decoupling matrix. -/
theorem unicycleDecouplingMatrix_det (θ d : ℝ) :
    (unicycleDecouplingMatrix θ d).det = d := by
  simp only [unicycleDecouplingMatrix_def, Matrix.det_mul, Matrix.det_fin_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  calc
    (Real.cos θ * Real.cos θ - -Real.sin θ * Real.sin θ) * (1 * d - 0 * 0)
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * d := by ring
    _ = d := by rw [Real.cos_sq_add_sin_sq θ, one_mul]

/-- Right inverse identity $M(\theta, d) M(\theta, d)^{-1} = I_2$ whenever $d \neq 0$. -/
theorem unicycleDecouplingMatrix_mul_inv (θ : ℝ) {d : ℝ} (hd : d ≠ 0) :
    unicycleDecouplingMatrix θ d * unicycleDecouplingInv θ d = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [unicycleDecouplingMatrix_def, unicycleDecouplingInv_def, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      ↓reduceIte, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply]
  · calc
      (Real.cos θ * 1 + -Real.sin θ * 0) * Real.cos θ +
          (Real.cos θ * 0 + -Real.sin θ * d) * (-Real.sin θ / d)
        = Real.cos θ ^ 2 + Real.sin θ ^ 2 := by field_simp [hd]; ring
      _ = 1 := Real.cos_sq_add_sin_sq θ
  · field_simp [hd]
    ring
  · field_simp [hd]
    ring
  · calc
      (Real.sin θ * 1 + Real.cos θ * 0) * Real.sin θ +
          (Real.sin θ * 0 + Real.cos θ * d) * (Real.cos θ / d)
        = Real.cos θ ^ 2 + Real.sin θ ^ 2 := by field_simp [hd]; ring
      _ = 1 := Real.cos_sq_add_sin_sq θ

/-- Left inverse identity $M(\theta, d)^{-1} M(\theta, d) = I_2$ whenever $d \neq 0$. -/
theorem unicycleDecouplingInv_mul_matrix (θ : ℝ) {d : ℝ} (hd : d ≠ 0) :
    unicycleDecouplingInv θ d * unicycleDecouplingMatrix θ d = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [unicycleDecouplingMatrix_def, unicycleDecouplingInv_def, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      ↓reduceIte, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply]
  · calc
      Real.cos θ * (Real.cos θ * 1 + -Real.sin θ * 0) +
          Real.sin θ * (Real.sin θ * 1 + Real.cos θ * 0)
        = Real.cos θ ^ 2 + Real.sin θ ^ 2 := by ring
      _ = 1 := Real.cos_sq_add_sin_sq θ
  · ring
  · field_simp [hd]
    ring
  · calc
      -Real.sin θ / d * (Real.cos θ * 0 + -Real.sin θ * d) +
          Real.cos θ / d * (Real.sin θ * 0 + Real.cos θ * d)
        = Real.cos θ ^ 2 + Real.sin θ ^ 2 := by field_simp [hd]; ring
      _ = 1 := Real.cos_sq_add_sin_sq θ

/-- **Unicycle offset-point kinematics** (`\eqref{omega}`, `root.tex:567-576`): along any trajectory
solving $\dot{x} = v\cos\theta$, $\dot{y} = v\sin\theta$, $\dot{\theta} = \omega$, the body-frame
offset point satisfies
$\dot{\boldsymbol{x}}_{\text{off}}(t) = M(\theta(t), d) (v(t), \omega(t))^T$. -/
theorem hasDerivWithinAt_unicycleOffsetPoint (d : ℝ) {x y θ v ω : ℝ → ℝ}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (v t * Real.cos (θ t)) (Ici 0) t)
    (hy : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (v t * Real.sin (θ t)) (Ici 0) t)
    (hθ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt θ (ω t) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ unicycleOffsetPoint d (x s) (y s) (θ s))
      ((unicycleDecouplingMatrix (θ t) d).toEuclideanLin (WithLp.toLp 2 ![v t, ω t]))
      (Ici 0) t := by
  let e₀ : Vec2 := WithLp.toLp 2 ![1, 0]
  let e₁ : Vec2 := WithLp.toLp 2 ![0, 1]
  have heq : (fun s ↦ unicycleOffsetPoint d (x s) (y s) (θ s)) =
      fun s ↦ (x s + d * Real.cos (θ s)) • e₀ + (y s + d * Real.sin (θ s)) • e₁ := by
    ext s j
    fin_cases j <;> simp [unicycleOffsetPoint_def, e₀, e₁]
  rw [heq]
  have hcos : HasDerivWithinAt (fun s ↦ Real.cos (θ s)) (-Real.sin (θ t) * ω t) (Ici 0) t :=
    (Real.hasDerivAt_cos (θ t)).comp_hasDerivWithinAt t (hθ t ht)
  have hsin : HasDerivWithinAt (fun s ↦ Real.sin (θ s)) (Real.cos (θ t) * ω t) (Ici 0) t :=
    (Real.hasDerivAt_sin (θ t)).comp_hasDerivWithinAt t (hθ t ht)
  have hx_tot : HasDerivWithinAt (fun s ↦ x s + d * Real.cos (θ s))
      (v t * Real.cos (θ t) + d * (-Real.sin (θ t) * ω t)) (Ici 0) t :=
    (hx t ht).add (hcos.const_mul d)
  have hy_tot : HasDerivWithinAt (fun s ↦ y s + d * Real.sin (θ s))
      (v t * Real.sin (θ t) + d * (Real.cos (θ t) * ω t)) (Ici 0) t :=
    (hy t ht).add (hsin.const_mul d)
  have htot := (hx_tot.smul_const e₀).add (hy_tot.smul_const e₁)
  refine htot.congr_deriv ?_
  ext j
  fin_cases j
  · change (v t * Real.cos (θ t) + d * (-Real.sin (θ t) * ω t)) * e₀.ofLp 0 +
        (v t * Real.sin (θ t) + d * (Real.cos (θ t) * ω t)) * e₁.ofLp 0 =
      ∑ b : Fin 2, unicycleDecouplingMatrix (θ t) d 0 b * (WithLp.toLp 2 ![v t, ω t]).ofLp b
    simp only [unicycleDecouplingMatrix_def, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, e₀, e₁]
    ring
  · change (v t * Real.cos (θ t) + d * (-Real.sin (θ t) * ω t)) * e₀.ofLp 1 +
        (v t * Real.sin (θ t) + d * (Real.cos (θ t) * ω t)) * e₁.ofLp 1 =
      ∑ b : Fin 2, unicycleDecouplingMatrix (θ t) d 1 b * (WithLp.toLp 2 ![v t, ω t]).ofLp b
    simp only [unicycleDecouplingMatrix_def, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, e₀, e₁]
    ring

/-- **Feedback-linearized single-integrator tracking** (`\eqref{omega}`, `root.tex:577-581`):
for $d \neq 0$, mapping the desired single-integrator velocity
$\tilde{\boldsymbol{u}}(t) \in \mathbb{R}^2$ to
$(v(t), \omega(t))^T = M(\theta(t), d)^{-1} \tilde{\boldsymbol{u}}(t)$ yields
$\dot{\boldsymbol{x}}_{\text{off}}(t) = \tilde{\boldsymbol{u}}(t)$. -/
theorem unicycle_feedbackLinearization_velocity {d : ℝ} (hd : d ≠ 0) {x y θ : ℝ → ℝ}
    {uTilde : ℝ → Vec2}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x
      (((unicycleDecouplingInv (θ t) d).toEuclideanLin (uTilde t)).ofLp 0 * Real.cos (θ t))
      (Ici 0) t)
    (hy : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y
      (((unicycleDecouplingInv (θ t) d).toEuclideanLin (uTilde t)).ofLp 0 * Real.sin (θ t))
      (Ici 0) t)
    (hθ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt θ
      (((unicycleDecouplingInv (θ t) d).toEuclideanLin (uTilde t)).ofLp 1) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ unicycleOffsetPoint d (x s) (y s) (θ s)) (uTilde t) (Ici 0) t := by
  have hd_off := hasDerivWithinAt_unicycleOffsetPoint d hx hy hθ ht
  refine hd_off.congr_deriv ?_
  have hvec : WithLp.toLp 2 ![((unicycleDecouplingInv (θ t) d).toEuclideanLin (uTilde t)).ofLp 0,
      ((unicycleDecouplingInv (θ t) d).toEuclideanLin (uTilde t)).ofLp 1] =
      (unicycleDecouplingInv (θ t) d).toEuclideanLin (uTilde t) := by
    ext j
    fin_cases j <;> simp
  rw [hvec]
  ext j
  have hmul := congr_fun (congr_fun (unicycleDecouplingMatrix_mul_inv (θ t) hd) j)
  change (∑ b : Fin 2, unicycleDecouplingMatrix (θ t) d j b *
      ∑ c : Fin 2, unicycleDecouplingInv (θ t) d b c * (uTilde t).ofLp c) = (uTilde t).ofLp j
  simp only [Fin.sum_univ_two, Fin.isValue]
  have h0 := hmul 0
  have h1 := hmul 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.one_apply] at h0 h1
  fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
    ↓reduceIte] at h0 h1 ⊢ <;> linear_combination (uTilde t).ofLp 0 * h0 + (uTilde t).ofLp 1 * h1

private lemma norm_toLp_two_zero (a : ℝ) : ‖WithLp.toLp 2 ![a, (0 : ℝ)]‖ = |a| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma nonvacuity_sheepField_zero :
    let xS₀ : Fin 2 → Vec2 := ![WithLp.toLp 2 ![4, 0], WithLp.toLp 2 ![-4, 0]]
    let xD₀ : Fin 2 → Vec2 := ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![-2, 0]]
    ∀ i : Fin 2, sheepField 64 1 1854 1 0 i xS₀ xD₀ = 0 := by
  intro xS₀ xD₀ i
  have h10 : xS₀ 1 - xS₀ 0 = WithLp.toLp 2 ![-8, 0] := by
    ext a
    fin_cases a <;> simp [xS₀]; norm_num
  have h01 : xS₀ 0 - xS₀ 1 = WithLp.toLp 2 ![8, 0] := by
    ext a
    fin_cases a <;> simp [xS₀]; norm_num
  have h00d : xS₀ 0 - xD₀ 0 = WithLp.toLp 2 ![2, 0] := by
    ext a
    fin_cases a <;> simp [xS₀, xD₀]; norm_num
  have h01d : xS₀ 0 - xD₀ 1 = WithLp.toLp 2 ![6, 0] := by
    ext a
    fin_cases a <;> simp [xS₀, xD₀]; norm_num
  have h10d : xS₀ 1 - xD₀ 0 = WithLp.toLp 2 ![-6, 0] := by
    ext a
    fin_cases a <;> simp [xS₀, xD₀]; norm_num
  have h11d : xS₀ 1 - xD₀ 1 = WithLp.toLp 2 ![-2, 0] := by
    ext a
    fin_cases a <;> simp [xS₀, xD₀]; norm_num
  fin_cases i
  · change sheepField 64 1 1854 1 0 0 xS₀ xD₀ = 0
    rw [sheepField_def, Fin.sum_univ_two, Fin.sum_univ_two, cohesionForce_self, zero_add,
      cohesionForce_def, repulsionForce_def, repulsionForce_def, h10, h00d, h01d,
      norm_toLp_two_zero, norm_toLp_two_zero, norm_toLp_two_zero]
    ext a
    fin_cases a <;> simp [xS₀]; norm_num
  · change sheepField 64 1 1854 1 0 1 xS₀ xD₀ = 0
    rw [sheepField_def, Fin.sum_univ_two, Fin.sum_univ_two, cohesionForce_self, add_zero,
      cohesionForce_def, repulsionForce_def, repulsionForce_def, h01, h10d, h11d,
      norm_toLp_two_zero, norm_toLp_two_zero, norm_toLp_two_zero]
    ext a
    fin_cases a <;> simp [xS₀]; norm_num

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness ($n = 2$ sheep, $m = 2$ dogs)
for `closedLoop_herding_and_collision_invariant` and `existsUnique_minNorm_combinedControl`. -/
theorem closedLoop_herding_and_collision_nonvacuity :
    let kS : ℝ := 64
    let kG : ℝ := 1
    let kD : ℝ := 1854
    let rS : ℝ := 1
    let xG : Vec2 := 0
    let xP : Vec2 := 0
    let rP : ℝ := 1
    let p₁ : ℝ := 1
    let p₂ : ℝ := 1
    let γ : ℝ := 1
    let xS : ℝ → Fin 2 → Vec2 := fun _ ↦ ![WithLp.toLp 2 ![4, 0], WithLp.toLp 2 ![-4, 0]]
    let xD : ℝ → Fin 2 → Vec2 := fun _ ↦ ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![-2, 0]]
    let uD : ℝ → DogVelSpace 2 := fun _ ↦ 0
    (0 ≤ rP ∧ 0 < rS ∧
      (∀ j : Fin 2, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xS s j)
        (sheepField kS kG kD rS xG j (xS t) (xD t)) (Ici 0) t) ∧
      (∀ k : Fin 2, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xD s k) (uD t k) (Ici 0) t) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ a b : Fin 2, a ≠ b → xS t a ≠ xS t b) ∧
      (∀ i : Fin 2,
        -zoneBarrierDot kS kG kD rS xG xP i (xS 0) (xD 0) / zoneBarrier xP rP (xS 0 i) < p₁) ∧
      (∀ i : Fin 2, ∀ k : Fin 2, rS ≤ ‖xS 0 i - xD 0 k‖) ∧
      (∀ t ∈ Ici (0 : ℝ),
        uD t ∈ combinedFeasibleSet kS kG kD rS xG xP rP (p₁ + p₂) (p₁ * p₂) γ (xS t) (xD t)) ∧
      (∀ i : Fin 2, xS 0 i ∈ protectedZoneCompl xP rP) ∧
      (combinedFeasibleSet kS kG kD rS xG xP rP (p₁ + p₂) (p₁ * p₂) γ
        (xS 0) (xD 0)).Nonempty) ∧
    ((IsProtectedZoneInvariant xP rP xS ∧
      ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin 2, ∀ k : Fin 2, rS ≤ ‖xS t i - xD t k‖) ∧
      (∃! uStar : DogVelSpace 2,
        uStar ∈ combinedFeasibleSet kS kG kD rS xG xP rP (p₁ + p₂) (p₁ * p₂) γ (xS 0) (xD 0) ∧
        ∀ u ∈ combinedFeasibleSet kS kG kD rS xG xP rP (p₁ + p₂) (p₁ * p₂) γ (xS 0) (xD 0),
          ‖uStar‖ ^ 2 ≤ ‖u‖ ^ 2)) := by
  intro kS kG kD rS xG xP rP p₁ p₂ γ xS xD uD
  have hrP : 0 ≤ rP := by norm_num
  have hrS : 0 < rS := by norm_num
  have hxS : ∀ j : Fin 2, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ xS s j)
      (sheepField kS kG kD rS xG j (xS t) (xD t)) (Ici 0) t := by
    intro j t _
    exact (hasDerivWithinAt_const t (Ici 0) (xS 0 j)).congr_deriv
      (nonvacuity_sheepField_zero j).symm
  have hxD : ∀ k : Fin 2, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ xD s k) (uD t k) (Ici 0) t := by
    intro k t _
    exact (hasDerivWithinAt_const t (Ici 0) (xD 0 k)).congr_deriv (rfl : (0 : Vec2) = uD t k)
  have hSS : ∀ t ∈ Ici (0 : ℝ), ∀ a b : Fin 2, a ≠ b → xS t a ≠ xS t b := by
    intro _ _ a b hab hEq
    have hdiff : xS 0 0 - xS 0 1 = WithLp.toLp 2 ![8, 0] := by
      ext c
      fin_cases c <;> simp [xS]; norm_num
    have hnorm : ‖xS 0 0 - xS 0 1‖ = 8 := by
      rw [hdiff, norm_toLp_two_zero]
      norm_num
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · change xS 0 0 = xS 0 1 at hEq
      rw [hEq, sub_self, norm_zero] at hnorm
      norm_num at hnorm
    · change xS 0 1 = xS 0 0 at hEq
      rw [hEq, sub_self, norm_zero] at hnorm
      norm_num at hnorm
    · exact absurd rfl hab
  have hnorm_xS : ∀ i : Fin 2, ‖xS 0 i - xP‖ = 4 := by
    intro i
    fin_cases i
    · change ‖xS 0 0 - xP‖ = 4
      have h0 : xS 0 0 - xP = WithLp.toLp 2 ![4, 0] := by
        ext c
        fin_cases c <;> simp [xS, xP]
      rw [h0, norm_toLp_two_zero]
      norm_num
    · change ‖xS 0 1 - xP‖ = 4
      have h1 : xS 0 1 - xP = WithLp.toLp 2 ![-4, 0] := by
        ext c
        fin_cases c <;> simp [xS, xP]
      rw [h1, norm_toLp_two_zero]
      norm_num
  have hinitPZ : ∀ i : Fin 2, xS 0 i ∈ protectedZoneCompl xP rP := by
    intro i
    rw [mem_protectedZoneCompl_iff, hnorm_xS i]
    norm_num
  have hp₁ : ∀ i : Fin 2,
      -zoneBarrierDot kS kG kD rS xG xP i (xS 0) (xD 0) /
        zoneBarrier xP rP (xS 0 i) < p₁ := by
    intro i
    rw [zoneBarrierDot_def, nonvacuity_sheepField_zero i, inner_zero_right, mul_zero,
      neg_zero, zero_div]
    norm_num
  have hinitCol : ∀ i : Fin 2, ∀ k : Fin 2, rS ≤ ‖xS 0 i - xD 0 k‖ := by
    intro i k
    fin_cases i <;> fin_cases k
    · change rS ≤ ‖xS 0 0 - xD 0 0‖
      have h : xS 0 0 - xD 0 0 = WithLp.toLp 2 ![2, 0] := by
        ext c
        fin_cases c <;> simp [xS, xD]; norm_num
      rw [h, norm_toLp_two_zero]
      norm_num
    · change rS ≤ ‖xS 0 0 - xD 0 1‖
      have h : xS 0 0 - xD 0 1 = WithLp.toLp 2 ![6, 0] := by
        ext c
        fin_cases c <;> simp [xS, xD]; norm_num
      rw [h, norm_toLp_two_zero]
      norm_num
    · change rS ≤ ‖xS 0 1 - xD 0 0‖
      have h : xS 0 1 - xD 0 0 = WithLp.toLp 2 ![-6, 0] := by
        ext c
        fin_cases c <;> simp [xS, xD]; norm_num
      rw [h, norm_toLp_two_zero]
      norm_num
    · change rS ≤ ‖xS 0 1 - xD 0 1‖
      have h : xS 0 1 - xD 0 1 = WithLp.toLp 2 ![-2, 0] := by
        ext c
        fin_cases c <;> simp [xS, xD]; norm_num
      rw [h, norm_toLp_two_zero]
      norm_num
  have hu₀ : (0 : DogVelSpace 2) ∈
      combinedFeasibleSet kS kG kD rS xG xP rP (p₁ + p₂) (p₁ * p₂) γ (xS 0) (xD 0) := by
    rw [combinedFeasibleSet_def, mem_inter_iff]
    refine ⟨?_, ?_⟩
    · rw [mem_herdingFeasibleSet_iff]
      intro i
      rw [herdingConstraintLHS_def, herdingConstraintRHS_def]
      have hfi : sheepField kS kG kD rS xG i (xS 0) (xD 0) = 0 :=
        nonvacuity_sheepField_zero i
      have hfj : ∀ j : Fin 2, sheepField kS kG kD rS xG j (xS 0) (xD 0) = 0 :=
        nonvacuity_sheepField_zero
      have hzb : 0 < zoneBarrier xP rP (xS 0 i) :=
        (zoneBarrier_pos_iff hrP).mpr (hinitPZ i)
      rw [hfi]
      simp only [hfj, PiLp.zero_apply, map_zero, inner_zero_right, Finset.sum_const_zero,
        norm_zero, mul_zero, add_zero]
      norm_num [p₁, p₂]
      linarith
    · rw [mem_collisionFeasibleSet_iff]
      intro i k
      rw [collisionConstraintLHS_def, collisionConstraintRHS_def, nonvacuity_sheepField_zero i]
      have hcb : 0 ≤ collisionBarrier rS (xS 0 i) (xD 0 k) :=
        (collisionBarrier_nonneg_iff hrS.le).mpr (hinitCol i k)
      simp only [PiLp.zero_apply, inner_zero_right, add_zero]
      linarith
  have hfeas : ∀ t ∈ Ici (0 : ℝ),
      uD t ∈ combinedFeasibleSet kS kG kD rS xG xP rP (p₁ + p₂) (p₁ * p₂) γ (xS t) (xD t) :=
    fun _ _ ↦ hu₀
  have hne : (combinedFeasibleSet kS kG kD rS xG xP rP (p₁ + p₂) (p₁ * p₂) γ
      (xS 0) (xD 0)).Nonempty :=
    ⟨0, hu₀⟩
  exact ⟨⟨hrP, hrS, hxS, hxD, hSS, hp₁, hinitCol, hfeas, hinitPZ, hne⟩,
    closedLoop_herding_and_collision_invariant kS kG kD rS xG xP rP p₁ p₂ γ
      hrP hrS hxS hxD hSS hp₁ hinitCol hfeas,
    existsUnique_minNorm_combinedControl kS kG kD rS xG xP rP (p₁ + p₂) (p₁ * p₂) γ
      (xS 0) (xD 0) hne⟩

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness on a moving circular
trajectory for `unicycle_feedbackLinearization_velocity`. -/
theorem unicycle_feedbackLinearization_nonvacuity :
    let d : ℝ := 1
    let x : ℝ → ℝ := Real.sin
    let y : ℝ → ℝ := fun s ↦ -Real.cos s
    let θ : ℝ → ℝ := fun s ↦ s
    let uTilde : ℝ → Vec2 := fun t ↦
      WithLp.toLp 2 ![Real.cos t - Real.sin t, Real.sin t + Real.cos t]
    (d ≠ 0 ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x
        (((unicycleDecouplingInv (θ t) d).toEuclideanLin (uTilde t)).ofLp 0 * Real.cos (θ t))
        (Ici 0) t) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y
        (((unicycleDecouplingInv (θ t) d).toEuclideanLin (uTilde t)).ofLp 0 * Real.sin (θ t))
        (Ici 0) t) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt θ
        (((unicycleDecouplingInv (θ t) d).toEuclideanLin (uTilde t)).ofLp 1) (Ici 0) t)) ∧
    (∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ unicycleOffsetPoint d (x s) (y s) (θ s))
        (uTilde t) (Ici 0) t) := by
  intro d x y θ uTilde
  have hd : d ≠ 0 := one_ne_zero
  have hinv0 : ∀ t : ℝ,
      ((unicycleDecouplingInv (θ t) d).toEuclideanLin (uTilde t)).ofLp 0 = 1 := by
    intro t
    change (∑ b : Fin 2, unicycleDecouplingInv t 1 0 b * (uTilde t).ofLp b) = 1
    simp only [unicycleDecouplingInv_def, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, uTilde]
    calc
      Real.cos t * (Real.cos t - Real.sin t) + Real.sin t * (Real.sin t + Real.cos t)
        = Real.cos t ^ 2 + Real.sin t ^ 2 := by ring
      _ = 1 := Real.cos_sq_add_sin_sq t
  have hinv1 : ∀ t : ℝ,
      ((unicycleDecouplingInv (θ t) d).toEuclideanLin (uTilde t)).ofLp 1 = 1 := by
    intro t
    change (∑ b : Fin 2, unicycleDecouplingInv t 1 1 b * (uTilde t).ofLp b) = 1
    simp only [unicycleDecouplingInv_def, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, uTilde]
    calc
      -Real.sin t / 1 * (Real.cos t - Real.sin t) + Real.cos t / 1 * (Real.sin t + Real.cos t)
        = Real.cos t ^ 2 + Real.sin t ^ 2 := by ring
      _ = 1 := Real.cos_sq_add_sin_sq t
  have hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x
      (((unicycleDecouplingInv (θ t) d).toEuclideanLin (uTilde t)).ofLp 0 * Real.cos (θ t))
      (Ici 0) t := by
    intro t _
    rw [hinv0 t, one_mul]
    exact (Real.hasDerivAt_sin t).hasDerivWithinAt
  have hy : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y
      (((unicycleDecouplingInv (θ t) d).toEuclideanLin (uTilde t)).ofLp 0 * Real.sin (θ t))
      (Ici 0) t := by
    intro t _
    rw [hinv0 t, one_mul]
    exact (Real.hasDerivAt_cos t).neg.hasDerivWithinAt.congr_deriv (neg_neg (Real.sin t))
  have hθ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt θ
      (((unicycleDecouplingInv (θ t) d).toEuclideanLin (uTilde t)).ofLp 1) (Ici 0) t := by
    intro t _
    rw [hinv1 t]
    exact (hasDerivAt_id t).hasDerivWithinAt
  exact ⟨⟨hd, hx, hy, hθ⟩,
    fun t ht ↦ unicycle_feedbackLinearization_velocity hd hx hy hθ ht⟩

end Papers.arxiv_2204_10945
