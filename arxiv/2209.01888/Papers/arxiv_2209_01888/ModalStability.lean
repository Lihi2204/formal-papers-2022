module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerald Gebhardt, Hamideh Saadabadi, Herbert
   Werner, "Event-Triggered l2-Optimal Formation Control with State-Estimation for Agents
   Modeled as LPV Systems", arXiv:2209.01888 (v1), https://arxiv.org/abs/2209.01888. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01888.ControllerSynthesis
public import Papers.arxiv_2209_01888.Estimators

/-!
# Modal Decoupling and Theorem 1 ($\ell_2$-Gain Bound and Closed-Loop Exponential Stability)

This module formalizes Section III-D, Section IV (Theorem 1), and the Appendix proof of Theorem 1
in Gebhardt, Saadabadi, and Werner (`arXiv:2209.01888v1`):

1. **Modal decoupling under homogeneous scheduling (Appendix, lines 1244–1268)**:
   - Agreement-mode annihilation of Laplacian-coupled outputs (`agreeModalCoord_etaHat_eq_zero`,
     `agreeModalCoord_z_eq_zero`), unit-eigenvalue conservation of the agreement integrator mode
     `agreeModalCoord_zeta_step` ($\zeta_{k+1}^\parallel = \zeta_k^\parallel$), and decoupled
     agreement dynamics `agreeModalCoord_x_step` and `agreeModalCoord_ztilde_step`.
   - Exact single-agent modal state-space transition `disagreeModalCoord_transition` for every
     disagreement mode $i \in \{1, \dots, |V|-1\}$ at its Laplacian eigenvalue
     $\lambda_i \in [\lambda_2(\mathcal{L}), \lambda_N(\mathcal{L})]$.
2. **Theorem 1: Network Dissipation, Induced $\ell_2$-Gain, and Exponential Stability**:
   - Network disagreement Lyapunov function `disagreeLyapunov` and one-step dissipation inequality
     `disagreement_dissipation_step` (Appendix eq. 28, `eq:et_stab`).
   - Induced $\ell_2$-gain bound `l2_gain_bound_of_synthesisLMI`: for zero initial state
     ($x_0 = 0, \zeta_0 = 0, \tilde{z}_0 = 0$) and any exogenous input $f = (r, w) \in \ell_2$,
     the performance output $z$ lies in $\ell_2$ and satisfies
     $\|z\|_{\ell_2} \le \gamma \|f\|_{\ell_2}$ (eq. 18, `e:T1`), together with
     `l2_gain_bound_of_synthesisLMI_of_constBw` under `k ≥ 1` homogeneous scheduling when
     $B_w^l = B_{w0}$ is constant across vertices.
   - True event-triggered closed-loop disagreement exponential stability
     `disagreement_exp_stability_of_synthesisLMI` when $f \equiv 0$ ($r \equiv 0, w \equiv 0$) and
     `SatisfiesEventTrigger` holds at every step (with full-state exponential stability proved in
     `Papers.arxiv_2209_01888.FullStateStability`).

## Main declarations

- `disagreeStateModal`, `agreeStateModal`, `disagreeExogModal`,
  `agreeModalCoord_estFormationError_eq_zero`, `agreeModalCoord_etaHat_eq_zero`,
  `agreeModalCoord_z_eq_zero`, `agreeModalCoord_zeta_step`, `agreeModalCoord_zeta_eq_init`,
  `agreeModalCoord_x_step`, `agreeModalCoord_ztilde_step`, `disagreeModalCoord_transition`.
- `disagreeLyapunov`, `disagreeLyapunov_nonneg`, `disagreeLyapunov_eq_zero_of_zero`,
  `sum_disagree_dotProduct_le_agentVecNormSq`,
  `sum_disagree_dotProduct_eq_agentVecNormSq_of_agree_zero`, `disagreement_dissipation_step`,
  `l2_gain_bound_of_synthesisLMI`, `l2_gain_bound_of_synthesisLMI_of_constBw`,
  `disagreement_exp_stability_of_synthesisLMI`.

## Source correspondence

Corresponds to `sample.tex` (`arXiv:2209.01888v1`), Section III-D
(`e:T1`), Section IV (Assumption 1, Theorem 1), and Appendix (`Proof of Theorem 1`, `eq:et_stab`,
`e:M`).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2209_01888/WitnessAndErrata.lean` for the
agreement-integrator/plant-mode repairs ($\zeta_{k+1}^\parallel = \zeta_k^\parallel$, common
agreement Stein $P_x > 0$), common-$B_u$ polytopic convexity repair, and the `k = 0` vs `k ≥ 1`
Assumption 1 boundary with explicit $K_3$ counterexamples.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2209_01888

/-! ### 1. Modal Decoupling Under Homogeneous Scheduling -/

section ModalDecoupling

/-- Packed single-agent modal state $\psi_k^{(i)} = [x_k^{(i)\top}, \zeta_k^{(i)\top},
\tilde{z}_k^{(i)\top}]^\top$ along the $i$-th disagreement eigenvector of $G$. -/
noncomputable def disagreeStateModal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {nx ny : ℕ}
    (i : Fin (SimpleGraph.laplacianDisagreeDim V))
    (x : V → Fin nx → ℝ) (zeta ztilde : V → Fin ny → ℝ) :
    AgentStateIdx nx ny → ℝ :=
  Sum.elim (G.disagreeModalCoord i x)
    (Sum.elim (G.disagreeModalCoord i zeta) (G.disagreeModalCoord i ztilde))

/-- Definitional unfolding of `disagreeStateModal`. -/
theorem disagreeStateModal_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {nx ny : ℕ}
    (i : Fin (SimpleGraph.laplacianDisagreeDim V))
    (x : V → Fin nx → ℝ) (zeta ztilde : V → Fin ny → ℝ) :
    disagreeStateModal G i x zeta ztilde =
      Sum.elim (G.disagreeModalCoord i x)
        (Sum.elim (G.disagreeModalCoord i zeta) (G.disagreeModalCoord i ztilde)) :=
  by rfl

/-- Packed agreement modal state $\psi_k^\parallel = [x_k^{\parallel\top},
\zeta_k^{\parallel\top}, \tilde{z}_k^{\parallel\top}]^\top$. -/
noncomputable def agreeStateModal {V : Type*} [Fintype V] {nx ny : ℕ}
    (x : V → Fin nx → ℝ) (zeta ztilde : V → Fin ny → ℝ) :
    AgentStateIdx nx ny → ℝ :=
  Sum.elim (SimpleGraph.agreeModalCoord x)
    (Sum.elim (SimpleGraph.agreeModalCoord zeta) (SimpleGraph.agreeModalCoord ztilde))

/-- Packed single-agent modal exogenous input $f_k^{(i)} = [r_k^{(i)\top}, w_k^{(i)\top}]^\top$
along the $i$-th disagreement eigenvector of $G$. -/
noncomputable def disagreeExogModal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ny nw : ℕ}
    (i : Fin (SimpleGraph.laplacianDisagreeDim V))
    (r : V → Fin ny → ℝ) (w : V → Fin nw → ℝ) :
    AgentExogIdx ny nw → ℝ :=
  Sum.elim (G.disagreeModalCoord i r) (G.disagreeModalCoord i w)

private lemma estFormationError_eq_lapSum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ny : ℕ}
    (r yhat : V → Fin ny → ℝ) :
    estFormationError G r yhat =
      fun v ↦ ∑ u : V, G.lapMatrix ℝ v u •
        ((1 : Matrix (Fin ny) (Fin ny) ℝ) *ᵥ (r u - yhat u)) := by
  ext v c
  have h := congr_fun (estFormationError_eq_kronEye_mulVec G r yhat) (v, c)
  rw [Function.uncurry_apply_pair, kronEye_mulVec_uncurry] at h
  rw [h]
  simp [Finset.sum_apply]

private lemma perfOutput_eq_lapSum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ny : ℕ}
    (ztilde : V → Fin ny → ℝ) :
    perfOutput G ztilde =
      fun v ↦ ∑ u : V, G.lapMatrix ℝ v u • ((1 : Matrix (Fin ny) (Fin ny) ℝ) *ᵥ ztilde u) := by
  ext v c
  rw [perfOutput_def, Function.curry_apply, kronEye_mulVec_uncurry]
  simp [Finset.sum_apply]

/-- The agreement modal coordinate of `estFormationError G r yhat` vanishes identically because
$\mathbf{1}^\top \mathcal{L} = 0$. -/
theorem agreeModalCoord_estFormationError_eq_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ny : ℕ} (r yhat : V → Fin ny → ℝ) :
    SimpleGraph.agreeModalCoord (estFormationError G r yhat) = 0 := by
  classical
  rw [estFormationError_eq_lapSum]
  exact G.agreeModalCoord_lapMulVec 1 (fun u ↦ r u - yhat u)

/-- Along any `ClosedLoopTrajectory`, the agreement modal coordinate of $\hat{\eta}_k$ is zero. -/
theorem agreeModalCoord_etaHat_eq_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s}
    {ctrl : GainScheduledController nx nu ny s} {αz βz : ℝ}
    (traj : ClosedLoopTrajectory V G plant ctrl αz βz) (k : ℕ) :
    SimpleGraph.agreeModalCoord (traj.etaHat k) = 0 :=
  agreeModalCoord_estFormationError_eq_zero G (traj.r k) (traj.yhat k)

/-- Along any `ClosedLoopTrajectory`, the agreement modal coordinate of the performance output
$z_k = \mathcal{L}_{(n_y)} \tilde{z}_k$ is zero. -/
theorem agreeModalCoord_z_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s}
    {ctrl : GainScheduledController nx nu ny s} {αz βz : ℝ}
    (traj : ClosedLoopTrajectory V G plant ctrl αz βz) (k : ℕ) :
    SimpleGraph.agreeModalCoord (traj.z k) = 0 := by
  rw [ClosedLoopTrajectory.z_def, perfOutput_eq_lapSum]
  exact G.agreeModalCoord_lapMulVec 1 (traj.ztilde k)

/-- Conservation of the agreement integrator mode: along any `ClosedLoopTrajectory`,
$\zeta_{k+1}^\parallel = \zeta_k^\parallel$ at every step $k$ (unit eigenvalue at $\lambda_1 = 0$).
-/
theorem agreeModalCoord_zeta_step {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s}
    {ctrl : GainScheduledController nx nu ny s} {αz βz : ℝ}
    (traj : ClosedLoopTrajectory V G plant ctrl αz βz) (k : ℕ) :
    SimpleGraph.agreeModalCoord (traj.zeta (k + 1)) =
      SimpleGraph.agreeModalCoord (traj.zeta k) := by
  have hstep : traj.zeta (k + 1) = traj.zeta k + traj.etaHat k := by
    ext v c
    exact congr_fun (traj.zeta_step k v) c
  rw [hstep, SimpleGraph.agreeModalCoord_add, agreeModalCoord_etaHat_eq_zero, add_zero]

/-- For every step $k$, the agreement integrator coordinate equals its initial value
$\zeta_0^\parallel$. -/
theorem agreeModalCoord_zeta_eq_init {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s}
    {ctrl : GainScheduledController nx nu ny s} {αz βz : ℝ}
    (traj : ClosedLoopTrajectory V G plant ctrl αz βz) (k : ℕ) :
    SimpleGraph.agreeModalCoord (traj.zeta k) =
      SimpleGraph.agreeModalCoord (traj.zeta 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [agreeModalCoord_zeta_step, ih]

/-- Under homogeneous scheduling, the agreement state mode evolves according to
$x_{k+1}^\parallel = (A(\alpha_k) + B_u(\alpha_k) F_x(\alpha_k)) x_k^\parallel +
B_u(\alpha_k) F_\zeta(\alpha_k) \zeta_k^\parallel + B_w(\alpha_k) w_k^\parallel$. -/
theorem agreeModalCoord_x_step {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s}
    {ctrl : GainScheduledController nx nu ny s} {αz βz : ℝ}
    (traj : ClosedLoopTrajectory V G plant ctrl αz βz)
    (hhom : IsHomogeneousScheduling traj.alpha) (v₀ : V) (k : ℕ) :
    let α := traj.alpha k v₀
    SimpleGraph.agreeModalCoord (traj.x (k + 1)) =
      (plant.evalA α + plant.evalBu α * ctrl.evalFx α) *ᵥ
          SimpleGraph.agreeModalCoord (traj.x k) +
        (plant.evalBu α * ctrl.evalFzeta α) *ᵥ
          SimpleGraph.agreeModalCoord (traj.zeta k) +
        plant.evalBw α *ᵥ SimpleGraph.agreeModalCoord (traj.w k) := by
  intro α
  have hstep : traj.x (k + 1) =
      (fun v ↦ (plant.evalA α + plant.evalBu α * ctrl.evalFx α) *ᵥ traj.x k v) +
        (fun v ↦ (plant.evalBu α * ctrl.evalFzeta α) *ᵥ traj.zeta k v) +
        (fun v ↦ plant.evalBw α *ᵥ traj.w k v) := by
    ext v c
    have hv : traj.alpha k v = α := by rw [isHomogeneousScheduling_def] at hhom; exact hhom k v v₀
    simp only [traj.x_step k v, hv, agentControlInput_def, Pi.add_apply, Matrix.add_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_mulVec]
    ring
  rw [hstep, SimpleGraph.agreeModalCoord_add, SimpleGraph.agreeModalCoord_add,
    SimpleGraph.agreeModalCoord_mulVec, SimpleGraph.agreeModalCoord_mulVec,
    SimpleGraph.agreeModalCoord_mulVec]

/-- Under homogeneous scheduling, the agreement filter mode evolves according to
$\tilde{z}_{k+1}^\parallel = -\alpha_z \tilde{z}_k^\parallel + \beta_z r_k^\parallel -
\beta_z C_y(\alpha_k) x_k^\parallel$. -/
theorem agreeModalCoord_ztilde_step {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s}
    {ctrl : GainScheduledController nx nu ny s} {αz βz : ℝ}
    (traj : ClosedLoopTrajectory V G plant ctrl αz βz)
    (hhom : IsHomogeneousScheduling traj.alpha) (v₀ : V) (k : ℕ) :
    let α := traj.alpha k v₀
    SimpleGraph.agreeModalCoord (traj.ztilde (k + 1)) =
      (-αz) • SimpleGraph.agreeModalCoord (traj.ztilde k) +
        βz • SimpleGraph.agreeModalCoord (traj.r k) +
        (-βz) • (plant.evalCy α *ᵥ SimpleGraph.agreeModalCoord (traj.x k)) := by
  intro α
  have hstep : traj.ztilde (k + 1) =
      ((-αz) • traj.ztilde k) + (βz • traj.r k) +
        ((-βz) • fun v ↦ plant.evalCy α *ᵥ traj.x k v) := by
    ext v c
    have hv : traj.alpha k v = α := by rw [isHomogeneousScheduling_def] at hhom; exact hhom k v v₀
    simp only [traj.ztilde_step k v, filterStateNext_def, hv, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hstep, SimpleGraph.agreeModalCoord_add, SimpleGraph.agreeModalCoord_add,
    SimpleGraph.agreeModalCoord_smul, SimpleGraph.agreeModalCoord_smul,
    SimpleGraph.agreeModalCoord_smul, SimpleGraph.agreeModalCoord_mulVec]

/-- Exact single-agent modal decoupling for every disagreement mode $i$: under homogeneous
scheduling, the $i$-th disagreement modal state $\psi_k^{(i)}$, estimated formation error
$\hat{\eta}_k^{(i)}$, and performance output $z_k^{(i)}$ evolve according to `modeACL`, `modeBe`,
`modeBf`, `modeCeta`, `modeDetae`, `modeDetaf`, and `modeCz` evaluated at
$\lambda_i = G.\mathrm{laplacianDisagreeEigenvalues}\;i$. -/
theorem disagreeModalCoord_transition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s}
    {ctrl : GainScheduledController nx nu ny s} {αz βz : ℝ}
    (traj : ClosedLoopTrajectory V G plant ctrl αz βz)
    (hhom : IsHomogeneousScheduling traj.alpha) (v₀ : V)
    (i : Fin (SimpleGraph.laplacianDisagreeDim V)) (k : ℕ) :
    let α := traj.alpha k v₀
    let lam := G.laplacianDisagreeEigenvalues i
    let ψ := disagreeStateModal G i (traj.x k) (traj.zeta k) (traj.ztilde k)
    let e := G.disagreeModalCoord i (traj.err k)
    let f := disagreeExogModal G i (traj.r k) (traj.w k)
    disagreeStateModal G i (traj.x (k + 1)) (traj.zeta (k + 1)) (traj.ztilde (k + 1)) =
        modeACL plant ctrl α αz βz lam *ᵥ ψ +
          modeBe nx ny lam *ᵥ e +
          modeBf plant α βz lam *ᵥ f ∧
      G.disagreeModalCoord i (traj.etaHat k) =
        modeCeta plant α lam *ᵥ ψ +
          modeDetae ny lam *ᵥ e +
          modeDetaf ny nw lam *ᵥ f ∧
      G.disagreeModalCoord i (traj.z k) =
        modeCz nx ny lam *ᵥ ψ := by
  intro α lam ψ e f
  have heta_eq : G.disagreeModalCoord i (traj.etaHat k) =
      lam • G.disagreeModalCoord i (traj.r k) -
        lam • (plant.evalCy α *ᵥ G.disagreeModalCoord i (traj.x k)) -
        lam • G.disagreeModalCoord i (traj.err k) := by
    have h1 : traj.etaHat k =
        (fun v ↦ ∑ u : V, G.lapMatrix ℝ v u • ((1 : Matrix (Fin ny) (Fin ny) ℝ) *ᵥ traj.r k u)) +
          ((-1 : ℝ) • fun v ↦ ∑ u : V, G.lapMatrix ℝ v u • (plant.evalCy α *ᵥ traj.x k u)) +
          ((-1 : ℝ) • fun v ↦ ∑ u : V, G.lapMatrix ℝ v u •
            ((1 : Matrix (Fin ny) (Fin ny) ℝ) *ᵥ traj.err k u)) := by
      ext v c
      rw [ClosedLoopTrajectory.etaHat_def, estFormationError_eq_lapSum]
      have hsub : ∀ u : V,
          G.lapMatrix ℝ v u * (traj.r k u c - traj.yhat k u c) =
            G.lapMatrix ℝ v u * traj.r k u c +
              (-1 : ℝ) * (G.lapMatrix ℝ v u * (plant.evalCy α *ᵥ traj.x k u) c) +
              (-1 : ℝ) * (G.lapMatrix ℝ v u * (traj.yhat k u c - traj.y k u c)) := by
        intro u
        have hy : traj.y k u c = (plant.evalCy α *ᵥ traj.x k u) c := by
          rw [ClosedLoopTrajectory.y_def]
          have hv : traj.alpha k u = α := by
            rw [isHomogeneousScheduling_def] at hhom; exact hhom k u v₀
          rw [hv]
        rw [hy]
        ring
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, Matrix.one_mulVec,
        ClosedLoopTrajectory.err_def, estError_apply, smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ hsub u
    rw [h1, G.disagreeModalCoord_add, G.disagreeModalCoord_add, G.disagreeModalCoord_smul,
      G.disagreeModalCoord_smul, G.disagreeModalCoord_lapMulVec, G.disagreeModalCoord_lapMulVec,
      G.disagreeModalCoord_lapMulVec]
    ext c
    simp only [Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hx_eq : G.disagreeModalCoord i (traj.x (k + 1)) =
      (plant.evalA α + plant.evalBu α * ctrl.evalFx α) *ᵥ G.disagreeModalCoord i (traj.x k) +
        (plant.evalBu α * ctrl.evalFzeta α) *ᵥ G.disagreeModalCoord i (traj.zeta k) +
        plant.evalBw α *ᵥ G.disagreeModalCoord i (traj.w k) := by
    have h1 : traj.x (k + 1) =
        (fun v ↦ (plant.evalA α + plant.evalBu α * ctrl.evalFx α) *ᵥ traj.x k v) +
          (fun v ↦ (plant.evalBu α * ctrl.evalFzeta α) *ᵥ traj.zeta k v) +
          (fun v ↦ plant.evalBw α *ᵥ traj.w k v) := by
      ext v c
      have hv : traj.alpha k v = α := by rw [isHomogeneousScheduling_def] at hhom; exact hhom k v v₀
      simp only [traj.x_step k v, hv, agentControlInput_def, Pi.add_apply, Matrix.add_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_mulVec]
      ring
    rw [h1, G.disagreeModalCoord_add, G.disagreeModalCoord_add, G.disagreeModalCoord_mulVec,
      G.disagreeModalCoord_mulVec, G.disagreeModalCoord_mulVec]
  have hzeta_eq : G.disagreeModalCoord i (traj.zeta (k + 1)) =
      G.disagreeModalCoord i (traj.zeta k) + G.disagreeModalCoord i (traj.etaHat k) := by
    have h1 : traj.zeta (k + 1) = traj.zeta k + traj.etaHat k := by
      ext v c
      exact congr_fun (traj.zeta_step k v) c
    rw [h1, G.disagreeModalCoord_add]
  have hztilde_eq : G.disagreeModalCoord i (traj.ztilde (k + 1)) =
      (-αz) • G.disagreeModalCoord i (traj.ztilde k) +
        βz • G.disagreeModalCoord i (traj.r k) +
        (-βz) • (plant.evalCy α *ᵥ G.disagreeModalCoord i (traj.x k)) := by
    have h1 : traj.ztilde (k + 1) =
        ((-αz) • traj.ztilde k) + (βz • traj.r k) +
          ((-βz) • fun v ↦ plant.evalCy α *ᵥ traj.x k v) := by
      ext v c
      have hv : traj.alpha k v = α := by rw [isHomogeneousScheduling_def] at hhom; exact hhom k v v₀
      simp only [traj.ztilde_step k v, filterStateNext_def, hv, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, G.disagreeModalCoord_add, G.disagreeModalCoord_add, G.disagreeModalCoord_smul,
      G.disagreeModalCoord_smul, G.disagreeModalCoord_smul, G.disagreeModalCoord_mulVec]
  have hz_eq : G.disagreeModalCoord i (traj.z k) =
      lam • G.disagreeModalCoord i (traj.ztilde k) := by
    rw [ClosedLoopTrajectory.z_def, perfOutput_eq_lapSum, G.disagreeModalCoord_lapMulVec]
    simp [Matrix.one_mulVec, lam]
  obtain ⟨htr_ψ, htr_η, htr_z⟩ := modeTransition_mulVec plant ctrl α αz βz lam
    (G.disagreeModalCoord i (traj.x k))
    (G.disagreeModalCoord i (traj.zeta k))
    (G.disagreeModalCoord i (traj.ztilde k))
    (G.disagreeModalCoord i (traj.err k))
    (G.disagreeModalCoord i (traj.r k))
    (G.disagreeModalCoord i (traj.w k))
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [disagreeStateModal, ψ, e, f, disagreeExogModal] at htr_ψ ⊢
    rw [htr_ψ, hx_eq, hzeta_eq, heta_eq, hztilde_eq]
  · dsimp only [ψ, e, f, disagreeStateModal, disagreeExogModal] at htr_η ⊢
    rw [htr_η, heta_eq]
  · dsimp only [ψ, disagreeStateModal] at htr_z ⊢
    rw [htr_z, hz_eq]

end ModalDecoupling

/-! ### 2. Theorem 1: Network Dissipation, Induced $\ell_2$-Gain, and Exponential Stability -/

section Theorem1

/-- Total disagreement quadratic Lyapunov function
$V_{\mathrm{dis}}(\psi_k) = \sum_{i=1}^{|V|-1} (\psi_k^{(i)})^\top S^{-1} \psi_k^{(i)}$. -/
noncomputable def disagreeLyapunov {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {nx ny : ℕ}
    (P : Matrix (AgentStateIdx nx ny) (AgentStateIdx nx ny) ℝ)
    (x : V → Fin nx → ℝ) (zeta ztilde : V → Fin ny → ℝ) : ℝ :=
  ∑ i : Fin (SimpleGraph.laplacianDisagreeDim V),
    let ψ := disagreeStateModal G i x zeta ztilde
    ψ ⬝ᵥ (P *ᵥ ψ)

/-- Definitional unfolding of `disagreeLyapunov`. -/
theorem disagreeLyapunov_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {nx ny : ℕ}
    (P : Matrix (AgentStateIdx nx ny) (AgentStateIdx nx ny) ℝ)
    (x : V → Fin nx → ℝ) (zeta ztilde : V → Fin ny → ℝ) :
    disagreeLyapunov G P x zeta ztilde =
      ∑ i : Fin (SimpleGraph.laplacianDisagreeDim V),
        disagreeStateModal G i x zeta ztilde ⬝ᵥ
          (P *ᵥ disagreeStateModal G i x zeta ztilde) :=
  by rfl

/-- Nonnegativity of `disagreeLyapunov` for positive-definite `P`. -/
theorem disagreeLyapunov_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {nx ny : ℕ}
    {P : Matrix (AgentStateIdx nx ny) (AgentStateIdx nx ny) ℝ} (hP : P.PosDef)
    (x : V → Fin nx → ℝ) (zeta ztilde : V → Fin ny → ℝ) :
    0 ≤ disagreeLyapunov G P x zeta ztilde :=
  Finset.sum_nonneg fun i _ ↦ by
    simpa using hP.posSemidef.dotProduct_mulVec_nonneg (disagreeStateModal G i x zeta ztilde)

/-- Zero initial state implies `disagreeLyapunov G P 0 0 0 = 0`. -/
theorem disagreeLyapunov_eq_zero_of_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {nx ny : ℕ}
    (P : Matrix (AgentStateIdx nx ny) (AgentStateIdx nx ny) ℝ) :
    disagreeLyapunov G P (0 : V → Fin nx → ℝ) (0 : V → Fin ny → ℝ) (0 : V → Fin ny → ℝ) = 0 := by
  unfold disagreeLyapunov
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h0 : disagreeStateModal G i (0 : V → Fin nx → ℝ) (0 : V → Fin ny → ℝ)
      (0 : V → Fin ny → ℝ) = 0 := by
    ext idx
    rcases idx with c | (c | c) <;> simp [disagreeStateModal]
  dsimp only
  rw [h0, Matrix.mulVec_zero, dotProduct_zero]

/-- Disagreement modal energy sum is bounded above by the full stacked Euclidean norm squared. -/
theorem sum_disagree_dotProduct_le_agentVecNormSq {V d : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] [Fintype d] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → d → ℝ) :
    (∑ i : Fin (SimpleGraph.laplacianDisagreeDim V),
      G.disagreeModalCoord i x ⬝ᵥ G.disagreeModalCoord i x) ≤ agentVecNormSq x := by
  have hparseval := G.sum_sq_eq_agree_add_sum_disagree x
  have hagree : 0 ≤ ∑ j : d, SimpleGraph.agreeModalCoord x j ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hdis : (∑ i : Fin (SimpleGraph.laplacianDisagreeDim V),
      G.disagreeModalCoord i x ⬝ᵥ G.disagreeModalCoord i x) =
      ∑ i : Fin (SimpleGraph.laplacianDisagreeDim V), ∑ j : d, G.disagreeModalCoord i x j ^ 2 := by
    simp [dotProduct, sq]
  rw [agentVecNormSq_eq_sum_sq, hparseval, hdis]
  linarith

/-- When the agreement modal coordinate vanishes, the disagreement modal energy sum equals the full
stacked Euclidean norm squared. -/
theorem sum_disagree_dotProduct_eq_agentVecNormSq_of_agree_zero {V d : Type*} [Fintype V]
    [Nonempty V] [DecidableEq V] [Fintype d] (G : SimpleGraph V) [DecidableRel G.Adj]
    {x : V → d → ℝ} (h0 : SimpleGraph.agreeModalCoord x = 0) :
    (∑ i : Fin (SimpleGraph.laplacianDisagreeDim V),
      G.disagreeModalCoord i x ⬝ᵥ G.disagreeModalCoord i x) = agentVecNormSq x := by
  have hparseval := G.sum_sq_eq_agree_add_sum_disagree x
  rw [agentVecNormSq_eq_sum_sq, hparseval, h0]
  simp [dotProduct, sq]

private lemma sum_disagreeExogModal_le_packExog {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {ny nw : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V → Fin ny → ℝ) (w : V → Fin nw → ℝ) :
    (∑ i : Fin (SimpleGraph.laplacianDisagreeDim V),
      disagreeExogModal G i r w ⬝ᵥ disagreeExogModal G i r w) ≤
      vecNormSq (packExog r w) := by
  have hsplit : (∑ i : Fin (SimpleGraph.laplacianDisagreeDim V),
      disagreeExogModal G i r w ⬝ᵥ disagreeExogModal G i r w) =
      (∑ i, G.disagreeModalCoord i r ⬝ᵥ G.disagreeModalCoord i r) +
        (∑ i, G.disagreeModalCoord i w ⬝ᵥ G.disagreeModalCoord i w) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [disagreeExogModal, dotProduct, Fintype.sum_sum_type]
  have hpack : vecNormSq (packExog r w) = agentVecNormSq r + agentVecNormSq w := by
    rw [vecNormSq_def, packExog_def, dotProduct, Fintype.sum_sum_type, agentVecNormSq_eq_uncurry,
      agentVecNormSq_eq_uncurry, vecNormSq_def, vecNormSq_def]
    rfl
  rw [hsplit, hpack]
  exact add_le_add (sum_disagree_dotProduct_le_agentVecNormSq G r)
    (sum_disagree_dotProduct_le_agentVecNormSq G w)

/-- **Network Dissipation Inequality**: on a nontrivial finite graph $G$, under homogeneous
scheduling, a `SynthesisLMICertificate` over `[G.algebraicConnectivity, G.maxLapEigenvalue]`, and
the local event-trigger condition `SatisfiesEventTrigger G σ (traj.r k) (traj.y k) (traj.yhat k)`
with $\sigma > 0$, the disagreement Lyapunov function satisfies
$V_{\mathrm{dis}}(\psi_{k+1}) - V_{\mathrm{dis}}(\psi_k) \le -\|z_k\|_2^2 + \gamma^2 \|f_k\|_2^2$.
-/
theorem disagreement_dissipation_step {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s} {αz βz σ γ : ℝ}
    (hσ : 0 < σ)
    (cert : SynthesisLMICertificate plant αz βz σ γ
      G.algebraicConnectivity G.maxLapEigenvalue)
    (traj : ClosedLoopTrajectory V G plant cert.controller αz βz)
    (hhom : IsHomogeneousScheduling traj.alpha) (k : ℕ)
    (het : SatisfiesEventTrigger G σ (traj.r k) (traj.y k) (traj.yhat k)) :
    disagreeLyapunov G cert.lyapunovP (traj.x (k + 1)) (traj.zeta (k + 1)) (traj.ztilde (k + 1)) -
        disagreeLyapunov G cert.lyapunovP (traj.x k) (traj.zeta k) (traj.ztilde k) ≤
      -vecNormSq (Function.uncurry (traj.z k)) +
        γ ^ 2 * vecNormSq (packExog (traj.r k) (traj.w k)) := by
  obtain ⟨v₀⟩ : Nonempty V := inferInstance
  have hmode : ∀ i : Fin (SimpleGraph.laplacianDisagreeDim V),
      let ψNext := disagreeStateModal G i (traj.x (k + 1)) (traj.zeta (k + 1)) (traj.ztilde (k + 1))
      let ψ := disagreeStateModal G i (traj.x k) (traj.zeta k) (traj.ztilde k)
      let η := G.disagreeModalCoord i (traj.etaHat k)
      let e := G.disagreeModalCoord i (traj.err k)
      let f := disagreeExogModal G i (traj.r k) (traj.w k)
      let z := G.disagreeModalCoord i (traj.z k)
      ψNext ⬝ᵥ (cert.lyapunovP *ᵥ ψNext) - ψ ⬝ᵥ (cert.lyapunovP *ᵥ ψ) ≤
        -(z ⬝ᵥ z) + γ ^ 2 * (f ⬝ᵥ f) - σ * (η ⬝ᵥ η) + e ⬝ᵥ e := by
    intro i
    obtain ⟨htr_ψ, htr_η, htr_z⟩ := disagreeModalCoord_transition traj hhom v₀ i k
    have hdiss := mode_dissipation_of_synthesisLMIMatrix hσ cert (traj.alpha_simplex k v₀)
      (G.mem_Icc_laplacianDisagreeEigenvalues i)
      (disagreeStateModal G i (traj.x k) (traj.zeta k) (traj.ztilde k))
      (G.disagreeModalCoord i (traj.err k))
      (disagreeExogModal G i (traj.r k) (traj.w k))
    dsimp only at hdiss ⊢
    rwa [← htr_ψ, ← htr_η, ← htr_z] at hdiss
  have hsum : (∑ i : Fin (SimpleGraph.laplacianDisagreeDim V),
      (disagreeStateModal G i (traj.x (k + 1)) (traj.zeta (k + 1)) (traj.ztilde (k + 1)) ⬝ᵥ
          (cert.lyapunovP *ᵥ
            disagreeStateModal G i (traj.x (k + 1)) (traj.zeta (k + 1)) (traj.ztilde (k + 1))) -
        disagreeStateModal G i (traj.x k) (traj.zeta k) (traj.ztilde k) ⬝ᵥ
          (cert.lyapunovP *ᵥ
            disagreeStateModal G i (traj.x k) (traj.zeta k) (traj.ztilde k)))) ≤
      ∑ i : Fin (SimpleGraph.laplacianDisagreeDim V),
        (-(G.disagreeModalCoord i (traj.z k) ⬝ᵥ G.disagreeModalCoord i (traj.z k)) +
          γ ^ 2 * (disagreeExogModal G i (traj.r k) (traj.w k) ⬝ᵥ
            disagreeExogModal G i (traj.r k) (traj.w k)) -
          σ * (G.disagreeModalCoord i (traj.etaHat k) ⬝ᵥ
            G.disagreeModalCoord i (traj.etaHat k)) +
          G.disagreeModalCoord i (traj.err k) ⬝ᵥ G.disagreeModalCoord i (traj.err k)) :=
    Finset.sum_le_sum fun i _ ↦ hmode i
  rw [Finset.sum_sub_distrib] at hsum
  have hz_sum : (∑ i : Fin (SimpleGraph.laplacianDisagreeDim V),
      G.disagreeModalCoord i (traj.z k) ⬝ᵥ G.disagreeModalCoord i (traj.z k)) =
      vecNormSq (Function.uncurry (traj.z k)) := by
    rw [sum_disagree_dotProduct_eq_agentVecNormSq_of_agree_zero G
        (agreeModalCoord_z_eq_zero traj k),
      agentVecNormSq_eq_uncurry]
  have hη_sum : (∑ i : Fin (SimpleGraph.laplacianDisagreeDim V),
      G.disagreeModalCoord i (traj.etaHat k) ⬝ᵥ G.disagreeModalCoord i (traj.etaHat k)) =
      agentVecNormSq (traj.etaHat k) :=
    sum_disagree_dotProduct_eq_agentVecNormSq_of_agree_zero G
      (agreeModalCoord_etaHat_eq_zero traj k)
  have he_le : (∑ i : Fin (SimpleGraph.laplacianDisagreeDim V),
      G.disagreeModalCoord i (traj.err k) ⬝ᵥ G.disagreeModalCoord i (traj.err k)) ≤
      agentVecNormSq (traj.err k) :=
    sum_disagree_dotProduct_le_agentVecNormSq G (traj.err k)
  have het_sum : agentVecNormSq (traj.err k) ≤ σ * agentVecNormSq (traj.etaHat k) :=
    agentVecNormSq_estError_le G het
  have hf_le : (∑ i : Fin (SimpleGraph.laplacianDisagreeDim V),
      disagreeExogModal G i (traj.r k) (traj.w k) ⬝ᵥ
        disagreeExogModal G i (traj.r k) (traj.w k)) ≤
      vecNormSq (packExog (traj.r k) (traj.w k)) :=
    sum_disagreeExogModal_le_packExog G (traj.r k) (traj.w k)
  have hγf : γ ^ 2 * (∑ i : Fin (SimpleGraph.laplacianDisagreeDim V),
      disagreeExogModal G i (traj.r k) (traj.w k) ⬝ᵥ
        disagreeExogModal G i (traj.r k) (traj.w k)) ≤
      γ ^ 2 * vecNormSq (packExog (traj.r k) (traj.w k)) :=
    mul_le_mul_of_nonneg_left hf_le (sq_nonneg γ)
  have hrhs_eq : (∑ i : Fin (SimpleGraph.laplacianDisagreeDim V),
      (-(G.disagreeModalCoord i (traj.z k) ⬝ᵥ G.disagreeModalCoord i (traj.z k)) +
        γ ^ 2 * (disagreeExogModal G i (traj.r k) (traj.w k) ⬝ᵥ
          disagreeExogModal G i (traj.r k) (traj.w k)) -
        σ * (G.disagreeModalCoord i (traj.etaHat k) ⬝ᵥ
          G.disagreeModalCoord i (traj.etaHat k)) +
        G.disagreeModalCoord i (traj.err k) ⬝ᵥ G.disagreeModalCoord i (traj.err k))) =
      -vecNormSq (Function.uncurry (traj.z k)) +
        γ ^ 2 * (∑ i, disagreeExogModal G i (traj.r k) (traj.w k) ⬝ᵥ
          disagreeExogModal G i (traj.r k) (traj.w k)) -
        σ * agentVecNormSq (traj.etaHat k) +
        (∑ i, G.disagreeModalCoord i (traj.err k) ⬝ᵥ G.disagreeModalCoord i (traj.err k)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, hz_sum, hη_sum]
  dsimp only [disagreeLyapunov]
  linarith [hsum, hrhs_eq, he_le, het_sum, hγf]

/-- **Induced $\ell_2$-Gain Bound**: on a nontrivial finite graph $G$ (in particular any connected
graph, where $0 < G.\mathrm{algebraicConnectivity}$), under homogeneous scheduling, a
`SynthesisLMICertificate` over `[G.algebraicConnectivity, G.maxLapEigenvalue]`, local
event-trigger satisfaction at every step ($\sigma > 0$), $\gamma \ge 0$, zero initial state
($x_0 = 0, \zeta_0 = 0, \tilde{z}_0 = 0$), and any $\ell_2$ exogenous input
$f_k = [r_k^\top, w_k^\top]^\top$, the performance output $z_k$ is an $\ell_2$ signal satisfying
$\|z\|_{\ell_2} \le \gamma \|f\|_{\ell_2}$. -/
theorem l2_gain_bound_of_synthesisLMI {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s} {αz βz σ γ : ℝ}
    (hσ : 0 < σ) (hγ : 0 ≤ γ)
    (cert : SynthesisLMICertificate plant αz βz σ γ
      G.algebraicConnectivity G.maxLapEigenvalue)
    (traj : ClosedLoopTrajectory V G plant cert.controller αz βz)
    (hhom : IsHomogeneousScheduling traj.alpha)
    (het : ∀ k, SatisfiesEventTrigger G σ (traj.r k) (traj.y k) (traj.yhat k))
    (hx0 : traj.x 0 = 0) (hzeta0 : traj.zeta 0 = 0) (hztilde0 : traj.ztilde 0 = 0)
    (hf : IsL2Signal (fun k ↦ packExog (traj.r k) (traj.w k))) :
    IsL2Signal (fun k ↦ Function.uncurry (traj.z k)) ∧
      signalL2Norm (fun k ↦ Function.uncurry (traj.z k)) ≤
        γ * signalL2Norm (fun k ↦ packExog (traj.r k) (traj.w k)) := by
  let Vseq : ℕ → ℝ := fun k ↦
    disagreeLyapunov G cert.lyapunovP (traj.x k) (traj.zeta k) (traj.ztilde k)
  have hV0 : Vseq 0 = 0 := by
    dsimp only [Vseq]
    rw [hx0, hzeta0, hztilde0, disagreeLyapunov_eq_zero_of_zero]
  have hpart : ∀ K : ℕ,
      ∑ k ∈ Finset.range K, vecNormSq (Function.uncurry (traj.z k)) ≤
        γ ^ 2 * signalL2EnergySq (fun k ↦ packExog (traj.r k) (traj.w k)) := by
    intro K
    have htele : Vseq K - Vseq 0 = ∑ k ∈ Finset.range K, (Vseq (k + 1) - Vseq k) := by
      induction K with
      | zero => simp
      | succ K ih => rw [Finset.sum_range_succ, ← ih]; ring
    have hstep_sum : ∑ k ∈ Finset.range K, (Vseq (k + 1) - Vseq k) ≤
        ∑ k ∈ Finset.range K,
          (-vecNormSq (Function.uncurry (traj.z k)) +
            γ ^ 2 * vecNormSq (packExog (traj.r k) (traj.w k))) :=
      Finset.sum_le_sum fun k _ ↦ disagreement_dissipation_step hσ cert traj hhom k (het k)
    rw [← htele, hV0, sub_zero, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum] at hstep_sum
    have hVK_nn : 0 ≤ Vseq K :=
      disagreeLyapunov_nonneg G cert.lyapunovP_posDef (traj.x K) (traj.zeta K) (traj.ztilde K)
    have hf_part : ∑ k ∈ Finset.range K, vecNormSq (packExog (traj.r k) (traj.w k)) ≤
        signalL2EnergySq (fun k ↦ packExog (traj.r k) (traj.w k)) :=
      hf.sum_le_tsum (Finset.range K) (fun k _ ↦ vecNormSq_nonneg _)
    have hγ_part := mul_le_mul_of_nonneg_left hf_part (sq_nonneg γ)
    linarith
  obtain ⟨hz_l2, hz_energy⟩ := isL2Signal_and_energy_le_of_partial_sum_le
    (fun k ↦ Function.uncurry (traj.z k)) hpart
  exact ⟨hz_l2, signalL2Norm_le_mul_of_energySq_le _ _ hγ hz_energy⟩

/-- **Induced $\ell_2$-Gain Bound under $k \ge 1$ Homogeneous Scheduling and Common $B_w$**:
when `plant.Bw` is vertex-independent (`∀ l, plant.Bw l = Bw0`), zero initial state
($x_0 = 0, \zeta_0 = 0, \tilde{z}_0 = 0$) ensures that heterogeneous scheduling at $k = 0$ does not
enter the closed-loop trajectory, so Assumption 1 for $k \ge 1$ suffices for the induced
$\ell_2$-gain bound $\|z\|_{\ell_2} \le \gamma \|f\|_{\ell_2}$. -/
theorem l2_gain_bound_of_synthesisLMI_of_constBw {V : Type*} [Fintype V] [Nontrivial V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s} {αz βz σ γ : ℝ}
    {Bw0 : Matrix (Fin nx) (Fin nw) ℝ} (hBw_const : ∀ l : Fin s, plant.Bw l = Bw0)
    (hσ : 0 < σ) (hγ : 0 ≤ γ)
    (cert : SynthesisLMICertificate plant αz βz σ γ
      G.algebraicConnectivity G.maxLapEigenvalue)
    (traj : ClosedLoopTrajectory V G plant cert.controller αz βz)
    (hhom : ∀ k : ℕ, 1 ≤ k → ∀ u v : V, traj.alpha k u = traj.alpha k v)
    (het : ∀ k, SatisfiesEventTrigger G σ (traj.r k) (traj.y k) (traj.yhat k))
    (hx0 : traj.x 0 = 0) (hzeta0 : traj.zeta 0 = 0) (hztilde0 : traj.ztilde 0 = 0)
    (hf : IsL2Signal (fun k ↦ packExog (traj.r k) (traj.w k))) :
    IsL2Signal (fun k ↦ Function.uncurry (traj.z k)) ∧
      signalL2Norm (fun k ↦ Function.uncurry (traj.z k)) ≤
        γ * signalL2Norm (fun k ↦ packExog (traj.r k) (traj.w k)) := by
  obtain ⟨v₀⟩ : Nonempty V := inferInstance
  have hBw_eval : ∀ α : Fin s → ℝ, IsSimplexCoord α → plant.evalBw α = Bw0 := fun α hα ↦ by
    rw [PolytopicLPVAgent.evalBw_def]
    simp [hBw_const, ← Finset.sum_smul, hα.2]
  let traj' : ClosedLoopTrajectory V G plant cert.controller αz βz :=
    { alpha := fun k v ↦ if k = 0 then traj.alpha 1 v₀ else traj.alpha k v
      alpha_simplex := fun k v ↦ by
        split_ifs
        · exact traj.alpha_simplex 1 v₀
        · exact traj.alpha_simplex k v
      x := traj.x
      zeta := traj.zeta
      ztilde := traj.ztilde
      yhat := traj.yhat
      r := traj.r
      w := traj.w
      x_step := fun k v ↦ by
        rcases k with _ | k
        · have hx := traj.x_step 0 v
          have hx0v : traj.x 0 v = 0 := congr_fun hx0 v
          have hz0v : traj.zeta 0 v = 0 := congr_fun hzeta0 v
          simp only [↓reduceIte, hx0v, hz0v, agentControlInput_def, Matrix.mulVec_zero,
            zero_add, add_zero] at hx ⊢
          rw [hBw_eval _ (traj.alpha_simplex 1 v₀),
            hBw_eval _ (traj.alpha_simplex 0 v)] at *
          exact hx
        · exact traj.x_step (k + 1) v
      zeta_step := traj.zeta_step
      ztilde_step := fun k v ↦ by
        rcases k with _ | k
        · have hzt := traj.ztilde_step 0 v
          have hcy0 : (fun u ↦ plant.evalCy (traj.alpha 1 v₀) *ᵥ traj.x 0 u) =
              fun u ↦ plant.evalCy (traj.alpha 0 u) *ᵥ traj.x 0 u := by
            ext u j
            have hx0u : traj.x 0 u = 0 := congr_fun hx0 u
            simp [hx0u]
          simpa [hcy0] using hzt
        · exact traj.ztilde_step (k + 1) v }
  have hhom' : IsHomogeneousScheduling traj'.alpha := by
    rw [isHomogeneousScheduling_def]
    intro k u v
    rcases k with _ | k
    · simp [traj']
    · exact hhom (k + 1) (Nat.succ_pos k) u v
  have het' : ∀ k, SatisfiesEventTrigger G σ (traj'.r k) (traj'.y k) (traj'.yhat k) := by
    intro k
    rcases k with _ | k
    · have hy0 : traj'.y 0 = traj.y 0 := by
        ext v j
        have hx0v : traj.x 0 v = 0 := congr_fun hx0 v
        rw [ClosedLoopTrajectory.y_def, ClosedLoopTrajectory.y_def]
        simp [traj', hx0v]
      simpa [traj', hy0] using het 0
    · have hy1 : traj'.y (k + 1) = traj.y (k + 1) := by
        ext v j
        rw [ClosedLoopTrajectory.y_def, ClosedLoopTrajectory.y_def]
        rfl
      simpa [traj', hy1] using het (k + 1)
  exact l2_gain_bound_of_synthesisLMI hσ hγ cert traj' hhom' het' hx0 hzeta0 hztilde0 hf

private lemma disagreePart_normSq_eq {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {nx ny : ℕ}
    (x : V → Fin nx → ℝ) (zeta ztilde : V → Fin ny → ℝ) :
    agentVecNormSq (SimpleGraph.disagreePart x) +
        agentVecNormSq (SimpleGraph.disagreePart zeta) +
        agentVecNormSq (SimpleGraph.disagreePart ztilde) =
      ∑ i : Fin (SimpleGraph.laplacianDisagreeDim V),
        (disagreeStateModal G i x zeta ztilde ⬝ᵥ disagreeStateModal G i x zeta ztilde) := by
  rw [agentVecNormSq_eq_sum_sq, agentVecNormSq_eq_sum_sq, agentVecNormSq_eq_sum_sq,
    G.sum_sq_disagreePart_eq x, G.sum_sq_disagreePart_eq zeta, G.sum_sq_disagreePart_eq ztilde,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [disagreeStateModal, dotProduct, sq, Fintype.sum_sum_type, add_assoc]

/-- **Event-Triggered Disagreement Exponential Stability**: on a nontrivial finite graph $G$
(in particular any connected graph, where $0 < G.\mathrm{algebraicConnectivity}$), under homogeneous
scheduling, a `SynthesisLMICertificate` over `[G.algebraicConnectivity, G.maxLapEigenvalue]`,
local event-trigger satisfaction at every step ($\sigma > 0$), and zero exogenous inputs
($r \equiv 0, w \equiv 0$), there exist constants $C > 0$ and $0 \le \rho < 1$ such that the
disagreement state components
$(x_k - \bar{x}_k, \zeta_k - \bar{\zeta}_k, \tilde{z}_k - \bar{\tilde{z}}_k)$ decay exponentially
at rate $\rho^k$ along the event-triggered closed-loop trajectory (even with nonzero bounded
estimation errors $e_k$). -/
theorem disagreement_exp_stability_of_synthesisLMI {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s} {αz βz σ γ : ℝ}
    (hσ : 0 < σ)
    (cert : SynthesisLMICertificate plant αz βz σ γ
      G.algebraicConnectivity G.maxLapEigenvalue)
    (traj : ClosedLoopTrajectory V G plant cert.controller αz βz)
    (hhom : IsHomogeneousScheduling traj.alpha)
    (het : ∀ k, SatisfiesEventTrigger G σ (traj.r k) (traj.y k) (traj.yhat k))
    (hr : ∀ k, traj.r k = 0) (hw : ∀ k, traj.w k = 0) :
    ∃ (C ρ : ℝ), 0 < C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ k : ℕ,
        agentVecNormSq (SimpleGraph.disagreePart (traj.x k)) +
            agentVecNormSq (SimpleGraph.disagreePart (traj.zeta k)) +
            agentVecNormSq (SimpleGraph.disagreePart (traj.ztilde k)) ≤
          C * ρ ^ k *
            (agentVecNormSq (SimpleGraph.disagreePart (traj.x 0)) +
              agentVecNormSq (SimpleGraph.disagreePart (traj.zeta 0)) +
              agentVecNormSq (SimpleGraph.disagreePart (traj.ztilde 0))) := by
  classical
  have : Nonempty (Fin (SimpleGraph.laplacianDisagreeDim V)) :=
    ⟨⟨0, SimpleGraph.pos_laplacianDisagreeDim V⟩⟩
  obtain ⟨v₀⟩ : Nonempty V := inferInstance
  have hs_pos : 0 < s := by
    by_contra hs0
    have h0 : s = 0 := Nat.eq_zero_of_not_pos hs0
    subst h0
    have h1 := (traj.alpha_simplex 0 v₀).2
    simp at h1
  have hs_ne : Nonempty (Fin s) := ⟨⟨0, hs_pos⟩⟩
  have hNeZero_s : NeZero s := ⟨Nat.ne_of_gt hs_pos⟩
  by_cases hne_st : Nonempty (AgentStateIdx nx ny)
  · obtain ⟨idx₀⟩ := hne_st
    obtain ⟨μ, hμ_pos, hmode_strict⟩ :=
      exists_strict_mode_dissipation_of_certificate (nw := nw) hσ cert
        G.laplacianDisagreeEigenvalues G.mem_Icc_laplacianDisagreeEigenvalues
    obtain ⟨αP, βP, hαP_pos, hβP_pos, hP_bds⟩ :=
      TauCeti.exists_uniform_quadratic_bounds
        (X := Unit) (fun _ ↦ cert.lyapunovP) continuous_const fun _ ↦ cert.lyapunovP_posDef
    have hnorm_sq : ∀ v : AgentStateIdx nx ny → ℝ,
        ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (AgentStateIdx nx ny))‖ ^ 2 = v ⬝ᵥ v :=
      fun v ↦ by simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)
    have hP_low : ∀ v : AgentStateIdx nx ny → ℝ, αP * (v ⬝ᵥ v) ≤ v ⬝ᵥ (cert.lyapunovP *ᵥ v) :=
      fun v ↦ by simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using
        (hP_bds () (WithLp.toLp 2 v)).1
    have hP_high : ∀ v : AgentStateIdx nx ny → ℝ, v ⬝ᵥ (cert.lyapunovP *ᵥ v) ≤ βP * (v ⬝ᵥ v) :=
      fun v ↦ by simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using
        (hP_bds () (WithLp.toLp 2 v)).2
    have hμ_le_βP : μ ≤ βP := by
      let e0 : AgentStateIdx nx ny → ℝ := Pi.single idx₀ 1
      have he0_dot : e0 ⬝ᵥ e0 = 1 := by simp [e0, dotProduct_single]
      let i₀ : Fin (SimpleGraph.laplacianDisagreeDim V) :=
        ⟨0, SimpleGraph.pos_laplacianDisagreeDim V⟩
      have hstep0 := hmode_strict i₀ (traj.alpha_simplex 0 v₀) e0 0
      simp only [Matrix.mulVec_zero, add_zero, dotProduct_zero] at hstep0
      let u0 := modeACL plant cert.controller (traj.alpha 0 v₀) αz βz
        (G.laplacianDisagreeEigenvalues i₀) *ᵥ e0
      have hnn1 : 0 ≤ u0 ⬝ᵥ (cert.lyapunovP *ᵥ u0) := by
        simpa [star_trivial] using cert.lyapunovP_posDef.posSemidef.dotProduct_mulVec_nonneg u0
      have hnn2 : 0 ≤ σ * ((modeCeta plant (traj.alpha 0 v₀)
          (G.laplacianDisagreeEigenvalues i₀) *ᵥ e0) ⬝ᵥ
          (modeCeta plant (traj.alpha 0 v₀) (G.laplacianDisagreeEigenvalues i₀) *ᵥ e0)) :=
        mul_nonneg hσ.le (vecNormSq_nonneg _)
      have hhi := hP_high e0
      rw [he0_dot] at hstep0 hhi
      linarith
    let ρ : ℝ := 1 - μ / βP
    have hρ₀ : 0 ≤ ρ := by
      dsimp only [ρ]
      have hdiv : μ / βP ≤ 1 := (div_le_one hβP_pos).mpr hμ_le_βP
      linarith
    have hρ₁ : ρ < 1 := by
      dsimp only [ρ]
      linarith [div_pos hμ_pos hβP_pos]
    let Vseq : ℕ → ℝ := fun k ↦
      disagreeLyapunov G cert.lyapunovP (traj.x k) (traj.zeta k) (traj.ztilde k)
    let Nseq : ℕ → ℝ := fun k ↦
      ∑ i : Fin (SimpleGraph.laplacianDisagreeDim V),
        (disagreeStateModal G i (traj.x k) (traj.zeta k) (traj.ztilde k) ⬝ᵥ
          disagreeStateModal G i (traj.x k) (traj.zeta k) (traj.ztilde k))
    have hV_step : ∀ k : ℕ, Vseq (k + 1) ≤ ρ * Vseq k := by
      intro k
      have hf0 : ∀ i : Fin (SimpleGraph.laplacianDisagreeDim V),
          disagreeExogModal G i (traj.r k) (traj.w k) = 0 := fun i ↦ by
        ext idx; rcases idx with c | c <;> simp [disagreeExogModal, hr k, hw k]
      have hm : ∀ i : Fin (SimpleGraph.laplacianDisagreeDim V),
          let ψNext := disagreeStateModal G i (traj.x (k + 1))
            (traj.zeta (k + 1)) (traj.ztilde (k + 1))
          let ψ := disagreeStateModal G i (traj.x k) (traj.zeta k) (traj.ztilde k)
          let η := G.disagreeModalCoord i (traj.etaHat k)
          let e := G.disagreeModalCoord i (traj.err k)
          ψNext ⬝ᵥ (cert.lyapunovP *ᵥ ψNext) - ψ ⬝ᵥ (cert.lyapunovP *ᵥ ψ) ≤
            -μ * (ψ ⬝ᵥ ψ) - σ * (η ⬝ᵥ η) + e ⬝ᵥ e := by
        intro i
        obtain ⟨htr_ψ, htr_η, _⟩ := disagreeModalCoord_transition traj hhom v₀ i k
        rw [hf0 i, Matrix.mulVec_zero, add_zero] at htr_ψ htr_η
        have hs := hmode_strict i (traj.alpha_simplex k v₀)
          (disagreeStateModal G i (traj.x k) (traj.zeta k) (traj.ztilde k))
          (G.disagreeModalCoord i (traj.err k))
        dsimp only at hs ⊢
        rwa [← htr_ψ, ← htr_η] at hs
      have hsum : (∑ i : Fin (SimpleGraph.laplacianDisagreeDim V),
          (disagreeStateModal G i (traj.x (k + 1)) (traj.zeta (k + 1)) (traj.ztilde (k + 1)) ⬝ᵥ
              (cert.lyapunovP *ᵥ
                disagreeStateModal G i (traj.x (k + 1)) (traj.zeta (k + 1))
                  (traj.ztilde (k + 1))) -
            disagreeStateModal G i (traj.x k) (traj.zeta k) (traj.ztilde k) ⬝ᵥ
              (cert.lyapunovP *ᵥ
                disagreeStateModal G i (traj.x k) (traj.zeta k) (traj.ztilde k)))) ≤
          ∑ i : Fin (SimpleGraph.laplacianDisagreeDim V),
            (-μ * (disagreeStateModal G i (traj.x k) (traj.zeta k) (traj.ztilde k) ⬝ᵥ
                disagreeStateModal G i (traj.x k) (traj.zeta k) (traj.ztilde k)) -
              σ * (G.disagreeModalCoord i (traj.etaHat k) ⬝ᵥ
                G.disagreeModalCoord i (traj.etaHat k)) +
              G.disagreeModalCoord i (traj.err k) ⬝ᵥ G.disagreeModalCoord i (traj.err k)) :=
        Finset.sum_le_sum fun i _ ↦ hm i
      rw [Finset.sum_sub_distrib] at hsum
      have hη_sum : (∑ i : Fin (SimpleGraph.laplacianDisagreeDim V),
          G.disagreeModalCoord i (traj.etaHat k) ⬝ᵥ G.disagreeModalCoord i (traj.etaHat k)) =
          agentVecNormSq (traj.etaHat k) :=
        sum_disagree_dotProduct_eq_agentVecNormSq_of_agree_zero G
          (agreeModalCoord_etaHat_eq_zero traj k)
      have he_le : (∑ i : Fin (SimpleGraph.laplacianDisagreeDim V),
          G.disagreeModalCoord i (traj.err k) ⬝ᵥ G.disagreeModalCoord i (traj.err k)) ≤
          agentVecNormSq (traj.err k) :=
        sum_disagree_dotProduct_le_agentVecNormSq G (traj.err k)
      have het_sum : agentVecNormSq (traj.err k) ≤ σ * agentVecNormSq (traj.etaHat k) :=
        agentVecNormSq_estError_le G (het k)
      have hrhs : (∑ i : Fin (SimpleGraph.laplacianDisagreeDim V),
          (-μ * (disagreeStateModal G i (traj.x k) (traj.zeta k) (traj.ztilde k) ⬝ᵥ
              disagreeStateModal G i (traj.x k) (traj.zeta k) (traj.ztilde k)) -
            σ * (G.disagreeModalCoord i (traj.etaHat k) ⬝ᵥ
              G.disagreeModalCoord i (traj.etaHat k)) +
            G.disagreeModalCoord i (traj.err k) ⬝ᵥ G.disagreeModalCoord i (traj.err k))) =
          -μ * Nseq k - σ * agentVecNormSq (traj.etaHat k) +
            (∑ i, G.disagreeModalCoord i (traj.err k) ⬝ᵥ G.disagreeModalCoord i (traj.err k)) := by
        simp only [Nseq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hη_sum]
      have hV_le_βN : Vseq k ≤ βP * Nseq k := by
        dsimp only [Vseq, disagreeLyapunov, Nseq]
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ hP_high _
      have hmul := mul_le_mul_of_nonneg_left hV_le_βN (div_nonneg hμ_pos.le hβP_pos.le)
      have hcancel : (μ / βP) * (βP * Nseq k) = μ * Nseq k := by
        field_simp [hβP_pos.ne']
      rw [hcancel] at hmul
      have hcomb : Vseq (k + 1) - Vseq k ≤ -μ * Nseq k := by
        dsimp only [Vseq, disagreeLyapunov] at hsum ⊢
        linarith [hsum, hrhs, he_le, het_sum]
      have hρ_eq : ρ * Vseq k = Vseq k - (μ / βP) * Vseq k := by
        dsimp only [ρ]; ring
      linarith [hcomb, hmul, hρ_eq]
    have hV_pow : ∀ k : ℕ, Vseq k ≤ ρ ^ k * Vseq 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc Vseq (k + 1)
            ≤ ρ * Vseq k := hV_step k
          _ ≤ ρ * (ρ ^ k * Vseq 0) := mul_le_mul_of_nonneg_left ih hρ₀
          _ = ρ ^ (k + 1) * Vseq 0 := by rw [pow_succ', mul_assoc]
    refine ⟨βP / αP, ρ, div_pos hβP_pos hαP_pos, hρ₀, hρ₁, fun k ↦ ?_⟩
    rw [disagreePart_normSq_eq (G := G), disagreePart_normSq_eq (G := G)]
    have hlow : αP * Nseq k ≤ Vseq k := by
      dsimp only [Nseq, Vseq, disagreeLyapunov]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ hP_low _
    have hhigh0 : Vseq 0 ≤ βP * Nseq 0 := by
      dsimp only [Nseq, Vseq, disagreeLyapunov]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ hP_high _
    have hcomb : αP * Nseq k ≤ ρ ^ k * (βP * Nseq 0) :=
      hlow.trans ((hV_pow k).trans (mul_le_mul_of_nonneg_left hhigh0 (pow_nonneg hρ₀ k)))
    have hdiv := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hαP_pos.le)
    have hleft : αP⁻¹ * (αP * Nseq k) = Nseq k := by field_simp [hαP_pos.ne']
    have hright : αP⁻¹ * (ρ ^ k * (βP * Nseq 0)) = (βP / αP) * ρ ^ k * Nseq 0 := by ring
    rwa [hleft, hright] at hdiv
  · have hempty : IsEmpty (AgentStateIdx nx ny) := not_nonempty_iff.mp hne_st
    have hnx0 : IsEmpty (Fin nx) := ⟨fun c ↦ hempty.false (Sum.inl c)⟩
    have hny0 : IsEmpty (Fin ny) := ⟨fun c ↦ hempty.false (Sum.inr (Sum.inl c))⟩
    refine ⟨1, 0, zero_lt_one, le_rfl, zero_lt_one, fun k ↦ ?_⟩
    have h0x : ∀ u : V → Fin nx → ℝ, agentVecNormSq u = 0 := fun u ↦ by
      simp [agentVecNormSq_eq_sum_sq]
    have h0y : ∀ u : V → Fin ny → ℝ, agentVecNormSq u = 0 := fun u ↦ by
      simp [agentVecNormSq_eq_sum_sq]
    simp [h0x, h0y]

end Theorem1

end Papers.arxiv_2209_01888
