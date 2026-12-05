module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario E. Villanueva, Matthias A. Müller,
   Boris Houska, "Configuration-Constrained Tube MPC", arXiv:2208.12554,
   https://arxiv.org/abs/2208.12554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12554.TubeMPCProblem
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Configuration-Constrained Tube MPC Feedback Law and Closed-Loop Stability

Formalizes Section 5.5 (`μ_MPC`, shifted-tube descent `eq::Ld`, and Theorem 4 `thm::stability`) of
Villanueva, Müller, and Houska, *Configuration-Constrained Tube MPC*, `arXiv:2208.12554`, under
standard Lean axioms.

## Main declarations

- `IsMPCFeedback`, `exists_mpcFeedback`, `mpcFeedback_mem_inputSet`,
  `mpcFeedback_nextState_mem_polyhedron`: convex-combination MPC feedback law
  $\mu_{\mathrm{MPC}}(\hat x) = \sum_{I \in \mathcal{V}} \theta_I u_{0,I}^\star(\hat x)$, input
  constraint satisfaction, and one-step robust tube enclosure.
- `shiftedTube`, `shiftedControl`, `shifted_joint_feasible_and_descent`: shifted tube and vertex
  control sequences $(\widetilde y, \widetilde u)$ and one-step rotated Lyapunov descent (`eq::Ld`).
- `exists_parametric_cctmpc_policy`: existence of parametric optimal CCTMPC solution selectors
  `(yStar, uStar)` and an admissible feedback selector `μMPC` on the feasible domain.
- `cctmpc_stability`: Theorem 4 (`thm::stability`), proving recursive feasibility, robust state
  enclosure $x_k \in P(Y, y_0^\star(x_k))$, and asymptotic stability
  $y^\star(x_k) \to [y_{\mathrm{s}}, \dots, y_{\mathrm{s}}]$ uniformly over all uncertainty
  realizations $[A_k, B_k] \in \Delta$ and $w_k \in \mathbb{W}$.

## Source correspondence

Formalizes Section 5.5 (`μ_MPC`, `eq::LDAUX`, `eq::Ld`, and Theorem 4 `thm::stability`) of
`arXiv:2208.12554`.

## Formalization Notes

Inherits the two `arXiv:2208.12554` corrections from `TerminalLyapunov.lean` ($\lambda \in
\mathbb{R}^m$ in `IsRegularSteadyState` and contractive $u_\sigma$ at $(\sigma, \beta \sigma)$);
no additional discrepancies arise in Section 5.5.
-/

public section

namespace Papers.arxiv_2208_12554

open Matrix Set

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => exact (continuous_const (y := (0 : ℝ))).congr fun _ ↦ by simp
  | insert i s hi ih =>
    exact ((hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).congr fun a ↦ by
        simp [Finset.sum_insert hi]

private lemma continuous_dotProduct_right {m : ℕ} (v : Fin m → ℝ) :
    Continuous (fun w : Fin m → ℝ ↦ v ⬝ᵥ w) := by
  simp only [dotProduct]
  exact continuous_finset_sum' Finset.univ fun i _ ↦
    (continuous_const.mul (continuous_apply i)).congr fun _ ↦ rfl

section MPCFeedback

variable {m nx nu nw l : ℕ}

/-- Admissible MPC convex-combination feedback law
$\mu_{\mathrm{MPC}}(\hat x) = \sum_{I \in \mathcal{V}} \theta_I u_{0,I}$. -/
def IsMPCFeedback (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
    (xHat : Fin nx → ℝ) (y0 : Fin m → ℝ)
    (u0 : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) (uMPC : Fin nu → ℝ) : Prop :=
  let _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
  ∃ θ : {I // I ∈ vertexIndexSet Y σ} → ℝ,
    (∀ I, 0 ≤ θ I) ∧ (∑ I, θ I = 1) ∧
    (∑ I, θ I • (vertexMatrix Y I.1 *ᵥ y0) = xHat) ∧
    uMPC = ∑ I, θ I • u0 I

theorem isMPCFeedback_def (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
    (xHat : Fin nx → ℝ) (y0 : Fin m → ℝ)
    (u0 : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) (uMPC : Fin nu → ℝ) :
    IsMPCFeedback Y σ xHat y0 u0 uMPC =
      let _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
      ∃ θ : {I // I ∈ vertexIndexSet Y σ} → ℝ,
        (∀ I, 0 ≤ θ I) ∧ (∑ I, θ I = 1) ∧
        (∑ I, θ I • (vertexMatrix Y I.1 *ᵥ y0) = xHat) ∧
        uMPC = ∑ I, θ I • u0 I := by rfl

theorem isMPCFeedback_eq (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
    [Fintype {I // I ∈ vertexIndexSet Y σ}]
    (xHat : Fin nx → ℝ) (y0 : Fin m → ℝ)
    (u0 : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) (uMPC : Fin nu → ℝ) :
    IsMPCFeedback Y σ xHat y0 u0 uMPC ↔
      ∃ θ : {I // I ∈ vertexIndexSet Y σ} → ℝ,
        (∀ I, 0 ≤ θ I) ∧ (∑ I, θ I = 1) ∧
        (∑ I, θ I • (vertexMatrix Y I.1 *ᵥ y0) = xHat) ∧
        uMPC = ∑ I, θ I • u0 I := by
  rw [isMPCFeedback_def]
  have h := Subsingleton.elim (Fintype.ofFinite {I // I ∈ vertexIndexSet Y σ}) ‹_›
  subst h; rfl

variable {Y : Matrix (Fin m) (Fin nx) ℝ} {σ : Fin m → ℝ}
  {Abar : Fin l → Matrix (Fin nx) (Fin nx) ℝ} {Bbar : Fin l → Matrix (Fin nx) (Fin nu) ℝ}
  {C : Matrix (Fin nx) (Fin nw) ℝ} {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)}
  {W : Set (Fin nw → ℝ)} {β : ℝ}

/-- Existence of an admissible MPC feedback input $\mu_{\mathrm{MPC}}(\hat x)$ whenever
$\hat x \in P(Y, y_0)$ and $y_0 \in \mathbb{Y}_{\mathcal{V}}$. -/
theorem exists_mpcFeedback
    (hC : IsContractiveTemplate Y σ Abar Bbar C X U W β)
    {xHat : Fin nx → ℝ} {y0 : Fin m → ℝ}
    (hxHat : xHat ∈ Y.halfspacePolyhedron y0)
    (hy0 : y0 ∈ configDomain Y (vertexIndexSet Y σ))
    (u0 : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) :
    ∃ uMPC : Fin nu → ℝ, IsMPCFeedback Y σ xHat y0 u0 uMPC := by
  have _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
  obtain ⟨θ, hθ0, hθ1, hθx⟩ := exists_convex_weights_of_mem_polyhedron Y σ
    hC.nonempty hC.isBounded hC.isEntirelySimple hy0 hxHat
  exact ⟨∑ I, θ I • u0 I, (isMPCFeedback_eq Y σ xHat y0 u0 _).mpr ⟨θ, hθ0, hθ1, hθx, rfl⟩⟩

/-- Any admissible MPC feedback input satisfies the convex input constraint
$\mu_{\mathrm{MPC}}(\hat x) \in \mathbb{U}$. -/
theorem mpcFeedback_mem_inputSet
    (hUconv : Convex ℝ U) {xHat : Fin nx → ℝ} {y0 : Fin m → ℝ}
    {u0 : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ} {uMPC : Fin nu → ℝ}
    (hfb : IsMPCFeedback Y σ xHat y0 u0 uMPC) (hu0 : ∀ I, u0 I ∈ U) :
    uMPC ∈ U := by
  have _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
  obtain ⟨θ, hθ0, hθ1, _, rfl⟩ := (isMPCFeedback_eq Y σ xHat y0 u0 uMPC).mp hfb
  exact hUconv.sum_mem (fun I _ ↦ hθ0 I) hθ1 (fun I _ ↦ hu0 I)

/-- One-step robust tube enclosure under the MPC feedback law: for every `[A, B] ∈ Δ` and
`w ∈ W`, the next state lies in `P(Y, y_1)`. -/
theorem mpcFeedback_nextState_mem_polyhedron
    (hWcomp : IsCompact W) (hWne : W.Nonempty)
    {xHat : Fin nx → ℝ} {y0 y1 : Fin m → ℝ}
    {u0 : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ} {uMPC : Fin nu → ℝ}
    (hfb : IsMPCFeedback Y σ xHat y0 u0 uMPC)
    (hu0 : u0 ∈ feasibleControls Y σ Abar Bbar C X U W y0 y1)
    {AB : Matrix (Fin nx) (Fin nx) ℝ × Matrix (Fin nx) (Fin nu) ℝ}
    (hAB : AB ∈ matrixPolytope Abar Bbar) {w : Fin nw → ℝ} (hw : w ∈ W) :
    AB.1 *ᵥ xHat + AB.2 *ᵥ uMPC + C *ᵥ w ∈ Y.halfspacePolyhedron y1 := by
  have _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
  obtain ⟨θ, hθ0, hθ1, hθx, rfl⟩ := (isMPCFeedback_eq Y σ xHat y0 u0 uMPC).mp hfb
  exact vertexControl_step_mem_polyhedron Y σ hWcomp hWne hθ0 hθ1 hθx
    (mem_feasibleControls_iff.mp hu0).2.2.2.2.2 hAB hw

end MPCFeedback

section StabilityTheorem

variable {m nx nu nw l : ℕ}

/-- The shifted tube parameter sequence $\widetilde y = [y_1, \dots, y_N, y_{\mathrm{s}} +
\alpha (\sigma - y_{\mathrm{s}})]$ for recursive feasibility and Lyapunov descent. -/
def shiftedTube {N : ℕ} (σ ys : Fin m → ℝ) (y : Fin (N + 1) → Fin m → ℝ) (α : ℝ) :
    Fin (N + 1) → Fin m → ℝ :=
  Fin.lastCases (ys + α • (σ - ys)) (fun k : Fin N ↦ y k.succ)

theorem shiftedTube_def {N : ℕ} (σ ys : Fin m → ℝ) (y : Fin (N + 1) → Fin m → ℝ) (α : ℝ) :
    shiftedTube σ ys y α = Fin.lastCases (ys + α • (σ - ys)) (fun k : Fin N ↦ y k.succ) := by rfl

@[simp]
theorem shiftedTube_castSucc {N : ℕ} (σ ys : Fin m → ℝ) (y : Fin (N + 1) → Fin m → ℝ) (α : ℝ)
    (k : Fin N) : shiftedTube σ ys y α k.castSucc = y k.succ := by
  rw [shiftedTube_def]; simp

@[simp]
theorem shiftedTube_last {N : ℕ} (σ ys : Fin m → ℝ) (y : Fin (N + 1) → Fin m → ℝ) (α : ℝ) :
    shiftedTube σ ys y α (Fin.last N) = ys + α • (σ - ys) := by
  rw [shiftedTube_def]; simp

theorem shiftedTube_zero {N : ℕ} (σ ys : Fin m → ℝ) (y : Fin (N + 1) → Fin m → ℝ) (α : ℝ)
    (hN : 0 < N) : shiftedTube σ ys y α 0 = y (⟨0, hN⟩ : Fin N).succ :=
  shiftedTube_castSucc σ ys y α ⟨0, hN⟩

/-- The shifted vertex control sequence $\widetilde u = [u_1, \dots, u_{N-1}, u_N]$ for recursive
feasibility and Lyapunov descent. -/
def shiftedControl {Y : Matrix (Fin m) (Fin nx) ℝ} {σ : Fin m → ℝ} {N : ℕ}
    (u : Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)
    (uN : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) :
    Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ :=
  fun k ↦ if h : k.val + 1 < N then u ⟨k.val + 1, h⟩ else uN

theorem shiftedControl_def {Y : Matrix (Fin m) (Fin nx) ℝ} {σ : Fin m → ℝ} {N : ℕ}
    (u : Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)
    (uN : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) :
    shiftedControl u uN = fun k ↦ if h : k.val + 1 < N then u ⟨k.val + 1, h⟩ else uN := by rfl

@[simp]
theorem shiftedControl_apply {Y : Matrix (Fin m) (Fin nx) ℝ} {σ : Fin m → ℝ} {N : ℕ}
    (u : Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)
    (uN : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) (k : Fin N) :
    shiftedControl u uN k = if h : k.val + 1 < N then u ⟨k.val + 1, h⟩ else uN := by rfl

private lemma exists_strictMono_of_forall_exists {P : ℕ → Prop}
    (h : ∀ n : ℕ, ∃ k ≥ n, P k) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, P (φ n) := by
  choose g hg_ge hgP using h
  refine ⟨Nat.rec (g 0) (fun _ prev ↦ g (prev + 1)), ?_, ?_⟩
  · exact strictMono_nat_of_lt_succ fun n ↦ Nat.lt_of_succ_le (hg_ge _)
  · intro n; cases n with
    | zero => exact hgP 0
    | succ n => exact hgP _

variable {Y : Matrix (Fin m) (Fin nx) ℝ} {σ : Fin m → ℝ}
  {Abar : Fin l → Matrix (Fin nx) (Fin nx) ℝ} {Bbar : Fin l → Matrix (Fin nx) (Fin nu) ℝ}
  {C : Matrix (Fin nx) (Fin nw) ℝ} {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)}
  {W : Set (Fin nw → ℝ)}
  {ℓ : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) → ℝ}
  {ys : Fin m → ℝ} {us uσ : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ}
  {lam : Fin m → ℝ} {β L_ell : ℝ} {N : ℕ}

/-- One-step shifted-tube feasibility and rotated Lyapunov descent. -/
theorem shifted_joint_feasible_and_descent
    (hβ1 : β < 1) (hσ_pos : ∀ i, 0 < σ i)
    (hXconv : Convex ℝ X) (hUconv : Convex ℝ U) (hWcomp : IsCompact W) (hWne : W.Nonempty)
    (hℓ_lip : ∀ p ∈ segment ℝ (ys, us) (σ, uσ), ∀ q ∈ segment ℝ (ys, us) (σ, uσ),
      |ℓ p - ℓ q| ≤ L_ell * stateControlDist p q)
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam) (hys_le : ys ≤ σ)
    (huσ : uσ ∈ feasibleControls Y σ Abar Bbar C X U W σ (β • σ)) (hN : 0 < N)
    {xHat : Fin nx → ℝ}
    {z : (Fin (N + 1) → Fin m → ℝ) ×
      (Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) ×
      ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) × ℝ}
    (hz : z ∈ jointFeasible Y σ Abar Bbar C X U W ys N xHat)
    {uMPC : Fin nu → ℝ} (hfb : IsMPCFeedback Y σ xHat (z.1 0) (z.2.1 ⟨0, hN⟩) uMPC)
    {AB : Matrix (Fin nx) (Fin nx) ℝ × Matrix (Fin nx) (Fin nu) ℝ}
    (hAB : AB ∈ matrixPolytope Abar Bbar) {w : Fin nw → ℝ} (hw : w ∈ W) :
    let γ := contractionRate β σ ys
    let ρ := terminalSlope L_ell γ σ ys uσ us lam
    let zTilde := (shiftedTube σ ys z.1 z.2.2.2, shiftedControl z.2.1 z.2.2.1,
      us + z.2.2.2 • (uσ - us), z.2.2.2 * γ)
    let xNext := AB.1 *ᵥ xHat + AB.2 *ᵥ uMPC + C *ᵥ w
    zTilde ∈ jointFeasible Y σ Abar Bbar C X U W ys N xNext ∧
    jointLyapunov Y σ ℓ ys us lam γ ρ N zTilde +
      (ℓ (z.1 0, z.2.1 ⟨0, hN⟩) + lam ⬝ᵥ (z.1 0 - z.1 (⟨0, hN⟩ : Fin N).succ) - ℓ (ys, us)) ≤
      jointLyapunov Y σ ℓ ys us lam γ ρ N z := by
  rcases z with ⟨y, u, uN, α⟩
  obtain ⟨hfree, _⟩ := mem_jointFeasible_iff.mp hz
  obtain ⟨hu, hα, huN⟩ := mem_jointFeasibleFree_iff.mp hfree
  obtain ⟨hγ0, hγ1, _, _⟩ := contractionRate_mem_and_lt_one hβ1 hσ_pos hys_le
  dsimp only; set γ := contractionRate β σ ys; set ρ := terminalSlope L_ell γ σ ys uσ us lam
  let yT := shiftedTube σ ys y α; let uT := shiftedControl u uN
  have hstep_feas : ∀ k : Fin N,
      uT k ∈ feasibleControls Y σ Abar Bbar C X U W (yT k.castSucc) (yT k.succ) := fun k ↦ by
    dsimp only [yT, uT]; rw [shiftedTube_castSucc, shiftedControl_apply]
    split_ifs with hk
    · have hk1 : k.succ = (⟨k.val + 1, hk⟩ : Fin N).castSucc := Fin.ext rfl
      rw [hk1, shiftedTube_castSucc]; exact hu ⟨k.val + 1, hk⟩
    · have hkl : k.succ = Fin.last N := Fin.ext (by simp; omega)
      rw [hkl, shiftedTube_last]; exact huN
  have hαγ : α * γ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hα.1 hγ0, by simpa using mul_le_mul hα.2 hγ1.le hγ0 zero_le_one⟩
  have huNT : us + α • (uσ - us) ∈ feasibleControls Y σ Abar Bbar C X U W
      (yT (Fin.last N)) (ys + (α * γ) • (σ - ys)) := by
    dsimp only [yT]; rw [shiftedTube_last]
    exact aux_control_mem_feasibleControls hβ1 hσ_pos hXconv hUconv hreg hys_le huσ hα
  have hxNext : AB.1 *ᵥ xHat + AB.2 *ᵥ uMPC + C *ᵥ w ∈ Y.halfspacePolyhedron (yT 0) := by
    dsimp only [yT]; rw [shiftedTube_zero σ ys y α hN]
    exact mpcFeedback_nextState_mem_polyhedron hWcomp hWne hfb (hu ⟨0, hN⟩) hAB hw
  refine ⟨mem_jointFeasible_iff.mpr ⟨mem_jointFeasibleFree_iff.mpr ⟨hstep_feas, hαγ, huNT⟩,
      hxNext⟩, ?_⟩
  let F : Fin (N + 1) → ℝ := Fin.lastCases
    (ℓ (y (Fin.last N), uN) + lam ⬝ᵥ (y (Fin.last N) - (ys + α • (σ - ys))) - ℓ (ys, us))
    (fun k : Fin N ↦ ℓ (y k.castSucc, u k) + lam ⬝ᵥ (y k.castSucc - y k.succ) - ℓ (ys, us))
  have hsum_shift :
      (∑ k : Fin N, (ℓ (yT k.castSucc, uT k) + lam ⬝ᵥ (yT k.castSucc - yT k.succ) - ℓ (ys, us))) =
        ∑ k : Fin N, F k.succ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [yT, uT]; rw [shiftedTube_castSucc, shiftedControl_apply]
    split_ifs with hk
    · have hk1 : k.succ = (⟨k.val + 1, hk⟩ : Fin N).castSucc := Fin.ext rfl
      rw [hk1, shiftedTube_castSucc]; simp only [F, Fin.lastCases_castSucc]
    · have hkl : k.succ = Fin.last N := Fin.ext (by simp; omega)
      rw [hkl, shiftedTube_last]; simp only [F, Fin.lastCases_last]
  have hF0 : F 0 = ℓ (y 0, u ⟨0, hN⟩) + lam ⬝ᵥ (y 0 - y (⟨0, hN⟩ : Fin N).succ) - ℓ (ys, us) := by
    have h0 : (0 : Fin (N + 1)) = (⟨0, hN⟩ : Fin N).castSucc := Fin.ext rfl
    rw [h0]; simp only [F, Fin.lastCases_castSucc]
  have hFsum : F 0 + ∑ k : Fin N, F k.succ =
      (∑ k : Fin N, (ℓ (y k.castSucc, u k) + lam ⬝ᵥ (y k.castSucc - y k.succ) - ℓ (ys, us))) +
        (ℓ (y (Fin.last N), uN) + lam ⬝ᵥ (y (Fin.last N) - (ys + α • (σ - ys))) - ℓ (ys, us)) := by
    rw [← Fin.sum_univ_succ F, Fin.sum_univ_castSucc F]
    simp only [F, Fin.lastCases_castSucc, Fin.lastCases_last]
  have haux := (aux_terminal_step_le (ℓ := ℓ) (us := us) (lam := lam) (uσ := uσ)
    hβ1 hσ_pos hℓ_lip hys_le hα).2
  dsimp only [yT, uT] at hsum_shift
  simp only [jointLyapunov_def, shiftedTube_last]
  linarith

/-- Existence of parametric optimal CCTMPC solution selectors `(yStar, uStar)` and an admissible
MPC feedback selector `μMPC` on the feasible domain. -/
theorem exists_parametric_cctmpc_policy
    (hC : IsContractiveTemplate Y σ Abar Bbar C X U W β) (hσ_pos : ∀ i, 0 < σ i)
    (hXconv : Convex ℝ X) (hXcl : IsClosed X) (hUconv : Convex ℝ U) (hUcl : IsClosed U)
    (hℓ_strict : StrictConvexOn ℝ Set.univ ℓ)
    (hℓ_lip : ∀ p ∈ segment ℝ (ys, us) (σ, uσ), ∀ q ∈ segment ℝ (ys, us) (σ, uσ),
      |ℓ p - ℓ q| ≤ L_ell * stateControlDist p q)
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam) (hys_le : ys ≤ σ)
    (hN : 0 < N) :
    let γ := contractionRate β σ ys
    let ρ := terminalSlope L_ell γ σ ys uσ us lam
    ∃ (yStar : (Fin nx → ℝ) → Fin (N + 1) → Fin m → ℝ)
      (uStar : (Fin nx → ℝ) → Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)
      (μMPC : (Fin nx → ℝ) → Fin nu → ℝ),
      (∀ xHat, (∃ y u, IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N xHat y u) →
        IsCCTMPCMinimizer Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N
          xHat (yStar xHat) (uStar xHat)) ∧
      (∀ xHat, (∃ y u, IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N xHat y u) →
        IsMPCFeedback Y σ xHat (yStar xHat 0) (uStar xHat ⟨0, hN⟩) (μMPC xHat)) := by
  classical
  obtain ⟨_, hγ1, _, _⟩ := contractionRate_mem_and_lt_one hC.beta_lt_one hσ_pos hys_le
  have hℓ_cont := continuous_of_strictConvexOn_univ hℓ_strict
  have hρ0 := terminalSlope_nonneg_of_segment_lip (lam := lam) hγ1.le hℓ_lip
  dsimp only; set γ := contractionRate β σ ys; set ρ := terminalSlope L_ell γ σ ys uσ us lam
  have hex : ∀ xHat, (∃ y u, IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N xHat y u) →
      ∃ yStar uStar, IsCCTMPCMinimizer Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N xHat yStar uStar :=
    fun _ hf ↦ exists_cctmpcMinimizer hXconv hXcl hUconv hUcl hℓ_cont hℓ_strict hreg hγ1 hρ0 hf
  let yS : (Fin nx → ℝ) → Fin (N + 1) → Fin m → ℝ := fun xHat ↦
    if hf : ∃ y u, IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N xHat y u then (hex xHat hf).choose
    else fun _ ↦ ys
  let uS : (Fin nx → ℝ) → Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ := fun xHat ↦
    if hf : ∃ y u, IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N xHat y u then
      (hex xHat hf).choose_spec.choose
    else fun _ ↦ us
  have hopt : ∀ xHat, (∃ y u, IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N xHat y u) →
      IsCCTMPCMinimizer Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N xHat (yS xHat) (uS xHat) := by
    intro xHat hf; simp only [yS, uS, hf, ↓reduceDIte]; exact (hex xHat hf).choose_spec.choose_spec
  have hfb_ex : ∀ xHat, (∃ y u, IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N xHat y u) →
      ∃ uMPC, IsMPCFeedback Y σ xHat (yS xHat 0) (uS xHat ⟨0, hN⟩) uMPC := fun xHat hf ↦ by
    have hfeasS := isFeasibleCCTMPC_iff.mp (isCCTMPCMinimizer_iff.mp (hopt xHat hf)).1
    exact exists_mpcFeedback hC hfeasS.1
      (mem_feasibleControls_iff.mp (hfeasS.2.1 ⟨0, hN⟩)).1 (uS xHat ⟨0, hN⟩)
  let μ : (Fin nx → ℝ) → Fin nu → ℝ := fun xHat ↦
    if hf : ∃ y u, IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N xHat y u then
      (hfb_ex xHat hf).choose
    else 0
  refine ⟨yS, uS, μ, hopt, fun xHat hf ↦ ?_⟩
  simp only [μ, hf, ↓reduceDIte]; exact (hfb_ex xHat hf).choose_spec

/-- Closed-loop recursive feasibility, robust state enclosure, and asymptotic stability of
configuration-constrained tube MPC: for a contractive template (`IsContractiveTemplate`) with
$\sigma > 0$, a regular steady state (`IsRegularSteadyState`) with $y_{\mathrm{s}} \le \sigma$, a
contractive reference control $u_\sigma$ at $(\sigma, \beta \sigma)$, a strictly convex stage cost
$\ell$ that is $\ell_2$-Lipschitz on the segment between $(y_{\mathrm{s}}, u_{\mathrm{s}})$ and
$(\sigma, u_\sigma)$, and prediction horizon $N > 0$, every closed-loop trajectory under
uncertainty realizations $[A_k, B_k] \in \Delta$ and $w_k \in \mathbb{W}$ remains feasible,
satisfies $x_k \in P(Y, y_0^\star(x_k))$ for all $k \in \mathbb{N}$, and satisfies
$y^\star(x_k) \to [y_{\mathrm{s}}, \dots, y_{\mathrm{s}}]$ as $k \to \infty$. -/
theorem cctmpc_stability
    (hC : IsContractiveTemplate Y σ Abar Bbar C X U W β) (hσ_pos : ∀ i, 0 < σ i)
    (hXconv : Convex ℝ X) (hXcl : IsClosed X) (hUconv : Convex ℝ U) (hUcl : IsClosed U)
    (hWcomp : IsCompact W) (hWne : W.Nonempty)
    (hℓ_strict : StrictConvexOn ℝ Set.univ ℓ)
    (hℓ_lip : ∀ p ∈ segment ℝ (ys, us) (σ, uσ), ∀ q ∈ segment ℝ (ys, us) (σ, uσ),
      |ℓ p - ℓ q| ≤ L_ell * stateControlDist p q)
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam) (hys_le : ys ≤ σ)
    (huσ : uσ ∈ feasibleControls Y σ Abar Bbar C X U W σ (β • σ)) (hN : 0 < N)
    {AB : ℕ → Matrix (Fin nx) (Fin nx) ℝ × Matrix (Fin nx) (Fin nu) ℝ}
    (hAB : ∀ k, AB k ∈ matrixPolytope Abar Bbar)
    {w : ℕ → Fin nw → ℝ} (hw : ∀ k, w k ∈ W)
    {yStar : (Fin nx → ℝ) → Fin (N + 1) → Fin m → ℝ}
    {uStar : (Fin nx → ℝ) → Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ}
    (hopt : ∀ xHat, (∃ y u, IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N xHat y u) →
      IsCCTMPCMinimizer Y σ Abar Bbar C X U W ℓ ys us lam
        (contractionRate β σ ys)
        (terminalSlope L_ell (contractionRate β σ ys) σ ys uσ us lam)
        N xHat (yStar xHat) (uStar xHat))
    {μMPC : (Fin nx → ℝ) → Fin nu → ℝ}
    (hμ : ∀ xHat, (∃ y u, IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N xHat y u) →
      IsMPCFeedback Y σ xHat (yStar xHat 0) (uStar xHat ⟨0, hN⟩) (μMPC xHat))
    {x : ℕ → Fin nx → ℝ}
    (hdyn : ∀ k, x (k + 1) = (AB k).1 *ᵥ x k + (AB k).2 *ᵥ μMPC (x k) + C *ᵥ w k)
    (hfeas0 : ∃ y u, IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N (x 0) y u) :
    (∀ k, ∃ y u, IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N (x k) y u) ∧
    (∀ k, x k ∈ Y.halfspacePolyhedron (yStar (x k) 0)) ∧
    Filter.Tendsto (fun k ↦ yStar (x k)) Filter.atTop (nhds (fun _ : Fin (N + 1) ↦ ys)) := by
  have _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
  obtain ⟨_, hγ1, _, _⟩ := contractionRate_mem_and_lt_one hC.beta_lt_one hσ_pos hys_le
  have hℓ_cont := continuous_of_strictConvexOn_univ hℓ_strict
  have hρ0 := terminalSlope_nonneg_of_segment_lip (lam := lam) hγ1.le hℓ_lip
  set γ := contractionRate β σ ys
  set ρ := terminalSlope L_ell γ σ ys uσ us lam
  have hrec : ∀ k, ∃ y u, IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N (x k) y u := by
    intro k; induction k with
    | zero => exact hfeas0
    | succ k ih =>
      obtain ⟨uN, α, hz, _, _, _⟩ := exists_joint_witness_of_isMinimizer
        hXconv hXcl hUconv hUcl hℓ_cont hℓ_strict hreg hγ1 hρ0 (hopt (x k) ih)
      have hsh := (shifted_joint_feasible_and_descent hC.beta_lt_one hσ_pos hXconv hUconv hWcomp
        hWne hℓ_lip hreg hys_le huσ hN hz (hμ (x k) ih) (hAB k) (hw k)).1
      rw [← hdyn k] at hsh
      obtain ⟨hsh_free, hsh_enc⟩ := mem_jointFeasible_iff.mp hsh
      obtain ⟨hsh_step, hsh_α, hsh_uN⟩ := mem_jointFeasibleFree_iff.mp hsh_free
      exact ⟨shiftedTube σ ys (yStar (x k)) α, shiftedControl (uStar (x k)) uN,
        isFeasibleCCTMPC_iff.mpr ⟨hsh_enc, hsh_step, α * γ, hsh_α, us + α • (uσ - us), hsh_uN⟩⟩
  have henc : ∀ k, x k ∈ Y.halfspacePolyhedron (yStar (x k) 0) :=
    fun k ↦ (isFeasibleCCTMPC_iff.mp (isCCTMPCMinimizer_iff.mp (hopt (x k) (hrec k))).1).1
  refine ⟨hrec, henc, ?_⟩
  choose uN α hzStar hminStar _ _ using fun k ↦ exists_joint_witness_of_isMinimizer
    hXconv hXcl hUconv hUcl hℓ_cont hℓ_strict hreg hγ1 hρ0 (hopt (x k) (hrec k))
  let Z := (Fin (N + 1) → Fin m → ℝ) ×
    (Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) ×
    ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) × ℝ
  let zStar : ℕ → Z := fun k ↦ (yStar (x k), uStar (x k), uN k, α k)
  let zTilde : ℕ → Z := fun k ↦ (shiftedTube σ ys (yStar (x k)) (α k),
    shiftedControl (uStar (x k)) (uN k), us + α k • (uσ - us), α k * γ)
  let Φ : Z → ℝ := jointLyapunov Y σ ℓ ys us lam γ ρ N
  let L : ℕ → ℝ := fun k ↦ Φ (zStar k)
  let r : ℕ → ℝ := fun k ↦ ℓ (yStar (x k) 0, uStar (x k) ⟨0, hN⟩) +
    lam ⬝ᵥ (yStar (x k) 0 - yStar (x k) (⟨0, hN⟩ : Fin N).succ) - ℓ (ys, us)
  have hsh : ∀ k, zTilde k ∈ jointFeasible Y σ Abar Bbar C X U W ys N (x (k + 1)) ∧
      Φ (zTilde k) + r k ≤ L k := fun k ↦ by
    have h := shifted_joint_feasible_and_descent hC.beta_lt_one hσ_pos hXconv hUconv hWcomp
      hWne hℓ_lip hreg hys_le huσ hN (hzStar k) (hμ (x k) (hrec k)) (hAB k) (hw k)
    rwa [← hdyn k] at h
  have hL_nonneg : ∀ k, 0 ≤ L k :=
    fun k ↦ jointLyapunov_nonneg hreg hγ1 hρ0 (mem_jointFeasible_iff.mp (hzStar k)).1
  have hr_nonneg : ∀ k, 0 ≤ r k := fun k ↦ by
    have hu0 : uStar (x k) ⟨0, hN⟩ ∈
        feasibleControls Y σ Abar Bbar C X U W
          (yStar (x k) 0) (yStar (x k) (⟨0, hN⟩ : Fin N).succ) :=
      (mem_jointFeasibleFree_iff.mp (mem_jointFeasible_iff.mp (hzStar k)).1).1 ⟨0, hN⟩
    have hsd := hreg.strong_duality _ _ _ hu0
    dsimp only [r]; linarith
  have hL_le_tilde : ∀ k, L (k + 1) ≤ Φ (zTilde k) := fun k ↦ hminStar (k + 1) (hsh k).1
  have hL_anti : Antitone L := antitone_nat_of_succ_le fun k ↦ by
    linarith [hL_le_tilde k, (hsh k).2, hr_nonneg k]
  have hL_bdd : BddBelow (Set.range L) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hL_nonneg k⟩
  let Linf : ℝ := ⨅ k, L k
  have hL_lim : Filter.Tendsto L Filter.atTop (nhds Linf) := tendsto_atTop_ciInf hL_anti hL_bdd
  have hL1_lim : Filter.Tendsto (fun k ↦ L (k + 1)) Filter.atTop (nhds Linf) :=
    hL_lim.comp (Filter.tendsto_add_atTop_nat 1)
  have hr_lim : Filter.Tendsto r Filter.atTop (nhds 0) :=
    squeeze_zero (g := fun k ↦ L k - L (k + 1)) hr_nonneg
      (fun k ↦ by linarith [hL_le_tilde k, (hsh k).2])
      (by simpa [sub_self] using hL_lim.sub hL1_lim)
  have htilde_lim : Filter.Tendsto (fun k ↦ Φ (zTilde k)) Filter.atTop (nhds Linf) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hL1_lim hL_lim hL_le_tilde
      (fun k ↦ by linarith [(hsh k).2, hr_nonneg k])
  let K : Set Z := {z ∈ jointFeasibleFree Y σ Abar Bbar C X U W ys N | Φ z ≤ L 0}
  have hK_comp : IsCompact K := isCompact_jointLyapunov_sublevel (N := N) hXconv hXcl hUconv hUcl
    hℓ_cont hℓ_strict hreg hγ1 hρ0 (L 0)
  have hzStar_K : ∀ k, zStar k ∈ K :=
    fun k ↦ ⟨(mem_jointFeasible_iff.mp (hzStar k)).1, hL_anti (Nat.zero_le k)⟩
  have hzTilde_K : ∀ k, zTilde k ∈ K := fun k ↦
    ⟨(mem_jointFeasible_iff.mp (hsh k).1).1,
      by linarith [(hsh k).2, hr_nonneg k, hL_anti (Nat.zero_le k)]⟩
  have hΦ_cont : Continuous Φ := continuous_jointLyapunov hℓ_cont
  have hy0_lim : Filter.Tendsto (fun k ↦ yStar (x k) 0) Filter.atTop (nhds ys) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    obtain ⟨φ, hφ_mono, hφ_dist⟩ := exists_strictMono_of_forall_exists hfreq
    obtain ⟨zLim, hzLimK, ψ, hψ_mono, hψ_lim⟩ :=
      hK_comp.tendsto_subseq fun n ↦ hzStar_K (φ n)
    have hcomp_mono : StrictMono (φ ∘ ψ) := hφ_mono.comp hψ_mono
    have hy0_sub : Filter.Tendsto (fun n ↦ (zStar (φ (ψ n))).1 0) Filter.atTop (nhds (zLim.1 0)) :=
      ((continuous_apply (0 : Fin (N + 1))).comp continuous_fst).tendsto zLim |>.comp hψ_lim
    have hdist_ge : ε ≤ dist (zLim.1 0) ys :=
      ge_of_tendsto (hy0_sub.dist tendsto_const_nhds)
        (Filter.Eventually.of_forall fun _ ↦ hφ_dist _)
    have hr_cont : Continuous (fun z : Z ↦ ℓ (z.1 0, z.2.1 ⟨0, hN⟩) +
        lam ⬝ᵥ (z.1 0 - z.1 (⟨0, hN⟩ : Fin N).succ) - ℓ (ys, us)) :=
      ((hℓ_cont.comp (((continuous_apply (0 : Fin (N + 1))).comp continuous_fst).prodMk
        ((continuous_apply (⟨0, hN⟩ : Fin N)).comp (continuous_fst.comp continuous_snd)))).add
        ((continuous_dotProduct_right lam).comp
          (((continuous_apply (0 : Fin (N + 1))).comp continuous_fst).sub
            ((continuous_apply (⟨0, hN⟩ : Fin N).succ).comp continuous_fst)))).sub continuous_const
    have hr_sub1 : Filter.Tendsto (fun n ↦ r (φ (ψ n))) Filter.atTop
        (nhds (ℓ (zLim.1 0, zLim.2.1 ⟨0, hN⟩) +
          lam ⬝ᵥ (zLim.1 0 - zLim.1 (⟨0, hN⟩ : Fin N).succ) - ℓ (ys, us))) :=
      (hr_cont.tendsto zLim).comp hψ_lim
    have hr_sub2 : Filter.Tendsto (fun n ↦ r (φ (ψ n))) Filter.atTop (nhds 0) :=
      hr_lim.comp hcomp_mono.tendsto_atTop
    have hr0 : ℓ (zLim.1 0, zLim.2.1 ⟨0, hN⟩) +
        lam ⬝ᵥ (zLim.1 0 - zLim.1 (⟨0, hN⟩ : Fin N).succ) - ℓ (ys, us) = 0 :=
      tendsto_nhds_unique hr_sub1 hr_sub2
    have hyl0 : zLim.1 0 = ys :=
      ((rotatedStage_eq_zero_iff hXconv hUconv hℓ_strict hreg
        ((mem_jointFeasibleFree_iff.mp hzLimK.1).1 ⟨0, hN⟩)).mp hr0).1
    rw [hyl0, dist_self] at hdist_ge; linarith
  have hdiff_lim : Filter.Tendsto (fun k ↦ (zTilde k).1 - yStar (x (k + 1))) Filter.atTop
      (nhds 0) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    obtain ⟨φ, hφ_mono, hφ_dist⟩ := exists_strictMono_of_forall_exists hfreq
    obtain ⟨⟨z₁, z₂⟩, ⟨hz₁K, hz₂K⟩, ψ, hψ_mono, hψ_lim⟩ :=
      (hK_comp.prod hK_comp).tendsto_subseq (x := fun n ↦ (zTilde (φ n), zStar (φ n + 1)))
        fun n ↦ ⟨hzTilde_K (φ n), hzStar_K (φ n + 1)⟩
    have hcomp_mono : StrictMono (φ ∘ ψ) := hφ_mono.comp hψ_mono
    have hz₁_lim : Filter.Tendsto (fun n ↦ zTilde (φ (ψ n))) Filter.atTop (nhds z₁) :=
      (continuous_fst.tendsto (z₁, z₂)).comp hψ_lim
    have hz₂_lim : Filter.Tendsto (fun n ↦ zStar (φ (ψ n) + 1)) Filter.atTop (nhds z₂) :=
      (continuous_snd.tendsto (z₁, z₂)).comp hψ_lim
    have hy_diff_sub : Filter.Tendsto (fun n ↦ (zTilde (φ (ψ n))).1 - (zStar (φ (ψ n) + 1)).1)
        Filter.atTop (nhds (z₁.1 - z₂.1)) :=
      ((continuous_fst.tendsto z₁).comp hz₁_lim).sub ((continuous_fst.tendsto z₂).comp hz₂_lim)
    have hdist_ge : ε ≤ dist (z₁.1 - z₂.1) 0 :=
      ge_of_tendsto (hy_diff_sub.dist tendsto_const_nhds)
        (Filter.Eventually.of_forall fun _ ↦ hφ_dist _)
    have hy_ne : z₁.1 ≠ z₂.1 := fun heq ↦ by rw [heq, sub_self, dist_self] at hdist_ge; linarith
    have hΦ₁ : Φ z₁ = Linf := tendsto_nhds_unique ((hΦ_cont.tendsto z₁).comp hz₁_lim)
      (htilde_lim.comp hcomp_mono.tendsto_atTop)
    have hΦ₂ : Φ z₂ = Linf := tendsto_nhds_unique ((hΦ_cont.tendsto z₂).comp hz₂_lim)
      (hL1_lim.comp hcomp_mono.tendsto_atTop)
    have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
    have hhalf_sum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have hmid_lim : Filter.Tendsto
        (fun n ↦ Φ ((1 / 2 : ℝ) • zTilde (φ (ψ n)) + (1 / 2 : ℝ) • zStar (φ (ψ n) + 1)))
        Filter.atTop (nhds (Φ ((1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂))) :=
      (hΦ_cont.tendsto _).comp ((hz₁_lim.const_smul (1 / 2 : ℝ)).add (hz₂_lim.const_smul _))
    have hmid_ge : Linf ≤ Φ ((1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂) :=
      le_of_tendsto_of_tendsto' (hL1_lim.comp hcomp_mono.tendsto_atTop) hmid_lim fun n ↦
        hminStar (φ (ψ n) + 1) (convex_jointFeasible hXconv hUconv (x (φ (ψ n) + 1))
          (hsh (φ (ψ n))).1 (hzStar (φ (ψ n) + 1)) hhalf_pos.le hhalf_pos.le hhalf_sum)
    have hmid_lt := jointLyapunov_strict_convex (ys := ys) (us := us) (lam := lam) (γ := γ)
      (ρ := ρ) hℓ_strict (Or.inl hy_ne) hhalf_pos hhalf_pos hhalf_sum
    change Φ ((1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂) < (1 / 2 : ℝ) * Φ z₁ + (1 / 2 : ℝ) * Φ z₂
      at hmid_lt
    linarith
  have hcoord : ∀ j : ℕ, (hj : j ≤ N) →
      Filter.Tendsto (fun k ↦ yStar (x k) ⟨j, Nat.lt_succ_of_le hj⟩) Filter.atTop (nhds ys) := by
    intro j; induction j with
    | zero => intro _; exact hy0_lim
    | succ j ih =>
      intro hj
      have hjN : j < N := Nat.lt_of_succ_le hj
      let jFin : Fin N := ⟨j, hjN⟩
      have hdiff_j : Filter.Tendsto
          (fun k ↦ yStar (x k) jFin.succ - yStar (x (k + 1)) jFin.castSucc)
          Filter.atTop (nhds 0) := by
        have h := ((continuous_apply jFin.castSucc).tendsto 0).comp hdiff_lim
        simpa only [Function.comp_def, Pi.sub_apply, Pi.zero_apply, zTilde, shiftedTube_castSucc]
          using h
      have hnext_j : Filter.Tendsto (fun k ↦ yStar (x (k + 1)) jFin.castSucc)
          Filter.atTop (nhds ys) :=
        (ih hjN.le).comp (Filter.tendsto_add_atTop_nat 1)
      have hsum_j : Filter.Tendsto (fun k ↦ yStar (x k) jFin.succ) Filter.atTop (nhds ys) := by
        simpa only [sub_add_cancel, zero_add] using hdiff_j.add hnext_j
      exact hsum_j
  exact tendsto_pi_nhds.mpr fun j ↦ hcoord j.val (Nat.le_of_lt_succ j.isLt)

end StabilityTheorem

end Papers.arxiv_2208_12554
