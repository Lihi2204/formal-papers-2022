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

public import Papers.arxiv_2208_12554.ErrataCounterexamples
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Joint Non-Vacuity Witnesses

Instantiates Theorem 3 (`terminalCost_isLyapunov`) and Theorem 4 (`cctmpc_stability`) of
Villanueva, Müller, and Houska, *Configuration-Constrained Tube MPC*, `arXiv:2208.12554`, on two
non-degenerate one-dimensional uncertain linear systems with nontrivial additive disturbance
($C \neq 0$, $\mathbb{W} = [-1, 1]$), all proved under standard Lean axioms:

1. **Regularized stage-cost witness (`sqrtStageCost`)**: $\overline A_1 = 1$, $\overline B_1 = 1$,
   $C = \frac{1}{4} I$, $\mathbb{W} = [-1, 1]$, $\sigma = (2, 2)^\top$,
   $y_{\mathrm{s}} = (\frac{1}{4}, \frac{1}{4})^\top$, $\lambda = 0$, $\gamma = \frac{3}{7}$,
   $x_0 = 1 \notin P(Y, y_{\mathrm{s}})$, $N = 2$ (`witness_terminalCost_isLyapunov`,
   `witness_cctmpc_stability`).
2. **Example 1 quadratic stage-cost witness (`quadraticStageCost`, `ex::eq::ell`)**:
   $\overline A_1 = \frac{1}{2} I$, $\overline B_1 = 1$, $C = \frac{1}{2} I$,
   $\mathbb{W} = [-1, 1]$, $Q = R = S = T = I$, $\sigma = (2, 2)^\top$,
   $y_{\mathrm{s}} = (\frac{1}{2}, \frac{1}{2})^\top$, $u_{\mathrm{s}} = (-\frac{1}{4},
   \frac{1}{4})$, $u_\sigma = (-1, 1)$, nonzero dual multiplier
   $\lambda = (-\frac{5}{4}, -\frac{5}{4})^\top$, $\gamma = \frac{1}{3}$, local Lipschitz constant
   $L_\ell = 8$ on $\mathrm{segment}((y_{\mathrm{s}}, u_{\mathrm{s}}), (\sigma, u_\sigma))$,
   $x_0 = 1 \notin P(Y, y_{\mathrm{s}})$, $N = 2$ (`quadWitness_terminalCost_isLyapunov`,
   `quadWitness_cctmpc_stability`).
-/

public section

namespace Papers.arxiv_2208_12554

open Matrix Set

section SqrtStageCostWitness

/-- System state matrix $\overline A_1 = 1$ for the regularized stage-cost witness. -/
def witnessAbar : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1

theorem witnessAbar_def : witnessAbar = fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

@[simp]
theorem witnessAbar_apply (j : Fin 1) : witnessAbar j = 1 := by rfl

/-- System input matrix $\overline B_1 = 1$ for the regularized stage-cost witness. -/
def witnessBbar : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1

theorem witnessBbar_def : witnessBbar = fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

@[simp]
theorem witnessBbar_apply (j : Fin 1) : witnessBbar j = 1 := by rfl

/-- Nontrivial disturbance matrix $C = \frac{1}{4} I$ for the regularized stage-cost witness. -/
noncomputable def witnessC : Matrix (Fin 1) (Fin 1) ℝ :=
  (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

theorem witnessC_def : witnessC = (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

/-- Template vector $\sigma = (2, 2)^\top$ for the 1D intended-domain witnesses. -/
def witnessSigma : Fin 2 → ℝ := ![2, 2]

theorem witnessSigma_def : witnessSigma = ![2, 2] := by rfl

@[simp]
theorem witnessSigma_zero : witnessSigma 0 = 2 := by rfl

@[simp]
theorem witnessSigma_one : witnessSigma 1 = 2 := by rfl

/-- Steady-state parameter $y_{\mathrm{s}} = (1/4, 1/4)^\top$ for the regularized witness. -/
noncomputable def witnessYs : Fin 2 → ℝ := ![1 / 4, 1 / 4]

theorem witnessYs_def : witnessYs = ![1 / 4, 1 / 4] := by rfl

@[simp]
theorem witnessYs_zero : witnessYs 0 = 1 / 4 := by rfl

@[simp]
theorem witnessYs_one : witnessYs 1 = 1 / 4 := by rfl

/-- Steady-state vertex control $u_{\mathrm{s}}$ sending vertex $+1/4$ to $-1/4$ and vertex
$-1/4$ to $+1/4$. -/
noncomputable def witnessUs :
    {I // I ∈ vertexIndexSet intervalTemplate witnessSigma} → Fin 1 → ℝ :=
  fun I _ ↦ if I.1 = {0} then -(1 / 4 : ℝ) else 1 / 4

theorem witnessUs_def :
    witnessUs =
      fun (I : {I // I ∈ vertexIndexSet intervalTemplate witnessSigma}) (_ : Fin 1) ↦
        if I.1 = {0} then -(1 / 4 : ℝ) else 1 / 4 := by rfl

@[simp]
theorem witnessUs_apply
    (I : {I // I ∈ vertexIndexSet intervalTemplate witnessSigma}) (j : Fin 1) :
    witnessUs I j = if I.1 = {0} then -(1 / 4 : ℝ) else 1 / 4 := by rfl

/-- Contractive vertex control $u_\sigma$ at $(\sigma, \frac{1}{2} \sigma)$ sending vertex $+2$ to
$-5/4$ and vertex $-2$ to $+5/4$. -/
noncomputable def witnessUsigma :
    {I // I ∈ vertexIndexSet intervalTemplate witnessSigma} → Fin 1 → ℝ :=
  fun I _ ↦ if I.1 = {0} then -(5 / 4 : ℝ) else 5 / 4

theorem witnessUsigma_def :
    witnessUsigma =
      fun (I : {I // I ∈ vertexIndexSet intervalTemplate witnessSigma}) (_ : Fin 1) ↦
        if I.1 = {0} then -(5 / 4 : ℝ) else 5 / 4 := by rfl

@[simp]
theorem witnessUsigma_apply
    (I : {I // I ∈ vertexIndexSet intervalTemplate witnessSigma}) (j : Fin 1) :
    witnessUsigma I j = if I.1 = {0} then -(5 / 4 : ℝ) else 5 / 4 := by rfl

/-- Strictly convex, $\sqrt{2}$-Lipschitz stage cost centered at
$(y_{\mathrm{s}}, u_{\mathrm{s}})$. -/
noncomputable def witnessEll :
    (Fin 2 → ℝ) × ({I // I ∈ vertexIndexSet intervalTemplate witnessSigma} → Fin 1 → ℝ) → ℝ :=
  sqrtStageCost intervalTemplate witnessSigma witnessYs witnessUs

theorem witnessEll_def :
    witnessEll = sqrtStageCost intervalTemplate witnessSigma witnessYs witnessUs := by rfl

theorem witness_disturbanceBound_eq :
    disturbanceBound intervalTemplate witnessC (box1D (-1) 1) = ![1 / 4, 1 / 4] := by
  ext i; rw [disturbanceBound_apply]; fin_cases i
  · refine IsGreatest.csSup_eq ⟨⟨fun _ ↦ 1, mem_box1D_iff.mpr ⟨by norm_num, le_rfl⟩,
      by simp [witnessC_def, intervalTemplate_mulVec_zero, Matrix.smul_mulVec, Matrix.one_mulVec]⟩,
      ?_⟩
    rintro _ ⟨w, hw, rfl⟩; obtain ⟨h1, h2⟩ := mem_box1D_iff.mp hw
    simp only [Fin.zero_eta, Matrix.cons_val_zero, witnessC_def, Matrix.smul_mulVec,
      Matrix.one_mulVec, intervalTemplate_mulVec_zero, Pi.smul_apply, smul_eq_mul]
    linarith
  · refine IsGreatest.csSup_eq ⟨⟨fun _ ↦ -1, mem_box1D_iff.mpr ⟨le_rfl, by norm_num⟩,
      by simp [witnessC_def, intervalTemplate_mulVec_one, Matrix.smul_mulVec, Matrix.one_mulVec]⟩,
      ?_⟩
    rintro _ ⟨w, hw, rfl⟩; obtain ⟨h1, h2⟩ := mem_box1D_iff.mp hw
    simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, witnessC_def,
      Matrix.smul_mulVec, Matrix.one_mulVec, intervalTemplate_mulVec_one, Pi.smul_apply,
      smul_eq_mul]
    linarith

theorem witness_W_nonempty : (box1D (-1) 1).Nonempty :=
  ⟨0, mem_box1D_iff.mpr ⟨by norm_num, by norm_num⟩⟩

theorem witness_sigma_pos : ∀ i, 0 < witnessSigma i := fun i ↦ by fin_cases i <;> simp

theorem witness_ys_le_sigma : witnessYs ≤ witnessSigma := fun i ↦ by
  fin_cases i <;> simp <;> norm_num

theorem witness_isContractiveTemplate :
    IsContractiveTemplate intervalTemplate witnessSigma witnessAbar witnessBbar witnessC
      (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1) (1 / 2) :=
  isContractiveTemplate_intervalTemplate (by simp) ⟨0, by simp⟩
    (fun x h1 h0 ↦ mem_box1D_iff.mpr
      ⟨by simp at h1; linarith, by simp at h0; linarith⟩)
    (by norm_num) (by norm_num) fun x h1 h0 ↦ by
      refine ⟨-x,
        mem_box1D_iff.mpr ⟨by simp at h0 ⊢; linarith, by simp at h1 ⊢; linarith⟩,
        fun w hw ↦ ?_⟩
      obtain ⟨hw1, hw2⟩ := mem_box1D_iff.mp hw
      refine ⟨(1 / 2 : ℝ) • w, ⟨by simp; linarith, by simp; linarith⟩, ?_⟩
      ext j; obtain rfl : j = 0 := Subsingleton.elim j 0
      simp only [witnessAbar_apply, witnessBbar_apply, witnessC_def, Matrix.one_mulVec,
        Matrix.smul_mulVec, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring

theorem witness_ell_strictConvex : StrictConvexOn ℝ Set.univ witnessEll :=
  strictConvexOn_sqrtStageCost intervalTemplate witnessSigma witnessYs witnessUs

theorem witness_ell_lip :
    ∀ p ∈ segment ℝ (witnessYs, witnessUs) (witnessSigma, witnessUsigma),
      ∀ q ∈ segment ℝ (witnessYs, witnessUs) (witnessSigma, witnessUsigma),
        |witnessEll p - witnessEll q| ≤ Real.sqrt 2 * stateControlDist p q :=
  fun p _ q _ ↦ sqrtStageCost_lip intervalTemplate witnessSigma witnessYs witnessUs p.1 p.2 q.1 q.2

theorem witness_isRegularSteadyState :
    IsRegularSteadyState intervalTemplate witnessSigma witnessAbar witnessBbar witnessC
      (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1) witnessEll witnessYs witnessUs 0 := by
  have hpos : 0 < witnessSigma 0 + witnessSigma 1 := by simp
  have hys_cd : witnessYs ∈
      configDomain intervalTemplate (vertexIndexSet intervalTemplate witnessSigma) :=
    (mem_configDomain_intervalTemplate_iff hpos).mpr (by simp)
  have hys_vert := intervalTemplate_vertices_mem_box1D hpos (y := witnessYs) (a := -2) (b := 2)
    (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
  rw [witnessEll_def]
  refine isRegularSteadyState_sqrtStageCost (mem_feasibleControls_iff.mpr
    ⟨hys_cd, hys_cd, hys_vert, hys_vert, fun ⟨I, hI⟩ ↦ ?_, fun ⟨I, hI⟩ _ ↦ ?_⟩)
  · rcases (mem_vertexIndexSet_intervalTemplate_iff hpos).mp hI with rfl | rfl <;>
      (rw [mem_box1D_iff]; simp; norm_num)
  · rw [witnessAbar_apply, witnessBbar_apply, witness_disturbanceBound_eq]
    rcases (mem_vertexIndexSet_intervalTemplate_iff hpos).mp hI with rfl | rfl
    · rw [vertexMatrix_intervalTemplate_zero_mulVec]
      intro k; fin_cases k <;> simp [intervalTemplate_mulVec_zero, intervalTemplate_mulVec_one]
    · rw [vertexMatrix_intervalTemplate_one_mulVec]
      have hne : ({1} : Finset (Fin 2)) ≠ {0} := by decide
      intro k; fin_cases k <;> simp [hne, intervalTemplate_mulVec_zero, intervalTemplate_mulVec_one]

theorem witness_uσ_mem_feasibleControls :
    witnessUsigma ∈
      feasibleControls intervalTemplate witnessSigma witnessAbar witnessBbar witnessC
        (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1)
        witnessSigma ((1 / 2 : ℝ) • witnessSigma) := by
  have hpos : 0 < witnessSigma 0 + witnessSigma 1 := by simp
  have hσ_cd : witnessSigma ∈
      configDomain intervalTemplate (vertexIndexSet intervalTemplate witnessSigma) :=
    (mem_configDomain_intervalTemplate_iff hpos).mpr (by simp)
  have hβσ_cd : ((1 / 2 : ℝ) • witnessSigma) ∈
      configDomain intervalTemplate (vertexIndexSet intervalTemplate witnessSigma) :=
    (mem_configDomain_intervalTemplate_iff hpos).mpr (by simp)
  have hσ_vert := intervalTemplate_vertices_mem_box1D hpos (y := witnessSigma) (a := -2) (b := 2)
    (by simp) (by simp) (by simp) (by simp)
  have hβσ_vert := intervalTemplate_vertices_mem_box1D hpos (y := (1 / 2 : ℝ) • witnessSigma)
    (a := -2) (b := 2) (by simp; norm_num) (by simp) (by simp) (by simp; norm_num)
  rw [mem_feasibleControls_iff]
  refine ⟨hσ_cd, hβσ_cd, hσ_vert, hβσ_vert, fun ⟨I, hI⟩ ↦ ?_, fun ⟨I, hI⟩ _ ↦ ?_⟩
  · rcases (mem_vertexIndexSet_intervalTemplate_iff hpos).mp hI with rfl | rfl <;>
      (rw [mem_box1D_iff]; simp; norm_num)
  · rw [witnessAbar_apply, witnessBbar_apply, witness_disturbanceBound_eq]
    rcases (mem_vertexIndexSet_intervalTemplate_iff hpos).mp hI with rfl | rfl
    · rw [vertexMatrix_intervalTemplate_zero_mulVec]
      intro k; fin_cases k <;>
        (simp [intervalTemplate_mulVec_zero, intervalTemplate_mulVec_one]; norm_num)
    · rw [vertexMatrix_intervalTemplate_one_mulVec]
      have hne : ({1} : Finset (Fin 2)) ≠ {0} := by decide
      intro k; fin_cases k <;>
        (simp [hne, intervalTemplate_mulVec_zero, intervalTemplate_mulVec_one]; norm_num)

theorem witness_contractionRate_eq :
    contractionRate (1 / 2) witnessSigma witnessYs = 3 / 7 := by
  rw [contractionRate_def]
  refine IsLeast.csInf_eq ⟨⟨by norm_num, fun i ↦ by fin_cases i <;> simp <;> norm_num⟩,
    fun γ' ⟨_, hineq⟩ ↦ ?_⟩
  have h0 := hineq 0
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, witnessSigma_zero, witnessYs_zero] at h0
  linarith

/-- Non-degeneracy of the regularized stage-cost witness: nontrivial disturbance ($C \neq 0$ and
$|\mathbb{W}| \ge 2$), distinct steady-state and template parameters ($y_{\mathrm{s}} \neq \sigma$,
$y_{\mathrm{s}} \neq 0$), and nonzero controls ($u_{\mathrm{s}} \neq 0$, $u_\sigma \neq 0$). -/
theorem witness_nontrivial :
    witnessC ≠ 0 ∧
      (∃ w₁ ∈ box1D (-1) 1, ∃ w₂ ∈ box1D (-1) 1, w₁ ≠ w₂) ∧
      witnessYs ≠ witnessSigma ∧
      witnessYs ≠ 0 ∧
      witnessUs ≠ 0 ∧
      witnessUsigma ≠ 0 := by
  have hpos : 0 < witnessSigma 0 + witnessSigma 1 := by simp
  let v0 : {I // I ∈ vertexIndexSet intervalTemplate witnessSigma} :=
    ⟨{0}, (mem_vertexIndexSet_intervalTemplate_iff hpos).mpr (Or.inl rfl)⟩
  refine ⟨fun h ↦ by have h00 := congrFun (congrFun h 0) 0; simp [witnessC_def] at h00,
    ⟨fun _ ↦ -1, mem_box1D_iff.mpr ⟨le_rfl, by norm_num⟩,
      fun _ ↦ 1, mem_box1D_iff.mpr ⟨by norm_num, le_rfl⟩,
      fun h ↦ by have h0 := congrFun h 0; norm_num at h0⟩,
    fun h ↦ by have h0 := congrFun h 0; simp at h0; norm_num at h0,
    fun h ↦ by have h0 := congrFun h 0; simp at h0,
    fun h ↦ by have h0 := congrFun (congrFun h v0) 0; simp [v0] at h0,
    fun h ↦ by have h0 := congrFun (congrFun h v0) 0; simp [v0] at h0⟩

/-- Intended-domain joint instantiation of `terminalCost_isLyapunov` on a 1D system with nontrivial
additive disturbance ($C = \frac{1}{4} I$, $\mathbb{W} = [-1, 1]$), contraction rate
$\gamma = \frac{3}{7}$, and nontrivial steady-state and contractive controls. -/
theorem witness_terminalCost_isLyapunov :
    let γ := contractionRate (1 / 2) witnessSigma witnessYs
    let ρ := terminalSlope (Real.sqrt 2) γ witnessSigma witnessYs witnessUsigma witnessUs 0
    (∀ y, 0 ≤ terminalCost intervalTemplate witnessSigma witnessAbar witnessBbar witnessC
      (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1) witnessEll witnessYs witnessUs 0 γ ρ y) ∧
    (∀ y, terminalCost intervalTemplate witnessSigma witnessAbar witnessBbar witnessC
      (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1) witnessEll witnessYs witnessUs 0 γ ρ y = 0 ↔
      y = witnessYs) ∧
    (∀ y, (⨅ yPlus : Fin 2 → ℝ,
        (rotatedCost intervalTemplate witnessSigma witnessAbar witnessBbar witnessC
            (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1)
            witnessEll witnessYs witnessUs 0 y yPlus +
          terminalCost intervalTemplate witnessSigma witnessAbar witnessBbar witnessC
            (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1) witnessEll witnessYs witnessUs 0
            γ ρ yPlus)) ≤
        terminalCost intervalTemplate witnessSigma witnessAbar witnessBbar witnessC
          (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1) witnessEll witnessYs witnessUs 0 γ ρ y) ∧
    (∀ y, terminalCost intervalTemplate witnessSigma witnessAbar witnessBbar witnessC
        (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1) witnessEll witnessYs witnessUs 0 γ ρ y < ⊤ →
      ∃ yPlus : Fin 2 → ℝ,
        rotatedCost intervalTemplate witnessSigma witnessAbar witnessBbar witnessC
            (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1)
            witnessEll witnessYs witnessUs 0 y yPlus +
          terminalCost intervalTemplate witnessSigma witnessAbar witnessBbar witnessC
            (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1) witnessEll witnessYs witnessUs 0
            γ ρ yPlus ≤
        terminalCost intervalTemplate witnessSigma witnessAbar witnessBbar witnessC
          (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1) witnessEll witnessYs witnessUs 0 γ ρ y) :=
  terminalCost_isLyapunov witness_isContractiveTemplate witness_sigma_pos
    (convex_box1D (-2) 2) (isClosed_box1D (-2) 2) (convex_box1D (-2) 2) (isClosed_box1D (-2) 2)
    witness_ell_strictConvex witness_ell_lip
    witness_isRegularSteadyState witness_ys_le_sigma witness_uσ_mem_feasibleControls

/-- Intended-domain joint instantiation of `cctmpc_stability` on the 1D system with nontrivial
additive disturbance ($C = \frac{1}{4} I$, $\mathbb{W} = [-1, 1]$), non-equilibrium initial state
$x_0 = 1 \in P(Y, \sigma) \setminus P(Y, y_{\mathrm{s}})$, and horizon $N = 2$: constructs
parametric CCTMPC minimizers, an MPC feedback law, and a closed-loop trajectory whose optimal tube
sequence converges to $[y_{\mathrm{s}}, \dots, y_{\mathrm{s}}]$. -/
theorem witness_cctmpc_stability
    {w : ℕ → Fin 1 → ℝ} (hw : ∀ k, w k ∈ box1D (-1) 1) :
    let γ := contractionRate (1 / 2) witnessSigma witnessYs
    let ρ := terminalSlope (Real.sqrt 2) γ witnessSigma witnessYs witnessUsigma witnessUs 0
    ∃ (yStar : (Fin 1 → ℝ) → Fin 3 → Fin 2 → ℝ)
      (uStar : (Fin 1 → ℝ) → Fin 2 →
        {I // I ∈ vertexIndexSet intervalTemplate witnessSigma} → Fin 1 → ℝ)
      (μMPC : (Fin 1 → ℝ) → Fin 1 → ℝ)
      (x : ℕ → Fin 1 → ℝ),
      x 0 = (fun _ ↦ 1) ∧
      x 0 ∉ intervalTemplate.halfspacePolyhedron witnessYs ∧
      (∀ k, x (k + 1) = witnessAbar 0 *ᵥ x k + witnessBbar 0 *ᵥ μMPC (x k) + witnessC *ᵥ w k) ∧
      (∀ k, IsCCTMPCMinimizer intervalTemplate witnessSigma witnessAbar witnessBbar witnessC
        (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1) witnessEll witnessYs witnessUs 0 γ ρ 2
        (x k) (yStar (x k)) (uStar (x k))) ∧
      (∀ k, IsMPCFeedback intervalTemplate witnessSigma (x k) (yStar (x k) 0)
        (uStar (x k) 0) (μMPC (x k))) ∧
      (∀ k, x k ∈ intervalTemplate.halfspacePolyhedron (yStar (x k) 0)) ∧
      Filter.Tendsto (fun k ↦ yStar (x k)) Filter.atTop (nhds (fun _ : Fin 3 ↦ witnessYs)) := by
  have hN : 0 < 2 := by norm_num
  obtain ⟨yStar, uStar, μMPC, hopt, hμ⟩ :=
    exists_parametric_cctmpc_policy witness_isContractiveTemplate witness_sigma_pos
      (convex_box1D (-2) 2) (isClosed_box1D (-2) 2) (convex_box1D (-2) 2) (isClosed_box1D (-2) 2)
      witness_ell_strictConvex witness_ell_lip witness_isRegularSteadyState witness_ys_le_sigma
      hN
  let x : ℕ → Fin 1 → ℝ := Nat.rec (fun _ ↦ 1)
    (fun k xk ↦ witnessAbar 0 *ᵥ xk + witnessBbar 0 *ᵥ μMPC xk + witnessC *ᵥ w k)
  have hx0_not_ys : x 0 ∉ intervalTemplate.halfspacePolyhedron witnessYs := by
    rw [mem_halfspacePolyhedron_intervalTemplate_iff]
    rintro ⟨_, hle⟩
    dsimp only [x] at hle
    rw [witnessYs_zero] at hle
    norm_num at hle
  have hfeas0 : ∃ y u, IsFeasibleCCTMPC intervalTemplate witnessSigma witnessAbar witnessBbar
      witnessC (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1) witnessYs 2 (x 0) y u := by
    let y0 : Fin 3 → Fin 2 → ℝ := ![witnessSigma, (1 / 2 : ℝ) • witnessSigma,
      (1 / 2 : ℝ) • witnessSigma]
    let uMid : {I // I ∈ vertexIndexSet intervalTemplate witnessSigma} → Fin 1 → ℝ :=
      witnessUs + (3 / 7 : ℝ) • (witnessUsigma - witnessUs)
    have hy_ray : witnessYs + (3 / 7 : ℝ) • (witnessSigma - witnessYs) =
        (1 / 2 : ℝ) • witnessSigma := by
      ext i; fin_cases i <;> (simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; norm_num)
    have hu_half : uMid ∈
        feasibleControls intervalTemplate witnessSigma witnessAbar witnessBbar witnessC
          (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1)
          ((1 / 2 : ℝ) • witnessSigma)
          (witnessYs + (3 / 7 : ℝ) • (witnessSigma - witnessYs)) := by
      have haux := aux_control_mem_feasibleControls (β := 1 / 2) (by norm_num) witness_sigma_pos
        (convex_box1D (-2) 2) (convex_box1D (-2) 2) witness_isRegularSteadyState witness_ys_le_sigma
        witness_uσ_mem_feasibleControls (α := 3 / 7) ⟨by norm_num, by norm_num⟩
      rw [witness_contractionRate_eq] at haux
      have hy_next_le : witnessYs + ((3 / 7 : ℝ) * (3 / 7)) • (witnessSigma - witnessYs) ≤
          (1 / 2 : ℝ) • witnessSigma := fun i ↦ by
        fin_cases i <;> (simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; norm_num)
      rw [hy_ray] at haux ⊢
      exact feasibleControls_mono_right haux hy_next_le
        (mem_feasibleControls_iff.mp witness_uσ_mem_feasibleControls).2.1
        (mem_feasibleControls_iff.mp witness_uσ_mem_feasibleControls).2.2.2.1
    have huMid : uMid ∈ feasibleControls intervalTemplate witnessSigma witnessAbar witnessBbar
        witnessC (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1)
        ((1 / 2 : ℝ) • witnessSigma) ((1 / 2 : ℝ) • witnessSigma) := by
      simpa only [hy_ray] using hu_half
    let u0 : Fin 2 → {I // I ∈ vertexIndexSet intervalTemplate witnessSigma} → Fin 1 → ℝ :=
      fun k ↦ if k = 0 then witnessUsigma else uMid
    refine ⟨y0, u0, isFeasibleCCTMPC_iff.mpr ⟨?_, ?_, 3 / 7, ⟨by norm_num, by norm_num⟩, uMid,
      ?_⟩⟩
    · rw [mem_halfspacePolyhedron_intervalTemplate_iff]
      dsimp only [x, y0]; simp; norm_num
    · intro k; fin_cases k
      · simpa [y0, u0] using witness_uσ_mem_feasibleControls
      · simpa [y0, u0] using huMid
    · simpa [y0] using hu_half
  have hAB : ∀ k : ℕ, (witnessAbar 0, witnessBbar 0) ∈ matrixPolytope witnessAbar witnessBbar :=
    fun _ ↦ vertex_mem_matrixPolytope witnessAbar witnessBbar 0
  have hstab := cctmpc_stability witness_isContractiveTemplate witness_sigma_pos
    (convex_box1D (-2) 2) (isClosed_box1D (-2) 2) (convex_box1D (-2) 2) (isClosed_box1D (-2) 2)
    (isCompact_box1D (-1) 1) witness_W_nonempty witness_ell_strictConvex witness_ell_lip
    witness_isRegularSteadyState witness_ys_le_sigma witness_uσ_mem_feasibleControls hN
    hAB hw hopt hμ (fun _ ↦ rfl) hfeas0
  exact ⟨yStar, uStar, μMPC, x, rfl, hx0_not_ys, fun _ ↦ rfl,
    fun k ↦ hopt (x k) (hstab.1 k), fun k ↦ hμ (x k) (hstab.1 k), hstab.2.1, hstab.2.2⟩

end SqrtStageCostWitness

section QuadraticStageCostWitness

/-- System state matrix $\overline A_1 = \frac{1}{2} I$ for the quadratic stage-cost witness. -/
noncomputable def quadWitnessAbar : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ ↦ (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

theorem quadWitnessAbar_def :
    quadWitnessAbar = fun _ ↦ (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

@[simp]
theorem quadWitnessAbar_apply (j : Fin 1) :
    quadWitnessAbar j = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

/-- Nontrivial disturbance matrix $C = \frac{1}{2} I$ for the quadratic stage-cost witness. -/
noncomputable def quadWitnessC : Matrix (Fin 1) (Fin 1) ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

theorem quadWitnessC_def :
    quadWitnessC = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

/-- Steady-state parameter $y_{\mathrm{s}} = (\frac{1}{2}, \frac{1}{2})^\top$ for the quadratic
stage-cost witness. -/
noncomputable def quadWitnessYs : Fin 2 → ℝ := ![1 / 2, 1 / 2]

theorem quadWitnessYs_def : quadWitnessYs = ![1 / 2, 1 / 2] := by rfl

@[simp]
theorem quadWitnessYs_zero : quadWitnessYs 0 = 1 / 2 := by rfl

@[simp]
theorem quadWitnessYs_one : quadWitnessYs 1 = 1 / 2 := by rfl

/-- Steady-state vertex control $u_{\mathrm{s}} = (-\frac{1}{4}, \frac{1}{4})$ for the quadratic
stage-cost witness. -/
noncomputable def quadWitnessUs :
    {I // I ∈ vertexIndexSet intervalTemplate witnessSigma} → Fin 1 → ℝ :=
  fun I _ ↦ if I.1 = {0} then -(1 / 4 : ℝ) else 1 / 4

theorem quadWitnessUs_def :
    quadWitnessUs =
      fun (I : {I // I ∈ vertexIndexSet intervalTemplate witnessSigma}) (_ : Fin 1) ↦
        if I.1 = {0} then -(1 / 4 : ℝ) else 1 / 4 := by rfl

@[simp]
theorem quadWitnessUs_apply
    (I : {I // I ∈ vertexIndexSet intervalTemplate witnessSigma}) (j : Fin 1) :
    quadWitnessUs I j = if I.1 = {0} then -(1 / 4 : ℝ) else 1 / 4 := by rfl

/-- Contractive vertex control $u_\sigma = (-1, 1)$ at $(\sigma, \frac{1}{2} \sigma)$ for the
quadratic stage-cost witness. -/
noncomputable def quadWitnessUsigma :
    {I // I ∈ vertexIndexSet intervalTemplate witnessSigma} → Fin 1 → ℝ :=
  fun I _ ↦ if I.1 = {0} then (-1 : ℝ) else 1

theorem quadWitnessUsigma_def :
    quadWitnessUsigma =
      fun (I : {I // I ∈ vertexIndexSet intervalTemplate witnessSigma}) (_ : Fin 1) ↦
        if I.1 = {0} then (-1 : ℝ) else 1 := by rfl

@[simp]
theorem quadWitnessUsigma_apply
    (I : {I // I ∈ vertexIndexSet intervalTemplate witnessSigma}) (j : Fin 1) :
    quadWitnessUsigma I j = if I.1 = {0} then (-1 : ℝ) else 1 := by rfl

/-- Nonzero Lagrange dual multiplier $\lambda = (-\frac{5}{4}, -\frac{5}{4})^\top$ for the
quadratic stage-cost witness. -/
noncomputable def quadWitnessLam : Fin 2 → ℝ := ![-(5 / 4 : ℝ), -(5 / 4 : ℝ)]

theorem quadWitnessLam_def : quadWitnessLam = ![-(5 / 4 : ℝ), -(5 / 4 : ℝ)] := by rfl

@[simp]
theorem quadWitnessLam_zero : quadWitnessLam 0 = -(5 / 4 : ℝ) := by rfl

@[simp]
theorem quadWitnessLam_one : quadWitnessLam 1 = -(5 / 4 : ℝ) := by rfl

/-- Positive-definite quadratic stage cost `quadraticStageCost` with identity weights
$Q = R = S = T = I$ on the 1D interval template. -/
noncomputable def quadWitnessEll :
    (Fin 2 → ℝ) × ({I // I ∈ vertexIndexSet intervalTemplate witnessSigma} → Fin 1 → ℝ) → ℝ :=
  quadraticStageCost (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 intervalTemplate witnessSigma

theorem quadWitnessEll_def :
    quadWitnessEll =
      quadraticStageCost (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 intervalTemplate witnessSigma := by
  rfl

private lemma witnessSigma_sum_pos : 0 < witnessSigma 0 + witnessSigma 1 := by simp

private abbrev witnessV0 : {I // I ∈ vertexIndexSet intervalTemplate witnessSigma} :=
  ⟨{0}, (mem_vertexIndexSet_intervalTemplate_iff witnessSigma_sum_pos).mpr (Or.inl rfl)⟩

private abbrev witnessV1 : {I // I ∈ vertexIndexSet intervalTemplate witnessSigma} :=
  ⟨{1}, (mem_vertexIndexSet_intervalTemplate_iff witnessSigma_sum_pos).mpr (Or.inr rfl)⟩

/-- Closed-form algebraic expression for `quadWitnessEll` in terms of `y` and vertex controls. -/
theorem quadWitness_ell_formula
    (y : Fin 2 → ℝ) (u : {I // I ∈ vertexIndexSet intervalTemplate witnessSigma} → Fin 1 → ℝ) :
    let hpos : 0 < witnessSigma 0 + witnessSigma 1 := by simp
    let v0 : {I // I ∈ vertexIndexSet intervalTemplate witnessSigma} :=
      ⟨{0}, (mem_vertexIndexSet_intervalTemplate_iff hpos).mpr (Or.inl rfl)⟩
    let v1 : {I // I ∈ vertexIndexSet intervalTemplate witnessSigma} :=
      ⟨{1}, (mem_vertexIndexSet_intervalTemplate_iff hpos).mpr (Or.inr rfl)⟩
    quadWitnessEll (y, u) =
      (y 0 - y 1) ^ 2 / 4 + (y 0 + y 1) ^ 2 / 2 +
        (u v0 0 + u v1 0) ^ 2 / 4 + (u v0 0 - u v1 0) ^ 2 / 2 := by
  have _ : Fintype {I // I ∈ vertexIndexSet intervalTemplate witnessSigma} := Fintype.ofFinite _
  dsimp only
  have hpos := witnessSigma_sum_pos
  have hcard : (Fintype.card {I // I ∈ vertexIndexSet intervalTemplate witnessSigma} : ℝ) = 2 := by
    have h := sum_vertexIndexSet_intervalTemplate hpos (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    linarith
  have hyBar : (vertexCenterMatrix intervalTemplate witnessSigma *ᵥ y) 0 = (y 0 - y 1) / 2 := by
    rw [vertexCenterMatrix_eq, hcard, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    have hsum : ((∑ I : {I // I ∈ vertexIndexSet intervalTemplate witnessSigma},
        vertexMatrix intervalTemplate I.1) *ᵥ y) 0 =
        ∑ I : {I // I ∈ vertexIndexSet intervalTemplate witnessSigma},
          (vertexMatrix intervalTemplate I.1 *ᵥ y) 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hsum, sum_vertexIndexSet_intervalTemplate hpos, vertexMatrix_intervalTemplate_zero_mulVec,
      vertexMatrix_intervalTemplate_one_mulVec]
    ring
  have huBar : avgControl intervalTemplate witnessSigma u 0 =
      (u witnessV0 0 + u witnessV1 0) / 2 := by
    rw [avgControl_eq, hcard, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      sum_vertexIndexSet_intervalTemplate hpos]
    change (2 : ℝ)⁻¹ * (u witnessV0 0 + u witnessV1 0) = (u witnessV0 0 + u witnessV1 0) / 2
    ring
  rw [quadWitnessEll_def, quadraticStageCost_eq]
  simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_one]
  rw [sum_vertexIndexSet_intervalTemplate hpos]
  simp only [Pi.sub_apply, vertexMatrix_intervalTemplate_zero_mulVec,
    vertexMatrix_intervalTemplate_one_mulVec, hyBar, huBar]
  change ((y 0 - y 1) / 2) * ((y 0 - y 1) / 2) +
      ((u witnessV0 0 + u witnessV1 0) / 2) * ((u witnessV0 0 + u witnessV1 0) / 2) +
    (((y 0 - (y 0 - y 1) / 2) * (y 0 - (y 0 - y 1) / 2) +
        (u witnessV0 0 - (u witnessV0 0 + u witnessV1 0) / 2) *
          (u witnessV0 0 - (u witnessV0 0 + u witnessV1 0) / 2)) +
      ((-y 1 - (y 0 - y 1) / 2) * (-y 1 - (y 0 - y 1) / 2) +
        (u witnessV1 0 - (u witnessV0 0 + u witnessV1 0) / 2) *
          (u witnessV1 0 - (u witnessV0 0 + u witnessV1 0) / 2))) = _
  ring

theorem quadWitness_disturbanceBound_eq :
    disturbanceBound intervalTemplate quadWitnessC (box1D (-1) 1) = ![1 / 2, 1 / 2] := by
  ext i; rw [disturbanceBound_apply]; fin_cases i
  · refine IsGreatest.csSup_eq ⟨⟨fun _ ↦ 1, mem_box1D_iff.mpr ⟨by norm_num, le_rfl⟩,
      by simp [quadWitnessC_def, intervalTemplate_mulVec_zero, Matrix.smul_mulVec,
        Matrix.one_mulVec]⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩; obtain ⟨h1, h2⟩ := mem_box1D_iff.mp hw
    simp only [Fin.zero_eta, Matrix.cons_val_zero, quadWitnessC_def, Matrix.smul_mulVec,
      Matrix.one_mulVec, intervalTemplate_mulVec_zero, Pi.smul_apply, smul_eq_mul]
    linarith
  · refine IsGreatest.csSup_eq ⟨⟨fun _ ↦ -1, mem_box1D_iff.mpr ⟨le_rfl, by norm_num⟩,
      by simp [quadWitnessC_def, intervalTemplate_mulVec_one, Matrix.smul_mulVec,
        Matrix.one_mulVec]⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩; obtain ⟨h1, h2⟩ := mem_box1D_iff.mp hw
    simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, quadWitnessC_def,
      Matrix.smul_mulVec, Matrix.one_mulVec, intervalTemplate_mulVec_one, Pi.smul_apply,
      smul_eq_mul]
    linarith

theorem quadWitness_ys_le_sigma : quadWitnessYs ≤ witnessSigma := fun i ↦ by
  fin_cases i <;> simp <;> norm_num

theorem quadWitness_isContractiveTemplate :
    IsContractiveTemplate intervalTemplate witnessSigma quadWitnessAbar witnessBbar quadWitnessC
      (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1) (1 / 2) :=
  isContractiveTemplate_intervalTemplate (by simp) ⟨0, by simp⟩
    (fun x h1 h0 ↦ mem_box1D_iff.mpr
      ⟨by simp at h1; linarith, by simp at h0; linarith⟩)
    (by norm_num) (by norm_num) fun x h1 h0 ↦ by
      refine ⟨(-(1 / 2 : ℝ)) • x,
        mem_box1D_iff.mpr ⟨by simp at h0 ⊢; linarith, by simp at h1 ⊢; linarith⟩,
        fun w hw ↦ ?_⟩
      obtain ⟨hw1, hw2⟩ := mem_box1D_iff.mp hw
      refine ⟨w, ⟨by simp; linarith, by simp; linarith⟩, ?_⟩
      ext j; obtain rfl : j = 0 := Subsingleton.elim j 0
      simp only [quadWitnessAbar_apply, witnessBbar_apply, quadWitnessC_def, Matrix.one_mulVec,
        Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

theorem quadWitness_ell_strictConvex : StrictConvexOn ℝ Set.univ quadWitnessEll := by
  have hpos := witnessSigma_sum_pos
  have hposDef : ∀ v : Fin 1 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v) := by
    intro v hv
    simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_one]
    exact mul_self_pos.mpr fun h0 ↦
      hv (funext fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; exact h0)
  refine strictConvexOn_quadraticStageCost (isEntirelySimple_intervalTemplate hpos) (fun k ↦ ?_)
    hposDef hposDef hposDef hposDef
  fin_cases k
  · exact ⟨{0}, (mem_vertexIndexSet_intervalTemplate_iff hpos).mpr (Or.inl rfl), by simp⟩
  · exact ⟨{1}, (mem_vertexIndexSet_intervalTemplate_iff hpos).mpr (Or.inr rfl), by simp⟩

/-- Local $\ell_2$-Lipschitz constant $L_\ell = 8$ of `quadraticStageCost` on the line segment
between $(y_{\mathrm{s}}, u_{\mathrm{s}})$ and $(\sigma, u_\sigma)$. -/
theorem quadWitness_ell_segment_lip :
    ∀ p ∈ segment ℝ (quadWitnessYs, quadWitnessUs) (witnessSigma, quadWitnessUsigma),
      ∀ q ∈ segment ℝ (quadWitnessYs, quadWitnessUs) (witnessSigma, quadWitnessUsigma),
        |quadWitnessEll p - quadWitnessEll q| ≤ (8 : ℝ) * stateControlDist p q := by
  have _ : Fintype {I // I ∈ vertexIndexSet intervalTemplate witnessSigma} := Fintype.ofFinite _
  have hne : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  rintro p ⟨a, b, ha, hb, hab, rfl⟩ q ⟨c, d, hc, hd, hcd, rfl⟩
  have ha_eq : a = 1 - b := by linarith
  have hc_eq : c = 1 - d := by linarith
  have hval : ∀ t : ℝ,
      quadWitnessEll ((1 - t) • (quadWitnessYs, quadWitnessUs) +
          t • (witnessSigma, quadWitnessUsigma)) =
        (5 / 8 : ℝ) * (1 + 3 * t) ^ 2 := fun t ↦ by
    have hf := quadWitness_ell_formula
      ((1 - t) • quadWitnessYs + t • witnessSigma)
      ((1 - t) • quadWitnessUs + t • quadWitnessUsigma)
    dsimp only at hf
    change quadWitnessEll ((1 - t) • quadWitnessYs + t • witnessSigma,
      (1 - t) • quadWitnessUs + t • quadWitnessUsigma) = _
    rw [hf]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, quadWitnessYs_zero, quadWitnessYs_one,
      witnessSigma_zero, witnessSigma_one, quadWitnessUs_apply, quadWitnessUsigma_apply, hne,
      ↓reduceIte]
    ring
  rw [ha_eq, hc_eq, hval b, hval d]
  have hdiff : |(5 / 8 : ℝ) * (1 + 3 * b) ^ 2 - (5 / 8 : ℝ) * (1 + 3 * d) ^ 2| ≤
      15 * |b - d| := by
    have hfac : (5 / 8 : ℝ) * (1 + 3 * b) ^ 2 - (5 / 8 : ℝ) * (1 + 3 * d) ^ 2 =
        (15 / 8 : ℝ) * (2 + 3 * b + 3 * d) * (b - d) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ (15 / 8 : ℝ) * (2 + 3 * b + 3 * d))]
    have hcoeff : (15 / 8 : ℝ) * (2 + 3 * b + 3 * d) ≤ 15 := by linarith
    exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
  have hdist : 2 * |b - d| ≤
      stateControlDist
        ((1 - b) • (quadWitnessYs, quadWitnessUs) + b • (witnessSigma, quadWitnessUsigma))
        ((1 - d) • (quadWitnessYs, quadWitnessUs) + d • (witnessSigma, quadWitnessUsigma)) := by
    rw [stateControlDist_eq intervalTemplate witnessSigma, Fin.sum_univ_two,
      sum_vertexIndexSet_intervalTemplate witnessSigma_sum_pos]
    simp only [Fin.sum_univ_one, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, quadWitnessYs_zero, quadWitnessYs_one,
      witnessSigma_zero, witnessSigma_one, quadWitnessUs_apply, quadWitnessUsigma_apply, hne,
      ↓reduceIte]
    refine Real.le_sqrt_of_sq_le ?_
    have hsq : (2 * |b - d|) ^ 2 = 4 * (b - d) ^ 2 := by rw [mul_pow, sq_abs]; ring
    rw [hsq]
    nlinarith [sq_nonneg (b - d)]
  linarith [abs_nonneg (b - d)]

theorem quadWitness_isRegularSteadyState :
    IsRegularSteadyState intervalTemplate witnessSigma quadWitnessAbar witnessBbar quadWitnessC
      (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1) quadWitnessEll
      quadWitnessYs quadWitnessUs quadWitnessLam := by
  have hpos := witnessSigma_sum_pos
  let v0 := witnessV0; let v1 := witnessV1
  have hne : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  have hval_ys : quadWitnessEll (quadWitnessYs, quadWitnessUs) = 5 / 8 := by
    have hf := quadWitness_ell_formula quadWitnessYs quadWitnessUs
    dsimp only at hf; rw [hf]; simp [hne]; ring
  have hfeas_ys : quadWitnessUs ∈
      feasibleControls intervalTemplate witnessSigma quadWitnessAbar witnessBbar quadWitnessC
        (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1) quadWitnessYs quadWitnessYs := by
    have hys_cd : quadWitnessYs ∈
        configDomain intervalTemplate (vertexIndexSet intervalTemplate witnessSigma) :=
      (mem_configDomain_intervalTemplate_iff hpos).mpr (by simp)
    have hys_vert := intervalTemplate_vertices_mem_box1D hpos (y := quadWitnessYs) (a := -2)
      (b := 2) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
    refine mem_feasibleControls_iff.mpr
      ⟨hys_cd, hys_cd, hys_vert, hys_vert, fun ⟨I, hI⟩ ↦ ?_, fun ⟨I, hI⟩ _ ↦ ?_⟩
    · rcases (mem_vertexIndexSet_intervalTemplate_iff hpos).mp hI with rfl | rfl <;>
        (rw [mem_box1D_iff]; simp; norm_num)
    · rw [quadWitnessAbar_apply, witnessBbar_apply, quadWitness_disturbanceBound_eq]
      rcases (mem_vertexIndexSet_intervalTemplate_iff hpos).mp hI with rfl | rfl
      · rw [vertexMatrix_intervalTemplate_zero_mulVec]
        intro k; fin_cases k <;>
          (simp [intervalTemplate_mulVec_zero, intervalTemplate_mulVec_one, Matrix.smul_mulVec,
            Matrix.one_mulVec]; norm_num)
      · rw [vertexMatrix_intervalTemplate_one_mulVec]
        intro k; fin_cases k <;>
          (simp [hne, intervalTemplate_mulVec_zero, intervalTemplate_mulVec_one, Matrix.smul_mulVec,
            Matrix.one_mulVec]; norm_num)
  have hdual : ∀ y yPlus u,
      u ∈ feasibleControls intervalTemplate witnessSigma quadWitnessAbar witnessBbar quadWitnessC
        (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1) y yPlus →
      quadWitnessEll (quadWitnessYs, quadWitnessUs) ≤
        quadWitnessEll (y, u) + quadWitnessLam ⬝ᵥ (y - yPlus) := by
    intro y yPlus u hu
    have hdyn := (mem_feasibleControls_iff.mp hu).2.2.2.2.2
    have h1 := hdyn v0 0 0
    have h2 := hdyn v0 0 1
    have h4 := hdyn v1 0 1
    rw [quadWitnessAbar_apply, witnessBbar_apply, quadWitness_disturbanceBound_eq] at h1 h2 h4
    simp only [v0, v1, vertexMatrix_intervalTemplate_zero_mulVec,
      vertexMatrix_intervalTemplate_one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, intervalTemplate_mulVec_zero,
      intervalTemplate_mulVec_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h1 h2 h4
    have hsum1 : 1 ≤ yPlus 0 + yPlus 1 := by linarith
    have hsum2 : 1 + (1 / 2 : ℝ) * (y 0 + y 1) + (u v0 0 - u v1 0) ≤ yPlus 0 + yPlus 1 := by
      linarith
    have hf := quadWitness_ell_formula y u
    dsimp only at hf
    rw [hval_ys, hf]
    have hdot : quadWitnessLam ⬝ᵥ (y - yPlus) =
        -(5 / 4 : ℝ) * (y 0 + y 1) + (5 / 4 : ℝ) * (yPlus 0 + yPlus 1) := by
      rw [dotProduct, Fin.sum_univ_two]; simp; ring
    rw [hdot]
    nlinarith [sq_nonneg (y 0 - y 1), sq_nonneg (u v0 0 + u v1 0),
      sq_nonneg (y 0 + y 1 - 1), sq_nonneg (u v0 0 - u v1 0 + 1 / 2)]
  refine ⟨hfeas_ys, fun y u hu ↦ by simpa using hdual y y u hu, fun y u hu heq ↦ ?_, hdual⟩
  have hdyn := (mem_feasibleControls_iff.mp hu).2.2.2.2.2
  have h1 := hdyn v0 0 0
  have h2 := hdyn v0 0 1
  have h4 := hdyn v1 0 1
  rw [quadWitnessAbar_apply, witnessBbar_apply, quadWitness_disturbanceBound_eq] at h1 h2 h4
  simp only [v0, v1, vertexMatrix_intervalTemplate_zero_mulVec,
    vertexMatrix_intervalTemplate_one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, intervalTemplate_mulVec_zero,
    intervalTemplate_mulVec_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h1 h2 h4
  have hf := quadWitness_ell_formula y u
  dsimp only at hf
  rw [hf, hval_ys] at heq
  have hy01 : y 0 - y 1 = 0 ∧ y 0 + y 1 = 1 := by
    constructor <;>
      nlinarith [sq_nonneg (y 0 - y 1), sq_nonneg (u v0 0 + u v1 0),
        sq_nonneg (y 0 + y 1 - 1), sq_nonneg (u v0 0 - u v1 0 + 1 / 2)]
  ext i; fin_cases i <;> (simp; linarith)

theorem quadWitness_uσ_mem_feasibleControls :
    quadWitnessUsigma ∈
      feasibleControls intervalTemplate witnessSigma quadWitnessAbar witnessBbar quadWitnessC
        (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1)
        witnessSigma ((1 / 2 : ℝ) • witnessSigma) := by
  have hpos : 0 < witnessSigma 0 + witnessSigma 1 := by simp
  have hσ_cd : witnessSigma ∈
      configDomain intervalTemplate (vertexIndexSet intervalTemplate witnessSigma) :=
    (mem_configDomain_intervalTemplate_iff hpos).mpr (by simp)
  have hβσ_cd : ((1 / 2 : ℝ) • witnessSigma) ∈
      configDomain intervalTemplate (vertexIndexSet intervalTemplate witnessSigma) :=
    (mem_configDomain_intervalTemplate_iff hpos).mpr (by simp)
  have hσ_vert := intervalTemplate_vertices_mem_box1D hpos (y := witnessSigma) (a := -2) (b := 2)
    (by simp) (by simp) (by simp) (by simp)
  have hβσ_vert := intervalTemplate_vertices_mem_box1D hpos (y := (1 / 2 : ℝ) • witnessSigma)
    (a := -2) (b := 2) (by simp; norm_num) (by simp) (by simp) (by simp; norm_num)
  rw [mem_feasibleControls_iff]
  refine ⟨hσ_cd, hβσ_cd, hσ_vert, hβσ_vert, fun ⟨I, hI⟩ ↦ ?_, fun ⟨I, hI⟩ _ ↦ ?_⟩
  · rcases (mem_vertexIndexSet_intervalTemplate_iff hpos).mp hI with rfl | rfl <;>
      (rw [mem_box1D_iff]; simp; norm_num)
  · rw [quadWitnessAbar_apply, witnessBbar_apply, quadWitness_disturbanceBound_eq]
    rcases (mem_vertexIndexSet_intervalTemplate_iff hpos).mp hI with rfl | rfl
    · rw [vertexMatrix_intervalTemplate_zero_mulVec]
      intro k; fin_cases k <;>
        (simp [intervalTemplate_mulVec_zero, intervalTemplate_mulVec_one, Matrix.smul_mulVec,
          Matrix.one_mulVec]; norm_num)
    · rw [vertexMatrix_intervalTemplate_one_mulVec]
      have hne : ({1} : Finset (Fin 2)) ≠ {0} := by decide
      intro k; fin_cases k <;>
        (simp [hne, intervalTemplate_mulVec_zero, intervalTemplate_mulVec_one, Matrix.smul_mulVec,
          Matrix.one_mulVec]; norm_num)

theorem quadWitness_contractionRate_eq :
    contractionRate (1 / 2) witnessSigma quadWitnessYs = 1 / 3 := by
  rw [contractionRate_def]
  refine IsLeast.csInf_eq ⟨⟨by norm_num, fun i ↦ by fin_cases i <;> simp <;> norm_num⟩,
    fun γ' ⟨_, hineq⟩ ↦ ?_⟩
  have h0 := hineq 0
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, witnessSigma_zero, quadWitnessYs_zero] at h0
  linarith

/-- Non-degeneracy of the quadratic stage-cost witness: nontrivial dynamics and disturbance
($\overline A_1 \neq 0$, $C \neq 0$, $|\mathbb{W}| \ge 2$), nonzero dual multiplier
$\lambda \neq 0$, distinct steady-state and template parameters, and nonzero controls. -/
theorem quadWitness_nontrivial :
    quadWitnessAbar 0 ≠ 0 ∧
      quadWitnessC ≠ 0 ∧
      quadWitnessLam ≠ 0 ∧
      (∃ w₁ ∈ box1D (-1) 1, ∃ w₂ ∈ box1D (-1) 1, w₁ ≠ w₂) ∧
      quadWitnessYs ≠ witnessSigma ∧
      quadWitnessYs ≠ 0 ∧
      quadWitnessUs ≠ 0 ∧
      quadWitnessUsigma ≠ 0 := by
  have hpos : 0 < witnessSigma 0 + witnessSigma 1 := by simp
  let v0 : {I // I ∈ vertexIndexSet intervalTemplate witnessSigma} :=
    ⟨{0}, (mem_vertexIndexSet_intervalTemplate_iff hpos).mpr (Or.inl rfl)⟩
  refine ⟨fun h ↦ by have h00 := congrFun (congrFun h 0) 0; simp [quadWitnessAbar_def] at h00,
    fun h ↦ by have h00 := congrFun (congrFun h 0) 0; simp [quadWitnessC_def] at h00,
    fun h ↦ by have h0 := congrFun h 0; simp at h0,
    ⟨fun _ ↦ -1, mem_box1D_iff.mpr ⟨le_rfl, by norm_num⟩,
      fun _ ↦ 1, mem_box1D_iff.mpr ⟨by norm_num, le_rfl⟩,
      fun h ↦ by have h0 := congrFun h 0; norm_num at h0⟩,
    fun h ↦ by have h0 := congrFun h 0; simp at h0; norm_num at h0,
    fun h ↦ by have h0 := congrFun h 0; simp at h0,
    fun h ↦ by have h0 := congrFun (congrFun h v0) 0; simp [v0] at h0,
    fun h ↦ by have h0 := congrFun (congrFun h v0) 0; simp [v0] at h0⟩

/-- Intended-domain joint instantiation of `terminalCost_isLyapunov` directly on
`quadraticStageCost` ($Q = R = S = T = I$) with nontrivial dynamics
$\overline A_1 = \frac{1}{2} I$, additive disturbance ($C = \frac{1}{2} I$,
$\mathbb{W} = [-1, 1]$), nonzero Lagrange multiplier $\lambda = (-\frac{5}{4}, -\frac{5}{4})^\top$,
contraction rate $\gamma = \frac{1}{3}$, and local segment Lipschitz constant $L_\ell = 8$. -/
theorem quadWitness_terminalCost_isLyapunov :
    let γ := contractionRate (1 / 2) witnessSigma quadWitnessYs
    let ρ := terminalSlope 8 γ witnessSigma quadWitnessYs quadWitnessUsigma quadWitnessUs
      quadWitnessLam
    (∀ y, 0 ≤ terminalCost intervalTemplate witnessSigma quadWitnessAbar witnessBbar quadWitnessC
      (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1) quadWitnessEll quadWitnessYs quadWitnessUs
      quadWitnessLam γ ρ y) ∧
    (∀ y, terminalCost intervalTemplate witnessSigma quadWitnessAbar witnessBbar quadWitnessC
      (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1) quadWitnessEll quadWitnessYs quadWitnessUs
      quadWitnessLam γ ρ y = 0 ↔ y = quadWitnessYs) ∧
    (∀ y, (⨅ yPlus : Fin 2 → ℝ,
        (rotatedCost intervalTemplate witnessSigma quadWitnessAbar witnessBbar quadWitnessC
            (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1)
            quadWitnessEll quadWitnessYs quadWitnessUs quadWitnessLam y yPlus +
          terminalCost intervalTemplate witnessSigma quadWitnessAbar witnessBbar quadWitnessC
            (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1) quadWitnessEll quadWitnessYs quadWitnessUs
            quadWitnessLam γ ρ yPlus)) ≤
        terminalCost intervalTemplate witnessSigma quadWitnessAbar witnessBbar quadWitnessC
          (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1) quadWitnessEll quadWitnessYs quadWitnessUs
          quadWitnessLam γ ρ y) ∧
    (∀ y, terminalCost intervalTemplate witnessSigma quadWitnessAbar witnessBbar quadWitnessC
        (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1) quadWitnessEll quadWitnessYs quadWitnessUs
        quadWitnessLam γ ρ y < ⊤ →
      ∃ yPlus : Fin 2 → ℝ,
        rotatedCost intervalTemplate witnessSigma quadWitnessAbar witnessBbar quadWitnessC
            (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1)
            quadWitnessEll quadWitnessYs quadWitnessUs quadWitnessLam y yPlus +
          terminalCost intervalTemplate witnessSigma quadWitnessAbar witnessBbar quadWitnessC
            (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1) quadWitnessEll quadWitnessYs quadWitnessUs
            quadWitnessLam γ ρ yPlus ≤
        terminalCost intervalTemplate witnessSigma quadWitnessAbar witnessBbar quadWitnessC
          (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1) quadWitnessEll quadWitnessYs quadWitnessUs
          quadWitnessLam γ ρ y) :=
  terminalCost_isLyapunov quadWitness_isContractiveTemplate witness_sigma_pos
    (convex_box1D (-2) 2) (isClosed_box1D (-2) 2) (convex_box1D (-2) 2) (isClosed_box1D (-2) 2)
    quadWitness_ell_strictConvex quadWitness_ell_segment_lip
    quadWitness_isRegularSteadyState quadWitness_ys_le_sigma quadWitness_uσ_mem_feasibleControls

/-- Intended-domain joint instantiation of `cctmpc_stability` directly on `quadraticStageCost`
($Q = R = S = T = I$) with nontrivial dynamics $\overline A_1 = \frac{1}{2} I$, additive
disturbance ($C = \frac{1}{2} I$, $\mathbb{W} = [-1, 1]$), nonzero Lagrange multiplier
$\lambda = (-\frac{5}{4}, -\frac{5}{4})^\top$, non-equilibrium initial state
$x_0 = 1 \in P(Y, \sigma) \setminus P(Y, y_{\mathrm{s}})$, and horizon $N = 2$. -/
theorem quadWitness_cctmpc_stability
    {w : ℕ → Fin 1 → ℝ} (hw : ∀ k, w k ∈ box1D (-1) 1) :
    let γ := contractionRate (1 / 2) witnessSigma quadWitnessYs
    let ρ := terminalSlope 8 γ witnessSigma quadWitnessYs quadWitnessUsigma quadWitnessUs
      quadWitnessLam
    ∃ (yStar : (Fin 1 → ℝ) → Fin 3 → Fin 2 → ℝ)
      (uStar : (Fin 1 → ℝ) → Fin 2 →
        {I // I ∈ vertexIndexSet intervalTemplate witnessSigma} → Fin 1 → ℝ)
      (μMPC : (Fin 1 → ℝ) → Fin 1 → ℝ)
      (x : ℕ → Fin 1 → ℝ),
      x 0 = (fun _ ↦ 1) ∧
      x 0 ∉ intervalTemplate.halfspacePolyhedron quadWitnessYs ∧
      (∀ k, x (k + 1) =
        quadWitnessAbar 0 *ᵥ x k + witnessBbar 0 *ᵥ μMPC (x k) + quadWitnessC *ᵥ w k) ∧
      (∀ k, IsCCTMPCMinimizer intervalTemplate witnessSigma quadWitnessAbar witnessBbar
        quadWitnessC (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1) quadWitnessEll quadWitnessYs
        quadWitnessUs quadWitnessLam γ ρ 2 (x k) (yStar (x k)) (uStar (x k))) ∧
      (∀ k, IsMPCFeedback intervalTemplate witnessSigma (x k) (yStar (x k) 0)
        (uStar (x k) 0) (μMPC (x k))) ∧
      (∀ k, x k ∈ intervalTemplate.halfspacePolyhedron (yStar (x k) 0)) ∧
      Filter.Tendsto (fun k ↦ yStar (x k)) Filter.atTop
        (nhds (fun _ : Fin 3 ↦ quadWitnessYs)) := by
  have hN : 0 < 2 := by norm_num
  obtain ⟨yStar, uStar, μMPC, hopt, hμ⟩ :=
    exists_parametric_cctmpc_policy quadWitness_isContractiveTemplate witness_sigma_pos
      (convex_box1D (-2) 2) (isClosed_box1D (-2) 2) (convex_box1D (-2) 2) (isClosed_box1D (-2) 2)
      quadWitness_ell_strictConvex quadWitness_ell_segment_lip quadWitness_isRegularSteadyState
      quadWitness_ys_le_sigma hN
  let x : ℕ → Fin 1 → ℝ := Nat.rec (fun _ ↦ 1)
    (fun k xk ↦ quadWitnessAbar 0 *ᵥ xk + witnessBbar 0 *ᵥ μMPC xk + quadWitnessC *ᵥ w k)
  have hx0_not_ys : x 0 ∉ intervalTemplate.halfspacePolyhedron quadWitnessYs := by
    rw [mem_halfspacePolyhedron_intervalTemplate_iff]
    rintro ⟨_, hle⟩
    dsimp only [x] at hle
    rw [quadWitnessYs_zero] at hle
    norm_num at hle
  have hfeas0 : ∃ y u, IsFeasibleCCTMPC intervalTemplate witnessSigma quadWitnessAbar witnessBbar
      quadWitnessC (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1) quadWitnessYs 2 (x 0) y u := by
    let y0 : Fin 3 → Fin 2 → ℝ := ![witnessSigma, (1 / 2 : ℝ) • witnessSigma,
      (1 / 2 : ℝ) • witnessSigma]
    let uMid : {I // I ∈ vertexIndexSet intervalTemplate witnessSigma} → Fin 1 → ℝ :=
      quadWitnessUs + (1 / 3 : ℝ) • (quadWitnessUsigma - quadWitnessUs)
    have hy_ray : quadWitnessYs + (1 / 3 : ℝ) • (witnessSigma - quadWitnessYs) =
        (1 / 2 : ℝ) • witnessSigma := by
      ext i; fin_cases i <;> (simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; norm_num)
    have hu_half : uMid ∈
        feasibleControls intervalTemplate witnessSigma quadWitnessAbar witnessBbar quadWitnessC
          (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1)
          ((1 / 2 : ℝ) • witnessSigma)
          (quadWitnessYs + (1 / 3 : ℝ) • (witnessSigma - quadWitnessYs)) := by
      have haux := aux_control_mem_feasibleControls (β := 1 / 2) (by norm_num) witness_sigma_pos
        (convex_box1D (-2) 2) (convex_box1D (-2) 2) quadWitness_isRegularSteadyState
        quadWitness_ys_le_sigma quadWitness_uσ_mem_feasibleControls (α := 1 / 3)
        ⟨by norm_num, by norm_num⟩
      rw [quadWitness_contractionRate_eq] at haux
      have hy_next_le : quadWitnessYs + ((1 / 3 : ℝ) * (1 / 3)) • (witnessSigma - quadWitnessYs) ≤
          (1 / 2 : ℝ) • witnessSigma := fun i ↦ by
        fin_cases i <;> (simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; norm_num)
      rw [hy_ray] at haux ⊢
      exact feasibleControls_mono_right haux hy_next_le
        (mem_feasibleControls_iff.mp quadWitness_uσ_mem_feasibleControls).2.1
        (mem_feasibleControls_iff.mp quadWitness_uσ_mem_feasibleControls).2.2.2.1
    have huMid : uMid ∈ feasibleControls intervalTemplate witnessSigma quadWitnessAbar witnessBbar
        quadWitnessC (box1D (-2) 2) (box1D (-2) 2) (box1D (-1) 1)
        ((1 / 2 : ℝ) • witnessSigma) ((1 / 2 : ℝ) • witnessSigma) := by
      simpa only [hy_ray] using hu_half
    let u0 : Fin 2 → {I // I ∈ vertexIndexSet intervalTemplate witnessSigma} → Fin 1 → ℝ :=
      fun k ↦ if k = 0 then quadWitnessUsigma else uMid
    refine ⟨y0, u0, isFeasibleCCTMPC_iff.mpr ⟨?_, ?_, 1 / 3, ⟨by norm_num, by norm_num⟩, uMid,
      ?_⟩⟩
    · rw [mem_halfspacePolyhedron_intervalTemplate_iff]
      dsimp only [x, y0]; simp; norm_num
    · intro k; fin_cases k
      · simpa [y0, u0] using quadWitness_uσ_mem_feasibleControls
      · simpa [y0, u0] using huMid
    · simpa [y0] using hu_half
  have hAB : ∀ k : ℕ,
      (quadWitnessAbar 0, witnessBbar 0) ∈ matrixPolytope quadWitnessAbar witnessBbar :=
    fun _ ↦ vertex_mem_matrixPolytope quadWitnessAbar witnessBbar 0
  have hstab := cctmpc_stability quadWitness_isContractiveTemplate witness_sigma_pos
    (convex_box1D (-2) 2) (isClosed_box1D (-2) 2) (convex_box1D (-2) 2) (isClosed_box1D (-2) 2)
    (isCompact_box1D (-1) 1) witness_W_nonempty quadWitness_ell_strictConvex
    quadWitness_ell_segment_lip quadWitness_isRegularSteadyState quadWitness_ys_le_sigma
    quadWitness_uσ_mem_feasibleControls hN hAB hw hopt hμ (fun _ ↦ rfl) hfeas0
  exact ⟨yStar, uStar, μMPC, x, rfl, hx0_not_ys, fun _ ↦ rfl,
    fun k ↦ hopt (x k) (hstab.1 k), fun k ↦ hμ (x k) (hstab.1 k), hstab.2.1, hstab.2.2⟩

end QuadraticStageCostWitness

end Papers.arxiv_2208_12554
