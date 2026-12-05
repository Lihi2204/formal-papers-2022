module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Leung, Frank Permenter, Ilya
   Kolmanovsky, "A Computationally Governed Log-domain Interior-point Method for Model
   Predictive Control", arXiv:2205.05648, https://arxiv.org/abs/2205.05648. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05648.ProblemSetup
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import PaperLib.Optimization.InteriorPoint.LogDomainConvergence

/-!
# Equilibrium Nullspace, DARE Existence, and Log-Domain Interior-Point Method (`arXiv:2205.05648`)

Formalizes the equilibrium nullspace matrix $Z$, unique reference solvability, unique
positive-definite DARE solution under Assumptions 1 and 3
from Section II, and Section III (`\label{sec:LDIPM}`, lines
222–312) of Leung, Permenter, and Kolmanovsky (`arXiv:2205.05648`): generic convex QP,
central-path/log-domain equivalence,
Theorem 2, Lemma 1, Theorem 3
(`\label{thm:convergenceOfLDIPM}`, correcting misprinted $W$ to $H$ and the $\eta_f$ lower guard
with explicit `longstepStep_eq_zero_counterexample`), and normal-matrix positive definiteness for
the condensed MPC QP.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2205_05648

/-! ### 1. Equilibrium Nullspace Matrix and DARE Existence/Uniqueness -/

section EquilibriumAndDARE

variable {ιx ιu ιy ιz ιv ιc : Type*}

/-- Equilibrium nullspace matrix
$Z = \begin{bmatrix} A - I & B & 0 \\ E & F & -I \end{bmatrix}$. -/
def equilibriumNullMatrix [DecidableEq ιx] [DecidableEq ιz]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (E : Matrix ιz ιx ℝ) (F : Matrix ιz ιu ℝ) :
    Matrix (ιx ⊕ ιz) (ιx ⊕ ιu ⊕ ιz) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl i, Sum.inl j => (A - 1) i j
    | Sum.inl i, Sum.inr (Sum.inl j) => B i j
    | Sum.inl _, Sum.inr (Sum.inr _) => 0
    | Sum.inr i, Sum.inl j => E i j
    | Sum.inr i, Sum.inr (Sum.inl j) => F i j
    | Sum.inr i, Sum.inr (Sum.inr j) => (-1 : Matrix ιz ιz ℝ) i j

/-- Stacked equilibrium basis matrix $[G_x^\top \ G_u^\top \ G_z^\top]^\top$ satisfies
$Z G = 0$ if and only if `IsEquilibriumBasis A B E F Gx Gu Gz`. -/
theorem equilibriumNullMatrix_mul_eq_zero_iff_isEquilibriumBasis
    [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιz] [DecidableEq ιz]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (E : Matrix ιz ιx ℝ) (F : Matrix ιz ιu ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (Gz : Matrix ιz ιv ℝ) :
    equilibriumNullMatrix A B E F * Matrix.of (Sum.elim Gx (Sum.elim Gu Gz)) = 0 ↔
      IsEquilibriumBasis A B E F Gx Gu Gz := by
  have hMul : equilibriumNullMatrix A B E F * Matrix.of (Sum.elim Gx (Sum.elim Gu Gz)) =
      Matrix.of (Sum.elim ((A - 1) * Gx + B * Gu) (E * Gx + F * Gu - Gz)) := by
    ext r j
    cases r with
    | inl i =>
      simp only [Matrix.mul_apply, equilibriumNullMatrix, Matrix.of_apply,
        Fintype.sum_sum_type, Sum.elim, zero_mul, Finset.sum_const_zero, add_zero]
      rfl
    | inr i =>
      simp only [Matrix.mul_apply, equilibriumNullMatrix, Matrix.of_apply,
        Fintype.sum_sum_type, Sum.elim, Matrix.neg_apply, Matrix.one_apply, ite_mul, neg_mul,
        one_mul, zero_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, Matrix.sub_apply, Matrix.add_apply]
      ring
  rw [hMul]
  constructor
  · intro hZero
    refine ⟨?_, ?_⟩
    · ext i j
      have hij := congrFun (congrFun hZero (Sum.inl i)) j
      simp only [Matrix.of_apply, Sum.elim, Matrix.zero_apply] at hij
      exact hij
    · ext i j
      have hij := congrFun (congrFun hZero (Sum.inr i)) j
      simp only [Matrix.of_apply, Sum.elim, Matrix.sub_apply, Matrix.zero_apply] at hij
      exact sub_eq_zero.mp hij
  · rintro ⟨h1, h2⟩
    ext r j
    cases r with
    | inl i =>
      have hij := congrFun (congrFun h1 i) j
      simp only [Matrix.of_apply, Sum.elim, Matrix.zero_apply] at hij ⊢
      exact hij
    | inr i =>
      have hij := congrFun (congrFun h2 i) j
      simp only [Matrix.of_apply, Sum.elim, Matrix.sub_apply, Matrix.zero_apply]
      exact sub_eq_zero.mpr hij

/-- Under Assumption 2, every tracking reference $r$ uniquely
determines a reference command $v$ with $\bar{z}_v = G_z v = r$. -/
theorem existsUnique_eqTracking_eq [Fintype ιv] [DecidableEq ιv]
    {Gz : Matrix ιv ιv ℝ} (hGz : IsAssumption2 Gz) (r : ιv → ℝ) :
    ∃! v : ιv → ℝ, eqTracking Gz v = r := by
  have hDet : IsUnit Gz.det := (Matrix.isUnit_iff_isUnit_det Gz).mp hGz
  refine ⟨Gz⁻¹ *ᵥ r, ?_, fun v hv ↦ ?_⟩
  · change Gz *ᵥ (Gz⁻¹ *ᵥ r) = r
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Gz hDet, Matrix.one_mulVec]
  · have hv' : Gz *ᵥ v = r := hv
    rw [← hv', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Gz hDet, Matrix.one_mulVec]

/-- Under Assumptions 1 and 3, there exists a unique
matrix $P$ that is positive definite and solves the stabilizing DARE for $(A, B, Q, R)$. -/
theorem existsUnique_dareSolution_of_assumptions
    [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιy]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ}
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ}
    (hA1 : IsAssumption1 A B Y h) (hA3 : IsAssumption3 Q R) :
    ∃! P : Matrix ιx ιx ℝ, P.PosDef ∧ Matrix.IsStabilizingDARE A B Q R P := by
  have hQ : Q.PosDef := hA3.1
  have hR : R.PosDef := hA3.2
  set P := Matrix.loewnerLim (Matrix.riccatiIter A B Q R 0)
  obtain ⟨hP_psd, hdare⟩ := Matrix.riccatiStep_loewnerLim_riccatiIter hQ.posSemidef hR hA1.1
  set K := Matrix.lqrGain A B R P
  set Astar := A - B * K
  have hStein : Matrix.steinLinearMap Astar P = Q + Kᵀ * R * K :=
    Matrix.steinLinearMap_of_dare hQ.posSemidef hR hP_psd hdare
  have hAP_psd : (Astarᵀ * P * Astar).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hP_psd.conjTranspose_mul_mul_same Astar
  have hKR_psd : (Kᵀ * R * K).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hR.posSemidef.conjTranspose_mul_mul_same K
  have hSub_psd : (P - Q).PosSemidef := by
    have hS := hStein
    rw [Matrix.steinLinearMap_apply] at hS
    have hEq : P - Q = Astarᵀ * P * Astar + Kᵀ * R * K := by
      calc
        P - Q = (P - Astarᵀ * P * Astar) + Astarᵀ * P * Astar - Q := by rw [sub_add_cancel]
        _ = Q + (Kᵀ * R * K + Astarᵀ * P * Astar) - Q := by rw [hS, add_assoc]
        _ = Astarᵀ * P * Astar + Kᵀ * R * K := by rw [add_sub_cancel_left, add_comm]
    rw [hEq]
    exact hAP_psd.add hKR_psd
  have hP_pos : P.PosDef := Matrix.posDef_of_posDef_of_posSemidef_sub hQ hSub_psd
  have hAstar_stab : Astar.IsSchurStable :=
    Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
      ⟨P, Q + Kᵀ * R * K, hP_pos, hQ.add_posSemidef hKR_psd, hStein⟩
  have hDARE : Matrix.IsStabilizingDARE A B Q R P :=
    Matrix.isStabilizingDARE_iff.mpr ⟨hP_psd, hdare, hAstar_stab⟩
  exact ⟨P, ⟨hP_pos, hDARE⟩, fun _ hP' ↦
    Matrix.eq_of_isStabilizingDARE hQ.posSemidef hR hP'.2 hDARE⟩

end EquilibriumAndDARE

/-! ### 2. Generic Convex QP and Log-Domain Interior-Point Method -/

section GenericQPLDIPM

variable {ιp ιm : Type*}

/-- Objective function $\frac{1}{2} z^\top H z + c^\top z$ of the generic QP. -/
noncomputable def genericQPObjective [Fintype ιp]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (z : ιp → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (z ⬝ᵥ (H *ᵥ z)) + c ⬝ᵥ z

/-- Primal feasibility predicate $A z + b \ge 0$ of the generic QP. -/
def IsGenericQPFeasible [Fintype ιp]
    (A : Matrix ιm ιp ℝ) (b : ιm → ℝ) (z : ιp → ℝ) : Prop :=
  ∀ i : ιm, 0 ≤ (A *ᵥ z + b) i

/-- Optimal value $V^*$ of the generic QP. -/
noncomputable def genericQPValue [Fintype ιp]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ) : ℝ :=
  sInf { val : ℝ | ∃ z : ιp → ℝ, IsGenericQPFeasible A b z ∧ val = genericQPObjective H c z }

/-- Standing assumptions on the generic QP (`\label{eq:genericQP}`, `main.tex:231`):
$H \succeq 0$, strict primal feasibility, bounded feasible sublevel sets, and $A^\top A + H \succ
0$.
-/
def IsGenericQPAssumptions [Fintype ιp] [Fintype ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ) : Prop :=
  H.PosSemidef ∧
    (∃ z₀ : ιp → ℝ, ∀ i : ιm, 0 < (A *ᵥ z₀ + b) i) ∧
    (∀ β : ℝ, Bornology.IsBounded
      { z : ιp → ℝ | genericQPObjective H c z ≤ β ∧ IsGenericQPFeasible A b z }) ∧
    (Aᵀ * A + H).PosDef

/-- Central-path conditions:
$A^\top \lambda = H z + c$, $s = A z + b$, $\lambda \ge 0$, $s \ge 0$, and
$s_i \lambda_i = \eta$ for all $i$. -/
def IsCentralPath [Fintype ιp] [Fintype ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (η : ℝ) (z : ιp → ℝ) (s lam : ιm → ℝ) : Prop :=
  Aᵀ *ᵥ lam = H *ᵥ z + c ∧ s = A *ᵥ z + b ∧
    (∀ i : ιm, 0 ≤ lam i) ∧ (∀ i : ιm, 0 ≤ s i) ∧ (∀ i : ιm, s i * lam i = η)

/-- Alias for `Optimization.InteriorPoint.IsLogDomainCentralPath`. -/
public abbrev IsLogDomainCentralPath := @Optimization.InteriorPoint.IsLogDomainCentralPath

/-- Alias for `Optimization.InteriorPoint.IsLogDomainNewtonStep`. -/
public abbrev IsLogDomainNewtonStep := @Optimization.InteriorPoint.IsLogDomainNewtonStep

/-- Alias for `Optimization.InteriorPoint.logDomainNewtonPrimal`. -/
public noncomputable abbrev logDomainNewtonPrimal :=
  @Optimization.InteriorPoint.logDomainNewtonPrimal

/-- Alias for `Optimization.InteriorPoint.logDomainNewtonDir`. -/
public noncomputable abbrev logDomainNewtonDir := @Optimization.InteriorPoint.logDomainNewtonDir

/-- Alias for `Optimization.InteriorPoint.logDomainDualVar`. -/
public noncomputable abbrev logDomainDualVar := @Optimization.InteriorPoint.logDomainDualVar

/-- Alias for `Optimization.InteriorPoint.logDomainPrimalSlack`. -/
public noncomputable abbrev logDomainPrimalSlack :=
  @Optimization.InteriorPoint.logDomainPrimalSlack

/-- Alias for `Optimization.InteriorPoint.longstepEtaStar`. -/
public noncomputable abbrev longstepEtaStar := @Optimization.InteriorPoint.longstepEtaStar

/-- Alias for `Optimization.InteriorPoint.longstepStep`. -/
public noncomputable abbrev longstepStep := @Optimization.InteriorPoint.longstepStep

/-- Alias for `Optimization.InteriorPoint.longstepIter`. -/
public noncomputable abbrev longstepIter := @Optimization.InteriorPoint.longstepIter

/-- Alias for `Optimization.InteriorPoint.longstepGuardedStep`. -/
public noncomputable abbrev longstepGuardedStep := @Optimization.InteriorPoint.longstepGuardedStep

/-- Alias for `Optimization.InteriorPoint.longstepGuardedIter`. -/
public noncomputable abbrev longstepGuardedIter := @Optimization.InteriorPoint.longstepGuardedIter

/-- Alias for `Optimization.InteriorPoint.longstepGuardedStopIter`. -/
public noncomputable abbrev longstepGuardedStopIter :=
  @Optimization.InteriorPoint.longstepGuardedStopIter

/-- Equivalence between the central-path conditions under
$\lambda = \sqrt{\eta} e^\gamma$, $s = \sqrt{\eta} e^{-\gamma}$ and the log-domain central-path
equations for $\eta \ge 0$. -/
theorem isCentralPath_iff_logDomain [Fintype ιp] [Fintype ιm]
    {H : Matrix ιp ιp ℝ} {c : ιp → ℝ} {A : Matrix ιm ιp ℝ} {b : ιm → ℝ}
    {η : ℝ} (hη : 0 ≤ η) {z : ιp → ℝ} {γ : ιm → ℝ} :
    IsCentralPath H c A b η z
        (Real.sqrt η • fun i ↦ Real.exp (-γ i))
        (Real.sqrt η • fun i ↦ Real.exp (γ i)) ↔
      IsLogDomainCentralPath H c A b η z γ := by
  dsimp only [IsLogDomainCentralPath]
  rw [IsCentralPath, Optimization.InteriorPoint.isLogDomainCentralPath_iff]
  have hMulVec : Aᵀ *ᵥ (Real.sqrt η • fun i ↦ Real.exp (γ i)) =
      Real.sqrt η • (Aᵀ *ᵥ fun i ↦ Real.exp (γ i)) :=
    Matrix.mulVec_smul Aᵀ (Real.sqrt η) _
  have hComp : ∀ i : ιm, (Real.sqrt η • fun i ↦ Real.exp (-γ i)) i *
      (Real.sqrt η • fun i ↦ Real.exp (γ i)) i = η := fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      Real.sqrt η * Real.exp (-γ i) * (Real.sqrt η * Real.exp (γ i))
          = (Real.sqrt η * Real.sqrt η) * (Real.exp (-γ i) * Real.exp (γ i)) := by ring
      _ = η := by
          rw [Real.mul_self_sqrt hη, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨hMulVec ▸ h1, h2⟩, fun ⟨h1, h2⟩ ↦
    ⟨hMulVec.trans h1, h2,
      fun _ ↦ mul_nonneg (Real.sqrt_nonneg η) (Real.exp_nonneg _),
      fun _ ↦ mul_nonneg (Real.sqrt_nonneg η) (Real.exp_nonneg _), hComp⟩⟩

/-- **Theorem 2 (`\label{thm:NewtonStep}`, Permenter 2021, Theorem 2.1)**: For all
$\gamma \in \mathbb{R}^m$ and $\eta > 0$, $(d(\gamma, \eta), z(\gamma, \eta))$ uniquely solves
`IsLogDomainNewtonStep`, satisfies `\label{eq:NewtonPrimalVar}`, and satisfies
$A^\top \Phi(\gamma) A + H \succ 0$. -/
theorem thm_NewtonStep [Fintype ιp] [Fintype ιm] [DecidableEq ιp] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} {c : ιp → ℝ} {A : Matrix ιm ιp ℝ} {b : ιm → ℝ}
    (hAssump : IsGenericQPAssumptions H c A b) {η : ℝ} (hη : 0 < η) (γ : ιm → ℝ) :
    (∀ (d : ιm → ℝ) (z : ιp → ℝ),
      IsLogDomainNewtonStep H c A b η γ d z ↔
        d = logDomainNewtonDir H c A b η γ ∧ z = logDomainNewtonPrimal H c A b η γ) ∧
      (Optimization.InteriorPoint.logDomainNormalMatrix H A γ).PosDef ∧
      Optimization.InteriorPoint.logDomainNormalMatrix H A γ *ᵥ
          logDomainNewtonPrimal H c A b η γ =
        (2 * Real.sqrt η) • (Aᵀ *ᵥ fun i ↦ Real.exp (γ i)) -
          (c + Aᵀ *ᵥ (Optimization.InteriorPoint.logDomainScaling γ *ᵥ b)) :=
  ⟨fun _ _ ↦ Optimization.InteriorPoint.isLogDomainNewtonStep_iff_eq hAssump.1 hAssump.2.2.2 hη,
    Optimization.InteriorPoint.posDef_logDomainNormalMatrix hAssump.1 hAssump.2.2.2 γ,
    Optimization.InteriorPoint.logDomainNormalMatrix_mulVec_newtonPrimal
      hAssump.1 hAssump.2.2.2 c b η γ⟩

/-- **Lemma 1 (`\label{lem:primalDualFeas}`, Permenter 2021, Lemma 3.3)**: For $\eta > 0$, if
$\lVert d(\gamma, \eta) \rVert_\infty \le 1$, then $(z, s, \lambda)$ is primal-dual feasible and
satisfies $\lVert s \circ \lambda \rVert_1 = \eta (m - \lVert d \rVert_2^2)$. -/
theorem lem_primalDualFeas [Fintype ιp] [Fintype ιm] [DecidableEq ιp] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} {c : ιp → ℝ} {A : Matrix ιm ιp ℝ} {b : ιm → ℝ}
    (hAssump : IsGenericQPAssumptions H c A b) {η : ℝ} (hη : 0 < η) (γ : ιm → ℝ)
    (hd : ‖logDomainNewtonDir H c A b η γ‖ ≤ 1) :
    let d := logDomainNewtonDir H c A b η γ
    let z := logDomainNewtonPrimal H c A b η γ
    let lam := logDomainDualVar η γ d
    let s := logDomainPrimalSlack η γ d
    A *ᵥ z + b = s ∧ Aᵀ *ᵥ lam = H *ᵥ z + c ∧
      (∀ i : ιm, 0 ≤ lam i) ∧ (∀ i : ιm, 0 ≤ s i) ∧
      (∑ i : ιm, |s i * lam i|) = η * ((Fintype.card ιm : ℝ) - ∑ i : ιm, d i ^ 2) :=
  Optimization.InteriorPoint.logDomain_primalDualFeasible_of_norm_le_one
    hAssump.1 hAssump.2.2.2 c b hη γ hd

/-- **Counterexample to unguarded `longstepStep`**: on $H = 1, A = 1, c = 0, b = 0$
(which satisfies `IsGenericQPAssumptions`) starting from $\gamma_0 = 0, \eta_0 = 2$, the
unguarded infimum over $\eta' > 0$ collapses $\eta$ to $0$ on step 1 (`main.tex:286`). -/
theorem longstepStep_eq_zero_counterexample :
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let c : Fin 1 → ℝ := 0
    let b : Fin 1 → ℝ := 0
    let γ₀ : Fin 1 → ℝ := 0
    let η₀ : ℝ := 2
    IsGenericQPAssumptions H c A b ∧ 0 < η₀ ∧
      (longstepStep H c A b (γ₀, η₀)).2 = 0 ∧
      ∀ k : ℕ, (longstepIter H c A b γ₀ η₀ (k + 1)).2 = 0 := by
  intro H A c b γ₀ η₀
  have hH : H.PosSemidef := Matrix.PosSemidef.one
  have hStrict : ∃ z₀ : Fin 1 → ℝ, ∀ i : Fin 1, 0 < (A *ᵥ z₀ + b) i := by
    refine ⟨fun _ ↦ 1, fun i ↦ ?_⟩
    fin_cases i; simp [A, b]
  have hSub : ∀ β : ℝ, Bornology.IsBounded
      { z : Fin 1 → ℝ | genericQPObjective H c z ≤ β ∧ IsGenericQPFeasible A b z } := by
    intro β
    refine (Metric.isBounded_iff_subset_closedBall (0 : Fin 1 → ℝ)).mpr ⟨|β| + 2, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; fin_cases i
    have hObj := hz.1
    simp only [genericQPObjective, H, c, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one,
      Pi.zero_apply, zero_mul, add_zero] at hObj
    change |z 0| ≤ |β| + 2
    rw [abs_le]
    constructor <;> nlinarith [le_abs_self β, neg_le_abs β, sq_nonneg (z 0)]
  have hHA : (Aᵀ * A + H).PosDef := by
    have hEq : Aᵀ * A + H = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [H, A]; norm_num
    rw [hEq]
    exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  exact ⟨⟨hH, hStrict, hSub, hHA⟩, Optimization.InteriorPoint.longstepStep_eq_zero_counterexample⟩

/-- **Theorem 3 (`\label{thm:convergenceOfLDIPM}`, Permenter 2021, Theorem 3.2)**: Under
`IsGenericQPAssumptions`, for every $(\gamma_0, \eta_0)$ with $\eta_0 > 0$ and every tolerance
$\eta_f > 0$, `longstepGuardedIter` terminates in finitely many steps $K$ at a state
$(\gamma_K, \eta_K)$ with $0 < \eta_K \le \eta_f$,
$\lVert d(\gamma_K, \eta_K) \rVert_\infty \le 1$, primal feasibility $A z_K + b \ge 0$, and
$m \eta_K$-suboptimality $\frac{1}{2} z_K^\top H z_K + c^\top z_K \le V^* + m \eta_K$
(correcting the source misprint $W$ to $H$ and the $\eta_f$ lower guard in `\label{algo:longstep}`).
-/
theorem thm_convergenceOfLDIPM
    [Fintype ιp] [Fintype ιm] [DecidableEq ιp] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} {c : ιp → ℝ} {A : Matrix ιm ιp ℝ} {b : ιm → ℝ}
    (hAssump : IsGenericQPAssumptions H c A b)
    (γ₀ : ιm → ℝ) {η₀ η_f : ℝ} (hη₀ : 0 < η₀) (hηf : 0 < η_f) :
    ∃ K : ℕ,
      let state := longstepGuardedIter H c A b η_f γ₀ η₀ K
      let z := logDomainNewtonPrimal H c A b state.2 state.1
      0 < state.2 ∧ state.2 ≤ η_f ∧ ‖logDomainNewtonDir H c A b state.2 state.1‖ ≤ 1 ∧
        IsGenericQPFeasible A b z ∧
        genericQPObjective H c z ≤
          genericQPValue H c A b + (Fintype.card ιm : ℝ) * state.2 := by
  obtain ⟨K, hPos, hLe, hDir, hFeas, hSubAll⟩ :=
    Optimization.InteriorPoint.longstepGuardedIter_terminates
      hAssump.1 hAssump.2.1 hAssump.2.2.1 hAssump.2.2.2 hη₀ hηf γ₀
  refine ⟨K, ?_⟩
  intro state z
  refine ⟨hPos, hLe, hDir, hFeas, ?_⟩
  have hLower : genericQPObjective H c z - (Fintype.card ιm : ℝ) * state.2 ≤
      genericQPValue H c A b := by
    refine le_csInf ⟨genericQPObjective H c z, z, hFeas, rfl⟩ ?_
    rintro val ⟨z', hz', rfl⟩
    have hBound := hSubAll z' hz'
    dsimp only [genericQPObjective]
    linarith
  linarith

/-- **Constructive stopping-time form of Theorem 3**:
instantiates `thm_convergenceOfLDIPM` at $K = \mathrm{longstepGuardedStopIter}$. -/
theorem thm_convergenceOfLDIPM_stopIter
    [Fintype ιp] [Fintype ιm] [DecidableEq ιp] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} {c : ιp → ℝ} {A : Matrix ιm ιp ℝ} {b : ιm → ℝ}
    (hAssump : IsGenericQPAssumptions H c A b)
    (γ₀ : ιm → ℝ) {η₀ η_f : ℝ} (hη₀ : 0 < η₀) (hηf : 0 < η_f) :
    let K := longstepGuardedStopIter H c A b η_f γ₀ η₀
    let state := longstepGuardedIter H c A b η_f γ₀ η₀ K
    let z := logDomainNewtonPrimal H c A b state.2 state.1
    0 < state.2 ∧ state.2 ≤ η_f ∧ ‖logDomainNewtonDir H c A b state.2 state.1‖ ≤ 1 ∧
      IsGenericQPFeasible A b z ∧
      genericQPObjective H c z ≤
        genericQPValue H c A b + (Fintype.card ιm : ℝ) * state.2 := by
  intro K state z
  obtain ⟨hPos, hLe, hDir, hFeas, hSubAll⟩ :=
    Optimization.InteriorPoint.longstepGuardedStopIter_spec
      hAssump.1 hAssump.2.1 hAssump.2.2.1 hAssump.2.2.2 hη₀ hηf γ₀
  refine ⟨hPos, hLe, hDir, hFeas, ?_⟩
  have hLower : genericQPObjective H c z - (Fintype.card ιm : ℝ) * state.2 ≤
      genericQPValue H c A b := by
    refine le_csInf ⟨genericQPObjective H c z, z, hFeas, rfl⟩ ?_
    rintro val ⟨z', hz', rfl⟩
    have hBound := hSubAll z' hz'
    dsimp only [genericQPObjective]
    linarith
  linarith

/-- For any $Q \succeq 0$, $R \succ 0$, $P \succeq 0$, the condensed MPC Hessian
$H = \text{condensedHessian}\ A\ B\ Q\ R\ P\ N$ satisfies $H \succ 0$ and
$M^\top M + H \succ 0$ for every constraint matrix $M$. -/
theorem condensedMPC_normalMatrix_posDef
    {ιx ιu : Type*} [Fintype ιx] [DecidableEq ιx] [Finite ιu] [Fintype ιm]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef)
    (N : ℕ) (M : Matrix ιm (Fin N × ιu) ℝ) :
    (condensedHessian A B Q R P N).PosDef ∧
      (Mᵀ * M + condensedHessian A B Q R P N).PosDef := by
  have hH := posDef_condensedHessian A B hQ hR hP N
  refine ⟨hH, ?_⟩
  rw [add_comm]
  exact hH.add_posSemidef <| by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self M

/-- **Exact QP equivalence of $\mathcal{P}_N(x, v)$ (`\label{eq:LMPC_OCP}` and
`\label{eq:Condensed_LMPC_OCP}`)**: for any fixed $v$ and condensed constraint matrices
$(M, L, b)$ representing `IsMPCFeasible`, $\mu^*$ is optimal for $\mathcal{P}_N(x, v)$ if and
only if it is primal feasible for $M \mu + L \theta + b \ge 0$ ($\theta = (x, v)$) and minimizes
the condensed quadratic objective $\frac{1}{2} \mu^\top H \mu + \mu^\top W \theta$ over all
primal-feasible $\mu$. -/
theorem isMPCOptimal_iff_condensedQP
    {ιx ιu ιy ιv ιc : Type*}
    [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιy] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef)
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {K : Matrix ιu ιx ℝ}
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ} {N : ℕ} {x : ιx → ℝ} {v : ιv → ℝ}
    {M : Matrix ιm (Fin N × ιu) ℝ} {L : Matrix ιm (ιx ⊕ ιv) ℝ} {b : ιm → ℝ}
    (hCondFeas : ∀ μ : Fin N → (ιu → ℝ),
      IsMPCFeasible A B C D Gx Gu K Y h N x v μ ↔
        ∀ i : ιm, 0 ≤ (M *ᵥ (fun p : Fin N × ιu ↦ μ p.1 p.2) + (L *ᵥ Sum.elim x v + b)) i)
    (μStar : Fin N → (ιu → ℝ)) :
    let H := condensedHessian A B Q R P N
    let W := condensedCrossMatrix A B Q R P Gx Gu N
    let θ : ιx ⊕ ιv → ℝ := Sum.elim x v
    let obj : (Fin N → (ιu → ℝ)) → ℝ := fun μ ↦
      let uFlat : Fin N × ιu → ℝ := fun p ↦ μ p.1 p.2
      (1 / 2 : ℝ) * (uFlat ⬝ᵥ (H *ᵥ uFlat)) + uFlat ⬝ᵥ (W *ᵥ θ)
    IsMPCOptimal A B C D Q R P Gx Gu K Y h N x v μStar ↔
      (∀ i : ιm, 0 ≤ (M *ᵥ (fun p : Fin N × ιu ↦ μStar p.1 p.2) + (L *ᵥ θ + b)) i) ∧
      ∀ μ : Fin N → (ιu → ℝ),
        (∀ i : ιm, 0 ≤ (M *ᵥ (fun p : Fin N × ιu ↦ μ p.1 p.2) + (L *ᵥ θ + b)) i) →
          obj μStar ≤ obj μ := by
  intro H W θ obj
  have hQuad : ∀ μ : Fin N → (ιu → ℝ),
      mpcCost A B Q R P Gx Gu x v μ =
        obj μ +
          (1 / 2 : ℝ) * (((initStateMatrix A N *ᵥ x - refStateMatrix Gx N *ᵥ v) ⬝ᵥ
              (blockStateWeight Q P N *ᵥ (initStateMatrix A N *ᵥ x - refStateMatrix Gx N *ᵥ v))) +
            ((refControlMatrix Gu N *ᵥ v) ⬝ᵥ
              (blockControlWeight R N *ᵥ (refControlMatrix Gu N *ᵥ v)))) :=
    fun μ ↦ mpcCost_eq_condensed_quad A B hQ hR hP Gx Gu N x v μ
  constructor
  · rintro ⟨hFeas, hVal⟩
    refine ⟨(hCondFeas μStar).mp hFeas, fun μ hμ ↦ ?_⟩
    have hLe := mpcOptimalValue_le_mpcCost hQ hR.posSemidef hP Gx Gu K Y h ((hCondFeas μ).mpr hμ)
    rw [← hVal, hQuad μStar, hQuad μ] at hLe
    linarith
  · rintro ⟨hFeasM, hMinObj⟩
    have hFeas : IsMPCFeasible A B C D Gx Gu K Y h N x v μStar := (hCondFeas μStar).mpr hFeasM
    refine ⟨hFeas, le_antisymm
      (le_csInf ⟨mpcCost A B Q R P Gx Gu x v μStar, μStar, hFeas, rfl⟩ ?_)
      (mpcOptimalValue_le_mpcCost hQ hR.posSemidef hP Gx Gu K Y h hFeas)⟩
    rintro val ⟨μ, hμ, rfl⟩
    have hLe := hMinObj μ ((hCondFeas μ).mp hμ)
    rw [hQuad μStar, hQuad μ]
    linarith

end GenericQPLDIPM

end Papers.arxiv_2205_05648
