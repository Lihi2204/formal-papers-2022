module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Du, Shijie Zhu, Yifei Wang, Boyu Han,
   Xiaohe He, "Optimal Demand Shut-offs of AC Microgrid using AO-SBQP Method", arXiv:2211.06135,
   https://arxiv.org/abs/2211.06135. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06135.ApproximateBQP

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# BQP Lagrangian, KKT Optimality, Active-Set LICQ, and Local Binary Convergence

Karush–Kuhn–Tucker (KKT) optimality system, active-set linear independence constraint
qualification (LICQ), outer-loop complementarity-penalized merit function $\psi(y)$, directional
gradient agreement, basin separation, exact one-step binary recovery, and finite-step geometric
penalty convergence from Section 4.2 of Xu Du, Shijie Zhu, Yifei Wang, Boyu Han, and Xiaohe He,
*Optimal Demand Shut-offs of AC Microgrid using AO-SBQP Method* (`arXiv:2211.06135`,
`ifacconf.tex`).

## Main declarations

- **Lagrangian, KKT optimality, and active-set LICQ**:
  - `Papers.«arxiv-2211.06135».bqpLagrangian`,
    `Papers.«arxiv-2211.06135».bqpLagrangian_eq_subproblemObj_add`,
    `Papers.«arxiv-2211.06135».IsBQPKKT`,
    `Papers.«arxiv-2211.06135».active_lower_step_eq_neg`,
    `Papers.«arxiv-2211.06135».active_upper_step_eq_neg_one_sub`,
    `Papers.«arxiv-2211.06135».bqpKKT_step_eq_neg_inv_mulVec`,
    `Papers.«arxiv-2211.06135».bqpKKT_step_eq_neg_inv_mulVec_of_negDef`,
    `Papers.«arxiv-2211.06135».isBQPSubproblemOpt_of_isBQPKKT`,
    `Papers.«arxiv-2211.06135».exists_isBQPKKT_of_isBQPSubproblemOpt`,
    `Papers.«arxiv-2211.06135».isBQPSubproblemOpt_iff_exists_isBQPKKT`,
    `Papers.«arxiv-2211.06135».HasBQPLICQ`,
    `Papers.«arxiv-2211.06135».unique_bqpKKT_multipliers_of_hasBQPLICQ`.
- **Merit function and local exact / finite-step binary convergence**:
  - `Papers.«arxiv-2211.06135».bqpMerit`,
    `Papers.«arxiv-2211.06135».hasFDerivAt_bqpMerit`,
    `Papers.«arxiv-2211.06135».hasFDerivAt_bqpFixedFrameObj`,
    `Papers.«arxiv-2211.06135».fderiv_bqpMerit_eq_fderiv_bqpFixedFrameObj_at_self`,
    `Papers.«arxiv-2211.06135».bqpMerit_le_of_isBQPFixedFrameOpt`,
    `Papers.«arxiv-2211.06135».bqpMerit_mono_of_isBQPFixedFrameOpt`,
    `Papers.«arxiv-2211.06135».complPenaltyGrad_dotProduct_sub_ge`,
    `Papers.«arxiv-2211.06135».eq_binary_of_isBQPSubproblemOpt_large_penalty`,
    `Papers.«arxiv-2211.06135».eq_binary_of_isBQPFixedFrameOpt_large_penalty`,
    `Papers.«arxiv-2211.06135».finite_step_convergence_bqp_penalty_schedule`.

## Source correspondence

Anchored to `ifacconf.tex` (`arXiv:2211.06135`):

- Section 4.2 (`\label{prop::LICQ}`, `\label{eq:larg of BQP}`, lines 476–525): `bqpLagrangian`,
  `IsBQPKKT`, `active_lower_step_eq_neg`, `active_upper_step_eq_neg_one_sub`,
  `bqpKKT_step_eq_neg_inv_mulVec`, `isBQPSubproblemOpt_of_isBQPKKT`,
  `exists_isBQPKKT_of_isBQPSubproblemOpt`, `HasBQPLICQ`,
  `unique_bqpKKT_multipliers_of_hasBQPLICQ`.
- Section 4.2 (`\label{eq: merit function}`, `\label{eq:convergence}`, lines 463–470 and
  527–538): `bqpMerit`, directional-gradient agreement
  `fderiv_bqpMerit_eq_fderiv_bqpFixedFrameObj_at_self`, `bqpMerit_le_of_isBQPFixedFrameOpt`,
  `complPenaltyGrad_dotProduct_sub_ge`, `eq_binary_of_isBQPSubproblemOpt_large_penalty`,
  `eq_binary_of_isBQPFixedFrameOpt_large_penalty`, and
  `finite_step_convergence_bqp_penalty_schedule`.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators Topology

namespace Papers.arxiv_2211_06135

open Optimization Complementarity UnitCommitment

/-! ### 1. Lagrangian, KKT Optimality System, and Active-Set LICQ -/

section KKTAndLICQ

variable {K D : Type*} [Fintype K] [Fintype D]

/-- Lagrangian $\mathcal{L}(y, \lambda, \mu, \gamma) = \frac{1}{2}\Delta y^\top Q \Delta y +
(g - \rho\nabla\phi(\tilde{y}))^\top \Delta y + \lambda^\top (b + A\Delta y) + \mu^\top y +
\gamma^\top (\mathbf{1} - y)$ of the approximate BQP subproblem, with $\Delta y = y - \tilde{y}$. -/
noncomputable def bqpLagrangian (Q : Matrix D D ℝ) (g yTilde : D → ℝ) (ρ : ℝ)
    (A : Matrix K D ℝ) (b : K → ℝ) (y : D → ℝ) (lam : K → ℝ) (mu gamma : D → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((y - yTilde) ⬝ᵥ (Q *ᵥ (y - yTilde))) +
    (g - ρ • complPenaltyGrad yTilde) ⬝ᵥ (y - yTilde) +
    lam ⬝ᵥ (b + A *ᵥ (y - yTilde)) + mu ⬝ᵥ y + gamma ⬝ᵥ (1 - y)

lemma bqpLagrangian_def (Q : Matrix D D ℝ) (g yTilde : D → ℝ) (ρ : ℝ)
    (A : Matrix K D ℝ) (b : K → ℝ) (y : D → ℝ) (lam : K → ℝ) (mu gamma : D → ℝ) :
    bqpLagrangian Q g yTilde ρ A b y lam mu gamma =
      (1 / 2 : ℝ) * ((y - yTilde) ⬝ᵥ (Q *ᵥ (y - yTilde))) +
        (g - ρ • complPenaltyGrad yTilde) ⬝ᵥ (y - yTilde) +
        lam ⬝ᵥ (b + A *ᵥ (y - yTilde)) + mu ⬝ᵥ y + gamma ⬝ᵥ (1 - y) := rfl

/-- Decomposition of `bqpLagrangian` into `bqpSubproblemObj` plus the three dual pairings. -/
theorem bqpLagrangian_eq_subproblemObj_add (Q : Matrix D D ℝ) (g yTilde : D → ℝ) (ρ : ℝ)
    (A : Matrix K D ℝ) (b : K → ℝ) (y : D → ℝ) (lam : K → ℝ) (mu gamma : D → ℝ) :
    bqpLagrangian Q g yTilde ρ A b y lam mu gamma =
      bqpSubproblemObj Q g yTilde ρ y +
        lam ⬝ᵥ (b + A *ᵥ (y - yTilde)) + mu ⬝ᵥ y + gamma ⬝ᵥ (1 - y) := by
  rw [bqpLagrangian_def, bqpSubproblemObj_def, bqpApproxObj_def]

/-- Karush–Kuhn–Tucker optimality system for maximizing `bqpSubproblemObj Q g yTilde ρ` over
`bqpFeasibleSet A b yTilde`. -/
def IsBQPKKT (Q : Matrix D D ℝ) (g yTilde : D → ℝ) (ρ : ℝ)
    (A : Matrix K D ℝ) (b : K → ℝ) (y : D → ℝ) (lam : K → ℝ) (mu gamma : D → ℝ) : Prop :=
  IsBQPFeasible A b yTilde y ∧
    (∀ i, 0 ≤ lam i) ∧ (∀ k, 0 ≤ mu k) ∧ (∀ k, 0 ≤ gamma k) ∧
    (∀ i, lam i * (b i + (A *ᵥ (y - yTilde)) i) = 0) ∧
    (∀ k, mu k * y k = 0) ∧ (∀ k, gamma k * (1 - y k) = 0) ∧
    Q *ᵥ (y - yTilde) + (g - ρ • complPenaltyGrad yTilde) + Aᵀ *ᵥ lam + mu - gamma = 0

lemma isBQPKKT_def (Q : Matrix D D ℝ) (g yTilde : D → ℝ) (ρ : ℝ)
    (A : Matrix K D ℝ) (b : K → ℝ) (y : D → ℝ) (lam : K → ℝ) (mu gamma : D → ℝ) :
    IsBQPKKT Q g yTilde ρ A b y lam mu gamma =
      (IsBQPFeasible A b yTilde y ∧
        (∀ i, 0 ≤ lam i) ∧ (∀ k, 0 ≤ mu k) ∧ (∀ k, 0 ≤ gamma k) ∧
        (∀ i, lam i * (b i + (A *ᵥ (y - yTilde)) i) = 0) ∧
        (∀ k, mu k * y k = 0) ∧ (∀ k, gamma k * (1 - y k) = 0) ∧
        Q *ᵥ (y - yTilde) + (g - ρ • complPenaltyGrad yTilde) + Aᵀ *ᵥ lam + mu - gamma = 0) := rfl

@[simp, grind =]
lemma isBQPKKT_iff {Q : Matrix D D ℝ} {g yTilde : D → ℝ} {ρ : ℝ}
    {A : Matrix K D ℝ} {b : K → ℝ} {y : D → ℝ} {lam : K → ℝ} {mu gamma : D → ℝ} :
    IsBQPKKT Q g yTilde ρ A b y lam mu gamma ↔
      IsBQPFeasible A b yTilde y ∧
        (∀ i, 0 ≤ lam i) ∧ (∀ k, 0 ≤ mu k) ∧ (∀ k, 0 ≤ gamma k) ∧
        (∀ i, lam i * (b i + (A *ᵥ (y - yTilde)) i) = 0) ∧
        (∀ k, mu k * y k = 0) ∧ (∀ k, gamma k * (1 - y k) = 0) ∧
        Q *ᵥ (y - yTilde) + (g - ρ • complPenaltyGrad yTilde) + Aᵀ *ᵥ lam + mu - gamma = 0 :=
  Iff.rfl

omit [Fintype K] [Fintype D] in
/-- Active lower box constraint shift: when $y_k = 0$, the step $\Delta y = y - \tilde{y}$
satisfies $\Delta y_k = -\tilde{y}_k$. -/
theorem active_lower_step_eq_neg {y yTilde : D → ℝ} {k : D} (hy : y k = 0) :
    (y - yTilde) k = -yTilde k := by
  simp [hy]

omit [Fintype K] [Fintype D] in
/-- Active upper box constraint shift: when $1 - y_k = 0$, the negated step $-\Delta y_k$
satisfies $-(y - \tilde{y})_k = -(1 - \tilde{y}_k)$. -/
theorem active_upper_step_eq_neg_one_sub {y yTilde : D → ℝ} {k : D} (hy : 1 - y k = 0) :
    -(y - yTilde) k = -(1 - yTilde k) := by
  simp only [Pi.sub_apply]; linarith

/-- Explicit primal step formula at any BQP KKT point when `Q` is nonsingular (`IsUnit Q.det`):
$y - \tilde{y} = -Q^{-1}(g - \rho \nabla\phi(\tilde{y}) + A^\top \lambda + \mu - \gamma)$. -/
theorem bqpKKT_step_eq_neg_inv_mulVec [DecidableEq D] {Q : Matrix D D ℝ}
    (hQ : IsUnit Q.det) {g yTilde : D → ℝ} {ρ : ℝ} {A : Matrix K D ℝ} {b : K → ℝ}
    {y : D → ℝ} {lam : K → ℝ} {mu gamma : D → ℝ}
    (hkkt : IsBQPKKT Q g yTilde ρ A b y lam mu gamma) :
    y - yTilde = -Q⁻¹ *ᵥ (g - ρ • complPenaltyGrad yTilde + Aᵀ *ᵥ lam + mu - gamma) := by
  have hstat : Q *ᵥ (y - yTilde) =
      -(g - ρ • complPenaltyGrad yTilde + Aᵀ *ᵥ lam + mu - gamma) := by
    ext k
    have hk := congrFun hkkt.2.2.2.2.2.2.2 k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hk ⊢
    linarith
  have hmul := congrArg (Q⁻¹ *ᵥ ·) hstat
  rwa [mulVec_mulVec, Matrix.nonsing_inv_mul Q hQ, one_mulVec, mulVec_neg, ← neg_mulVec] at hmul

/-- Specialization of `bqpKKT_step_eq_neg_inv_mulVec` when `Q` is strictly negative definite
(`(-Q).PosDef`). -/
theorem bqpKKT_step_eq_neg_inv_mulVec_of_negDef [DecidableEq D] {Q : Matrix D D ℝ}
    (hQ : (-Q).PosDef) {g yTilde : D → ℝ} {ρ : ℝ} {A : Matrix K D ℝ} {b : K → ℝ}
    {y : D → ℝ} {lam : K → ℝ} {mu gamma : D → ℝ}
    (hkkt : IsBQPKKT Q g yTilde ρ A b y lam mu gamma) :
    y - yTilde = -Q⁻¹ *ᵥ (g - ρ • complPenaltyGrad yTilde + Aᵀ *ᵥ lam + mu - gamma) := by
  have hunit : IsUnit Q := _root_.neg_neg Q ▸ hQ.isUnit.neg
  exact bqpKKT_step_eq_neg_inv_mulVec (Q.isUnit_iff_isUnit_det.mp hunit) hkkt

private noncomputable def bqpStackedMatrix (A : Matrix K D ℝ) : Matrix (K ⊕ D ⊕ D) D ℝ := by
  classical
  exact Matrix.of fun r l ↦
    match r with
    | Sum.inl i => -A i l
    | Sum.inr (Sum.inl k) => if k = l then -1 else 0
    | Sum.inr (Sum.inr k) => if k = l then 1 else 0

private def bqpStackedRHS (b : K → ℝ) (yTilde : D → ℝ) : K ⊕ D ⊕ D → ℝ
  | Sum.inl i => b i
  | Sum.inr (Sum.inl k) => yTilde k
  | Sum.inr (Sum.inr k) => 1 - yTilde k

omit [Fintype K] in
private lemma bqpStackedFeasible_iff (A : Matrix K D ℝ) (b : K → ℝ) (yTilde y : D → ℝ) :
    IsBQPFeasible A b yTilde y ↔
      Optimization.IsQPFeasible (bqpStackedMatrix A) (bqpStackedRHS b yTilde) (y - yTilde) := by
  classical
  rw [isBQPFeasible_iff, Optimization.isQPFeasible_iff, isUnitBoxVec_iff]
  have hinl (i : K) : (bqpStackedMatrix A *ᵥ (y - yTilde)) (Sum.inl i) =
      -(A *ᵥ (y - yTilde)) i := by
    simp [bqpStackedMatrix, mulVec, dotProduct, Finset.sum_neg_distrib]
  have hinrl (k : D) : (bqpStackedMatrix A *ᵥ (y - yTilde)) (Sum.inr (Sum.inl k)) =
      -(y k - yTilde k) := by
    simp [bqpStackedMatrix, mulVec, dotProduct]
  have hinrr (k : D) : (bqpStackedMatrix A *ᵥ (y - yTilde)) (Sum.inr (Sum.inr k)) =
      y k - yTilde k := by
    simp [bqpStackedMatrix, mulVec, dotProduct]
  constructor
  · rintro ⟨haff, hbox⟩ r
    rcases r with i | (k | k)
    · rw [hinl]; dsimp [bqpStackedRHS]; linarith [haff i]
    · rw [hinrl]; dsimp [bqpStackedRHS]; linarith [(hbox k).1]
    · rw [hinrr]; dsimp [bqpStackedRHS]; linarith [(hbox k).2]
  · intro hqp
    refine ⟨fun i ↦ ?_, fun k ↦ ⟨?_, ?_⟩⟩
    · have hi := hqp (Sum.inl i); rw [hinl] at hi; dsimp [bqpStackedRHS] at hi; linarith
    · have hk := hqp (Sum.inr (Sum.inl k)); rw [hinrl] at hk
      dsimp [bqpStackedRHS] at hk; linarith
    · have hk := hqp (Sum.inr (Sum.inr k)); rw [hinrr] at hk
      dsimp [bqpStackedRHS] at hk; linarith

omit [Fintype K] in
private lemma bqpSubproblemOpt_iff_isQPPrimalOpt (Q : Matrix D D ℝ) (g yTilde : D → ℝ) (ρ : ℝ)
    (A : Matrix K D ℝ) (b : K → ℝ) (y : D → ℝ) :
    IsBQPSubproblemOpt Q g yTilde ρ A b yTilde y ↔
      Optimization.IsQPPrimalOpt (-Q) (-(g - ρ • complPenaltyGrad yTilde))
        (bqpStackedMatrix A) (bqpStackedRHS b yTilde) (y - yTilde) := by
  rw [isBQPSubproblemOpt_iff, Optimization.isQPPrimalOpt_iff,
    bqpStackedFeasible_iff A b yTilde y]
  refine and_congr_right fun _ ↦ ⟨fun hmax p hp ↦ ?_, fun hmin y' hy' ↦ ?_⟩
  · have hy'_feas : IsBQPFeasible A b yTilde (p + yTilde) := by
      rw [bqpStackedFeasible_iff]; simpa [add_sub_cancel_right] using hp
    have hle := hmax (p + yTilde) hy'_feas
    rw [bqpSubproblemObj_def, bqpSubproblemObj_def, add_sub_cancel_right,
      bqpApproxObj_eq_neg_qpObj, bqpApproxObj_eq_neg_qpObj] at hle
    linarith
  · have hp : Optimization.IsQPFeasible (bqpStackedMatrix A) (bqpStackedRHS b yTilde)
        (y' - yTilde) := (bqpStackedFeasible_iff A b yTilde y').mp hy'
    have hle := hmin (y' - yTilde) hp
    rw [bqpSubproblemObj_def, bqpSubproblemObj_def,
      bqpApproxObj_eq_neg_qpObj, bqpApproxObj_eq_neg_qpObj]
    linarith

private lemma isBQPKKT_iff_isQPKKT_stacked (Q : Matrix D D ℝ) (g yTilde : D → ℝ) (ρ : ℝ)
    (A : Matrix K D ℝ) (b : K → ℝ) (y : D → ℝ) (lam : K → ℝ) (mu gamma : D → ℝ) :
    IsBQPKKT Q g yTilde ρ A b y lam mu gamma ↔
      Optimization.IsQPKKT (-Q) (-(g - ρ • complPenaltyGrad yTilde))
        (bqpStackedMatrix A) (bqpStackedRHS b yTilde) (y - yTilde)
        (Sum.elim lam (Sum.elim mu gamma)) := by
  classical
  rw [isBQPKKT_iff, Optimization.isQPKKT_iff, bqpStackedFeasible_iff A b yTilde y]
  have hinl (i : K) : (bqpStackedMatrix A *ᵥ (y - yTilde)) (Sum.inl i) -
      bqpStackedRHS b yTilde (Sum.inl i) = -(b i + (A *ᵥ (y - yTilde)) i) := by
    simp [bqpStackedMatrix, bqpStackedRHS, mulVec, dotProduct, Finset.sum_neg_distrib]
    ring
  have hinrl (k : D) : (bqpStackedMatrix A *ᵥ (y - yTilde)) (Sum.inr (Sum.inl k)) -
      bqpStackedRHS b yTilde (Sum.inr (Sum.inl k)) = -y k := by
    simp [bqpStackedMatrix, bqpStackedRHS, mulVec, dotProduct]
  have hinrr (k : D) : (bqpStackedMatrix A *ᵥ (y - yTilde)) (Sum.inr (Sum.inr k)) -
      bqpStackedRHS b yTilde (Sum.inr (Sum.inr k)) = -(1 - y k) := by
    simp [bqpStackedMatrix, bqpStackedRHS, mulVec, dotProduct]
  have htr (l : D) : ((bqpStackedMatrix A)ᵀ *ᵥ Sum.elim lam (Sum.elim mu gamma)) l =
      -(Aᵀ *ᵥ lam) l - mu l + gamma l := by
    conv_lhs =>
      simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, bqpStackedMatrix, Matrix.of_apply]
    have h1 : (∑ x : K, -A x l * lam x) = -(Aᵀ *ᵥ lam) l := by
      simp [mulVec, dotProduct, Finset.sum_neg_distrib]
    have h2 : (∑ x : D, (if x = l then (-1 : ℝ) else 0) * mu x) = -mu l := by simp
    have h3 : (∑ x : D, (if x = l then (1 : ℝ) else 0) * gamma x) = gamma l := by simp
    rw [h1, h2, h3]; ring
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hlam, hmu, hgam, hcl, hcm, hcg, hstat⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro (i | k | k)
      · exact hlam i
      · exact hmu k
      · exact hgam k
    · rintro (i | k | k)
      · simp only [Sum.elim_inl, hinl i, mul_neg, neg_eq_zero]; exact hcl i
      · simp only [Sum.elim_inr, Sum.elim_inl, hinrl k, mul_neg, neg_eq_zero]; exact hcm k
      · simp only [Sum.elim_inr, hinrr k, mul_neg, neg_eq_zero]; exact hcg k
    · ext l
      have hl := congrFun hstat l
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, neg_mulVec, htr l] at hl ⊢
      linarith
  · rintro ⟨hnn, hcs, hstat⟩
    refine ⟨fun i ↦ hnn (Sum.inl i), fun k ↦ hnn (Sum.inr (Sum.inl k)),
      fun k ↦ hnn (Sum.inr (Sum.inr k)), fun i ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
    · have hi := hcs (Sum.inl i)
      simpa only [Sum.elim_inl, hinl i, mul_neg, neg_eq_zero] using hi
    · have hk := hcs (Sum.inr (Sum.inl k))
      simpa only [Sum.elim_inr, Sum.elim_inl, hinrl k, mul_neg, neg_eq_zero] using hk
    · have hk := hcs (Sum.inr (Sum.inr k))
      simpa only [Sum.elim_inr, hinrr k, mul_neg, neg_eq_zero] using hk
    · ext l
      have hl := congrFun hstat l
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, neg_mulVec, htr l] at hl ⊢
      linarith

/-- KKT sufficiency: when `Q` is negative semidefinite (`(-Q).PosSemidef`), any KKT point `y` is a
global maximizer of the approximate BQP subproblem. -/
theorem isBQPSubproblemOpt_of_isBQPKKT {Q : Matrix D D ℝ} (hQ : (-Q).PosSemidef)
    {g yTilde : D → ℝ} {ρ : ℝ} {A : Matrix K D ℝ} {b : K → ℝ} {y : D → ℝ}
    {lam : K → ℝ} {mu gamma : D → ℝ}
    (hkkt : IsBQPKKT Q g yTilde ρ A b y lam mu gamma) :
    IsBQPSubproblemOpt Q g yTilde ρ A b yTilde y := by
  rw [bqpSubproblemOpt_iff_isQPPrimalOpt]
  exact Optimization.isQPPrimalOpt_of_isQPKKT hQ
    ((isBQPKKT_iff_isQPKKT_stacked Q g yTilde ρ A b y lam mu gamma).mp hkkt)

/-- Polyhedral KKT necessity: for any symmetric `Q` (`Q.IsSymm`), every global maximizer `y` of the
approximate BQP subproblem admits KKT multipliers `(lam, mu, gamma)` (with no constraint
qualification required, by linearity of all constraints). -/
theorem exists_isBQPKKT_of_isBQPSubproblemOpt {Q : Matrix D D ℝ} (hQ : Q.IsSymm)
    {g yTilde : D → ℝ} {ρ : ℝ} {A : Matrix K D ℝ} {b : K → ℝ} {y : D → ℝ}
    (hopt : IsBQPSubproblemOpt Q g yTilde ρ A b yTilde y) :
    ∃ (lam : K → ℝ) (mu gamma : D → ℝ), IsBQPKKT Q g yTilde ρ A b y lam mu gamma := by
  have hqp : Optimization.IsQPPrimalOpt (-Q) (-(g - ρ • complPenaltyGrad yTilde))
      (bqpStackedMatrix A) (bqpStackedRHS b yTilde) (y - yTilde) :=
    (bqpSubproblemOpt_iff_isQPPrimalOpt Q g yTilde ρ A b y).mp hopt
  obtain ⟨ξ, hξ⟩ := Optimization.exists_isQPKKT_of_isQPPrimalOpt hQ.neg hqp
  let lam : K → ℝ := fun i ↦ ξ (Sum.inl i)
  let mu : D → ℝ := fun k ↦ ξ (Sum.inr (Sum.inl k))
  let gamma : D → ℝ := fun k ↦ ξ (Sum.inr (Sum.inr k))
  have hξ_eq : Sum.elim lam (Sum.elim mu gamma) = ξ := by
    ext (i | k | k) <;> rfl
  rw [← hξ_eq] at hξ
  exact ⟨lam, mu, gamma, (isBQPKKT_iff_isQPKKT_stacked Q g yTilde ρ A b y lam mu gamma).mpr hξ⟩

/-- Exact KKT characterization of global optimality for concave approximate BQP subproblems
(`(-Q).PosSemidef`). -/
theorem isBQPSubproblemOpt_iff_exists_isBQPKKT {Q : Matrix D D ℝ} (hQ : (-Q).PosSemidef)
    (g yTilde : D → ℝ) (ρ : ℝ) (A : Matrix K D ℝ) (b : K → ℝ) (y : D → ℝ) :
    IsBQPSubproblemOpt Q g yTilde ρ A b yTilde y ↔
      ∃ (lam : K → ℝ) (mu gamma : D → ℝ), IsBQPKKT Q g yTilde ρ A b y lam mu gamma := by
  have hsymm : Q.IsSymm := by
    have hneg : (-Q).IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
    simpa using hneg.neg
  exact ⟨exists_isBQPKKT_of_isBQPSubproblemOpt hsymm,
    fun ⟨_, _, _, hkkt⟩ ↦ isBQPSubproblemOpt_of_isBQPKKT hQ hkkt⟩

/-- Active-constraint Linear Independence Constraint Qualification (LICQ) for the approximate BQP
subproblem at `y`: the gradients of all affine and unit-box constraints active at `y` are linearly
independent. -/
def HasBQPLICQ (A : Matrix K D ℝ) (b : K → ℝ) (yTilde y : D → ℝ) : Prop :=
  ∀ (lam : K → ℝ) (mu gamma : D → ℝ),
    (∀ i, b i + (A *ᵥ (y - yTilde)) i ≠ 0 → lam i = 0) →
    (∀ k, y k ≠ 0 → mu k = 0) →
    (∀ k, 1 - y k ≠ 0 → gamma k = 0) →
    Aᵀ *ᵥ lam + mu - gamma = 0 →
    lam = 0 ∧ mu = 0 ∧ gamma = 0

lemma hasBQPLICQ_def (A : Matrix K D ℝ) (b : K → ℝ) (yTilde y : D → ℝ) :
    HasBQPLICQ A b yTilde y =
      (∀ (lam : K → ℝ) (mu gamma : D → ℝ),
        (∀ i, b i + (A *ᵥ (y - yTilde)) i ≠ 0 → lam i = 0) →
        (∀ k, y k ≠ 0 → mu k = 0) →
        (∀ k, 1 - y k ≠ 0 → gamma k = 0) →
        Aᵀ *ᵥ lam + mu - gamma = 0 →
        lam = 0 ∧ mu = 0 ∧ gamma = 0) := rfl

@[simp, grind =]
lemma hasBQPLICQ_iff {A : Matrix K D ℝ} {b : K → ℝ} {yTilde y : D → ℝ} :
    HasBQPLICQ A b yTilde y ↔
      ∀ (lam : K → ℝ) (mu gamma : D → ℝ),
        (∀ i, b i + (A *ᵥ (y - yTilde)) i ≠ 0 → lam i = 0) →
        (∀ k, y k ≠ 0 → mu k = 0) →
        (∀ k, 1 - y k ≠ 0 → gamma k = 0) →
        Aᵀ *ᵥ lam + mu - gamma = 0 →
        lam = 0 ∧ mu = 0 ∧ gamma = 0 := Iff.rfl

/-- Under active-set LICQ (`HasBQPLICQ A b yTilde y`), the KKT multipliers `(lam, mu, gamma)` at `y`
are unique. -/
theorem unique_bqpKKT_multipliers_of_hasBQPLICQ {Q : Matrix D D ℝ} {g yTilde : D → ℝ} {ρ : ℝ}
    {A : Matrix K D ℝ} {b : K → ℝ} {y : D → ℝ}
    (hlicq : HasBQPLICQ A b yTilde y)
    {lam₁ lam₂ : K → ℝ} {mu₁ mu₂ gamma₁ gamma₂ : D → ℝ}
    (hkkt₁ : IsBQPKKT Q g yTilde ρ A b y lam₁ mu₁ gamma₁)
    (hkkt₂ : IsBQPKKT Q g yTilde ρ A b y lam₂ mu₂ gamma₂) :
    lam₁ = lam₂ ∧ mu₁ = mu₂ ∧ gamma₁ = gamma₂ := by
  have hact_lam : ∀ i, b i + (A *ᵥ (y - yTilde)) i ≠ 0 → (lam₁ - lam₂) i = 0 := fun i hi ↦ by
    have h1 : lam₁ i = 0 := (mul_eq_zero.mp (hkkt₁.2.2.2.2.1 i)).resolve_right hi
    have h2 : lam₂ i = 0 := (mul_eq_zero.mp (hkkt₂.2.2.2.2.1 i)).resolve_right hi
    simp [h1, h2]
  have hact_mu : ∀ k, y k ≠ 0 → (mu₁ - mu₂) k = 0 := fun k hk ↦ by
    have h1 : mu₁ k = 0 := (mul_eq_zero.mp (hkkt₁.2.2.2.2.2.1 k)).resolve_right hk
    have h2 : mu₂ k = 0 := (mul_eq_zero.mp (hkkt₂.2.2.2.2.2.1 k)).resolve_right hk
    simp [h1, h2]
  have hact_gam : ∀ k, 1 - y k ≠ 0 → (gamma₁ - gamma₂) k = 0 := fun k hk ↦ by
    have h1 : gamma₁ k = 0 := (mul_eq_zero.mp (hkkt₁.2.2.2.2.2.2.1 k)).resolve_right hk
    have h2 : gamma₂ k = 0 := (mul_eq_zero.mp (hkkt₂.2.2.2.2.2.2.1 k)).resolve_right hk
    simp [h1, h2]
  have hdiff : Aᵀ *ᵥ (lam₁ - lam₂) + (mu₁ - mu₂) - (gamma₁ - gamma₂) = 0 := by
    ext k
    have h1 := congrFun hkkt₁.2.2.2.2.2.2.2 k
    have h2 := congrFun hkkt₂.2.2.2.2.2.2.2 k
    simp only [mulVec_sub, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢
    linarith
  obtain ⟨hl, hm, hg⟩ := hlicq (lam₁ - lam₂) (mu₁ - mu₂) (gamma₁ - gamma₂)
    hact_lam hact_mu hact_gam hdiff
  exact ⟨sub_eq_zero.mp hl, sub_eq_zero.mp hm, sub_eq_zero.mp hg⟩

end KKTAndLICQ

/-! ### 2. Merit Function, Basin Separation, and Local Exact / Finite-Step Convergence -/

section MeritAndConvergence

variable {K D : Type*} [Fintype D]

omit [Fintype D] in
private lemma isSymm_of_neg_posSemidef {Q : Matrix D D ℝ} (hQ : (-Q).PosSemidef) : Q.IsSymm := by
  have hneg : (-Q).IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
  simpa using hneg.neg

private lemma dotProduct_mulVec_comm_of_isSymm {Q : Matrix D D ℝ} (hQ : Q.IsSymm)
    (u v : D → ℝ) : u ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (Q *ᵥ u) := by
  calc u ⬝ᵥ (Q *ᵥ v) = (u ᵥ* Q) ⬝ᵥ v := dotProduct_mulVec u Q v
    _ = (Qᵀ *ᵥ u) ⬝ᵥ v := by rw [← mulVec_transpose]
    _ = (Q *ᵥ u) ⬝ᵥ v := by rw [hQ.eq]
    _ = v ⬝ᵥ (Q *ᵥ u) := dotProduct_comm _ _

/-- Outer-loop complementarity-penalized quadratic merit function
$\psi(y) = \frac{1}{2} y^\top Q y + g^\top y - \rho \phi(y)$. -/
noncomputable def bqpMerit (Q : Matrix D D ℝ) (g : D → ℝ) (ρ : ℝ) (y : D → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (y ⬝ᵥ (Q *ᵥ y)) + g ⬝ᵥ y - ρ * complPenalty y

lemma bqpMerit_def (Q : Matrix D D ℝ) (g : D → ℝ) (ρ : ℝ) (y : D → ℝ) :
    bqpMerit Q g ρ y = (1 / 2 : ℝ) * (y ⬝ᵥ (Q *ᵥ y)) + g ⬝ᵥ y - ρ * complPenalty y := rfl

@[simp]
lemma bqpMerit_zero (Q : Matrix D D ℝ) (g : D → ℝ) (ρ : ℝ) : bqpMerit Q g ρ 0 = 0 := by
  simp [bqpMerit_def]

private lemma hasFDerivAt_half_quad {Q : Matrix D D ℝ} (hQ : Q.IsSymm) (y : D → ℝ) :
    HasFDerivAt (fun z : D → ℝ ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (Q *ᵥ z)))
      (dotProductCLM (Q *ᵥ y)) y := by
  let π (k : D) : (D → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ ℝ) k
  have hmulVec (i : D) : HasFDerivAt (fun z : D → ℝ ↦ (Q *ᵥ z) i)
      (∑ j : D, Q i j • π j) y := by
    have hterm (j : D) : HasFDerivAt (fun z : D → ℝ ↦ Q i j * z j) (Q i j • π j) y :=
      ((π j).hasFDerivAt.const_mul (Q i j)).congr_fderiv (by ext h; simp [smul_eq_mul])
    exact HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
  have hquad : HasFDerivAt (fun z : D → ℝ ↦ z ⬝ᵥ (Q *ᵥ z))
      (∑ i : D, ((Q *ᵥ y) i • π i + y i • ∑ j : D, Q i j • π j)) y := by
    have hterm (i : D) : HasFDerivAt (fun z : D → ℝ ↦ z i * (Q *ᵥ z) i)
        ((Q *ᵥ y) i • π i + y i • ∑ j : D, Q i j • π j) y :=
      ((π i).hasFDerivAt.mul (hmulVec i)).congr_fderiv (by
        ext h; simp only [add_apply, smul_apply, smul_eq_mul, π, ContinuousLinearMap.proj_apply]
        ring)
    exact HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
  refine (hquad.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext h
  simp only [smul_apply, sum_apply, add_apply, smul_eq_mul, dotProductCLM_apply, π,
    ContinuousLinearMap.proj_apply]
  have h1 : (∑ i : D, ((Q *ᵥ y) i * h i + y i * ∑ j : D, Q i j * h j)) =
      (Q *ᵥ y) ⬝ᵥ h + y ⬝ᵥ (Q *ᵥ h) := by
    rw [Finset.sum_add_distrib]; rfl
  rw [h1, dotProduct_mulVec_comm_of_isSymm hQ y h, dotProduct_comm h (Q *ᵥ y)]
  ring

private lemma hasFDerivAt_dotProduct_const (c y : D → ℝ) :
    HasFDerivAt (fun z : D → ℝ ↦ c ⬝ᵥ z) (dotProductCLM c) y := by
  have heq : (fun z : D → ℝ ↦ c ⬝ᵥ z) = ⇑(dotProductCLM c) :=
    funext fun z ↦ (dotProductCLM_apply c z).symm
  rw [heq]
  exact (dotProductCLM c).hasFDerivAt

/-- For symmetric `Q`, the Fréchet derivative of `bqpFixedFrameObj Q g yTilde ρ` at `y` is
`dotProductCLM (Q *ᵥ y + g - ρ • complPenaltyGrad yTilde)`. -/
theorem hasFDerivAt_bqpFixedFrameObj {Q : Matrix D D ℝ} (hQ : Q.IsSymm)
    (g yTilde : D → ℝ) (ρ : ℝ) (y : D → ℝ) :
    HasFDerivAt (bqpFixedFrameObj Q g yTilde ρ)
      (dotProductCLM (Q *ᵥ y + g - ρ • complPenaltyGrad yTilde)) y := by
  have hfn : bqpFixedFrameObj Q g yTilde ρ =
      fun z ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (Q *ᵥ z)) + (g - ρ • complPenaltyGrad yTilde) ⬝ᵥ z :=
    funext fun z ↦ (bqpFixedFrameObj_def Q g yTilde ρ z).trans (bqpApproxObj_def Q g yTilde ρ z)
  rw [hfn]
  have h1 := hasFDerivAt_half_quad hQ y
  have h2 := hasFDerivAt_dotProduct_const (g - ρ • complPenaltyGrad yTilde) y
  refine (h1.add h2).congr_fderiv ?_
  ext h
  simp only [add_apply, dotProductCLM_apply, add_dotProduct, sub_dotProduct]
  ring

/-- For symmetric `Q`, the Fréchet derivative of `bqpMerit Q g ρ` at `yk` is
`dotProductCLM (Q *ᵥ yk + g - ρ • complPenaltyGrad yk)`. -/
theorem hasFDerivAt_bqpMerit {Q : Matrix D D ℝ} (hQ : Q.IsSymm)
    (g : D → ℝ) (ρ : ℝ) (yk : D → ℝ) :
    HasFDerivAt (bqpMerit Q g ρ)
      (dotProductCLM (Q *ᵥ yk + g - ρ • complPenaltyGrad yk)) yk := by
  have h1 := hasFDerivAt_half_quad hQ yk
  have h2 := hasFDerivAt_dotProduct_const g yk
  have h3 := (hasFDerivAt_complPenalty yk).const_mul ρ
  refine ((h1.add h2).sub h3).congr_fderiv ?_
  ext h
  simp only [sub_apply, add_apply, smul_apply, dotProductCLM_apply, smul_eq_mul,
    add_dotProduct, sub_dotProduct, smul_dotProduct]

/-- Directional-gradient agreement at the linearization point `yk`: for symmetric `Q`, the Fréchet
derivatives of `bqpMerit Q g ρ` and `bqpFixedFrameObj Q g yk ρ` at `yk` coincide identically
(and both evaluate $\Delta y \mapsto (Q y^k + g - \rho \nabla\phi(y^k))^\top \Delta y$). -/
theorem fderiv_bqpMerit_eq_fderiv_bqpFixedFrameObj_at_self {Q : Matrix D D ℝ} (hQ : Q.IsSymm)
    (g : D → ℝ) (ρ : ℝ) (yk : D → ℝ) :
    fderiv ℝ (bqpMerit Q g ρ) yk = fderiv ℝ (bqpFixedFrameObj Q g yk ρ) yk := by
  rw [(hasFDerivAt_bqpMerit hQ g ρ yk).fderiv,
    (hasFDerivAt_bqpFixedFrameObj hQ g yk ρ yk).fderiv]

/-- Quantitative merit ascent along fixed-frame subproblem iterates: if `yk` is feasible and
`yNext` globally maximizes `bqpFixedFrameObj Q g yk ρ` over `bqpFeasibleSet A b yTilde`, then
$\psi(y^k) + \rho \|y^{\mathrm{next}} - y^k\|_2^2 \le \psi(y^{\mathrm{next}})$. -/
theorem bqpMerit_le_of_isBQPFixedFrameOpt {Q : Matrix D D ℝ} {g yk : D → ℝ} {ρ : ℝ}
    {A : Matrix K D ℝ} {b : K → ℝ} {yTilde yNext : D → ℝ}
    (hyk : IsBQPFeasible A b yTilde yk)
    (hopt : IsBQPFixedFrameOpt Q g yk ρ A b yTilde yNext) :
    bqpMerit Q g ρ yk + ρ * ((yNext - yk) ⬝ᵥ (yNext - yk)) ≤ bqpMerit Q g ρ yNext := by
  have hle := hopt.2 yk hyk
  rw [bqpFixedFrameObj_def, bqpFixedFrameObj_def, bqpApproxObj_def, bqpApproxObj_def,
    sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct] at hle
  simp only [smul_eq_mul] at hle
  have hpen := complPenalty_eq_linApprox_sub_sq yNext yk
  have hlin : (yNext - yk) ⬝ᵥ complPenaltyGrad yk =
      complPenaltyGrad yk ⬝ᵥ yNext - complPenaltyGrad yk ⬝ᵥ yk := by
    rw [dotProduct_comm, dotProduct_sub]
  rw [bqpMerit_def, bqpMerit_def, hpen, hlin]
  linarith

/-- Monotonicity of `bqpMerit` along fixed-frame subproblem iterates for `0 ≤ ρ`. -/
theorem bqpMerit_mono_of_isBQPFixedFrameOpt {Q : Matrix D D ℝ} {g yk : D → ℝ} {ρ : ℝ}
    {A : Matrix K D ℝ} {b : K → ℝ} {yTilde yNext : D → ℝ}
    (hyk : IsBQPFeasible A b yTilde yk)
    (hopt : IsBQPFixedFrameOpt Q g yk ρ A b yTilde yNext) (hρ : 0 ≤ ρ) :
    bqpMerit Q g ρ yk ≤ bqpMerit Q g ρ yNext := by
  have hsq : 0 ≤ (yNext - yk) ⬝ᵥ (yNext - yk) :=
    Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (yNext k - yk k)
  linarith [bqpMerit_le_of_isBQPFixedFrameOpt hyk hopt, mul_nonneg hρ hsq]

/-- **Basin Separation Lemma**: if `yStar` is binary, `y` lies in the unit box $[0, 1]^D$, and
$\|\tilde{y} - y^*\|_\infty \le \delta$, then
$(1 - 2\delta) \sum_k |y_k - y^*_k| \le \nabla\phi(\tilde{y})^\top (y - y^*)$. -/
theorem complPenaltyGrad_dotProduct_sub_ge {yStar y yTilde : D → ℝ} {δ : ℝ}
    (hyStar : UnitCommitment.IsBinaryVec yStar)
    (hy : IsUnitBoxVec y)
    (hδ : ∀ k, |yTilde k - yStar k| ≤ δ) :
    (1 - 2 * δ) * ∑ k : D, |y k - yStar k| ≤ complPenaltyGrad yTilde ⬝ᵥ (y - yStar) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  obtain ⟨hy0, hy1⟩ := (isUnitBoxVec_iff y).mp hy k
  have hkδ := abs_le.mp (hδ k)
  simp only [complPenaltyGrad_apply, Pi.sub_apply]
  rcases (UnitCommitment.isBinaryVec_iff yStar).mp hyStar k with h0 | h1
  · rw [h0, sub_zero, abs_of_nonneg hy0]
    rw [h0, sub_zero] at hkδ
    nlinarith
  · rw [h1]
    have hnonpos : y k - 1 ≤ 0 := by linarith
    rw [abs_of_nonpos hnonpos]
    rw [h1] at hkδ
    nlinarith

private lemma bqpSubproblemObj_sub_eq_of_isSymm {Q : Matrix D D ℝ} (hQ : Q.IsSymm)
    (g yHat : D → ℝ) (ρ : ℝ) (y yStar : D → ℝ) :
    bqpSubproblemObj Q g yHat ρ y - bqpSubproblemObj Q g yHat ρ yStar =
      (g + Q *ᵥ (yStar - yHat)) ⬝ᵥ (y - yStar) -
        ρ * (complPenaltyGrad yHat ⬝ᵥ (y - yStar)) +
        (1 / 2 : ℝ) * ((y - yStar) ⬝ᵥ (Q *ᵥ (y - yStar))) := by
  let dStar : D → ℝ := yStar - yHat
  let Δ : D → ℝ := y - yStar
  have hstep : y - yHat = dStar + Δ := by dsimp [dStar, Δ]; abel
  have hcomm := dotProduct_mulVec_comm_of_isSymm hQ Δ dStar
  have hcomm2 := dotProduct_comm (Q *ᵥ dStar) Δ
  change bqpApproxObj Q g yHat ρ (y - yHat) - bqpApproxObj Q g yHat ρ dStar =
    (g + Q *ᵥ dStar) ⬝ᵥ Δ - ρ * (complPenaltyGrad yHat ⬝ᵥ Δ) + (1 / 2 : ℝ) * (Δ ⬝ᵥ (Q *ᵥ Δ))
  rw [hstep, bqpApproxObj_def, bqpApproxObj_def]
  simp only [mulVec_add, add_dotProduct, dotProduct_add, sub_dotProduct, smul_dotProduct,
    smul_eq_mul, hcomm, hcomm2]
  ring

/-- **Exact Local 1-Step Binary Convergence (`bqpSubproblemObj`)**: if `Q` is negative semidefinite
(`(-Q).PosSemidef`), `yStar` is a feasible binary vector in `bqpFeasibleSet A b yTilde`,
`yTilde` lies in the open $\ell_\infty$-basin $\|\tilde{y} - y^*\|_\infty \le \delta < \frac{1}{2}$,
and the penalty weight satisfies $|g_k + (Q(y^* - \tilde{y}))_k| < \rho (1 - 2\delta)$ for all `k`,
then every global maximizer `y` of the approximate BQP subproblem equals `yStar` (so the unit step
$\alpha = 1$ lands on `yStar` with zero complementarity residual $\phi = 0$). -/
theorem eq_binary_of_isBQPSubproblemOpt_large_penalty
    {Q : Matrix D D ℝ} (hQ : (-Q).PosSemidef)
    {g yTilde yStar : D → ℝ} {ρ δ : ℝ} {A : Matrix K D ℝ} {b : K → ℝ}
    (hyStar_bin : UnitCommitment.IsBinaryVec yStar)
    (hyStar_feas : IsBQPFeasible A b yTilde yStar)
    (hbasin : ∀ k, |yTilde k - yStar k| ≤ δ) (hδ : δ < 1 / 2)
    (hρ : ∀ k, |g k + (Q *ᵥ (yStar - yTilde)) k| < ρ * (1 - 2 * δ))
    {y : D → ℝ} (hopt : IsBQPSubproblemOpt Q g yTilde ρ A b yTilde y) :
    y = yStar ∧
      yTilde + (1 : ℝ) • (y - yTilde) = yStar ∧
      complPenalty (yTilde + (1 : ℝ) • (y - yTilde)) = 0 := by
  have hy_eq : y = yStar := by
    by_contra hne
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hne
    have hgap_pos : 0 < 1 - 2 * δ := by linarith
    have hρ_pos : 0 < ρ := by
      have hk₀_lt := lt_of_le_of_lt (abs_nonneg _) (hρ k₀)
      nlinarith
    have hge0 : 0 ≤ bqpSubproblemObj Q g yTilde ρ y - bqpSubproblemObj Q g yTilde ρ yStar :=
      sub_nonneg.mpr (hopt.2 yStar hyStar_feas)
    rw [bqpSubproblemObj_sub_eq_of_isSymm (isSymm_of_neg_posSemidef hQ)] at hge0
    have hquad_nonpos : (y - yStar) ⬝ᵥ (Q *ᵥ (y - yStar)) ≤ 0 := by
      have hnn : 0 ≤ (y - yStar) ⬝ᵥ ((-Q) *ᵥ (y - yStar)) := by
        simpa using hQ.dotProduct_mulVec_nonneg (y - yStar)
      rw [neg_mulVec, dotProduct_neg] at hnn
      linarith
    have hsep := mul_le_mul_of_nonneg_left
      (complPenaltyGrad_dotProduct_sub_ge hyStar_bin hopt.1.2 hbasin) hρ_pos.le
    have hlin_lt : (g + Q *ᵥ (yStar - yTilde)) ⬝ᵥ (y - yStar) <
        ρ * ((1 - 2 * δ) * ∑ k : D, |y k - yStar k|) := by
      have hrhs : ρ * ((1 - 2 * δ) * ∑ k : D, |y k - yStar k|) =
          ∑ k : D, (ρ * (1 - 2 * δ)) * |y k - yStar k| := by
        rw [← mul_assoc, Finset.mul_sum]
      rw [hrhs]
      calc (g + Q *ᵥ (yStar - yTilde)) ⬝ᵥ (y - yStar)
          ≤ ∑ k : D, |(g k + (Q *ᵥ (yStar - yTilde)) k) * (y k - yStar k)| :=
            Finset.sum_le_sum fun k _ ↦ le_abs_self _
        _ = ∑ k : D, |g k + (Q *ᵥ (yStar - yTilde)) k| * |y k - yStar k| :=
            Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
        _ < ∑ k : D, (ρ * (1 - 2 * δ)) * |y k - yStar k| := by
            refine Finset.sum_lt_sum
              (fun k _ ↦ mul_le_mul_of_nonneg_right (hρ k).le (abs_nonneg _))
              ⟨k₀, Finset.mem_univ k₀,
                mul_lt_mul_of_pos_right (hρ k₀) (abs_pos.mpr (sub_ne_zero.mpr hk₀))⟩
    linarith
  have hstep : yTilde + (1 : ℝ) • (y - yTilde) = yStar := by
    rw [one_smul, add_sub_cancel, hy_eq]
  exact ⟨hy_eq, hstep,
    hstep ▸ (complPenalty_eq_zero_iff_isBinaryVec (isUnitBoxVec_of_isBinaryVec hyStar_bin)).mpr
      hyStar_bin⟩

/-- **Exact Local 1-Step Binary Convergence (`bqpFixedFrameObj`)**: under `(-Q).PosSemidef`,
if `yStar` is a feasible binary vector in `bqpFeasibleSet A b yTilde`,
$\|\tilde{y} - y^*\|_\infty \le \delta < \frac{1}{2}$, and
$|(Q y^*)_k + g_k| < \rho (1 - 2\delta)$ for all `k`, then every global maximizer `y` of
`bqpFixedFrameObj Q g yTilde ρ` over `bqpFeasibleSet A b yTilde` equals `yStar`. -/
theorem eq_binary_of_isBQPFixedFrameOpt_large_penalty
    {Q : Matrix D D ℝ} (hQ : (-Q).PosSemidef)
    {g yTilde yStar : D → ℝ} {ρ δ : ℝ} {A : Matrix K D ℝ} {b : K → ℝ}
    (hyStar_bin : UnitCommitment.IsBinaryVec yStar)
    (hyStar_feas : IsBQPFeasible A b yTilde yStar)
    (hbasin : ∀ k, |yTilde k - yStar k| ≤ δ) (hδ : δ < 1 / 2)
    (hρ : ∀ k, |(Q *ᵥ yStar) k + g k| < ρ * (1 - 2 * δ))
    {y : D → ℝ} (hopt : IsBQPFixedFrameOpt Q g yTilde ρ A b yTilde y) :
    y = yStar ∧ complPenalty y = 0 := by
  have hsymm := isSymm_of_neg_posSemidef hQ
  have hshift : ∀ z : D → ℝ,
      bqpSubproblemObj Q (g + Q *ᵥ yTilde) yTilde ρ z =
        bqpFixedFrameObj Q g yTilde ρ z +
          ((1 / 2 : ℝ) * (yTilde ⬝ᵥ (Q *ᵥ yTilde)) -
            (g + Q *ᵥ yTilde - ρ • complPenaltyGrad yTilde) ⬝ᵥ yTilde) := fun z ↦ by
    have hcomm := dotProduct_mulVec_comm_of_isSymm hsymm z yTilde
    have hcomm_self := dotProduct_comm (Q *ᵥ yTilde) yTilde
    rw [bqpSubproblemObj_def, bqpFixedFrameObj_def, bqpApproxObj_def, bqpApproxObj_def,
      mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_sub,
      add_sub_right_comm, add_dotProduct, add_dotProduct,
      dotProduct_comm (Q *ᵥ yTilde) z, hcomm, hcomm_self]
    ring
  have hopt_sub : IsBQPSubproblemOpt Q (g + Q *ᵥ yTilde) yTilde ρ A b yTilde y :=
    ⟨hopt.1, fun y' hy' ↦ by rw [hshift y', hshift y]; linarith [hopt.2 y' hy']⟩
  have hρ_sub : ∀ k, |(g + Q *ᵥ yTilde) k + (Q *ᵥ (yStar - yTilde)) k| < ρ * (1 - 2 * δ) :=
    fun k ↦ by
      have hk : (g + Q *ᵥ yTilde) k + (Q *ᵥ (yStar - yTilde)) k = (Q *ᵥ yStar) k + g k := by
        simp only [mulVec_sub, Pi.add_apply, Pi.sub_apply]; ring
      rw [hk]; exact hρ k
  obtain ⟨hy_eq, -, hpen⟩ := eq_binary_of_isBQPSubproblemOpt_large_penalty hQ hyStar_bin
    hyStar_feas hbasin hδ hρ_sub hopt_sub
  rw [one_smul, add_sub_cancel] at hpen
  exact ⟨hy_eq, hpen⟩

/-- **Finite-Step Inner-Loop Termination under Geometric Penalty Updates**: given initial `yTilde`
in the open $\ell_\infty$-basin $\|\tilde{y} - y^*\|_\infty \le \delta < \frac{1}{2}$ of a feasible
binary point `yStar`, negative semidefinite `Q` (`(-Q).PosSemidef`), initial penalty `0 < ρ₀`,
update factor `1 < β`, and complementarity tolerance `0 < ε`, there exists a step index `N : ℕ`
such that for every `n ≥ N`, `yStar` is the unique global maximizer of the BQP subproblem at
penalty $\rho_n = \beta^n \rho_0$ and satisfies $|\phi(y^*)| = 0 \le \varepsilon$. -/
theorem finite_step_convergence_bqp_penalty_schedule
    {Q : Matrix D D ℝ} (hQ : (-Q).PosSemidef)
    {g yTilde yStar : D → ℝ} {δ ρ₀ β ε : ℝ} {A : Matrix K D ℝ} {b : K → ℝ}
    (hyStar_bin : UnitCommitment.IsBinaryVec yStar)
    (hyStar_feas : IsBQPFeasible A b yTilde yStar)
    (hbasin : ∀ k, |yTilde k - yStar k| ≤ δ) (hδ : δ < 1 / 2)
    (hρ₀ : 0 < ρ₀) (hβ : 1 < β) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      IsBQPSubproblemOpt Q g yTilde (β ^ n * ρ₀) A b yTilde yStar ∧
      (∀ y, IsBQPSubproblemOpt Q g yTilde (β ^ n * ρ₀) A b yTilde y → y = yStar) ∧
      complPenalty yStar = 0 ∧
      |complPenalty yStar| ≤ ε := by
  let M : ℝ := ∑ k : D, |g k + (Q *ᵥ (yStar - yTilde)) k|
  have hdenom_pos : 0 < ρ₀ * (1 - 2 * δ) := mul_pos hρ₀ (by linarith)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (M / (ρ₀ * (1 - 2 * δ))) hβ
  refine ⟨N, fun n hn ↦ ?_⟩
  have hpow : β ^ N ≤ β ^ n := pow_le_pow_right₀ hβ.le hn
  have hM_lt : M < (β ^ n * ρ₀) * (1 - 2 * δ) := by
    have hlt : M / (ρ₀ * (1 - 2 * δ)) < β ^ n := lt_of_lt_of_le hN hpow
    have hmul := (div_lt_iff₀ hdenom_pos).mp hlt
    linarith
  have hρn : ∀ k : D, |g k + (Q *ᵥ (yStar - yTilde)) k| < (β ^ n * ρ₀) * (1 - 2 * δ) :=
    fun k ↦ lt_of_le_of_lt
      (Finset.single_le_sum (f := fun j : D ↦ |g j + (Q *ᵥ (yStar - yTilde)) j|)
        (fun j _ ↦ abs_nonneg _) (Finset.mem_univ k))
      hM_lt
  have hunique : ∀ y, IsBQPSubproblemOpt Q g yTilde (β ^ n * ρ₀) A b yTilde y → y = yStar :=
    fun y hy ↦ (eq_binary_of_isBQPSubproblemOpt_large_penalty hQ hyStar_bin hyStar_feas
      hbasin hδ hρn hy).1
  obtain ⟨yOpt, hyOpt⟩ := exists_isBQPSubproblemOpt Q g yTilde (β ^ n * ρ₀) A b yTilde
    ⟨yStar, hyStar_feas⟩
  have hyStar_opt : IsBQPSubproblemOpt Q g yTilde (β ^ n * ρ₀) A b yTilde yStar :=
    hunique yOpt hyOpt ▸ hyOpt
  have hpen0 : complPenalty yStar = 0 :=
    (complPenalty_eq_zero_iff_isBinaryVec (isUnitBoxVec_of_isBinaryVec hyStar_bin)).mpr hyStar_bin
  refine ⟨hyStar_opt, hunique, hpen0, ?_⟩
  rw [hpen0, abs_zero]
  exact hε.le

end MeritAndConvergence

end Papers.arxiv_2211_06135
