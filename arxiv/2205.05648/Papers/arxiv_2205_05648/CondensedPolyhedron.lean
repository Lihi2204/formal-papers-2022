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

public import Papers.arxiv_2205_05648.NominalStability

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Optimal MPC Existence/Uniqueness, Non-Polyhedrality of $\mathcal{O}_\infty$, and Fixed-$v$ QP

This module formalizes three structural results complementing Section II of Jordan Leung, Frank
Permenter, and Ilya V. Kolmanovsky,
*A Computationally Governed Log-domain Interior-point Method for Model Predictive Control*
(`arXiv:2205.05648`):

1. **Existence and uniqueness of the optimal MPC control sequence $\mu^*(x, v)$ on $\Gamma_N$**:
   - `exists_isMPCOptimal_of_mem_feasibleParamSet`: attainment of `mpcOptimalValue` on $\Gamma_N$
     via closedness of the feasible set, $R \succ 0$ sublevel coercivity, and `IsCompact`.
   - `unique_isMPCOptimal`: uniqueness of $\mu^*(x, v)$ via strict convexity of the condensed QP
     objective (`mpcCost_eq_condensed_quad` and `posDef_condensedHessian`).
   - `stabilityOfMPC_unconditional`: instantiation of `stabilityOfMPC` (`NominalStability.lean`)
     via `Classical.choose` without passing `(μStar, hμStar)` as hypotheses.
2. **Counterexample to global polyhedrality of $\mathcal{O}_\infty$ on $\mathbb{R}^{n + n_v}$**:
   - `maxAdmissibleSet_not_polyhedral`: explicit $2 \times 2$ diagonal tracking system
     satisfying Assumptions 1–3 and `Matrix.IsStabilizingDARE` whose maximal constraint
     admissible set $\mathcal{O}_\infty \subseteq \mathbb{R}^2 \times \mathbb{R}^1$ admits no
     finite linear inequality representation $M_x x + M_v v + b \ge 0$.
3. **Sharp repair: finite determination of $\mathcal{O}_\infty(v)$ and condensed QP constraints**:
   - `exists_kStar_maxAdmissibleSetSlice`: for fixed $v \in \mathrm{Int}\,\mathcal{V}$,
     $\mathcal{O}_\infty(v)$ is finitely determined at some horizon $k^* \in \mathbb{N}$ via
     Kalman unobservable/orthogonal decomposition, Cayley–Hamilton truncation, and Schur decay.
   - `exists_kStar_maxAdmissibleSet_on_compact`: uniform finite determination horizon $k^*$ across
     any compact subset $K_V \subseteq \mathrm{Int}\,\mathcal{V}$.
   - `exists_condensedConstraints_of_mem_interior`: existence of finite condensed QP constraint
     matrices $(M, L, b)$ representing `IsMPCFeasible` for any $v \in \mathrm{Int}\,\mathcal{V}$.
   - `exists_condensedConstraints_on_segment`: uniform condensed QP constraint matrices
     $(M, L_x, L_v, b)$ across any line segment $[v_0, r] \subseteq \mathrm{Int}\,\mathcal{V}$.

## Main declarations

- `Papers.arxiv_2205_05648.exists_isMPCOptimal_of_mem_feasibleParamSet`,
  `Papers.arxiv_2205_05648.unique_isMPCOptimal`,
  `Papers.arxiv_2205_05648.mpcOptimalControl`,
  `Papers.arxiv_2205_05648.mpcFeedbackLaw`,
  `Papers.arxiv_2205_05648.stabilityOfMPC_unconditional`.
- `Papers.arxiv_2205_05648.maxAdmissibleSet_not_polyhedral`.
- `Papers.arxiv_2205_05648.exists_kStar_maxAdmissibleSetSlice`,
  `Papers.arxiv_2205_05648.exists_kStar_maxAdmissibleSet_on_compact`,
  `Papers.arxiv_2205_05648.exists_condensedConstraints_of_mem_interior`,
  `Papers.arxiv_2205_05648.exists_condensedConstraints_on_segment`.

## Source correspondence

Compiled TeX `main.tex` (`arXiv:2205.05648`):
- `\label{eq:LMPC_OCP}` (lines 154–162), `\label{eq:Condensed_LMPC_OCP}` (lines 183–198),
  `\label{eq:MPC_Feedback_Law}` (lines 200–204), `\label{thm:stabilityOfMPC}` (lines 206–212).

## Formalization Notes

See `Papers/arxiv_2205_05648/README.md` (`## Formalization Notes`) for global polyhedrality of
$\mathcal{O}_\infty$ on $\mathbb{R}^{n + n_v}$ (line 183) vs. fixed-$v$ and compact-subset
polyhedrality in $\mathrm{Int}\,\mathcal{V}$.
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace Papers.arxiv_2205_05648

/-! ### 1. Existence and Uniqueness of Optimal MPC Control on $\Gamma_N$ -/

section OptimalMPCExistenceUniqueness

variable {ιx ιu ιy ιz ιv ιc : Type*}

private lemma continuous_mulVec_comp {α β γ : Type*} [Fintype α] [TopologicalSpace β]
    (M : Matrix γ α ℝ) {f : β → (α → ℝ)} (hf : Continuous f) :
    Continuous (fun b ↦ M *ᵥ f b) :=
  continuous_pi_iff.mpr fun _ ↦ continuous_finsetSum _ fun j _ ↦
    continuous_const.mul ((continuous_apply j).comp hf)

private lemma continuous_quadForm {α β : Type*} [Fintype α] [TopologicalSpace β]
    (M : Matrix α α ℝ) {f : β → (α → ℝ)} (hf : Continuous f) :
    Continuous (fun b ↦ f b ⬝ᵥ (M *ᵥ f b)) :=
  continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp hf).mul ((continuous_apply i).comp (continuous_mulVec_comp M hf))

private lemma mpcStateSeq_succ_nat [Fintype ιx] [Fintype ιu]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (x : ιx → ℝ)
    {N : ℕ} (μ : Fin N → (ιu → ℝ)) (k : ℕ) :
    mpcStateSeq A B x μ (k + 1) =
      A *ᵥ mpcStateSeq A B x μ k + B *ᵥ (if hk : k < N then μ ⟨k, hk⟩ else 0) :=
  Matrix.controlTrajectory_succ A B x _ k

private lemma continuous_mpcStateSeq [Fintype ιx] [Fintype ιu]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (x : ιx → ℝ) (N k : ℕ) :
    Continuous (fun μ : Fin N → (ιu → ℝ) ↦ mpcStateSeq A B x μ k) := by
  induction k with
  | zero => simpa only [mpcStateSeq_zero] using continuous_const
  | succ k ih =>
    simp only [mpcStateSeq_succ_nat]
    refine (continuous_mulVec_comp A ih).add ?_
    by_cases hk : k < N
    · simp only [hk, dite_true]
      exact continuous_mulVec_comp B (continuous_apply (⟨k, hk⟩ : Fin N))
    · simp only [hk, dite_false]; exact continuous_const

private lemma mpcCost_eq [Fintype ιx] [Fintype ιu] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (Q : Matrix ιx ιx ℝ) (R : Matrix ιu ιu ℝ) (P : Matrix ιx ιx ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (x : ιx → ℝ) (v : ιv → ℝ)
    {N : ℕ} (μ : Fin N → (ιu → ℝ)) :
    mpcCost A B Q R P Gx Gu x v μ =
      ((mpcStateSeq A B x μ N - eqState Gx v) ⬝ᵥ
          (P *ᵥ (mpcStateSeq A B x μ N - eqState Gx v))) +
        ∑ j : Fin N,
          (((mpcStateSeq A B x μ j.val - eqState Gx v) ⬝ᵥ
              (Q *ᵥ (mpcStateSeq A B x μ j.val - eqState Gx v))) +
            ((μ j - eqControl Gu v) ⬝ᵥ (R *ᵥ (μ j - eqControl Gu v)))) := rfl

private lemma continuous_mpcCost [Fintype ιx] [Fintype ιu] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (Q : Matrix ιx ιx ℝ) (R : Matrix ιu ιu ℝ) (P : Matrix ιx ιx ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (x : ιx → ℝ) (v : ιv → ℝ) (N : ℕ) :
    Continuous (fun μ : Fin N → (ιu → ℝ) ↦ mpcCost A B Q R P Gx Gu x v μ) := by
  simp only [mpcCost_eq]
  exact (continuous_quadForm P ((continuous_mpcStateSeq A B x N N).sub continuous_const)).add
    (continuous_finsetSum _ fun i _ ↦
      (continuous_quadForm Q ((continuous_mpcStateSeq A B x N i.val).sub continuous_const)).add
        (continuous_quadForm R ((continuous_apply i).sub continuous_const)))

private lemma mem_maxAdmissibleSet_pair_iff [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [Fintype ιy] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (K : Matrix ιu ιx ℝ)
    (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ) (x : ιx → ℝ) (v : ιv → ℝ) :
    (x, v) ∈ maxAdmissibleSet A B C D Gx Gu K Y h ↔
      ∀ k : ℕ, constrainedOutput C D (lqrTraj A B Gx K x v k)
        (lqrTrackingFeedback Gx Gu K (lqrTraj A B Gx K x v k) v) ∈
        constraintSet Y h := Iff.rfl

private lemma isMPCFeasible_local_iff [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [Fintype ιy] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (K : Matrix ιu ιx ℝ)
    (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ) (N : ℕ) (x : ιx → ℝ) (v : ιv → ℝ)
    (μ : Fin N → (ιu → ℝ)) :
    IsMPCFeasible A B C D Gx Gu K Y h N x v μ ↔
      (∀ i : Fin N, constrainedOutput C D (mpcStateSeq A B x μ i.val) (μ i) ∈ constraintSet Y h) ∧
      (mpcStateSeq A B x μ N, v) ∈ maxAdmissibleSet A B C D Gx Gu K Y h := Iff.rfl

private lemma isClosed_isMPCFeasible [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [Fintype ιy] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (K : Matrix ιu ιx ℝ)
    (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ) (N : ℕ) (x : ιx → ℝ) (v : ιv → ℝ) :
    IsClosed { μ : Fin N → (ιu → ℝ) | IsMPCFeasible A B C D Gx Gu K Y h N x v μ } := by
  have hSetEq : { μ : Fin N → (ιu → ℝ) | IsMPCFeasible A B C D Gx Gu K Y h N x v μ } =
      (⋂ i : Fin N, { μ : Fin N → (ιu → ℝ) |
        constrainedOutput C D (mpcStateSeq A B x μ i.val) (μ i) ∈ constraintSet Y h }) ∩
      (⋂ k : ℕ, { μ : Fin N → (ιu → ℝ) |
        constrainedOutput C D (lqrTraj A B Gx K (mpcStateSeq A B x μ N) v k)
          (lqrTrackingFeedback Gx Gu K (lqrTraj A B Gx K (mpcStateSeq A B x μ N) v k) v) ∈
          constraintSet Y h }) := by
    ext μ
    simp only [isMPCFeasible_local_iff, mem_maxAdmissibleSet_pair_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hSetEq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ ?_) (isClosed_iInter fun k ↦ ?_)
  · exact (isClosed_constraintSet Y h).preimage
      ((continuous_mulVec_comp C (continuous_mpcStateSeq A B x N i.val)).add
        (continuous_mulVec_comp D (continuous_apply i)))
  · have hTraj : Continuous (fun μ : Fin N → (ιu → ℝ) ↦
        lqrTraj A B Gx K (mpcStateSeq A B x μ N) v k) :=
      continuous_const.add (continuous_mulVec_comp ((A - B * K) ^ k)
        ((continuous_mpcStateSeq A B x N N).sub continuous_const))
    exact (isClosed_constraintSet Y h).preimage ((continuous_mulVec_comp C hTraj).add
      (continuous_mulVec_comp D (continuous_const.sub
        (continuous_mulVec_comp K (hTraj.sub continuous_const)))))

private lemma stage_control_quad_le_mpcCost [Fintype ιx] [Fintype ιu] [Fintype ιv]
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : P.PosSemidef)
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ)
    (x : ιx → ℝ) (v : ιv → ℝ) {N : ℕ} (μ : Fin N → (ιu → ℝ)) (i : Fin N) :
    (μ i - eqControl Gu v) ⬝ᵥ (R *ᵥ (μ i - eqControl Gu v)) ≤
      mpcCost A B Q R P Gx Gu x v μ := by
  rw [mpcCost_eq]
  have hP0 : 0 ≤ (mpcStateSeq A B x μ N - eqState Gx v) ⬝ᵥ
      (P *ᵥ (mpcStateSeq A B x μ N - eqState Gx v)) := by
    simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg _
  have hQ0 : 0 ≤ (mpcStateSeq A B x μ i.val - eqState Gx v) ⬝ᵥ
      (Q *ᵥ (mpcStateSeq A B x μ i.val - eqState Gx v)) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg _
  have hSum := Finset.single_le_sum
    (f := fun j : Fin N ↦
      ((mpcStateSeq A B x μ j.val - eqState Gx v) ⬝ᵥ
          (Q *ᵥ (mpcStateSeq A B x μ j.val - eqState Gx v))) +
        ((μ j - eqControl Gu v) ⬝ᵥ (R *ᵥ (μ j - eqControl Gu v))))
    (fun j _ ↦ add_nonneg
      (by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg _)
      (by simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg _))
    (Finset.mem_univ i)
  linarith

/-- **Existence of an optimal MPC control sequence on $\Gamma_N$**:
whenever $Q \succeq 0$, $R \succ 0$, $P \succeq 0$, and $(x, v) \in \Gamma_N$, there exists a
feasible control sequence $\mu^*$ attaining `mpcOptimalValue`. -/
theorem exists_isMPCOptimal_of_mem_feasibleParamSet
    [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιy] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef)
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {K : Matrix ιu ιx ℝ}
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ} {N : ℕ} {x : ιx → ℝ} {v : ιv → ℝ}
    (hx : (x, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N) :
    ∃ μStar : Fin N → (ιu → ℝ), IsMPCOptimal A B C D Q R P Gx Gu K Y h N x v μStar := by
  obtain ⟨μ₀, hFeas₀⟩ := hx
  obtain ⟨cR, hcRPos, hRlb⟩ := exists_pos_lower_bound_of_posDef hR
  set c₀ : ℝ := mpcCost A B Q R P Gx Gu x v μ₀
  set S : Set (Fin N → (ιu → ℝ)) :=
    { μ | IsMPCFeasible A B C D Gx Gu K Y h N x v μ } ∩
      { μ | mpcCost A B Q R P Gx Gu x v μ ≤ c₀ }
  have hContCost := continuous_mpcCost A B Q R P Gx Gu x v N
  have hSClosed : IsClosed S :=
    (isClosed_isMPCFeasible A B C D Gx Gu K Y h N x v).inter
      (isClosed_le hContCost continuous_const)
  have hSBounded : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (fun _ : Fin N ↦ eqControl Gu v)]
    refine ⟨Real.sqrt (c₀ / cR), fun μ hμ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm,
      pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg (c₀ / cR))]
    intro i; rw [Pi.sub_apply]
    refine Real.le_sqrt_of_sq_le ((le_div_iff₀' hcRPos).mpr ?_)
    have h1 := hRlb (μ i - eqControl Gu v)
    have h2 := stage_control_quad_le_mpcCost hQ hR.posSemidef hP A B Gx Gu x v μ i
    have h3 : mpcCost A B Q R P Gx Gu x v μ ≤ c₀ := hμ.2
    linarith
  have hSCompact : IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hSClosed, hSBounded⟩
  have hInit : μ₀ ∈ S := ⟨hFeas₀, show mpcCost A B Q R P Gx Gu x v μ₀ ≤ c₀ from le_rfl⟩
  obtain ⟨μStar, hμStarMem, hμStarMin⟩ :=
    hSCompact.exists_isMinOn ⟨μ₀, hInit⟩ hContCost.continuousOn
  refine ⟨μStar, hμStarMem.1, le_antisymm
    (le_csInf ⟨mpcCost A B Q R P Gx Gu x v μStar, μStar, hμStarMem.1, rfl⟩ ?_)
    (mpcOptimalValue_le_mpcCost hQ hR.posSemidef hP Gx Gu K Y h hμStarMem.1)⟩
  rintro val ⟨μ, hμFeas, rfl⟩
  by_cases hLe : mpcCost A B Q R P Gx Gu x v μ ≤ c₀
  · exact hμStarMin ⟨hμFeas, hLe⟩
  · exact le_trans hμStarMem.2 (le_of_not_ge hLe)

private lemma mpcStateSeq_midpoint [Fintype ιx] [Fintype ιu]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (x : ιx → ℝ)
    {N : ℕ} (μ₁ μ₂ : Fin N → (ιu → ℝ)) (k : ℕ) :
    mpcStateSeq A B x ((1 / 2 : ℝ) • μ₁ + (1 / 2 : ℝ) • μ₂) k =
      (1 / 2 : ℝ) • mpcStateSeq A B x μ₁ k + (1 / 2 : ℝ) • mpcStateSeq A B x μ₂ k := by
  induction k with
  | zero => ext i; simp [mpcStateSeq_zero]; ring
  | succ k ih =>
    simp only [mpcStateSeq_succ_nat] at ih ⊢
    rw [ih, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    by_cases hk : k < N
    · ext i
      simp only [hk, dite_true, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_add,
        Matrix.mulVec_smul, smul_eq_mul]
      ring
    · simp only [hk, dite_false, Matrix.mulVec_zero, add_zero]

private lemma isMPCFeasible_midpoint [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [Fintype ιy] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {K : Matrix ιu ιx ℝ}
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ} {N : ℕ} {x : ιx → ℝ} {v : ιv → ℝ}
    {μ₁ μ₂ : Fin N → (ιu → ℝ)}
    (h₁ : IsMPCFeasible A B C D Gx Gu K Y h N x v μ₁)
    (h₂ : IsMPCFeasible A B C D Gx Gu K Y h N x v μ₂) :
    IsMPCFeasible A B C D Gx Gu K Y h N x v ((1 / 2 : ℝ) • μ₁ + (1 / 2 : ℝ) • μ₂) := by
  set μMid : Fin N → (ιu → ℝ) := (1 / 2 : ℝ) • μ₁ + (1 / 2 : ℝ) • μ₂
  have hConv := convex_constraintSet Y h
  have hHalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hSum : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
  have hDiffHalf : ∀ u₁ u₂ : ιx → ℝ,
      (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ - eqState Gx v =
        (1 / 2 : ℝ) • (u₁ - eqState Gx v) + (1 / 2 : ℝ) • (u₂ - eqState Gx v) := fun u₁ u₂ ↦ by
    ext j; simp; ring
  refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
  · have hEq : constrainedOutput C D (mpcStateSeq A B x μMid i.val) (μMid i) =
        (1 / 2 : ℝ) • constrainedOutput C D (mpcStateSeq A B x μ₁ i.val) (μ₁ i) +
        (1 / 2 : ℝ) • constrainedOutput C D (mpcStateSeq A B x μ₂ i.val) (μ₂ i) := by
      simp only [constrainedOutput_def, mpcStateSeq_midpoint, μMid, Pi.add_apply, Pi.smul_apply,
        Matrix.mulVec_add, Matrix.mulVec_smul]
      ext j; simp; ring
    exact hEq ▸ hConv (h₁.1 i) (h₂.1 i) hHalf hHalf hSum
  · have hTraj : lqrTraj A B Gx K (mpcStateSeq A B x μMid N) v k =
        (1 / 2 : ℝ) • lqrTraj A B Gx K (mpcStateSeq A B x μ₁ N) v k +
        (1 / 2 : ℝ) • lqrTraj A B Gx K (mpcStateSeq A B x μ₂ N) v k := by
      simp only [lqrTraj_def]
      rw [mpcStateSeq_midpoint, hDiffHalf, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul]
      ext j; simp; ring
    have hOut : constrainedOutput C D (lqrTraj A B Gx K (mpcStateSeq A B x μMid N) v k)
        (lqrTrackingFeedback Gx Gu K (lqrTraj A B Gx K (mpcStateSeq A B x μMid N) v k) v) =
        (1 / 2 : ℝ) • constrainedOutput C D (lqrTraj A B Gx K (mpcStateSeq A B x μ₁ N) v k)
          (lqrTrackingFeedback Gx Gu K (lqrTraj A B Gx K (mpcStateSeq A B x μ₁ N) v k) v) +
        (1 / 2 : ℝ) • constrainedOutput C D (lqrTraj A B Gx K (mpcStateSeq A B x μ₂ N) v k)
          (lqrTrackingFeedback Gx Gu K (lqrTraj A B Gx K (mpcStateSeq A B x μ₂ N) v k) v) := by
      simp only [constrainedOutput_def, lqrTrackingFeedback_def, hTraj, hDiffHalf,
        Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_sub]
      ext j; simp; ring
    exact hOut ▸ hConv (h₁.2 k) (h₂.2 k) hHalf hHalf hSum

/-- **Uniqueness of the optimal MPC control sequence on $\Gamma_N$**:
whenever $Q \succeq 0$, $R \succ 0$, and $P \succeq 0$, the optimal control sequence $\mu^*(x, v)$
is unique. -/
theorem unique_isMPCOptimal
    [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιy] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef)
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {K : Matrix ιu ιx ℝ}
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ} {N : ℕ} {x : ιx → ℝ} {v : ιv → ℝ}
    {μ₁ μ₂ : Fin N → (ιu → ℝ)}
    (hOpt₁ : IsMPCOptimal A B C D Q R P Gx Gu K Y h N x v μ₁)
    (hOpt₂ : IsMPCOptimal A B C D Q R P Gx Gu K Y h N x v μ₂) :
    μ₁ = μ₂ := by
  by_contra hNe
  set μMid : Fin N → (ιu → ℝ) := (1 / 2 : ℝ) • μ₁ + (1 / 2 : ℝ) • μ₂
  have hMidGe := mpcOptimalValue_le_mpcCost hQ hR.posSemidef hP Gx Gu K Y h
    (isMPCFeasible_midpoint hOpt₁.1 hOpt₂.1)
  set H := condensedHessian A B Q R P N
  set W := condensedCrossMatrix A B Q R P Gx Gu N
  set θ : ιx ⊕ ιv → ℝ := Sum.elim x v
  set u₁ : Fin N × ιu → ℝ := fun p ↦ μ₁ p.1 p.2
  set u₂ : Fin N × ιu → ℝ := fun p ↦ μ₂ p.1 p.2
  set uMid : Fin N × ιu → ℝ := fun p ↦ μMid p.1 p.2
  have hUMid : uMid = (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ := by ext p; simp [uMid, μMid, u₁, u₂]
  have hQ₁ := mpcCost_eq_condensed_quad A B hQ hR hP Gx Gu N x v μ₁
  have hQ₂ := mpcCost_eq_condensed_quad A B hQ hR hP Gx Gu N x v μ₂
  have hQMid := mpcCost_eq_condensed_quad A B hQ hR hP Gx Gu N x v μMid
  dsimp only at hQ₁ hQ₂ hQMid
  have hHPos := posDef_condensedHessian A B hQ hR hP N
  have hDiffNe : u₁ - u₂ ≠ 0 := fun h0 ↦ hNe <| by
    ext i a; exact sub_eq_zero.mp (congrFun h0 (i, a))
  have hQuadPos : 0 < (u₁ - u₂) ⬝ᵥ (H *ᵥ (u₁ - u₂)) := by
    simpa only [star_trivial] using hHPos.dotProduct_mulVec_pos hDiffNe
  have hComm := hHPos.isHermitian.isSymm.dotProduct_mulVec_comm (x := u₂) (y := u₁)
  have hPar : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (u₁ ⬝ᵥ (H *ᵥ u₁))) +
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (u₂ ⬝ᵥ (H *ᵥ u₂))) -
      (1 / 2 : ℝ) * (uMid ⬝ᵥ (H *ᵥ uMid)) =
      (1 / 8 : ℝ) * ((u₁ - u₂) ⬝ᵥ (H *ᵥ (u₁ - u₂))) := by
    rw [hUMid, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, add_dotProduct,
      dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hComm]
    ring
  have hLin : uMid ⬝ᵥ (W *ᵥ θ) =
      (1 / 2 : ℝ) * (u₁ ⬝ᵥ (W *ᵥ θ)) + (1 / 2 : ℝ) * (u₂ ⬝ᵥ (W *ᵥ θ)) := by
    rw [hUMid, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hStrict : mpcCost A B Q R P Gx Gu x v μMid <
      (1 / 2 : ℝ) * mpcCost A B Q R P Gx Gu x v μ₁ +
        (1 / 2 : ℝ) * mpcCost A B Q R P Gx Gu x v μ₂ := by linarith
  rw [hOpt₁.2, hOpt₂.2] at hStrict
  linarith

/-- Noncomputable optimal MPC control sequence selector $\mu^*(x, v)$ on $\Gamma_N$. -/
noncomputable def mpcOptimalControl [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [Fintype ιy] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ)
    (Q : Matrix ιx ιx ℝ) (R : Matrix ιu ιu ℝ) (P : Matrix ιx ιx ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (K : Matrix ιu ιx ℝ)
    (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ) (N : ℕ) (x : ιx → ℝ) (v : ιv → ℝ) :
    Fin N → (ιu → ℝ) :=
  @dite _ ((x, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N ∧
      Q.PosSemidef ∧ R.PosDef ∧ P.PosSemidef)
    (Classical.propDecidable _)
    (fun hCond ↦ Classical.choose
      (exists_isMPCOptimal_of_mem_feasibleParamSet hCond.2.1 hCond.2.2.1 hCond.2.2.2 hCond.1))
    (fun _ ↦ 0)

/-- On $\Gamma_N$ with $Q \succeq 0$, $R \succ 0$, and $P \succeq 0$, `mpcOptimalControl` attains
`IsMPCOptimal`. -/
theorem isMPCOptimal_mpcOptimalControl
    [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιy] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef)
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {K : Matrix ιu ιx ℝ}
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ} {N : ℕ} {x : ιx → ℝ} {v : ιv → ℝ}
    (hx : (x, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N) :
    IsMPCOptimal A B C D Q R P Gx Gu K Y h N x v
      (mpcOptimalControl A B C D Q R P Gx Gu K Y h N x v) := by
  have hCond : (x, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N ∧
      Q.PosSemidef ∧ R.PosDef ∧ P.PosSemidef := ⟨hx, hQ, hR, hP⟩
  rw [mpcOptimalControl, dite_eq_left hCond]
  exact Classical.choose_spec
    (exists_isMPCOptimal_of_mem_feasibleParamSet hCond.2.1 hCond.2.2.1 hCond.2.2.2 hCond.1)

/-- Optimal MPC state-feedback policy $u^*(x, v) = \Xi \mu^*(x, v)$. -/
noncomputable def mpcFeedbackLaw [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιy] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ)
    (Q : Matrix ιx ιx ℝ) (R : Matrix ιu ιu ℝ) (P : Matrix ιx ιx ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (K : Matrix ιu ιx ℝ)
    (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ) (N : ℕ) [NeZero N] (x : ιx → ℝ) (v : ιv → ℝ) :
    ιu → ℝ :=
  firstControlSelector N *ᵥ
    (fun p : Fin N × ιu ↦ mpcOptimalControl A B C D Q R P Gx Gu K Y h N x v p.1 p.2)

/-- Pointwise evaluation of `mpcFeedbackLaw`. -/
@[simp, grind =]
lemma mpcFeedbackLaw_apply [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιy] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ)
    (Q : Matrix ιx ιx ℝ) (R : Matrix ιu ιu ℝ) (P : Matrix ιx ιx ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (K : Matrix ιu ιx ℝ)
    (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ) (N : ℕ) [NeZero N] (x : ιx → ℝ) (v : ιv → ℝ) :
    mpcFeedbackLaw A B C D Q R P Gx Gu K Y h N x v =
      mpcOptimalControl A B C D Q R P Gx Gu K Y h N x v 0 :=
  firstControlSelector_mulVec N _

/-- **Unconditional Theorem 1**: instantiating `stabilityOfMPC` with
`mpcOptimalControl` yields recursive feasibility, pointwise output constraint satisfaction,
asymptotic convergence $\lim_{k \to \infty} x_k = \bar{x}_v$, and asymptotic stability of
$\bar{x}_v$ without passing `(μStar, hμStar)` as hypotheses. -/
theorem stabilityOfMPC_unconditional [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιy] [Fintype ιv] [DecidableEq ιv] [Finite ιc]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {E : Matrix ιv ιx ℝ} {F : Matrix ιv ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {Gz : Matrix ιv ιv ℝ}
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ}
    (hAss1 : IsAssumption1 A B Y h) (hEq : IsEquilibriumBasis A B E F Gx Gu Gz)
    (hAss2 : IsAssumption2 Gz) {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hAss3 : IsAssumption3 Q R) (hP : P.PosDef) (hdare : Matrix.IsStabilizingDARE A B Q R P)
    {N : ℕ} [NeZero N] :
    let K := Matrix.lqrGain A B R P
    let uStar : (ιx → ℝ) → (ιv → ℝ) → (ιu → ℝ) :=
      mpcFeedbackLaw A B C D Q R P Gx Gu K Y h N
    (∀ x₀ v, (x₀, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N →
      (∀ k : ℕ, (closedLoopTrajectory A B uStar x₀ v k, v) ∈
        feasibleParamSet A B C D Gx Gu K Y h N) ∧
      (∀ k : ℕ, constrainedOutput C D (closedLoopTrajectory A B uStar x₀ v k)
        (uStar (closedLoopTrajectory A B uStar x₀ v k) v) ∈ constraintSet Y h) ∧
      Tendsto (closedLoopTrajectory A B uStar x₀ v) atTop (𝓝 (eqState Gx v))) ∧
    (∀ v, v ∈ interior (admissibleRefSet C D Gx Gu Y h) →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x₀ : ιx → ℝ, ‖x₀ - eqState Gx v‖ < δ →
        (x₀, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N ∧
        (∀ k : ℕ, ‖closedLoopTrajectory A B uStar x₀ v k - eqState Gx v‖ < ε) ∧
        Tendsto (closedLoopTrajectory A B uStar x₀ v) atTop (𝓝 (eqState Gx v))) :=
  stabilityOfMPC hAss1 hEq hAss2 hAss3 hP hdare
    (μStar := mpcOptimalControl A B C D Q R P Gx Gu (Matrix.lqrGain A B R P) Y h N)
    (fun _ _ hx ↦ isMPCOptimal_mpcOptimalControl hAss3.1.posSemidef hAss3.2 hP.posSemidef hx)

end OptimalMPCExistenceUniqueness

/-! ### 2. Counterexample to Global Polyhedrality of $\mathcal{O}_\infty$ on $\mathbb{R}^{n+n_v}$ -/

section GlobalNonPolyhedralityCounterexample

private noncomputable abbrev ceA : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 0; 0, 1 / 3]
private noncomputable abbrev ceB : Matrix (Fin 2) (Fin 1) ℝ := !![(1 : ℝ); 0]
private noncomputable abbrev ceC : Matrix (Fin 1) (Fin 2) ℝ := !![(1 : ℝ), 1]
private noncomputable abbrev ceGx : Matrix (Fin 2) (Fin 1) ℝ := !![(2 : ℝ); 0]
private noncomputable abbrev ceGu : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ)]
private noncomputable abbrev ceGz : Matrix (Fin 1) (Fin 1) ℝ := !![(2 : ℝ)]
private noncomputable abbrev ceY : Matrix (Fin 2) (Fin 1) ℝ := !![(1 : ℝ); -1]
private noncomputable abbrev ceH : Fin 2 → ℝ := ![1, 1]
private noncomputable abbrev ceQ : Matrix (Fin 2) (Fin 2) ℝ := !![(7 / 4 : ℝ), 0; 0, 1]
private noncomputable abbrev ceR : Matrix (Fin 1) (Fin 1) ℝ := !![(2 : ℝ)]
private noncomputable abbrev ceP : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 0; 0, 9 / 8]
private noncomputable abbrev ceK : Matrix (Fin 1) (Fin 2) ℝ := !![(1 / 4 : ℝ), 0]
private noncomputable abbrev ceAcl : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 4 : ℝ), 0; 0, 1 / 3]

private lemma ceAcl_pow (k : ℕ) :
    ceAcl ^ k = !![(1 / 4 : ℝ) ^ k, 0; 0, (1 / 3 : ℝ) ^ k] := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

private lemma ce_posDef_diag2 {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) :
    (!![d₀, 0; 0, d₁] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> rfl)) ?_
  intro x hx
  have hNe : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra hBoth; push Not at hBoth; exact hx (by ext i; fin_cases i <;> tauto)
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rcases hNe with h0 | h1
  · nlinarith [mul_self_pos.mpr h0, sq_nonneg (x 1)]
  · nlinarith [mul_self_pos.mpr h1, sq_nonneg (x 0)]

private lemma ce_system_assumptions :
    IsAssumption1 ceA ceB ceY ceH ∧ IsEquilibriumBasis ceA ceB ceC 0 ceGx ceGu ceGz ∧
    IsAssumption2 ceGz ∧ IsAssumption3 ceQ ceR ∧ ceP.PosDef ∧
    Matrix.IsStabilizingDARE ceA ceB ceQ ceR ceP ∧ Matrix.lqrGain ceA ceB ceR ceP = ceK ∧
    ceA - ceB * Matrix.lqrGain ceA ceB ceR ceP = ceAcl := by
  have hSubAcl : ceA - ceB * ceK = ceAcl := by
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hSchur : ceAcl.IsSchurStable := by
    rw [Matrix.isSchurStable_iff]
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [ceAcl_pow, Matrix.zero_apply, Matrix.of_apply]
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hYEq : constraintSet ceY ceH =
      Set.Icc (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ 1) := by
    ext y; rw [mem_constraintSet_iff]; simp only [Set.mem_Icc, Pi.le_def]
    constructor
    · intro hy
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i; change -1 ≤ y 0; have h1 := hy 1
        simp [Matrix.mulVec, dotProduct] at h1; linarith
      · fin_cases i; change y 0 ≤ 1; have h0 := hy 0
        simp [Matrix.mulVec, dotProduct] at h0; linarith
    · rintro ⟨hLo, hHi⟩ i
      have hy0 := hLo 0; have hy1 := hHi 0
      fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> linarith
  have hZeroInt : (0 : Fin 1 → ℝ) ∈ interior (constraintSet ceY ceH) := by
    have hPi : constraintSet ceY ceH =
        Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1 := by
      rw [hYEq]; ext y; simp [Set.mem_Icc, Pi.le_def]
    rw [hPi, interior_pi_set Set.finite_univ]
    simp only [Set.mem_pi, Set.mem_univ, interior_Icc, Set.mem_Ioo, forall_true_left]
    intro i; fin_cases i; norm_num
  have hEqBasis : IsEquilibriumBasis ceA ceB ceC 0 ceGx ceGu ceGz := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hGzUnit : IsUnit ceGz := ⟨⟨ceGz, !![(1 / 2 : ℝ)],
    by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply],
    by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]⟩, rfl⟩
  have hRPos : ceR.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i; fin_cases j; rfl)) ?_
    intro u hu
    have hu0 : u 0 ≠ 0 := fun h0 ↦ hu (by ext i; fin_cases i; exact h0)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero]
    nlinarith [mul_self_pos.mpr hu0]
  have hHess : Matrix.lqrControlHessian ceB ceR ceP = !![(4 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j
    rw [Matrix.lqrControlHessian_def]; simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hInv : (!![(4 : ℝ)])⁻¹ = !![(1 / 4 : ℝ)] :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply])
  have hGain : Matrix.lqrGain ceA ceB ceR ceP = ceK := by
    ext i j; fin_cases i; fin_cases j <;>
      rw [Matrix.lqrGain_def] <;> simp [hHess, hInv, Matrix.mul_apply, Fin.sum_univ_two]
  have hRiccati : Matrix.riccatiStep ceA ceB ceQ ceR ceP = ceP := by
    ext i j; fin_cases i <;> fin_cases j <;>
      rw [Matrix.riccatiStep_def] <;> simp [hHess, hInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hQPos := ce_posDef_diag2 (d₀ := 7 / 4) (d₁ := 1) (by norm_num) (by norm_num)
  have hPPos := ce_posDef_diag2 (d₀ := 2) (d₁ := 9 / 8) (by norm_num) (by norm_num)
  have hDARE : Matrix.IsStabilizingDARE ceA ceB ceQ ceR ceP := by
    rw [Matrix.isStabilizingDARE_iff, hGain, hSubAcl]
    exact ⟨hPPos.posSemidef, hRiccati, hSchur⟩
  have hAclGain : ceA - ceB * Matrix.lqrGain ceA ceB ceR ceP = ceAcl := by rw [hGain, hSubAcl]
  exact ⟨⟨⟨ceK, by rwa [hSubAcl]⟩, hYEq ▸ isCompact_Icc, hZeroInt⟩, hEqBasis, hGzUnit,
    ⟨hQPos, hRPos⟩, hPPos, hDARE, hGain, hAclGain⟩

private lemma ce_mem_maxAdmissibleSet_iff (x : Fin 2 → ℝ) (v : Fin 1 → ℝ) :
    (x, v) ∈ maxAdmissibleSet ceA ceB ceC 0 ceGx ceGu ceK ceY ceH ↔
      ∀ k : ℕ,
        -1 ≤ 2 * v 0 + (1 / 4 : ℝ) ^ k * (x 0 - 2 * v 0) + (1 / 3 : ℝ) ^ k * x 1 ∧
        2 * v 0 + (1 / 4 : ℝ) ^ k * (x 0 - 2 * v 0) + (1 / 3 : ℝ) ^ k * x 1 ≤ 1 := by
  have hAcl : ceA - ceB * ceK = ceAcl := by
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  refine forall_congr' fun k ↦ ?_
  have hOut : constrainedOutput ceC (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (lqrTraj ceA ceB ceGx ceK x v k)
      (lqrTrackingFeedback ceGx ceGu ceK (lqrTraj ceA ceB ceGx ceK x v k) v) 0 =
      2 * v 0 + (1 / 4 : ℝ) ^ k * (x 0 - 2 * v 0) + (1 / 3 : ℝ) ^ k * x 1 := by
    rw [constrainedOutput_def, lqrTraj_def, hAcl, ceAcl_pow, eqState_def]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Pi.add_apply,
      Pi.sub_apply, Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [mem_constraintSet_iff]
  constructor
  · intro hk
    have h0 := hk 0; have h1 := hk 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    rw [hOut] at h0 h1; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hLo, hHi⟩ i
    fin_cases i
    · change (ceY *ᵥ _) 0 ≤ ceH 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_fin_one]
      rw [hOut]; linarith
    · change (ceY *ᵥ _) 1 ≤ ceH 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hOut]; linarith

private noncomputable def ceHfn (n k : ℕ) : ℝ :=
  (1 / 3 : ℝ) ^ k - (7 / 9 : ℝ) * (4 / 3 : ℝ) ^ n * (1 / 4 : ℝ) ^ k -
    (13 / 72 : ℝ) * (1 / 3 : ℝ) ^ n

private lemma ceHfn_self (n : ℕ) : ceHfn n n = (1 / 24 : ℝ) * (1 / 3 : ℝ) ^ n := by
  simp only [ceHfn]
  have hPow : (4 / 3 : ℝ) ^ n * (1 / 4 : ℝ) ^ n = (1 / 3 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  rw [mul_assoc, hPow]; ring

private lemma ceHfn_ne {n k : ℕ} (hne : k ≠ n) :
    ceHfn n k ≤ -(1 / 24 : ℝ) * (1 / 3 : ℝ) ^ n := by
  have hPowNonneg : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ n := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = k + (d + 1) := ⟨n - k - 1, by omega⟩
    have hCancel : (4 / 3 : ℝ) ^ k * (1 / 4 : ℝ) ^ k = (1 / 3 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    have hPow1 : (4 / 3 : ℝ) ^ (k + (d + 1)) * (1 / 4 : ℝ) ^ k =
        (4 / 3 : ℝ) ^ (d + 1) * (1 / 3 : ℝ) ^ k := by
      rw [pow_add]; calc
        (4 / 3 : ℝ) ^ k * (4 / 3 : ℝ) ^ (d + 1) * (1 / 4 : ℝ) ^ k
            = (4 / 3 : ℝ) ^ (d + 1) * ((4 / 3 : ℝ) ^ k * (1 / 4 : ℝ) ^ k) := by ring
        _ = (4 / 3 : ℝ) ^ (d + 1) * (1 / 3 : ℝ) ^ k := by rw [hCancel]
    have hGe43 : (4 / 3 : ℝ) ≤ (4 / 3 : ℝ) ^ (d + 1) := by
      have h1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      rw [pow_succ']; linarith
    have hPowK : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := by positivity
    have hLead : (1 / 3 : ℝ) ^ k - (7 / 9 : ℝ) * (4 / 3 : ℝ) ^ (k + (d + 1)) *
        (1 / 4 : ℝ) ^ k ≤ 0 := by rw [mul_assoc, hPow1]; nlinarith
    simp only [ceHfn]; nlinarith
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = n + (d + 1) := ⟨k - n - 1, by omega⟩
    have hPowK : (1 / 3 : ℝ) ^ (n + (d + 1)) = (1 / 3 : ℝ) ^ (d + 1) * (1 / 3 : ℝ) ^ n := by
      rw [pow_add]; ring
    have hCancel : (4 / 3 : ℝ) ^ n * (1 / 4 : ℝ) ^ n = (1 / 3 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    have hPowMix : (4 / 3 : ℝ) ^ n * (1 / 4 : ℝ) ^ (n + (d + 1)) =
        (1 / 3 : ℝ) ^ n * (1 / 4 : ℝ) ^ (d + 1) := by
      rw [pow_add]; calc
        (4 / 3 : ℝ) ^ n * ((1 / 4 : ℝ) ^ n * (1 / 4 : ℝ) ^ (d + 1))
            = ((4 / 3 : ℝ) ^ n * (1 / 4 : ℝ) ^ n) * (1 / 4 : ℝ) ^ (d + 1) := by ring
        _ = (1 / 3 : ℝ) ^ n * (1 / 4 : ℝ) ^ (d + 1) := by rw [hCancel]
    have hCoeff : (1 / 3 : ℝ) ^ (d + 1) - (7 / 9 : ℝ) * (1 / 4 : ℝ) ^ (d + 1) - 13 / 72 ≤
        -(1 / 24 : ℝ) := by
      rcases d with _ | d
      · norm_num
      · have h13 : (1 / 3 : ℝ) ^ (d + 2) ≤ 1 / 9 := by
          have h1 : (1 / 3 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          rw [show d + 2 = d + 1 + 1 by rfl, pow_succ, pow_succ]; linarith
        have h14 : (0 : ℝ) ≤ (7 / 9 : ℝ) * (1 / 4 : ℝ) ^ (d + 2) := by positivity
        linarith
    have hEq : ceHfn n (n + (d + 1)) =
        ((1 / 3 : ℝ) ^ (d + 1) - (7 / 9 : ℝ) * (1 / 4 : ℝ) ^ (d + 1) - 13 / 72) *
          (1 / 3 : ℝ) ^ n := by simp only [ceHfn, hPowK, mul_assoc, hPowMix]; ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_right hCoeff hPowNonneg

private lemma ceHfn_abs_le (n k : ℕ) : |ceHfn n k| ≤ 2 + (4 / 3 : ℝ) ^ n := by
  have h1 : |(1 / 3 : ℝ) ^ k| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : |(7 / 9 : ℝ) * (4 / 3 : ℝ) ^ n * (1 / 4 : ℝ) ^ k| ≤ (4 / 3 : ℝ) ^ n := by
    rw [abs_of_nonneg (by positivity)]
    have h14 : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h43 : (0 : ℝ) ≤ (4 / 3 : ℝ) ^ n := by positivity
    nlinarith
  have h3 : |(13 / 72 : ℝ) * (1 / 3 : ℝ) ^ n| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    have h13 : (1 / 3 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  calc
    |ceHfn n k| = |((1 / 3 : ℝ) ^ k - (7 / 9 : ℝ) * (4 / 3 : ℝ) ^ n * (1 / 4 : ℝ) ^ k) -
        (13 / 72 : ℝ) * (1 / 3 : ℝ) ^ n| := rfl
    _ ≤ |(1 / 3 : ℝ) ^ k - (7 / 9 : ℝ) * (4 / 3 : ℝ) ^ n * (1 / 4 : ℝ) ^ k| +
        |(13 / 72 : ℝ) * (1 / 3 : ℝ) ^ n| := abs_sub _ _
    _ ≤ (|(1 / 3 : ℝ) ^ k| + |(7 / 9 : ℝ) * (4 / 3 : ℝ) ^ n * (1 / 4 : ℝ) ^ k|) +
        |(13 / 72 : ℝ) * (1 / 3 : ℝ) ^ n| := add_le_add (abs_sub _ _) le_rfl
    _ ≤ 2 + (4 / 3 : ℝ) ^ n := by linarith

/-- **Counterexample to global polyhedrality of $\mathcal{O}_\infty$ on $\mathbb{R}^{n + n_v}$
(`main.tex:183`)**: the $2 \times 2$ diagonal tracking system
satisfies Assumptions 1–3 and `Matrix.IsStabilizingDARE` with $K = [\frac{1}{4} \ 0]$ and
$A - B K = \mathrm{diag}(\frac{1}{4}, \frac{1}{3})$, yet $\mathcal{O}_\infty \subseteq
\mathbb{R}^2 \times \mathbb{R}^1$ is not globally polyhedral. -/
theorem maxAdmissibleSet_not_polyhedral :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 0; 0, 1 / 3]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![(1 : ℝ); 0]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![(1 : ℝ), 1]
    let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    let E : Matrix (Fin 1) (Fin 2) ℝ := !![(1 : ℝ), 1]
    let F : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Gx : Matrix (Fin 2) (Fin 1) ℝ := !![(2 : ℝ); 0]
    let Gu : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ)]
    let Gz : Matrix (Fin 1) (Fin 1) ℝ := !![(2 : ℝ)]
    let Y : Matrix (Fin 2) (Fin 1) ℝ := !![(1 : ℝ); -1]
    let h : Fin 2 → ℝ := ![1, 1]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![(7 / 4 : ℝ), 0; 0, 1]
    let R : Matrix (Fin 1) (Fin 1) ℝ := !![(2 : ℝ)]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 0; 0, 9 / 8]
    IsAssumption1 A B Y h ∧
    IsEquilibriumBasis A B E F Gx Gu Gz ∧
    IsAssumption2 Gz ∧
    IsAssumption3 Q R ∧
    P.PosDef ∧
    Matrix.IsStabilizingDARE A B Q R P ∧
    Matrix.lqrGain A B R P = !![(1 / 4 : ℝ), 0] ∧
    A - B * Matrix.lqrGain A B R P = !![(1 / 4 : ℝ), 0; 0, 1 / 3] ∧
    ¬ ∃ (m : ℕ) (Mx : Matrix (Fin m) (Fin 2) ℝ) (Mv : Matrix (Fin m) (Fin 1) ℝ)
        (b : Fin m → ℝ),
      ∀ (x : Fin 2 → ℝ) (v : Fin 1 → ℝ),
        (x, v) ∈ maxAdmissibleSet A B C D Gx Gu (Matrix.lqrGain A B R P) Y h ↔
          ∀ i : Fin m, 0 ≤ (Mx *ᵥ x + Mv *ᵥ v + b) i := by
  classical
  obtain ⟨hAss1, hEq, hAss2, hAss3, hP, hDARE, hGain, hAcl⟩ := ce_system_assumptions
  refine ⟨hAss1, hEq, hAss2, hAss3, hP, hDARE, hGain, hAcl, ?_⟩
  change ¬ ∃ (m : ℕ) (Mx : Matrix (Fin m) (Fin 2) ℝ) (Mv : Matrix (Fin m) (Fin 1) ℝ)
      (b : Fin m → ℝ), ∀ (x : Fin 2 → ℝ) (v : Fin 1 → ℝ),
      (x, v) ∈ maxAdmissibleSet ceA ceB ceC 0 ceGx ceGu
        (Matrix.lqrGain ceA ceB ceR ceP) ceY ceH ↔
        ∀ i : Fin m, 0 ≤ (Mx *ᵥ x + Mv *ᵥ v + b) i
  rw [hGain]
  rintro ⟨m, Mx, Mv, b, hRep⟩
  set xStar : Fin 2 → ℝ := ![1, 0]
  set vStar : Fin 1 → ℝ := ![1 / 2]
  set wx : ℕ → Fin 2 → ℝ :=
    fun n ↦ ![-(7 / 9 : ℝ) * (4 / 3 : ℝ) ^ n - (13 / 72 : ℝ) * (1 / 3 : ℝ) ^ n, 1]
  set wv : ℕ → Fin 1 → ℝ := fun n ↦ ![-(13 / 144 : ℝ) * (1 / 3 : ℝ) ^ n]
  have hRayOut : ∀ (n : ℕ) (t : ℝ) (k : ℕ),
      2 * (vStar + t • wv n) 0 +
        (1 / 4 : ℝ) ^ k * ((xStar + t • wx n) 0 - 2 * (vStar + t • wv n) 0) +
        (1 / 3 : ℝ) ^ k * (xStar + t • wx n) 1 = 1 + t * ceHfn n k := fun n t k ↦ by
    simp only [xStar, vStar, wx, wv, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, ceHfn]
    ring
  have hpStarGe : ∀ i : Fin m, 0 ≤ (Mx *ᵥ xStar + Mv *ᵥ vStar + b) i := by
    refine (hRep xStar vStar).mp ((ce_mem_maxAdmissibleSet_iff xStar vStar).mpr fun k ↦ ?_)
    have h0 := hRayOut 0 0 k; simp only [zero_smul, add_zero, zero_mul] at h0; rw [h0]; norm_num
  let lin : Fin m → ℕ → ℝ := fun i n ↦ (Mx *ᵥ wx n + Mv *ᵥ wv n) i
  have hAffRay : ∀ (i : Fin m) (n : ℕ) (t : ℝ),
      (Mx *ᵥ (xStar + t • wx n) + Mv *ᵥ (vStar + t • wv n) + b) i =
        (Mx *ᵥ xStar + Mv *ᵥ vStar + b) i + t * lin i n := fun i n t ↦ by
    simp only [lin, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hExistsActive : ∀ n : ℕ, ∃ i : Fin m,
      (Mx *ᵥ xStar + Mv *ᵥ vStar + b) i = 0 ∧ lin i n < 0 := by
    intro n
    let τ : Fin m → ℝ := fun i ↦
      if hPos : 0 < (Mx *ᵥ xStar + Mv *ᵥ vStar + b) i then
        if hNeg : lin i n < 0 then (Mx *ᵥ xStar + Mv *ᵥ vStar + b) i / (-lin i n) else 1
      else 1
    have hτPos : ∀ i : Fin m, 0 < τ i := fun i ↦ by
      dsimp only [τ]; split_ifs with h1 h2
      · exact div_pos h1 (neg_pos.mpr h2)
      · exact zero_lt_one
      · exact zero_lt_one
    let t : ℝ := (1 / 2 : ℝ) *
      if hNe : (Finset.univ : Finset (Fin m)).Nonempty then Finset.univ.inf' hNe τ else 1
    have htPos : 0 < t := by
      dsimp only [t]; split_ifs with hNe
      · exact mul_pos (by norm_num) ((Finset.lt_inf'_iff hNe).mpr fun i _ ↦ hτPos i)
      · norm_num
    have hNotAll : ¬ ∀ i : Fin m,
        0 ≤ (Mx *ᵥ (xStar + t • wx n) + Mv *ᵥ (vStar + t • wv n) + b) i := by
      intro hAll
      have hn := ((ce_mem_maxAdmissibleSet_iff _ _).mp ((hRep _ _).mpr hAll) n).2
      rw [hRayOut n t n, ceHfn_self n] at hn
      have hPos : 0 < t * ((1 / 24 : ℝ) * (1 / 3 : ℝ) ^ n) := by positivity
      linarith
    push Not at hNotAll
    obtain ⟨i, hiLt⟩ := hNotAll
    rw [hAffRay i n t] at hiLt
    have hiZero : (Mx *ᵥ xStar + Mv *ᵥ vStar + b) i = 0 := by
      by_contra hNe0
      have hiPos : 0 < (Mx *ᵥ xStar + Mv *ᵥ vStar + b) i :=
        lt_of_le_of_ne (hpStarGe i) (Ne.symm hNe0)
      have hNeFin : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ i⟩
      have htLtτ : t < τ i := by
        have hInfPos : 0 < Finset.univ.inf' hNeFin τ :=
          (Finset.lt_inf'_iff hNeFin).mpr fun j _ ↦ hτPos j
        have hInfLe := Finset.inf'_le τ (Finset.mem_univ i)
        dsimp only [t]; rw [dite_eq_left hNeFin]; linarith
      by_cases hLinNeg : lin i n < 0
      · have hτEq : τ i = (Mx *ᵥ xStar + Mv *ᵥ vStar + b) i / (-lin i n) := by
          simp only [τ, dite_eq_left hiPos, dite_eq_left hLinNeg]
        rw [hτEq] at htLtτ
        have hMul := (lt_div_iff₀ (neg_pos.mpr hLinNeg)).mp htLtτ
        linarith
      · push Not at hLinNeg
        have hProd := mul_nonneg htPos.le hLinNeg
        linarith
    have hLinNeg : lin i n < 0 := by nlinarith
    exact ⟨i, hiZero, hLinNeg⟩
  let f : Fin (m + 1) → Fin m := fun n ↦ Classical.choose (hExistsActive n.val)
  have hfSpec : ∀ n : Fin (m + 1),
      (Mx *ᵥ xStar + Mv *ᵥ vStar + b) (f n) = 0 ∧ lin (f n) n.val < 0 :=
    fun n ↦ Classical.choose_spec (hExistsActive n.val)
  obtain ⟨a₁, a₂, haNe, haEq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt f
      (by simp : Fintype.card (Fin m) < Fintype.card (Fin (m + 1)))
  wlog haLt : a₁.val < a₂.val generalizing a₁ a₂
  · exact this a₂ a₁ haNe.symm haEq.symm
      (lt_of_le_of_ne (Nat.le_of_not_gt haLt) fun h ↦ haNe (Fin.ext h).symm)
  set n₁ : ℕ := a₁.val
  set n₂ : ℕ := a₂.val
  set iStar : Fin m := f a₁
  have hiZero : (Mx *ᵥ xStar + Mv *ᵥ vStar + b) iStar = 0 := (hfSpec a₁).1
  have hLin1 : lin iStar n₁ < 0 := (hfSpec a₁).2
  have hLin2 : lin iStar n₂ < 0 := haEq ▸ (hfSpec a₂).2
  have hnNe : n₁ ≠ n₂ := Nat.ne_of_lt haLt
  have hh21Pos : 0 < -ceHfn n₂ n₁ := by
    have h := ceHfn_ne hnNe; have hP3 : (0 : ℝ) < (1 / 3 : ℝ) ^ n₂ := by positivity
    linarith
  have hh11Pos : 0 < ceHfn n₁ n₁ := by rw [ceHfn_self]; positivity
  set M₁ : ℝ := 2 + (4 / 3 : ℝ) ^ n₁
  set M₂ : ℝ := 2 + (4 / 3 : ℝ) ^ n₂
  set denom : ℝ := (-ceHfn n₂ n₁) * M₁ + ceHfn n₁ n₁ * M₂
  have hDenomPos : 0 < denom := by positivity
  set ε : ℝ := 1 / denom
  have hεPos : 0 < ε := by positivity
  set t₁ : ℝ := ε * (-ceHfn n₂ n₁)
  set t₂ : ℝ := ε * ceHfn n₁ n₁
  have ht₁Pos : 0 < t₁ := by positivity
  have ht₂Pos : 0 < t₂ := by positivity
  set xComb : Fin 2 → ℝ := xStar + t₁ • wx n₁ + t₂ • wx n₂
  set vComb : Fin 1 → ℝ := vStar + t₁ • wv n₁ + t₂ • wv n₂
  have hCombMem : (xComb, vComb) ∈ maxAdmissibleSet ceA ceB ceC 0 ceGx ceGu ceK ceY ceH := by
    rw [ce_mem_maxAdmissibleSet_iff]
    intro k
    have hOut : 2 * vComb 0 + (1 / 4 : ℝ) ^ k * (xComb 0 - 2 * vComb 0) +
        (1 / 3 : ℝ) ^ k * xComb 1 = 1 + (t₁ * ceHfn n₁ k + t₂ * ceHfn n₂ k) := by
      simp only [xComb, vComb, xStar, vStar, wx, wv, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, ceHfn]
      ring
    rw [hOut]
    have hUpper : t₁ * ceHfn n₁ k + t₂ * ceHfn n₂ k ≤ 0 := by
      by_cases hk1 : k = n₁
      · rw [hk1]
        have hC : t₁ * ceHfn n₁ n₁ + t₂ * ceHfn n₂ n₁ = 0 := by dsimp [t₁, t₂]; ring
        linarith
      · by_cases hk2 : k = n₂
        · rw [hk2]
          have hProd : ceHfn n₁ n₁ * ceHfn n₂ n₂ ≤ (-ceHfn n₂ n₁) * (-ceHfn n₁ n₂) := by
            have hA : ceHfn n₂ n₂ ≤ -ceHfn n₂ n₁ := by
              rw [ceHfn_self]; linarith [ceHfn_ne hnNe]
            have hB : ceHfn n₁ n₁ ≤ -ceHfn n₁ n₂ := by
              rw [ceHfn_self]; linarith [ceHfn_ne hnNe.symm]
            have hC22 : 0 ≤ ceHfn n₂ n₂ := by rw [ceHfn_self]; positivity
            have hM12 : 0 ≤ -ceHfn n₁ n₂ := by linarith
            rw [mul_comm (-ceHfn n₂ n₁) (-ceHfn n₁ n₂)]
            exact mul_le_mul hB hA hC22 hM12
          have hEq : t₁ * ceHfn n₁ n₂ + t₂ * ceHfn n₂ n₂ =
              ε * (ceHfn n₁ n₁ * ceHfn n₂ n₂ - (-ceHfn n₂ n₁) * (-ceHfn n₁ n₂)) := by
            dsimp [t₁, t₂]; ring
          rw [hEq]; exact mul_nonpos_of_nonneg_of_nonpos hεPos.le (sub_nonpos.mpr hProd)
        · have hN1 : ceHfn n₁ k ≤ 0 := by
            have h := ceHfn_ne hk1; have hP3 : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ n₁ := by positivity
            nlinarith
          have hN2 : ceHfn n₂ k ≤ 0 := by
            have h := ceHfn_ne hk2; have hP3 : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ n₂ := by positivity
            nlinarith
          exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht₁Pos.le hN1)
            (mul_nonpos_of_nonneg_of_nonpos ht₂Pos.le hN2)
    have hLower : -2 ≤ t₁ * ceHfn n₁ k + t₂ * ceHfn n₂ k := by
      have hB1 := neg_le_of_abs_le (ceHfn_abs_le n₁ k)
      have hB2 := neg_le_of_abs_le (ceHfn_abs_le n₂ k)
      have hSum1 : t₁ * M₁ + t₂ * M₂ = 1 := by
        dsimp [t₁, t₂, ε]; field_simp [hDenomPos.ne']; dsimp [denom]; ring
      nlinarith
    exact ⟨by linarith, by linarith⟩
  have hCombGe := (hRep xComb vComb).mp hCombMem iStar
  have hCombEq : (Mx *ᵥ xComb + Mv *ᵥ vComb + b) iStar =
      (Mx *ᵥ xStar + Mv *ᵥ vStar + b) iStar + t₁ * lin iStar n₁ + t₂ * lin iStar n₂ := by
    simp only [xComb, vComb, lin, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hCombEq, hiZero, zero_add] at hCombGe
  have hT1 := mul_neg_of_pos_of_neg ht₁Pos hLin1
  have hT2 := mul_neg_of_pos_of_neg ht₂Pos hLin2
  linarith

end GlobalNonPolyhedralityCounterexample

/-! ### 3. Finite Determination of $\mathcal{O}_\infty(v)$ and Condensed QP Constraints -/

section FixedRefCondensedPolyhedron

variable {ιx ιu ιy ιz ιv ιc : Type*}

private lemma eqOutput_mem_interior_constraintSet [Fintype ιx] [Fintype ιu] [Fintype ιy]
    [Fintype ιv]
    {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ} {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ}
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ}
    (hZero : (0 : ιy → ℝ) ∈ interior (constraintSet Y h))
    {v : ιv → ℝ} (hv : v ∈ interior (admissibleRefSet C D Gx Gu Y h)) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (eqOutput C D Gx Gu v) ρ ⊆ constraintSet Y h := by
  rw [mem_interior_iff_mem_nhds, Metric.nhds_basis_ball.mem_iff] at hZero hv
  obtain ⟨r, hrPos, hrBall⟩ := hZero
  obtain ⟨s, hsPos, hsBall⟩ := hv
  set δ : ℝ := s / (2 * (‖v‖ + 1))
  have hδPos : 0 < δ := by positivity
  have hv1Mem : (1 + δ) • v ∈ Metric.ball v s := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hSub : (1 + δ) • v - v = δ • v := by ext i; simp; ring
    rw [hSub, norm_smul, Real.norm_of_nonneg hδPos.le]
    have hFrac : ‖v‖ / (‖v‖ + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [norm_nonneg v])
    calc
      δ * ‖v‖ = s / 2 * (‖v‖ / (‖v‖ + 1)) := by dsimp [δ]; field_simp
      _ ≤ s / 2 * 1 := mul_le_mul_of_nonneg_left hFrac (by positivity)
      _ < s := by linarith
  have hOut1Mem : (1 + δ) • eqOutput C D Gx Gu v ∈ constraintSet Y h := by
    have hEq : (1 + δ) • eqOutput C D Gx Gu v = eqOutput C D Gx Gu ((1 + δ) • v) := by
      simp [eqOutput_def, Matrix.mulVec_smul]
    exact hEq ▸ hsBall hv1Mem
  refine ⟨δ / (1 + δ) * r, by positivity, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  set z : ιy → ℝ := ((1 + δ) / δ) • (y - eqOutput C D Gx Gu v)
  have hzMem : z ∈ Metric.ball (0 : ιy → ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      (1 + δ) / δ * ‖y - eqOutput C D Gx Gu v‖
          < (1 + δ) / δ * (δ / (1 + δ) * r) := mul_lt_mul_of_pos_left hy (by positivity)
      _ = r := by field_simp
  have hyCombo : y =
      (1 / (1 + δ)) • ((1 + δ) • eqOutput C D Gx Gu v) + (δ / (1 + δ)) • z := by
    ext i; simp only [z, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
  exact hyCombo ▸ convex_constraintSet Y h hOut1Mem (hrBall hzMem) (by positivity) (by positivity)
    (by field_simp)

private lemma lqr_constrainedOutput_eq [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (K : Matrix ιu ιx ℝ)
    (x : ιx → ℝ) (v : ιv → ℝ) (k : ℕ) :
    constrainedOutput C D (lqrTraj A B Gx K x v k)
        (lqrTrackingFeedback Gx Gu K (lqrTraj A B Gx K x v k) v) =
      eqOutput C D Gx Gu v + (C - D * K) *ᵥ (((A - B * K) ^ k) *ᵥ (x - eqState Gx v)) := by
  set e_k : ιx → ℝ := ((A - B * K) ^ k) *ᵥ (x - eqState Gx v)
  have hCG : (C * Gx) *ᵥ v = C *ᵥ (Gx *ᵥ v) := (Matrix.mulVec_mulVec v C Gx).symm
  have hDG : (D * Gu) *ᵥ v = D *ᵥ (Gu *ᵥ v) := (Matrix.mulVec_mulVec v D Gu).symm
  have hDK : (D * K) *ᵥ e_k = D *ᵥ (K *ᵥ e_k) := (Matrix.mulVec_mulVec e_k D K).symm
  dsimp only [e_k] at hDK
  rw [eqState_def] at hDK
  simp only [constrainedOutput_def, lqrTraj_def, lqrTrackingFeedback_def, eqOutput_def, eqState_def,
    eqControl_def, add_sub_cancel_left]
  rw [Matrix.mulVec_add, Matrix.mulVec_sub (A := D), Matrix.sub_mulVec, Matrix.add_mulVec,
    hCG, hDG, ← hDK]
  ext j; simp only [Pi.add_apply, Pi.sub_apply]; dsimp only [e_k]; rw [eqState_def]; ring

private lemma exists_ortho_lower_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →ₗ[ℝ] F) :
    ∃ β : ℝ, 0 < β ∧ ∀ z : (LinearMap.ker L)ᗮ, β * ‖z‖ ≤ ‖L (z : E)‖ := by
  rcases subsingleton_or_nontrivial (LinearMap.ker L)ᗮ with _ | _
  · exact ⟨1, zero_lt_one, fun z ↦ by simp [Subsingleton.elim z 0]⟩
  · have hCont : Continuous (fun z : (LinearMap.ker L)ᗮ ↦ ‖L (z : E)‖) :=
      (L.continuous_of_finiteDimensional.comp continuous_subtype_val).norm
    obtain ⟨z₀, hz₀Mem, hz₀Min⟩ := (isCompact_sphere (0 : (LinearMap.ker L)ᗮ) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hCont.continuousOn
    have hz₀Norm : ‖z₀‖ = 1 := mem_sphere_zero_iff_norm.mp hz₀Mem
    have hLz₀Ne : L (z₀ : E) ≠ 0 := fun h0 ↦ by
      have hz₀Bot : (z₀ : E) ∈ (⊥ : Submodule ℝ E) :=
        (LinearMap.ker L).inf_orthogonal_eq_bot ▸ Submodule.mem_inf.mpr ⟨h0, z₀.2⟩
      rw [Submodule.mem_bot] at hz₀Bot
      have hz₀Zero : z₀ = 0 := Subtype.ext hz₀Bot
      rw [hz₀Zero, norm_zero] at hz₀Norm
      exact zero_ne_one hz₀Norm
    refine ⟨‖L (z₀ : E)‖, norm_pos_iff.mpr hLz₀Ne, fun z ↦ ?_⟩
    by_cases hz0 : z = 0
    · simp [hz0]
    · have hNormPos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      set u : (LinearMap.ker L)ᗮ := ‖z‖⁻¹ • z
      have huMem : u ∈ Metric.sphere (0 : (LinearMap.ker L)ᗮ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hNormPos).le,
          inv_mul_cancel₀ hNormPos.ne']
      have hMinU := hz₀Min huMem
      dsimp only [Set.mem_ofPred_eq] at hMinU
      have hScale : ‖L (u : E)‖ = ‖z‖⁻¹ * ‖L (z : E)‖ := by
        simp only [u, Submodule.coe_smul, map_smul, norm_smul,
          Real.norm_of_nonneg (inv_pos.mpr hNormPos).le]
      rw [hScale] at hMinU
      have hMul := mul_le_mul_of_nonneg_left hMinU hNormPos.le
      have hCancel : ‖z‖ * (‖z‖⁻¹ * ‖L (z : E)‖) = ‖L (z : E)‖ := by field_simp [hNormPos.ne']
      linarith

private lemma norm_mulVec_le_l1 {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (z : β → ℝ) :
    ‖M *ᵥ z‖ ≤ (∑ i : α, ∑ j : β, |M i j|) * ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (norm_nonneg z))).mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
  calc
    |∑ j : β, M i j * z j| ≤ ∑ j : β, |M i j * z j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : β, |M i j| * |z j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : β, |M i j| * ‖z‖ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (abs_nonneg _)
    _ = (∑ j : β, |M i j|) * ‖z‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i' : α, ∑ j : β, |M i' j|) * ‖z‖ := mul_le_mul_of_nonneg_right (Finset.single_le_sum
        (f := fun i' : α ↦ ∑ j : β, |M i' j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)) (norm_nonneg z)

private lemma exists_kStar_of_uniform_bounds
    [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιy] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {K : Matrix ιu ιx ℝ}
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ}
    (hAss1 : IsAssumption1 A B Y h) (hSchur : (A - B * K).IsSchurStable)
    {KV : Set (ιv → ℝ)} {ρ Mv : ℝ} (hρPos : 0 < ρ)
    (hBall : ∀ v ∈ KV, Metric.ball (eqOutput C D Gx Gu v) ρ ⊆ constraintSet Y h)
    (hBound : ∀ v ∈ KV, ‖eqOutput C D Gx Gu v‖ ≤ Mv) :
    ∃ kStar : ℕ, ∀ v ∈ KV, ∀ x : ιx → ℝ,
      (x, v) ∈ maxAdmissibleSet A B C D Gx Gu K Y h ↔
        ∀ k ≤ kStar, constrainedOutput C D (lqrTraj A B Gx K x v k)
          (lqrTrackingFeedback Gx Gu K (lqrTraj A B Gx K x v k) v) ∈ constraintSet Y h := by
  set Acl : Matrix ιx ιx ℝ := A - B * K
  set Ccl : Matrix ιy ιx ℝ := C - D * K
  set n : ℕ := Fintype.card ιx
  obtain ⟨RY, hRY⟩ := hAss1.2.1.isBounded.subset_closedBall (0 : ιy → ℝ)
  set E := EuclideanSpace ℝ ιx
  let obs : E →ₗ[ℝ] (Fin n → (ιy → ℝ)) :=
    { toFun := fun e j ↦ Ccl *ᵥ ((Acl ^ j.val) *ᵥ e.ofLp)
      map_add' := fun e₁ e₂ ↦ by
        ext j i
        change (Ccl *ᵥ ((Acl ^ j.val) *ᵥ (e₁.ofLp + e₂.ofLp))) i =
          (Ccl *ᵥ ((Acl ^ j.val) *ᵥ e₁.ofLp)) i + (Ccl *ᵥ ((Acl ^ j.val) *ᵥ e₂.ofLp)) i
        rw [Matrix.mulVec_add, Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun c e ↦ by
        ext j i
        change (Ccl *ᵥ ((Acl ^ j.val) *ᵥ (c • e.ofLp))) i =
          c * (Ccl *ᵥ ((Acl ^ j.val) *ᵥ e.ofLp)) i
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] }
  set U : Submodule ℝ E := LinearMap.ker obs
  have hKerUnobs : ∀ e₀ : E, e₀ ∈ U → ∀ k : ℕ, Ccl *ᵥ ((Acl ^ k) *ᵥ e₀.ofLp) = 0 := by
    intro e₀ he₀ k
    have hUpTo : e₀.ofLp ∈ Matrix.unobservableSubmoduleUpTo Acl Ccl n := by
      rw [Matrix.mem_unobservableSubmoduleUpTo_iff]
      intro j hj
      have hjEq : (Ccl * Acl ^ j) *ᵥ e₀.ofLp = obs e₀ ⟨j, hj⟩ := by
        simp [obs, Matrix.mulVec_mulVec]
      rw [hjEq, LinearMap.mem_ker.mp he₀]; rfl
    have hFull : e₀.ofLp ∈ Matrix.unobservableSubmodule Acl Ccl := by
      rwa [← Matrix.unobservableSubmoduleUpTo_card Acl Ccl]
    rw [Matrix.mulVec_mulVec]
    exact Matrix.mem_unobservableSubmodule_iff.mp hFull k
  obtain ⟨β, hβPos, hOrthoLb⟩ := exists_ortho_lower_bound obs
  set M_obs : ℝ := max 0 (RY + Mv)
  have hMobsNonneg : 0 ≤ M_obs := le_max_left _ _
  set M_perp : ℝ := M_obs / β
  have hMperpNonneg : 0 ≤ M_perp := div_nonneg hMobsNonneg hβPos.le
  set C_W : ℝ := ∑ i : ιy, ∑ j : ιx, |Ccl i j|
  have hCWNonneg : 0 ≤ C_W :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set M_const : ℝ := C_W * M_perp + 1
  have hMconstPos : 0 < M_const := by positivity
  set S_pow : ℕ → ℝ := fun k ↦ ∑ a : ιx, ∑ b : ιx, |(Acl ^ k) a b|
  have hTendstoPow : Tendsto (fun k : ℕ ↦ M_const * S_pow k) atTop (𝓝 0) := by
    have hLimMat := Matrix.isSchurStable_iff.mp hSchur
    have hLimS : Tendsto S_pow atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _a : ιx, ∑ _b : ιx, |(0 : ℝ)| by simp]
      exact tendsto_finsetSum _ fun a _ ↦ tendsto_finsetSum _ fun b _ ↦
        ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hLimMat) a)) b).abs
    simpa only [mul_zero] using tendsto_const_nhds.mul hLimS
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_nhds.mp hTendstoPow ρ hρPos).exists_forall_of_atTop
  refine ⟨max n K₁, fun v hv x ↦ ⟨fun hx k _ ↦ hx k, fun hPrefix k ↦ ?_⟩⟩
  by_cases hkLe : k ≤ max n K₁
  · exact hPrefix k hkLe
  · have hK₁Le : K₁ ≤ k := le_trans (le_max_right n K₁) (Nat.lt_of_not_ge hkLe).le
    set e : E := (EuclideanSpace.equiv ιx ℝ).symm (x - eqState Gx v)
    have heOfLp : e.ofLp = x - eqState Gx v := rfl
    set e₀ : E := U.starProjection e
    set ePerp : E := Uᗮ.starProjection e
    have he₀Mem : e₀ ∈ U := by
      change U.starProjection e ∈ U
      rw [Submodule.starProjection_apply]; exact (U.orthogonalProjectionOnto e).2
    have hePerpMem : ePerp ∈ Uᗮ := by
      change Uᗮ.starProjection e ∈ Uᗮ
      rw [Submodule.starProjection_apply]; exact (Uᗮ.orthogonalProjectionOnto e).2
    have heSum : e₀ + ePerp = e := Submodule.starProjection_add_starProjection_orthogonal e
    have hObsLe : ‖obs e‖ ≤ M_obs := by
      rw [pi_norm_le_iff_of_nonneg hMobsNonneg]
      intro j
      have hjMem := hPrefix j.val (le_trans j.isLt.le (le_max_left n K₁))
      rw [lqr_constrainedOutput_eq] at hjMem
      have hjBall := hRY hjMem
      rw [Metric.mem_closedBall, dist_zero_right] at hjBall
      have hObsJ : obs e j =
          (eqOutput C D Gx Gu v + (C - D * K) *ᵥ (((A - B * K) ^ j.val) *ᵥ (x - eqState Gx v))) -
            eqOutput C D Gx Gu v := by simp [obs, heOfLp, Acl, Ccl]
      rw [hObsJ]
      have hSubLe := norm_sub_le
        (eqOutput C D Gx Gu v + (C - D * K) *ᵥ (((A - B * K) ^ j.val) *ᵥ (x - eqState Gx v)))
        (eqOutput C D Gx Gu v)
      have hBoundV := hBound v hv
      have hMaxLe : RY + Mv ≤ M_obs := le_max_right _ _
      linarith
    have hObsPerp : obs e = obs ePerp := by
      calc
        obs e = obs (e₀ + ePerp) := by rw [heSum]
        _ = obs e₀ + obs ePerp := map_add obs e₀ ePerp
        _ = obs ePerp := by rw [LinearMap.mem_ker.mp he₀Mem, zero_add]
    have hePerpNorm : ‖(⟨ePerp, hePerpMem⟩ : Uᗮ)‖ ≤ M_perp := by
      refine (le_div_iff₀' hβPos).mpr ?_
      calc
        β * ‖(⟨ePerp, hePerpMem⟩ : Uᗮ)‖ ≤ ‖obs ePerp‖ := hOrthoLb ⟨ePerp, hePerpMem⟩
        _ = ‖obs e‖ := by rw [← hObsPerp]
        _ ≤ M_obs := hObsLe
    have hePerpOfLpNorm : ‖ePerp.ofLp‖ ≤ M_perp :=
      (pi_norm_le_iff_of_nonneg hMperpNonneg).mpr fun a ↦
        (PiLp.norm_apply_le ePerp a).trans hePerpNorm
    have hOutSplit : Ccl *ᵥ ((Acl ^ k) *ᵥ (x - eqState Gx v)) =
        Ccl *ᵥ ((Acl ^ k) *ᵥ ePerp.ofLp) := by
      have hOfLpSum : x - eqState Gx v = e₀.ofLp + ePerp.ofLp := by
        rw [← heOfLp, ← heSum]; rfl
      rw [hOfLpSum, Matrix.mulVec_add, Matrix.mulVec_add, hKerUnobs e₀ he₀Mem k, zero_add]
    have hSPowNonneg : 0 ≤ S_pow k :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hPowNorm : ‖(Acl ^ k) *ᵥ ePerp.ofLp‖ ≤ S_pow k * M_perp :=
      (norm_mulVec_le_l1 (Acl ^ k) ePerp.ofLp).trans
        (mul_le_mul_of_nonneg_left hePerpOfLpNorm hSPowNonneg)
    have hOutNorm : ‖Ccl *ᵥ ((Acl ^ k) *ᵥ (x - eqState Gx v))‖ < ρ := by
      rw [hOutSplit]
      have hCclLe := (norm_mulVec_le_l1 Ccl ((Acl ^ k) *ᵥ ePerp.ofLp)).trans
        (mul_le_mul_of_nonneg_left hPowNorm hCWNonneg)
      have hProdLe : C_W * (S_pow k * M_perp) ≤ M_const * S_pow k := by
        dsimp only [M_const]; nlinarith
      have hLtK₁ := hK₁ k hK₁Le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hMconstPos.le hSPowNonneg)] at hLtK₁
      linarith
    rw [lqr_constrainedOutput_eq]
    refine hBall v hv ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hOutNorm

/-- **Finite determination of $\mathcal{O}_\infty(v)$ for $v \in \mathrm{Int}\,\mathcal{V}$**:
under Assumption 1, Schur stability of $A - B K$, and $v \in \mathrm{Int}\,\mathcal{V}$, there
exists $k^* \in \mathbb{N}$ such that $(x, v) \in \mathcal{O}_\infty$ holds if and only if the
closed-loop LQR output constraints hold for all $k \le k^*$. -/
theorem exists_kStar_maxAdmissibleSetSlice
    [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιy] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {K : Matrix ιu ιx ℝ}
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ}
    (hAss1 : IsAssumption1 A B Y h) (hSchur : (A - B * K).IsSchurStable)
    {v : ιv → ℝ} (hv : v ∈ interior (admissibleRefSet C D Gx Gu Y h)) :
    ∃ kStar : ℕ, ∀ x : ιx → ℝ,
      (x, v) ∈ maxAdmissibleSet A B C D Gx Gu K Y h ↔
        ∀ k ≤ kStar, constrainedOutput C D (lqrTraj A B Gx K x v k)
          (lqrTrackingFeedback Gx Gu K (lqrTraj A B Gx K x v k) v) ∈ constraintSet Y h := by
  obtain ⟨ρ, hρPos, hBallY⟩ := eqOutput_mem_interior_constraintSet hAss1.2.2 hv
  obtain ⟨kStar, hkStar⟩ := exists_kStar_of_uniform_bounds (KV := {v})
    (Mv := ‖eqOutput C D Gx Gu v‖) hAss1 hSchur hρPos
    (fun w hw ↦ (Set.mem_singleton_iff.mp hw) ▸ hBallY)
    (fun w hw ↦ (Set.mem_singleton_iff.mp hw) ▸ le_rfl)
  exact ⟨kStar, hkStar v (Set.mem_singleton v)⟩

/-- **Uniform finite determination of $\mathcal{O}_\infty(v)$ on compact subsets of
$\mathrm{Int}\,\mathcal{V}$**: under Assumption 1, Schur stability of $A - B K$, and a compact
subset $K_V \subseteq \mathrm{Int}\,\mathcal{V}$, there exists a uniform $k^* \in \mathbb{N}$
valid for every $v \in K_V$. -/
theorem exists_kStar_maxAdmissibleSet_on_compact
    [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιy] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {K : Matrix ιu ιx ℝ}
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ}
    (hAss1 : IsAssumption1 A B Y h) (hSchur : (A - B * K).IsSchurStable)
    {KV : Set (ιv → ℝ)} (hKVc : IsCompact KV)
    (hKV : KV ⊆ interior (admissibleRefSet C D Gx Gu Y h)) :
    ∃ kStar : ℕ, ∀ v ∈ KV, ∀ x : ιx → ℝ,
      (x, v) ∈ maxAdmissibleSet A B C D Gx Gu K Y h ↔
        ∀ k ≤ kStar, constrainedOutput C D (lqrTraj A B Gx K x v k)
          (lqrTrackingFeedback Gx Gu K (lqrTraj A B Gx K x v k) v) ∈ constraintSet Y h := by
  have hContOut : Continuous (fun v : ιv → ℝ ↦ eqOutput C D Gx Gu v) := by
    simp only [eqOutput_def]
    exact continuous_mulVec_comp (C * Gx + D * Gu) continuous_id
  have hKOut : IsCompact (eqOutput C D Gx Gu '' KV) := hKVc.image hContOut
  have hSubInt : eqOutput C D Gx Gu '' KV ⊆ interior (constraintSet Y h) := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨r, hrPos, hrBall⟩ := eqOutput_mem_interior_constraintSet hAss1.2.2 (hKV hv)
    exact mem_interior_iff_mem_nhds.mpr (Metric.nhds_basis_ball.mem_iff.mpr ⟨r, hrPos, hrBall⟩)
  obtain ⟨ρ, hρPos, hLeb⟩ := lebesgue_number_lemma_of_metric (ι := Unit)
    (c := fun _ ↦ interior (constraintSet Y h)) hKOut (fun _ ↦ isOpen_interior)
    (hSubInt.trans (Set.subset_iUnion (fun _ : Unit ↦ interior (constraintSet Y h)) ()))
  have hBall : ∀ v ∈ KV, Metric.ball (eqOutput C D Gx Gu v) ρ ⊆ constraintSet Y h := by
    intro v hv
    obtain ⟨_, hSub⟩ := hLeb (eqOutput C D Gx Gu v) ⟨v, hv, rfl⟩
    exact hSub.trans interior_subset
  obtain ⟨Mv, hMv⟩ := hKOut.isBounded.subset_closedBall (0 : ιy → ℝ)
  have hBound : ∀ v ∈ KV, ‖eqOutput C D Gx Gu v‖ ≤ Mv := fun v hv ↦ by
    have hMem := hMv ⟨v, hv, rfl⟩
    rwa [Metric.mem_closedBall, dist_zero_right] at hMem
  exact exists_kStar_of_uniform_bounds hAss1 hSchur hρPos hBall hBound

private lemma condensedConstraints_of_kStar
    [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιy] [Fintype ιv] [Finite ιc]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ)
    {E : Matrix ιz ιx ℝ} {F : Matrix ιz ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {Gz : Matrix ιz ιv ℝ}
    (K : Matrix ιu ιx ℝ) (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ)
    (hEq : IsEquilibriumBasis A B E F Gx Gu Gz) (N kStar : ℕ) :
    ∃ (m : ℕ) (M : Matrix (Fin m) (Fin N × ιu) ℝ)
      (L : Matrix (Fin m) (ιx ⊕ ιv) ℝ) (b : Fin m → ℝ),
      ∀ (v : ιv → ℝ),
        (∀ x : ιx → ℝ, (x, v) ∈ maxAdmissibleSet A B C D Gx Gu K Y h ↔
          ∀ k ≤ kStar, constrainedOutput C D (lqrTraj A B Gx K x v k)
            (lqrTrackingFeedback Gx Gu K (lqrTraj A B Gx K x v k) v) ∈ constraintSet Y h) →
        ∀ (x : ιx → ℝ) (μ : Fin N → (ιu → ℝ)),
          IsMPCFeasible A B C D Gx Gu K Y h N x v μ ↔
            ∀ i : Fin m,
              0 ≤ (M *ᵥ (fun p : Fin N × ιu ↦ μ p.1 p.2) + (L *ᵥ Sum.elim x v + b)) i := by
  classical
  have hFinC : Fintype ιc := Fintype.ofFinite ιc
  set Acl : Matrix ιx ιx ℝ := A - B * K
  set Ccl : Matrix ιy ιx ℝ := C - D * K
  set S := predictionMatrix A B N
  let idxTy := (Fin N × ιc) ⊕ (Fin (kStar + 1) × ιc)
  set m : ℕ := Fintype.card idxTy
  let e : idxTy ≃ Fin m := Fintype.equivFin idxTy
  let M₀ : idxTy → (Fin N × ιu) → ℝ := fun idx p ↦
    match idx with
    | Sum.inl (s, r) =>
        -(∑ j : ιx, (Y * C) r j * S (s.castSucc, j) p) -
          (if p.1 = s then (Y * D) r p.2 else 0)
    | Sum.inr (k, r) =>
        -(∑ j : ιx, (Y * Ccl * Acl ^ k.val) r j * S (Fin.last N, j) p)
  let L₀ : idxTy → (ιx ⊕ ιv) → ℝ := fun idx q ↦
    match idx, q with
    | Sum.inl (s, r), Sum.inl j => -((Y * C * A ^ s.val) r j)
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr (k, r), Sum.inl j => -((Y * Ccl * Acl ^ k.val * A ^ N) r j)
    | Sum.inr (k, r), Sum.inr l =>
        -((Y * (C * Gx + D * Gu) - Y * Ccl * Acl ^ k.val * Gx) r l)
  let b₀ : idxTy → ℝ := fun idx ↦ match idx with | Sum.inl (_, r) => h r | Sum.inr (_, r) => h r
  refine ⟨m, Matrix.of (fun i p ↦ M₀ (e.symm i) p), Matrix.of (fun i q ↦ L₀ (e.symm i) q),
    fun i ↦ b₀ (e.symm i), fun v hkStar x μ ↦ ?_⟩
  set uFlat : Fin N × ιu → ℝ := fun p ↦ μ p.1 p.2
  have hStatePred : ∀ (k : Fin (N + 1)) (j : ιx),
      mpcStateSeq A B x μ k.val j = ((A ^ k.val) *ᵥ x) j + (S *ᵥ uFlat) (k, j) := fun k j ↦ by
    have hCtrlX : mpcStateSeq A B x μ k.val =
        A.controlTrajectory B x (fun t ↦ if ht : t < N then μ ⟨t, ht⟩ else 0) k.val := rfl
    have hCtrl0 : mpcStateSeq A B 0 μ k.val =
        A.controlTrajectory B 0 (fun t ↦ if ht : t < N then μ ⟨t, ht⟩ else 0) k.val := rfl
    rw [predictionMatrix_mulVec A B N μ k j, hCtrlX, hCtrl0,
      Matrix.controlTrajectory_eq_pow_add_sum, Matrix.controlTrajectory_eq_pow_add_sum,
      Matrix.mulVec_zero, Pi.add_apply, zero_add]
  have hStageIff : (∀ s : Fin N,
      constrainedOutput C D (mpcStateSeq A B x μ s.val) (μ s) ∈ constraintSet Y h) ↔
      ∀ (s : Fin N) (r : ιc),
        0 ≤ M₀ (Sum.inl (s, r)) ⬝ᵥ uFlat + L₀ (Sum.inl (s, r)) ⬝ᵥ Sum.elim x v +
          b₀ (Sum.inl (s, r)) := by
    refine forall_congr' fun s ↦ ?_
    rw [mem_constraintSet_iff]
    refine forall_congr' fun r ↦ ?_
    have hM : M₀ (Sum.inl (s, r)) ⬝ᵥ uFlat =
        -(∑ j : ιx, (Y * C) r j * (S *ᵥ uFlat) (s.castSucc, j)) - (Y *ᵥ (D *ᵥ μ s)) r := by
      simp only [M₀, dotProduct, sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      have h1 : (∑ p : Fin N × ιu, (∑ j : ιx, (Y * C) r j * S (s.castSucc, j) p) * uFlat p) =
          ∑ j : ιx, (Y * C) r j * (S *ᵥ uFlat) (s.castSucc, j) := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      have h2 : (∑ p : Fin N × ιu, (if p.1 = s then (Y * D) r p.2 else 0) * uFlat p) =
          (Y *ᵥ (D *ᵥ μ s)) r := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
        · rw [Matrix.mulVec_mulVec (μ s) Y D]
          simp only [↓reduceIte, Matrix.mulVec, dotProduct, uFlat]
        · intro s' _ hs'; simp [hs']
        · intro hMem; exact absurd (Finset.mem_univ s) hMem
      rw [h1, h2]
    have hL : L₀ (Sum.inl (s, r)) ⬝ᵥ Sum.elim x v =
        -((Y *ᵥ (C *ᵥ ((A ^ s.val) *ᵥ x))) r) := by
      have hL0 : L₀ (Sum.inl (s, r)) ⬝ᵥ Sum.elim x v = -((Y * C * A ^ s.val) *ᵥ x) r := by
        simp only [L₀, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
          Finset.sum_const_zero, add_zero, neg_mul, Finset.sum_neg_distrib]
        rfl
      rw [hL0, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hOut : (Y *ᵥ constrainedOutput C D (mpcStateSeq A B x μ s.val) (μ s)) r =
        (Y *ᵥ (C *ᵥ ((A ^ s.val) *ᵥ x))) r +
          (∑ j : ιx, (Y * C) r j * (S *ᵥ uFlat) (s.castSucc, j)) + (Y *ᵥ (D *ᵥ μ s)) r := by
      rw [constrainedOutput_def, Matrix.mulVec_add, Pi.add_apply]
      have hYC : (Y *ᵥ (C *ᵥ mpcStateSeq A B x μ s.val)) r =
          (Y *ᵥ (C *ᵥ ((A ^ s.val) *ᵥ x))) r +
            ∑ j : ιx, (Y * C) r j * (S *ᵥ uFlat) (s.castSucc, j) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        change (∑ j : ιx, (Y * C) r j * mpcStateSeq A B x μ s.val j) = _
        have hSum : (∑ j : ιx, (Y * C) r j * mpcStateSeq A B x μ s.val j) =
            ∑ j : ιx, ((Y * C) r j * ((A ^ s.val) *ᵥ x) j +
              (Y * C) r j * (S *ᵥ uFlat) (s.castSucc, j)) :=
          Finset.sum_congr rfl fun j _ ↦ by
            have hP := hStatePred s.castSucc j
            simp only [Fin.val_castSucc] at hP
            rw [hP, mul_add]
        rw [hSum, Finset.sum_add_distrib]
        rfl
      rw [hYC]
    dsimp only [b₀]; rw [hM, hL, hOut]; constructor <;> intro hIn <;> linarith
  let Q : ℕ → Prop := fun k ↦
    constrainedOutput C D (lqrTraj A B Gx K (mpcStateSeq A B x μ N) v k)
      (lqrTrackingFeedback Gx Gu K (lqrTraj A B Gx K (mpcStateSeq A B x μ N) v k) v) ∈
      constraintSet Y h
  have hTermIff : (∀ k ≤ kStar, Q k) ↔
      ∀ (k : Fin (kStar + 1)) (r : ιc),
        0 ≤ M₀ (Sum.inr (k, r)) ⬝ᵥ uFlat + L₀ (Sum.inr (k, r)) ⬝ᵥ Sum.elim x v +
          b₀ (Sum.inr (k, r)) := by
    have hFinNat : (∀ k ≤ kStar, Q k) ↔ ∀ k : Fin (kStar + 1), Q k.val :=
      ⟨fun hk k ↦ hk k.val (Nat.lt_succ_iff.mp k.isLt),
       fun hk k hkLe ↦ hk ⟨k, Nat.lt_succ_of_le hkLe⟩⟩
    rw [hFinNat]
    refine forall_congr' fun k ↦ ?_
    dsimp only [Q]
    rw [mem_constraintSet_iff]
    refine forall_congr' fun r ↦ ?_
    set ξN := mpcStateSeq A B x μ N
    have hM : M₀ (Sum.inr (k, r)) ⬝ᵥ uFlat =
        -(∑ j : ιx, (Y * Ccl * Acl ^ k.val) r j * (S *ᵥ uFlat) (Fin.last N, j)) := by
      simp only [M₀, dotProduct, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hL : L₀ (Sum.inr (k, r)) ⬝ᵥ Sum.elim x v =
        -((Y * Ccl * Acl ^ k.val) *ᵥ ((A ^ N) *ᵥ x)) r -
          ((Y *ᵥ eqOutput C D Gx Gu v) r -
            ((Y * Ccl * Acl ^ k.val) *ᵥ eqState Gx v) r) := by
      have hX : (∑ j : ιx, (Y * Ccl * Acl ^ k.val * A ^ N) r j * x j) =
          ((Y * Ccl * Acl ^ k.val) *ᵥ ((A ^ N) *ᵥ x)) r := by
        change ((Y * Ccl * Acl ^ k.val * A ^ N) *ᵥ x) r = _
        rw [← Matrix.mulVec_mulVec]
      have hV : (∑ l : ιv, (Y * (C * Gx + D * Gu) - Y * Ccl * Acl ^ k.val * Gx) r l * v l) =
          (Y *ᵥ eqOutput C D Gx Gu v) r - ((Y * Ccl * Acl ^ k.val) *ᵥ eqState Gx v) r := by
        change ((Y * (C * Gx + D * Gu) - Y * Ccl * Acl ^ k.val * Gx) *ᵥ v) r = _
        rw [Matrix.sub_mulVec, Pi.sub_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        rfl
      have hL0 : L₀ (Sum.inr (k, r)) ⬝ᵥ Sum.elim x v =
          -(∑ j : ιx, (Y * Ccl * Acl ^ k.val * A ^ N) r j * x j) -
            (∑ l : ιv, (Y * (C * Gx + D * Gu) - Y * Ccl * Acl ^ k.val * Gx) r l * v l) := by
        simp only [L₀, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          neg_mul, Finset.sum_neg_distrib]
        ring
      rw [hL0, hX, hV]
    have hOut : (Y *ᵥ constrainedOutput C D (lqrTraj A B Gx K ξN v k.val)
        (lqrTrackingFeedback Gx Gu K (lqrTraj A B Gx K ξN v k.val) v)) r =
        ((Y *ᵥ eqOutput C D Gx Gu v) r - ((Y * Ccl * Acl ^ k.val) *ᵥ eqState Gx v) r) +
          ((Y * Ccl * Acl ^ k.val) *ᵥ ((A ^ N) *ᵥ x)) r +
          (∑ j : ιx, (Y * Ccl * Acl ^ k.val) r j * (S *ᵥ uFlat) (Fin.last N, j)) := by
      have hEqOut : constrainedOutput C D (eqState Gx v) (eqControl Gu v) =
          eqOutput C D Gx Gu v := (eqState_fixed hEq v).2.2
      have hCclDef : C - D * K = Ccl := rfl
      have hAclDef : A - B * K = Acl := rfl
      rw [lqr_constrainedOutput_eq, hCclDef, hAclDef, ← hEqOut, Matrix.mulVec_add,
        Matrix.mulVec_sub (A := Acl ^ k.val), Matrix.mulVec_sub (A := Ccl),
        Matrix.mulVec_sub (A := Y)]
      have hSplit : (Y *ᵥ (Ccl *ᵥ ((Acl ^ k.val) *ᵥ ξN))) r =
          ((Y * Ccl * Acl ^ k.val) *ᵥ ((A ^ N) *ᵥ x)) r +
            ∑ j : ιx, (Y * Ccl * Acl ^ k.val) r j * (S *ᵥ uFlat) (Fin.last N, j) := by
        have h1 : (Y *ᵥ (Ccl *ᵥ ((Acl ^ k.val) *ᵥ ξN))) r =
            ((Y * Ccl * Acl ^ k.val) *ᵥ ξN) r := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        rw [h1]
        simp only [Matrix.mulVec, dotProduct]
        have hSum : (∑ j : ιx, (Y * Ccl * Acl ^ k.val) r j * ξN j) =
            ∑ j : ιx, ((Y * Ccl * Acl ^ k.val) r j * ((A ^ N) *ᵥ x) j +
              (Y * Ccl * Acl ^ k.val) r j * (S *ᵥ uFlat) (Fin.last N, j)) :=
          Finset.sum_congr rfl fun j _ ↦ by
            have hP := hStatePred (Fin.last N) j
            simp only [Fin.val_last] at hP
            dsimp only [ξN]
            rw [hP, mul_add]
        rw [hSum, Finset.sum_add_distrib]
        rfl
      have hEqTerm : (Y *ᵥ (Ccl *ᵥ ((Acl ^ k.val) *ᵥ eqState Gx v))) r =
          ((Y * Ccl * Acl ^ k.val) *ᵥ eqState Gx v) r := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      simp only [Pi.add_apply, Pi.sub_apply]
      rw [hSplit, hEqTerm, hEqOut]
      ring
    dsimp only [b₀]; rw [hM, hL, hOut]; constructor <;> intro hIn <;> linarith
  let P : idxTy → Prop := fun idx ↦ 0 ≤ M₀ idx ⬝ᵥ uFlat + L₀ idx ⬝ᵥ Sum.elim x v + b₀ idx
  have hIdxIff : ((∀ (s : Fin N) (r : ιc), P (Sum.inl (s, r))) ∧
      (∀ (k : Fin (kStar + 1)) (r : ιc), P (Sum.inr (k, r)))) ↔ ∀ idx : idxTy, P idx :=
    ⟨fun ⟨h1, h2⟩ idx ↦ match idx with | Sum.inl (s, r) => h1 s r | Sum.inr (k, r) => h2 k r,
     fun hAll ↦ ⟨fun s r ↦ hAll (Sum.inl (s, r)), fun k r ↦ hAll (Sum.inr (k, r))⟩⟩
  rw [isMPCFeasible_iff, hkStar (mpcStateSeq A B x μ N), hStageIff, hTermIff, hIdxIff]
  refine ⟨fun hAll i ↦ ?_, fun hAll idx ↦ ?_⟩
  · simpa [P, Matrix.mulVec, dotProduct, add_assoc] using hAll (e.symm i)
  · simpa [P, Matrix.mulVec, dotProduct, add_assoc] using hAll (e idx)

/-- **Existence of condensed QP linear constraints for $v \in \mathrm{Int}\,\mathcal{V}$**:
under Assumption 1, equilibrium parameterization, Schur stability of $A - B K$, and
$v \in \mathrm{Int}\,\mathcal{V}$, there exist $m \in \mathbb{N}$ and matrices/vectors
$(M, L, b)$ such that `IsMPCFeasible` is equivalent to $M \mu + L \theta + b \ge 0$ with
$\theta = (x, v)$. -/
theorem exists_condensedConstraints_of_mem_interior
    [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιy] [Fintype ιv] [Finite ιc]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {E : Matrix ιz ιx ℝ} {F : Matrix ιz ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {Gz : Matrix ιz ιv ℝ}
    {K : Matrix ιu ιx ℝ} {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ}
    (hAss1 : IsAssumption1 A B Y h) (hEq : IsEquilibriumBasis A B E F Gx Gu Gz)
    (hSchur : (A - B * K).IsSchurStable)
    {N : ℕ} {v : ιv → ℝ} (hv : v ∈ interior (admissibleRefSet C D Gx Gu Y h)) :
    ∃ (m : ℕ) (M : Matrix (Fin m) (Fin N × ιu) ℝ)
      (L : Matrix (Fin m) (ιx ⊕ ιv) ℝ) (b : Fin m → ℝ),
      ∀ (x : ιx → ℝ) (μ : Fin N → (ιu → ℝ)),
        IsMPCFeasible A B C D Gx Gu K Y h N x v μ ↔
          ∀ i : Fin m,
            0 ≤ (M *ᵥ (fun p : Fin N × ιu ↦ μ p.1 p.2) + (L *ᵥ Sum.elim x v + b)) i := by
  obtain ⟨kStar, hkStar⟩ := exists_kStar_maxAdmissibleSetSlice hAss1 hSchur hv
  obtain ⟨m, M, L, b, hRep⟩ := condensedConstraints_of_kStar C D K Y h hEq N kStar
  exact ⟨m, M, L, b, hRep v hkStar⟩

/-- **Uniform condensed QP linear constraints on a line segment in $\mathrm{Int}\,\mathcal{V}$**:
for any $v_0, r \in \mathrm{Int}\,\mathcal{V}$, there exist $m \in \mathbb{N}$ and uniform
matrices/vectors $(M, L_x, L_v, b)$ representing `IsMPCFeasible` at every
$v(\kappa) = v_0 + \kappa (r - v_0)$ for $\kappa \in [0, 1]$. -/
theorem exists_condensedConstraints_on_segment
    [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιy] [Fintype ιv] [Finite ιc]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {E : Matrix ιz ιx ℝ} {F : Matrix ιz ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {Gz : Matrix ιz ιv ℝ}
    {K : Matrix ιu ιx ℝ} {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ}
    (hAss1 : IsAssumption1 A B Y h) (hEq : IsEquilibriumBasis A B E F Gx Gu Gz)
    (hSchur : (A - B * K).IsSchurStable)
    (N : ℕ) {v₀ r : ιv → ℝ}
    (hv₀ : v₀ ∈ interior (admissibleRefSet C D Gx Gu Y h))
    (hr : r ∈ interior (admissibleRefSet C D Gx Gu Y h)) :
    ∃ (m : ℕ) (M : Matrix (Fin m) (Fin N × ιu) ℝ)
      (Lx : Matrix (Fin m) ιx ℝ) (Lv : Matrix (Fin m) ιv ℝ) (b : Fin m → ℝ),
      ∀ (κ : ℝ), 0 ≤ κ → κ ≤ 1 → ∀ (x : ιx → ℝ) (μ : Fin N → (ιu → ℝ)),
        IsMPCFeasible A B C D Gx Gu K Y h N x (v₀ + κ • (r - v₀)) μ ↔
          ∀ i : Fin m, 0 ≤ (M *ᵥ (fun p : Fin N × ιu ↦ μ p.1 p.2) +
            (Lx *ᵥ x + Lv *ᵥ (v₀ + κ • (r - v₀)) + b)) i := by
  let seg : ℝ → (ιv → ℝ) := fun κ ↦ v₀ + κ • (r - v₀)
  have hSegCont : Continuous seg := continuous_const.add (continuous_id.smul continuous_const)
  have hKVc : IsCompact (seg '' Set.Icc (0 : ℝ) 1) := isCompact_Icc.image hSegCont
  have hKV : seg '' Set.Icc (0 : ℝ) 1 ⊆ interior (admissibleRefSet C D Gx Gu Y h) := by
    rintro _ ⟨κ, ⟨hκ0, hκ1⟩, rfl⟩
    have hEqSeg : seg κ = (1 - κ) • v₀ + κ • r := by
      ext j
      simp only [seg, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hEqSeg]
    exact (convex_admissibleRefSet C D Gx Gu Y h).interior hv₀ hr
      (sub_nonneg.mpr hκ1) hκ0 (sub_add_cancel 1 κ)
  obtain ⟨kStar, hkStar⟩ := exists_kStar_maxAdmissibleSet_on_compact hAss1 hSchur hKVc hKV
  obtain ⟨m, M, L, b, hRep⟩ := condensedConstraints_of_kStar C D K Y h hEq N kStar
  let Lx : Matrix (Fin m) ιx ℝ := Matrix.of fun i j ↦ L i (Sum.inl j)
  let Lv : Matrix (Fin m) ιv ℝ := Matrix.of fun i l ↦ L i (Sum.inr l)
  refine ⟨m, M, Lx, Lv, b, fun κ hκ0 hκ1 x μ ↦ ?_⟩
  have hSplit : ∀ v : ιv → ℝ, L *ᵥ Sum.elim x v = Lx *ᵥ x + Lv *ᵥ v := fun v ↦ by
    ext i
    simp only [Lx, Lv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Matrix.of_apply, Pi.add_apply]
  rw [← hSplit (v₀ + κ • (r - v₀))]
  exact hRep (seg κ) (hkStar (seg κ) ⟨κ, ⟨hκ0, hκ1⟩, rfl⟩) x μ

end FixedRefCondensedPolyhedron

end Papers.arxiv_2205_05648
