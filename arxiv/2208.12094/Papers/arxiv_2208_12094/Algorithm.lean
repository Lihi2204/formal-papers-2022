module

/- Source paper attribution (adapted work):
Manuel Berkemeier, Sebastian Peitz, "Multi-Objective Trust-Region Filter Method for Nonlinear
Constraints using Inexact Gradients", arXiv:2208.12094 (v2, 2023-04-19),
https://arxiv.org/abs/2208.12094. Copyright © 2022 Manuel Berkemeier, Sebastian Peitz.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2208_12094.Filter
public import Papers.arxiv_2208_12094.FullyLinear
public import Papers.arxiv_2208_12094.Optimality
public import Papers.arxiv_2208_12094.Subproblems

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Algorithm Specification, Standing Assumptions, Criticality Routine, and Loop Invariants

Formalization of the algorithmic parameters, standing assumptions, Criticality Routine, trust-region
filter algorithm, and core loop invariants from Manuel Berkemeier and Sebastian Peitz,
*Multi-Objective Trust-Region Filter Method for Nonlinear Constraints using Inexact Gradients*
(`arXiv:2208.12094v2`).

## Main declarations

- **Algorithmic parameters**: `AlgorithmConstants` and derived positivity/ordering lemmas.
- **Standing assumptions**: `IsNormalStep.unique`, `AssNormalStepExistsBounded`,
  `AssNormalStepExistsBounded.eq_zero_of_feasible`, `AssHessNormBounded`,
  `assHessNormBounded_of_fderiv_gradient_le`, `AssSufficientDecrease`,
  `AssSufficientDecrease.modCrit_bound`, `AssClosedBoundedSmooth` (restriction, continuity of
  `maxScalar` and `infeasibility`, uniform bounds, open `C^2` neighborhoods, and convergent
  subsequences).
- **Criticality Routine**: `CriticalityRoutineFinite` and `CriticalityRoutineInfinite` with
  geometric radius, compatibility, criticality, and convergence lemmas.
- **Trust-Region Filter Algorithm and invariants**: `TrustRegionFilterRun`, `NormalStepsBounded`,
  `filterSeq_add`, `filterSeq_keep`, `isAcceptablePair_seq`, `mem_filterSeq_of_mem_filterIndices`,
  `infeasibility_pos_of_mem_filterIndices`, `nonFilter_step_eq_or_decrease`,
  `Δ_le_ΔBar_next_div_γ₀`, `not_critExitedByBreak_of_θ_small`, `hasCoveringRadii`,
  `exists_tail_outside_finite`, `chiTwo_equiv_chi`, `chiTwo_nonneg`, `chi_nonneg`, and
  `exists_filterIndices_tail`.

## Source correspondence

Anchored to (`arXiv:2208.12094v2`):
`multiobjective_trust_region_filter_method_for_nonlinear_constraints_using_inexact_gradients.tex`

- Assumption 5 (`.tex:1092-1100`): `AssNormalStepExistsBounded`,
  `TrustRegionFilterRun.NormalStepsBounded`.
- Assumption 7 (`.tex:1252-1264`): `AssHessNormBounded`, `assHessNormBounded_of_fderiv_gradient_le`.
- Assumption 8 and Corollary 1 (`.tex:1270-1332`):
  `AssSufficientDecrease`, `AssSufficientDecrease.modCrit_bound`.
- Assumption 9 (`.tex:1632-1635`): `AssClosedBoundedSmooth`.
- Section 3 parameter table, initialization, compatibility, restoration, descent, criticality,
  acceptance, filter test, iterate updates, and model updates (`.tex:1379-1456`):
  `AlgorithmConstants`, `TrustRegionFilterRun`.
- Criticality Routine and Eq. `(3.2)` (`.tex:1477-1562`, `.tex:1514`):
  `CriticalityRoutineFinite`, `CriticalityRoutineInfinite`.

## Formalization Notes

1. **Criticality-test infeasibility threshold**: The parameter table writes `0 ≤ ε_θ ≤ δ_n`, while
   the criticality test requires strict inequality `θ_k < ε_θ` and the convergence analysis
   deduces `θ_k < ε_θ` from `θ_k → 0`; we require `0 < εθ ≤ δn`.
2. **Trust-region radius growth cap**: On very successful steps (Step 7, `.tex:1442-1450`), the
   iterate update writes `ΔBar_{k+1} ∈ [Δ_k, max {γ_2 Δ_k, Δ_max}]`, which would allow
   `ΔBar_{k+1} > Δ_max`; we use `min (γ_2 * Δ_k) Δ_max`.
3. **Surrogate Hessian bound domain**: The source restricts the
   Hessian bound to `L̂_k(x^k) ∩ B_k`, whereas the normal-step objective bound applies Taylor's
   theorem on `[x^k, x_n^k]`, which leaves `L̂_k(x^k)` when `x^k` is infeasible.
   `AssHessNormBounded` requires differentiability and `H`-Lipschitz gradient on all of
   `trustRegionBall (νTr k) (xSeq k) (ΔSeq k)`.
4. **Tangential step-size positivity (Assumption 8 vs. Step 5 acceptance test)**:
   The sufficient-decrease assumption writes `σ_k ≥ 0`, whereas the acceptance test requires
   `σ_k > 0`; `TrustRegionFilterRun` enforces `0 < σSeq k`.
-/

public section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2208_12094

/-! ### 1. Algorithmic Parameters -/

/-- Algorithmic constants from Berkemeier–Peitz (`arXiv:2208.12094v2`). The source parameter table
writes `0 ≤ εθ ≤ δn`, whereas the criticality test checks `θ_k < εθ` and the convergence analysis
deduces `θ_k < εθ` from `θ_k → 0`, so we require `0 < εθ ≤ δn`. -/
structure AlgorithmConstants where
  /-- Initial trust-region radius `ΔInit > 0`. -/
  ΔInit : ℝ
  /-- Maximum trust-region radius `ΔMax ≥ ΔInit`. -/
  ΔMax : ℝ
  hΔInit_pos : 0 < ΔInit
  hΔInit_le : ΔInit ≤ ΔMax
  /-- Lower trust-region shrinking factor `γ₀ ∈ (0, γ₁]`. -/
  γ₀ : ℝ
  /-- Upper trust-region shrinking factor `γ₁ ∈ [γ₀, 1)`. -/
  γ₁ : ℝ
  /-- Trust-region expansion factor `γ₂ ≥ 1`. -/
  γ₂ : ℝ
  hγ₀_pos : 0 < γ₀
  hγ₀_le_γ₁ : γ₀ ≤ γ₁
  hγ₁_lt_one : γ₁ < 1
  hone_le_γ₂ : 1 ≤ γ₂
  /-- Minimum acceptable trial-step ratio threshold `ν₁ ∈ (0, ν₀]`. -/
  ν₁ : ℝ
  /-- Very-successful trial-step ratio threshold `ν₀ ∈ [ν₁, 1)`. -/
  ν₀ : ℝ
  hν₁_pos : 0 < ν₁
  hν₁_le_ν₀ : ν₁ ≤ ν₀
  hν₀_lt_one : ν₀ < 1
  /-- Constraint-violation threshold `δn > 0` for normal-step existence. -/
  δn : ℝ
  /-- Linear upper-bound constant `cUbn > 0` relating `‖n_k‖` to `θ_k`. -/
  cUbn : ℝ
  hδn_pos : 0 < δn
  hcUbn_pos : 0 < cUbn
  /-- Criticality-test threshold `εχ ∈ (0, 1)`. -/
  εχ : ℝ
  /-- Criticality-test infeasibility threshold `εθ ∈ (0, δn]`. -/
  εθ : ℝ
  hεχ_pos : 0 < εχ
  hεχ_lt_one : εχ < 1
  hεθ_pos : 0 < εθ
  hεθ_le_δn : εθ ≤ δn
  /-- Normal-step compatibility radius fraction `cDelta ∈ (0, 1)`. -/
  cDelta : ℝ
  /-- Normal-step compatibility scaling factor `cMu > 0`. -/
  cMu : ℝ
  /-- Normal-step compatibility exponent `μ ∈ (0, 1)`. -/
  μ : ℝ
  hcDelta_pos : 0 < cDelta
  hcDelta_lt_one : cDelta < 1
  hcMu_pos : 0 < cMu
  hμ_pos : 0 < μ
  hμ_lt_one : μ < 1
  /-- Switching-condition scaling constant `κθ ∈ (0, 1)`. -/
  κθ : ℝ
  /-- Switching-condition exponent `ψ > 1 / (1 + μ)`. -/
  ψ : ℝ
  hκθ_pos : 0 < κθ
  hκθ_lt_one : κθ < 1
  hψ_gt : 1 / (1 + μ) < ψ
  /-- Criticality Routine lower-radius factor `B ∈ (0, M)`. -/
  B : ℝ
  /-- Criticality Routine stopping factor `M > B`. -/
  M : ℝ
  /-- Criticality Routine radius backtracking factor `α ∈ (0, 1)`. -/
  α : ℝ
  hB_pos : 0 < B
  hB_lt_M : B < M
  hα_pos : 0 < α
  hα_lt_one : α < 1
  /-- Sufficient-decrease constant `cSd ∈ (0, 1)`. -/
  cSd : ℝ
  /-- Sufficient-decrease Hessian/norm denominator `W ≥ 1`. -/
  W : ℝ
  hcSd_pos : 0 < cSd
  hcSd_lt_one : cSd < 1
  hW_ge_one : 1 ≤ W
  /-- Filter envelope margin `γθ ∈ (0, 1)`. -/
  γθ : ℝ
  hγθ_pos : 0 < γθ
  hγθ_lt_one : γθ < 1

namespace AlgorithmConstants

variable (cfg : AlgorithmConstants)

lemma hΔMax_pos : 0 < cfg.ΔMax := lt_of_lt_of_le cfg.hΔInit_pos cfg.hΔInit_le
lemma hM_pos : 0 < cfg.M := cfg.hB_pos.trans cfg.hB_lt_M
lemma hW_pos : 0 < cfg.W := lt_of_lt_of_le zero_lt_one cfg.hW_ge_one
lemma hψ_pos : 0 < cfg.ψ := lt_trans (div_pos zero_lt_one (by linarith [cfg.hμ_pos])) cfg.hψ_gt
lemma hψ_mul_gt_one : 1 < cfg.ψ * (1 + cfg.μ) := by
  have h1 := (div_lt_iff₀ (by linarith [cfg.hμ_pos] : 0 < 1 + cfg.μ)).mp cfg.hψ_gt; linarith
lemma hψ_mul_sub_one_pos : 0 < cfg.ψ * (1 + cfg.μ) - 1 := sub_pos.mpr cfg.hψ_mul_gt_one
lemma hone_sub_γθ_pos : 0 < 1 - cfg.γθ := sub_pos.mpr cfg.hγθ_lt_one
lemma hone_sub_γθ_lt_one : 1 - cfg.γθ < 1 := sub_lt_self 1 cfg.hγθ_pos
lemma hone_sub_ν₀_pos : 0 < 1 - cfg.ν₀ := sub_pos.mpr cfg.hν₀_lt_one
lemma hγ₀_lt_one : cfg.γ₀ < 1 := lt_of_le_of_lt cfg.hγ₀_le_γ₁ cfg.hγ₁_lt_one
lemma hγ₁_pos : 0 < cfg.γ₁ := lt_of_lt_of_le cfg.hγ₀_pos cfg.hγ₀_le_γ₁
lemma hγ₂_pos : 0 < cfg.γ₂ := lt_of_lt_of_le zero_lt_one cfg.hone_le_γ₂
lemma hν₀_pos : 0 < cfg.ν₀ := lt_of_lt_of_le cfg.hν₁_pos cfg.hν₁_le_ν₀

end AlgorithmConstants

/-! ### 2. Standing Assumptions -/

section StandingAssumptions

variable {n K M P : ℕ}

/-- Uniqueness of the minimum-Euclidean-norm normal step on the convex approximate linearized
feasible set, proved via the parallelogram law in `EuclideanSpace ℝ (Fin n)`. -/
theorem IsNormalStep.unique {mh : Fin M → EuclideanSpace ℝ (Fin n) → ℝ}
    {mg : Fin P → EuclideanSpace ℝ (Fin n) → ℝ} {x n₁ n₂ : EuclideanSpace ℝ (Fin n)}
    (h₁ : IsNormalStep mh mg x n₁) (h₂ : IsNormalStep mh mg x n₂) : n₁ = n₂ := by
  have hmid : x + (1 / 2 : ℝ) • (n₁ + n₂) ∈ approxLinearizedFeasibleSet mh mg x := by
    have hcomb : x + (1 / 2 : ℝ) • (n₁ + n₂) =
        (1 / 2 : ℝ) • (x + n₁) + (1 / 2 : ℝ) • (x + n₂) := by
      have hx : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x = x := by rw [← add_smul]; norm_num
      calc x + (1 / 2 : ℝ) • (n₁ + n₂)
          = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x + ((1 / 2 : ℝ) • n₁ + (1 / 2 : ℝ) • n₂) := by
            rw [hx, smul_add]
        _ = (1 / 2 : ℝ) • (x + n₁) + (1 / 2 : ℝ) • (x + n₂) := by simp only [smul_add]; abel
    rw [hcomb]
    exact convex_approxLinearizedFeasibleSet mh mg x h₁.mem h₂.mem (by norm_num) (by norm_num)
      (by norm_num)
  have hle1 : ‖n₁‖ ^ 2 ≤ ‖n₂‖ ^ 2 := h₁.norm_sq_le h₂.mem
  have hle2 : ‖n₂‖ ^ 2 ≤ ‖n₁‖ ^ 2 := h₂.norm_sq_le h₁.mem
  have hmid_le : ‖n₁‖ ^ 2 ≤ ‖(1 / 2 : ℝ) • (n₁ + n₂)‖ ^ 2 := h₁.norm_sq_le hmid
  rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow] at hmid_le
  have hpar := parallelogram_law_with_norm ℝ n₁ n₂
  have hdiff0 : ‖n₁ - n₂‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖n₁ - n₂‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hdiff0 (sq_nonneg ‖n₁ - n₂‖))))

/-- Normal-step existence and bound: whenever
`prob.infeasibility x ≤ δn`, a normal step `nStep` exists with
`νTr nStep ≤ cUbn * prob.infeasibility x`. -/
def AssNormalStepExistsBounded (prob : MultiobjectiveProblem n K M P) (δn cUbn : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (νTr : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (mh : Fin M → EuclideanSpace ℝ (Fin n) → ℝ)
    (mg : Fin P → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  prob.infeasibility x ≤ δn →
    ∃ nStep : EuclideanSpace ℝ (Fin n),
      IsNormalStep mh mg x nStep ∧ νTr nStep ≤ cUbn * prob.infeasibility x

lemma assNormalStepExistsBounded_def (prob : MultiobjectiveProblem n K M P) (δn cUbn : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (νTr : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (mh : Fin M → EuclideanSpace ℝ (Fin n) → ℝ) (mg : Fin P → EuclideanSpace ℝ (Fin n) → ℝ) :
    AssNormalStepExistsBounded prob δn cUbn x νTr mh mg = (prob.infeasibility x ≤ δn →
      ∃ nStep, IsNormalStep mh mg x nStep ∧ νTr nStep ≤ cUbn * prob.infeasibility x) := by rfl

@[grind =]
lemma assNormalStepExistsBounded_iff (prob : MultiobjectiveProblem n K M P) (δn cUbn : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (νTr : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (mh : Fin M → EuclideanSpace ℝ (Fin n) → ℝ) (mg : Fin P → EuclideanSpace ℝ (Fin n) → ℝ) :
    AssNormalStepExistsBounded prob δn cUbn x νTr mh mg ↔ (prob.infeasibility x ≤ δn →
      ∃ nStep, IsNormalStep mh mg x nStep ∧ νTr nStep ≤ cUbn * prob.infeasibility x) := by
  rw [assNormalStepExistsBounded_def prob δn cUbn x νTr mh mg]

/-- At a feasible point (`prob.infeasibility x = 0`), under `AssNormalStepExistsBounded` with
`0 ≤ δn` and an equivalent seminorm `νTr`, every normal step at `x` vanishes. -/
theorem AssNormalStepExistsBounded.eq_zero_of_feasible
    {prob : MultiobjectiveProblem n K M P} {δn cUbn c : ℝ}
    {x nStep : EuclideanSpace ℝ (Fin n)} {νTr : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {mh : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {mg : Fin P → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : AssNormalStepExistsBounded prob δn cUbn x νTr mh mg)
    (hδn : 0 ≤ δn) (hθ : prob.infeasibility x = 0)
    (hν : IsEquivNorm c νTr) (hn : IsNormalStep mh mg x nStep) : nStep = 0 := by
  obtain ⟨n₀, hn₀, hbd⟩ := (assNormalStepExistsBounded_iff ..).mp h (by linarith)
  have hn₀_zero : n₀ = 0 :=
    hν.eq_zero_iff.mp (le_antisymm (by simpa [hθ] using hbd) (apply_nonneg νTr n₀))
  exact (hn.unique hn₀).trans hn₀_zero

/-- Uniform surrogate Hessian norm bound: every objective
surrogate `mf k l` is differentiable with `H`-Lipschitz gradient on the trust-region ball
`trustRegionBall (νTr k) (xSeq k) (ΔSeq k)`. -/
def AssHessNormBounded (mf : ℕ → Fin K → EuclideanSpace ℝ (Fin n) → ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (ΔSeq : ℕ → ℝ)
    (νTr : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (H : ℝ) : Prop :=
  0 < H ∧ ∀ k l,
    (∀ z ∈ trustRegionBall (νTr k) (xSeq k) (ΔSeq k), DifferentiableAt ℝ (mf k l) z) ∧
    LipschitzOnWith (Real.toNNReal H) (gradient (mf k l))
      (trustRegionBall (νTr k) (xSeq k) (ΔSeq k))

lemma assHessNormBounded_def (mf : ℕ → Fin K → EuclideanSpace ℝ (Fin n) → ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (ΔSeq : ℕ → ℝ)
    (νTr : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (H : ℝ) :
    AssHessNormBounded mf xSeq ΔSeq νTr H = (0 < H ∧ ∀ k l,
      (∀ z ∈ trustRegionBall (νTr k) (xSeq k) (ΔSeq k), DifferentiableAt ℝ (mf k l) z) ∧
      LipschitzOnWith (Real.toNNReal H) (gradient (mf k l))
        (trustRegionBall (νTr k) (xSeq k) (ΔSeq k))) := by rfl

@[grind =]
lemma assHessNormBounded_iff (mf : ℕ → Fin K → EuclideanSpace ℝ (Fin n) → ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (ΔSeq : ℕ → ℝ)
    (νTr : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (H : ℝ) :
    AssHessNormBounded mf xSeq ΔSeq νTr H ↔ 0 < H ∧ ∀ k l,
      (∀ z ∈ trustRegionBall (νTr k) (xSeq k) (ΔSeq k), DifferentiableAt ℝ (mf k l) z) ∧
      LipschitzOnWith (Real.toNNReal H) (gradient (mf k l))
        (trustRegionBall (νTr k) (xSeq k) (ΔSeq k)) := Iff.rfl

private lemma differentiableAt_gradient_of_contDiffAt {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ z) :
    DifferentiableAt ℝ (gradient φ) z := by
  let dualInv : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      map_add' := fun u v ↦ map_add _ u v
      map_smul' := fun c u ↦ by simp
      cont := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous }
  have hgrad_eq : gradient φ = fun w ↦ dualInv (fderiv ℝ φ w) := rfl
  rw [hgrad_eq]
  exact dualInv.differentiableAt.comp z
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))

/-- Derivation of `AssHessNormBounded` from `C^2` regularity and a uniform operator-norm bound
`‖fderiv ℝ (gradient (mf k l)) z‖ ≤ H` on each trust-region ball. -/
theorem assHessNormBounded_of_fderiv_gradient_le
    {mf : ℕ → Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {ΔSeq : ℕ → ℝ}
    {νTr : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin n))} {H : ℝ} (hH : 0 < H)
    (hC2 : ∀ k l, ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ trustRegionBall (νTr k) (xSeq k) (ΔSeq k) ⊆ U ∧ ContDiffOn ℝ 2 (mf k l) U)
    (hbound : ∀ k l, ∀ z ∈ trustRegionBall (νTr k) (xSeq k) (ΔSeq k),
      ‖fderiv ℝ (gradient (mf k l)) z‖ ≤ H) :
    AssHessNormBounded mf xSeq ΔSeq νTr H := by
  rw [assHessNormBounded_iff]
  refine ⟨hH, fun k l ↦ ?_⟩
  obtain ⟨U, hU_open, hBU, hU_C2⟩ := hC2 k l
  have hC2_at : ∀ z ∈ trustRegionBall (νTr k) (xSeq k) (ΔSeq k), ContDiffAt ℝ 2 (mf k l) z :=
    fun z hz ↦ hU_C2.contDiffAt (hU_open.mem_nhds (hBU hz))
  refine ⟨fun z hz ↦ (hC2_at z hz).differentiableAt (by norm_num), ?_⟩
  refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun z hz ↦ differentiableAt_gradient_of_contDiffAt (hC2_at z hz))
    (fun z hz ↦ ?_) (convex_trustRegionBall (νTr k) (xSeq k) (ΔSeq k))
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal H hH.le]
  exact hbound k l z hz

/-- Tangential sufficient decrease assumption: on every
non-restoration iteration `k`, the tangential step yields sufficient decrease of `maxScalar (mf k)`
relative to `ω₂`. -/
def AssSufficientDecrease [NeZero K]
    (mf : ℕ → Fin K → EuclideanSpace ℝ (Fin n) → ℝ)
    (mg : ℕ → Fin P → EuclideanSpace ℝ (Fin n) → ℝ)
    (mh : ℕ → Fin M → EuclideanSpace ℝ (Fin n) → ℝ)
    (xSeq nSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (σSeq ΔSeq : ℕ → ℝ) (restoreIndices : Set ℕ) (cSd W : ℝ) : Prop :=
  ∀ k ∉ restoreIndices,
    let xN := xSeq k + nSeq k
    let ω₂ := critVal (mf k) xN (approxLinearizedFeasibleSet (mh k) (mg k) (xSeq k))
      (normTwoSeminorm n)
    cSd * ω₂ * min (ω₂ / W) (min (ΔSeq k) 1) ≤
      maxScalar (mf k) xN - maxScalar (mf k) (xN + σSeq k • dSeq k)

lemma assSufficientDecrease_def [NeZero K]
    (mf : ℕ → Fin K → EuclideanSpace ℝ (Fin n) → ℝ)
    (mg : ℕ → Fin P → EuclideanSpace ℝ (Fin n) → ℝ)
    (mh : ℕ → Fin M → EuclideanSpace ℝ (Fin n) → ℝ)
    (xSeq nSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (σSeq ΔSeq : ℕ → ℝ) (restoreIndices : Set ℕ) (cSd W : ℝ) :
    AssSufficientDecrease mf mg mh xSeq nSeq dSeq σSeq ΔSeq restoreIndices cSd W =
      (∀ k ∉ restoreIndices,
        let xN := xSeq k + nSeq k
        let ω₂ := critVal (mf k) xN (approxLinearizedFeasibleSet (mh k) (mg k) (xSeq k))
          (normTwoSeminorm n)
        cSd * ω₂ * min (ω₂ / W) (min (ΔSeq k) 1) ≤
          maxScalar (mf k) xN - maxScalar (mf k) (xN + σSeq k • dSeq k)) := by rfl

@[grind =]
lemma assSufficientDecrease_iff [NeZero K]
    (mf : ℕ → Fin K → EuclideanSpace ℝ (Fin n) → ℝ)
    (mg : ℕ → Fin P → EuclideanSpace ℝ (Fin n) → ℝ)
    (mh : ℕ → Fin M → EuclideanSpace ℝ (Fin n) → ℝ)
    (xSeq nSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (σSeq ΔSeq : ℕ → ℝ) (restoreIndices : Set ℕ) (cSd W : ℝ) :
    AssSufficientDecrease mf mg mh xSeq nSeq dSeq σSeq ΔSeq restoreIndices cSd W ↔
      (∀ k ∉ restoreIndices,
        let xN := xSeq k + nSeq k
        let ω₂ := critVal (mf k) xN (approxLinearizedFeasibleSet (mh k) (mg k) (xSeq k))
          (normTwoSeminorm n)
        cSd * ω₂ * min (ω₂ / W) (min (ΔSeq k) 1) ≤
          maxScalar (mf k) xN - maxScalar (mf k) (xN + σSeq k • dSeq k)) := Iff.rfl

/-- Modified criticality sufficient-decrease form
derived from `AssSufficientDecrease`: bounds the surrogate decrease in terms of `modCrit ω₂`. -/
theorem AssSufficientDecrease.modCrit_bound [NeZero K]
    {mf : ℕ → Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    {mg : ℕ → Fin P → EuclideanSpace ℝ (Fin n) → ℝ}
    {mh : ℕ → Fin M → EuclideanSpace ℝ (Fin n) → ℝ}
    {xSeq nSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {σSeq ΔSeq : ℕ → ℝ} {restoreIndices : Set ℕ} {cSd W : ℝ}
    (hsd : AssSufficientDecrease mf mg mh xSeq nSeq dSeq σSeq ΔSeq restoreIndices cSd W)
    (hW : 1 ≤ W) (hcSd : 0 ≤ cSd) {k : ℕ} (hk : k ∉ restoreIndices)
    (hxN : xSeq k + nSeq k ∈ approxLinearizedFeasibleSet (mh k) (mg k) (xSeq k))
    (hΔ : 0 ≤ ΔSeq k) :
    let xN := xSeq k + nSeq k
    let χ₂ := modCrit (critVal (mf k) xN (approxLinearizedFeasibleSet (mh k) (mg k) (xSeq k))
      (normTwoSeminorm n))
    cSd * χ₂ * min (χ₂ / W) (ΔSeq k) ≤
      maxScalar (mf k) xN - maxScalar (mf k) (xN + σSeq k • dSeq k) :=
  sufficient_decrease_modCrit hW hcSd (critVal_nonneg hxN (isEquivNorm_normTwoSeminorm n)) hΔ
    ((assSufficientDecrease_iff ..).mp hsd k hk)

/-- Combined compactness, covering, and Lipschitz-gradient smoothness assumption: `S` is
contained in a
compact set `Kset` on which all objective and constraint functions are `C^2` with Lipschitz
gradients. -/
def AssClosedBoundedSmooth (prob : MultiobjectiveProblem n K M P)
    (S : Set (EuclideanSpace ℝ (Fin n))) (Lf Lg Lh : ℝ) : Prop :=
  ∃ Kset : Set (EuclideanSpace ℝ (Fin n)),
    IsCompact Kset ∧ S ⊆ Kset ∧ IsProblemSmoothOn prob.obj prob.ineqCon prob.eqCon Kset Lf Lg Lh

lemma assClosedBoundedSmooth_def (prob : MultiobjectiveProblem n K M P)
    (S : Set (EuclideanSpace ℝ (Fin n))) (Lf Lg Lh : ℝ) :
    AssClosedBoundedSmooth prob S Lf Lg Lh = (∃ Kset, IsCompact Kset ∧ S ⊆ Kset ∧
      IsProblemSmoothOn prob.obj prob.ineqCon prob.eqCon Kset Lf Lg Lh) := by rfl

@[grind =]
lemma assClosedBoundedSmooth_iff (prob : MultiobjectiveProblem n K M P)
    (S : Set (EuclideanSpace ℝ (Fin n))) (Lf Lg Lh : ℝ) :
    AssClosedBoundedSmooth prob S Lf Lg Lh ↔ ∃ Kset, IsCompact Kset ∧ S ⊆ Kset ∧
      IsProblemSmoothOn prob.obj prob.ineqCon prob.eqCon Kset Lf Lg Lh := by
  rw [assClosedBoundedSmooth_def prob S Lf Lg Lh]

private lemma continuousOn_finset_sup' {ι : Type*}
    {T : Set (EuclideanSpace ℝ (Fin n))} {s : Finset ι} (hs : s.Nonempty)
    {F : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hF : ∀ i ∈ s, ContinuousOn (F i) T) :
    ContinuousOn (fun x ↦ s.sup' hs (fun i ↦ F i x)) T := by
  refine Finset.Nonempty.cons_induction (fun a ha ↦ ?_) (fun a t ha ht ih hcons ↦ ?_) hs hF
  · simpa using ha a (Finset.mem_singleton_self a)
  · have hEq : (fun x ↦ (t.cons a ha).sup' (Finset.cons_nonempty ha) (fun i ↦ F i x)) =
        fun x ↦ max (F a x) (t.sup' ht (fun i ↦ F i x)) := by
      ext x; exact Finset.sup'_cons ht (fun i ↦ F i x)
    rw [hEq]
    exact fun x hx ↦ (hcons a (Finset.mem_cons_self a t) x hx).max
      (ih (fun i hi ↦ hcons i (Finset.mem_cons_of_mem hi)) x hx)

private lemma continuousOn_maxScalar_of_smooth [NeZero K] {prob : MultiobjectiveProblem n K M P}
    {T : Set (EuclideanSpace ℝ (Fin n))} {Lf : ℝ}
    (hf : IsSmoothLipGradFamilyOn prob.obj T Lf) : ContinuousOn prob.maxScalar T := by
  have hEq : prob.maxScalar =
      fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun l ↦ prob.obj l x) :=
    funext fun x ↦ prob.maxScalar_def x
  rw [hEq]
  rw [isSmoothLipGradFamilyOn_def] at hf
  exact continuousOn_finset_sup' Finset.univ_nonempty
    fun l _ ↦ (hf.2 l).differentiableOn.continuousOn

private lemma continuousOn_finMaxZero {m : ℕ} {T : Set (EuclideanSpace ℝ (Fin n))}
    {F : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hF : ∀ i, ContinuousOn (F i) T) :
    ContinuousOn (fun x ↦ finMaxZero (fun i ↦ F i x)) T := by
  have hEq : (fun x ↦ finMaxZero (fun i ↦ F i x)) =
      fun x ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun o : Option (Fin m) ↦ Option.elim o 0 (fun i ↦ F i x)) :=
    funext fun x ↦ finMaxZero_def (fun i ↦ F i x)
  rw [hEq]
  refine continuousOn_finset_sup' Finset.univ_nonempty fun o _ ↦ ?_
  cases o with
  | none => exact continuousOn_const
  | some i => exact hF i

private lemma continuousOn_infeasibility_of_smooth {prob : MultiobjectiveProblem n K M P}
    {T : Set (EuclideanSpace ℝ (Fin n))} {Lg Lh : ℝ}
    (hg : IsSmoothLipGradFamilyOn prob.ineqCon T Lg)
    (hh : IsSmoothLipGradFamilyOn prob.eqCon T Lh) : ContinuousOn prob.infeasibility T := by
  have hEq : prob.infeasibility = fun x ↦
      max (finMaxZero fun i ↦ |prob.eqCon i x|) (finMaxZero fun j ↦ prob.ineqCon j x) :=
    funext fun x ↦ prob.infeasibility_def x
  rw [hEq]
  rw [isSmoothLipGradFamilyOn_def] at hg hh
  exact fun x hx ↦
    (continuousOn_finMaxZero (fun i ↦ (hh.2 i).differentiableOn.continuousOn.abs) x hx).max
      (continuousOn_finMaxZero (fun j ↦ (hg.2 j).differentiableOn.continuousOn) x hx)

private lemma exists_open_contDiffOn_of_smooth {prob : MultiobjectiveProblem n K M P}
    {Kset : Set (EuclideanSpace ℝ (Fin n))} {Lf Lg Lh : ℝ}
    (hsmooth : IsProblemSmoothOn prob.obj prob.ineqCon prob.eqCon Kset Lf Lg Lh)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Kset) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ x ∈ U ∧
      (∀ l, ContDiffOn ℝ 2 (prob.obj l) U) ∧
      (∀ i, ContDiffOn ℝ 2 (prob.eqCon i) U) ∧
      (∀ j, ContDiffOn ℝ 2 (prob.ineqCon j) U) := by
  rw [isProblemSmoothOn_def, isSmoothLipGradFamilyOn_def, isSmoothLipGradFamilyOn_def,
    isSmoothLipGradFamilyOn_def] at hsmooth
  rcases hsmooth with ⟨hf, hg, hh⟩
  choose Uf hUf_open hKUf hUf_C2 _ using fun l ↦ ((isSmoothLipGradOn_def ..).mp (hf.2 l)).2
  choose Ug hUg_open hKUg hUg_C2 _ using fun j ↦ ((isSmoothLipGradOn_def ..).mp (hg.2 j)).2
  choose Uh hUh_open hKUh hUh_C2 _ using fun i ↦ ((isSmoothLipGradOn_def ..).mp (hh.2 i)).2
  let U : Set (EuclideanSpace ℝ (Fin n)) := (⋂ l, Uf l) ∩ (⋂ j, Ug j) ∩ (⋂ i, Uh i)
  have hU_open : IsOpen U :=
    ((isOpen_iInter_of_finite hUf_open).inter (isOpen_iInter_of_finite hUg_open)).inter
      (isOpen_iInter_of_finite hUh_open)
  have hxU : x ∈ U :=
    ⟨⟨Set.mem_iInter.mpr fun l ↦ hKUf l hx, Set.mem_iInter.mpr fun j ↦ hKUg j hx⟩,
      Set.mem_iInter.mpr fun i ↦ hKUh i hx⟩
  refine ⟨U, hU_open, hxU, ?_, ?_, ?_⟩
  · exact fun l ↦ (hUf_C2 l).mono (fun _ hz ↦ Set.mem_iInter.mp hz.1.1 l)
  · exact fun i ↦ (hUh_C2 i).mono (fun _ hz ↦ Set.mem_iInter.mp hz.2 i)
  · exact fun j ↦ (hUg_C2 j).mono (fun _ hz ↦ Set.mem_iInter.mp hz.1.2 j)

namespace AssClosedBoundedSmooth

/-- Restricting smoothness from the compact superset `Kset` down to `S`. -/
theorem isProblemSmoothOn {prob : MultiobjectiveProblem n K M P}
    {S : Set (EuclideanSpace ℝ (Fin n))} {Lf Lg Lh : ℝ}
    (h : AssClosedBoundedSmooth prob S Lf Lg Lh) :
    IsProblemSmoothOn prob.obj prob.ineqCon prob.eqCon S Lf Lg Lh := by
  obtain ⟨_, _, hSK, hsm⟩ := (assClosedBoundedSmooth_iff ..).mp h
  rw [isProblemSmoothOn_def, isSmoothLipGradFamilyOn_def, isSmoothLipGradFamilyOn_def,
    isSmoothLipGradFamilyOn_def] at hsm ⊢
  rcases hsm with ⟨hf, hg, hh⟩
  exact ⟨⟨hf.1, fun l ↦ (hf.2 l).mono hSK⟩, ⟨hg.1, fun j ↦ (hg.2 j).mono hSK⟩,
    ⟨hh.1, fun i ↦ (hh.2 i).mono hSK⟩⟩

/-- Continuity of `prob.maxScalar` on `S` under `AssClosedBoundedSmooth`. -/
theorem continuousOn_maxScalar [NeZero K] {prob : MultiobjectiveProblem n K M P}
    {S : Set (EuclideanSpace ℝ (Fin n))} {Lf Lg Lh : ℝ}
    (h : AssClosedBoundedSmooth prob S Lf Lg Lh) : ContinuousOn prob.maxScalar S :=
  continuousOn_maxScalar_of_smooth ((isProblemSmoothOn_def ..).mp h.isProblemSmoothOn).1

/-- Continuity of `prob.infeasibility` on `S` under `AssClosedBoundedSmooth`. -/
theorem continuousOn_infeasibility {prob : MultiobjectiveProblem n K M P}
    {S : Set (EuclideanSpace ℝ (Fin n))} {Lf Lg Lh : ℝ}
    (h : AssClosedBoundedSmooth prob S Lf Lg Lh) : ContinuousOn prob.infeasibility S :=
  continuousOn_infeasibility_of_smooth
    ((isProblemSmoothOn_def ..).mp h.isProblemSmoothOn).2.1
    ((isProblemSmoothOn_def ..).mp h.isProblemSmoothOn).2.2

/-- Any sequence in `S` has uniformly bounded objective scalarization `prob.maxScalar`. -/
theorem exists_bounds_maxScalar [NeZero K] {prob : MultiobjectiveProblem n K M P}
    {S : Set (EuclideanSpace ℝ (Fin n))} {Lf Lg Lh : ℝ}
    (h : AssClosedBoundedSmooth prob S Lf Lg Lh)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hx : ∀ k, xSeq k ∈ S) :
    ∃ fmin fmax : ℝ, ∀ k, fmin ≤ prob.maxScalar (xSeq k) ∧ prob.maxScalar (xSeq k) ≤ fmax := by
  obtain ⟨Kset, hK_comp, hSK, hsmooth⟩ := (assClosedBoundedSmooth_iff ..).mp h
  rw [isProblemSmoothOn_def] at hsmooth
  have hK_ne : Kset.Nonempty := ⟨xSeq 0, hSK (hx 0)⟩
  have hcont := continuousOn_maxScalar_of_smooth hsmooth.1
  obtain ⟨xMin, _, hmin⟩ := hK_comp.exists_isMinOn hK_ne hcont
  obtain ⟨xMax, _, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hcont
  exact ⟨prob.maxScalar xMin, prob.maxScalar xMax,
    fun k ↦ ⟨hmin (hSK (hx k)), hmax (hSK (hx k))⟩⟩

/-- Any sequence in `S` has uniformly bounded constraint violation `prob.infeasibility`. -/
theorem exists_bound_infeasibility {prob : MultiobjectiveProblem n K M P}
    {S : Set (EuclideanSpace ℝ (Fin n))} {Lf Lg Lh : ℝ}
    (h : AssClosedBoundedSmooth prob S Lf Lg Lh)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hx : ∀ k, xSeq k ∈ S) :
    ∃ θmax : ℝ, ∀ k, prob.infeasibility (xSeq k) ≤ θmax := by
  obtain ⟨Kset, hK_comp, hSK, hsmooth⟩ := (assClosedBoundedSmooth_iff ..).mp h
  rw [isProblemSmoothOn_def] at hsmooth
  have hK_ne : Kset.Nonempty := ⟨xSeq 0, hSK (hx 0)⟩
  have hcont := continuousOn_infeasibility_of_smooth hsmooth.2.1 hsmooth.2.2
  obtain ⟨xMax, _, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hcont
  exact ⟨prob.infeasibility xMax, fun k ↦ hmax (hSK (hx k))⟩

/-- Every point `x ∈ S` admits a common open neighborhood `U` on which all objective and
constraint functions are `C^2`. -/
theorem exists_open_contDiffOn {prob : MultiobjectiveProblem n K M P}
    {S : Set (EuclideanSpace ℝ (Fin n))} {Lf Lg Lh : ℝ}
    (h : AssClosedBoundedSmooth prob S Lf Lg Lh)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ x ∈ U ∧
      (∀ l, ContDiffOn ℝ 2 (prob.obj l) U) ∧
      (∀ i, ContDiffOn ℝ 2 (prob.eqCon i) U) ∧
      (∀ j, ContDiffOn ℝ 2 (prob.ineqCon j) U) := by
  obtain ⟨_, _, hSK, hsmooth⟩ := (assClosedBoundedSmooth_iff ..).mp h
  exact exists_open_contDiffOn_of_smooth hsmooth (hSK hx)

/-- Every sequence in `S` admits a convergent subsequence `xSeq ∘ φ → xBar` such that all
objective and constraint functions are `C^2` on a common open neighborhood of `xBar`. -/
theorem exists_convergent_subseq {prob : MultiobjectiveProblem n K M P}
    {S : Set (EuclideanSpace ℝ (Fin n))} {Lf Lg Lh : ℝ}
    (h : AssClosedBoundedSmooth prob S Lf Lg Lh)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hx : ∀ k, xSeq k ∈ S) :
    ∃ (xBar : EuclideanSpace ℝ (Fin n)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (xSeq ∘ φ) atTop (𝓝 xBar) ∧
        ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ xBar ∈ U ∧
          (∀ l, ContDiffOn ℝ 2 (prob.obj l) U) ∧
          (∀ j, ContDiffOn ℝ 2 (prob.ineqCon j) U) ∧
          (∀ i, ContDiffOn ℝ 2 (prob.eqCon i) U) := by
  obtain ⟨Kset, hK_comp, hSK, hsmooth⟩ := (assClosedBoundedSmooth_iff ..).mp h
  obtain ⟨xBar, hxBar_K, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq fun k ↦ hSK (hx k)
  obtain ⟨U, hU_open, hxBar_U, hUf, hUh, hUg⟩ := exists_open_contDiffOn_of_smooth hsmooth hxBar_K
  exact ⟨xBar, φ, hφ_mono, hφ_lim, U, hU_open, hxBar_U, hUf, hUg, hUh⟩

end AssClosedBoundedSmooth

end StandingAssumptions

/-! ### 3. Criticality Routine Structures and Lemmas -/

section CriticalityRoutine

/-- A finite execution of the Criticality Routine at iterate `x` and preliminary radius
`ΔBar > 0`, terminating after `J` geometric shrink steps either because `δ_J ≤ M χ_J` or via
`BREAK` when no compatible normal step exists for `α δ_J`. -/
structure CriticalityRoutineFinite (n K M P : ℕ) [NeZero K]
    (prob : MultiobjectiveProblem n K M P) (C : AlgorithmConstants)
    (x : EuclideanSpace ℝ (Fin n)) (ΔBar : ℝ)
    (νTr νProb : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) where
  hΔBar_pos : 0 < ΔBar
  /-- Number of geometric radius-shrinking iterations completed before exit. -/
  J : ℕ
  /-- Sequence of loop trust-region radii `δ_j` for `j = 0, …, J`. -/
  δ : Fin (J + 1) → ℝ
  hδ0 : δ 0 = ΔBar
  hδ_step : ∀ j : Fin J, δ j.succ = C.α * δ j.castSucc
  /-- Objective surrogate models at each Criticality Routine sub-iteration `j`. -/
  mf : Fin (J + 1) → Fin K → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Inequality constraint surrogate models at each sub-iteration `j`. -/
  mg : Fin (J + 1) → Fin P → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Equality constraint surrogate models at each sub-iteration `j`. -/
  mh : Fin (J + 1) → Fin M → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Compatible normal step `n_j` computed at each sub-iteration `j`. -/
  nStep : Fin (J + 1) → EuclideanSpace ℝ (Fin n)
  hnorm : ∀ j, IsNormalStep (mh j) (mg j) x (nStep j)
  hcomp : ∀ j, IsCompatibleNormalStep C.cDelta C.cMu C.μ νTr (δ j) (nStep j)
  hloop_cond : ∀ j : Fin J,
    C.M * modCrit (critVal (mf j.castSucc) (x + nStep j.castSucc)
      (approxLinearizedFeasibleSet (mh j.castSucc) (mg j.castSucc) x) νProb) < δ j.castSucc
  /-- Flag recording whether the loop exited via `BREAK` (`true`) or `δ_J ≤ M χ_J` (`false`). -/
  exitedByBreak : Bool
  hexit :
    (exitedByBreak = false ∧
      δ (Fin.last J) ≤ C.M * modCrit (critVal (mf (Fin.last J)) (x + nStep (Fin.last J))
        (approxLinearizedFeasibleSet (mh (Fin.last J)) (mg (Fin.last J)) x) νProb)) ∨
    (exitedByBreak = true ∧
      C.M * modCrit (critVal (mf (Fin.last J)) (x + nStep (Fin.last J))
        (approxLinearizedFeasibleSet (mh (Fin.last J)) (mg (Fin.last J)) x) νProb) <
        δ (Fin.last J) ∧
      ∃ mhNext mgNext,
        (∀ nNext, IsNormalStep mhNext mgNext x nNext →
          ¬ IsCompatibleNormalStep C.cDelta C.cMu C.μ νTr (C.α * δ (Fin.last J)) nNext) ∧
        AssNormalStepExistsBounded prob C.δn C.cUbn x νTr mhNext mgNext)

namespace CriticalityRoutineFinite

variable {n K M P : ℕ} [NeZero K] {prob : MultiobjectiveProblem n K M P}
  {C : AlgorithmConstants} {x : EuclideanSpace ℝ (Fin n)} {ΔBar : ℝ}
  {νTr νProb : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
  (crit : CriticalityRoutineFinite n K M P prob C x ΔBar νTr νProb)

/-- Modified criticality measure `χ_j` at loop step `j`. -/
noncomputable def chi (j : Fin (crit.J + 1)) : ℝ :=
  modCrit (critVal (crit.mf j) (x + crit.nStep j)
    (approxLinearizedFeasibleSet (crit.mh j) (crit.mg j) x) νProb)
lemma chi_def (j : Fin (crit.J + 1)) :
    crit.chi j = modCrit (critVal (crit.mf j) (x + crit.nStep j)
      (approxLinearizedFeasibleSet (crit.mh j) (crit.mg j) x) νProb) := by rfl
@[simp, grind =] lemma chi_apply (j : Fin (crit.J + 1)) :
    crit.chi j = modCrit (critVal (crit.mf j) (x + crit.nStep j)
      (approxLinearizedFeasibleSet (crit.mh j) (crit.mg j) x) νProb) := by rfl

/-- Nonnegativity of `crit.chi j` at every loop step `j` when `νProb` is norm-equivalent. -/
theorem chi_nonneg {c : ℝ} (hν : IsEquivNorm c νProb) (j : Fin (crit.J + 1)) : 0 ≤ crit.chi j :=
  modCrit_nonneg (critVal_nonneg (crit.hnorm j).mem hν)

/-- Final modified criticality value `χ_J` returned by the Criticality Routine. -/
noncomputable def finalChi : ℝ := crit.chi (Fin.last crit.J)
lemma finalChi_def : crit.finalChi = crit.chi (Fin.last crit.J) := by rfl
@[simp, grind =] lemma finalChi_eq : crit.finalChi = crit.chi (Fin.last crit.J) := by rfl

/-- Nonnegativity of `crit.finalChi` when `νProb` is norm-equivalent. -/
theorem finalChi_nonneg {c : ℝ} (hν : IsEquivNorm c νProb) : 0 ≤ crit.finalChi :=
  crit.chi_nonneg hν (Fin.last crit.J)

/-- Final radius `min (max (δ_J) (B * χ_J)) ΔBar` returned by the Criticality Routine. -/
noncomputable def finalDelta : ℝ := min (max (crit.δ (Fin.last crit.J)) (C.B * crit.finalChi)) ΔBar
lemma finalDelta_def :
    crit.finalDelta = min (max (crit.δ (Fin.last crit.J)) (C.B * crit.finalChi)) ΔBar := by rfl
@[simp, grind =] lemma finalDelta_eq :
    crit.finalDelta = min (max (crit.δ (Fin.last crit.J)) (C.B * crit.finalChi)) ΔBar := by rfl

/-- Closed-form geometric formula `δ_j = α^j * ΔBar`. -/
theorem δ_eq_pow (j : Fin (crit.J + 1)) : crit.δ j = C.α ^ (j : ℕ) * ΔBar := by
  induction j using Fin.induction with
  | zero => simp [crit.hδ0]
  | succ i ih =>
    rw [crit.hδ_step i, ih, Fin.val_succ, Fin.val_castSucc, pow_succ', mul_assoc]

/-- Positivity of every loop radius `δ_j`. -/
theorem δ_pos (j : Fin (crit.J + 1)) : 0 < crit.δ j := by
  rw [crit.δ_eq_pow j]; exact mul_pos (pow_pos C.hα_pos _) crit.hΔBar_pos

/-- Every loop radius satisfies `δ_j ≤ ΔBar`. -/
theorem δ_le_ΔBar (j : Fin (crit.J + 1)) : crit.δ j ≤ ΔBar := by
  rw [crit.δ_eq_pow j]
  exact mul_le_of_le_one_left crit.hΔBar_pos.le (pow_le_one₀ C.hα_pos.le C.hα_lt_one.le)

/-- The final trust-region radius is at least `δ_J`. -/
theorem δ_last_le_finalDelta : crit.δ (Fin.last crit.J) ≤ crit.finalDelta :=
  le_min (le_max_left _ _) (crit.δ_le_ΔBar (Fin.last crit.J))

/-- The final trust-region radius does not exceed `ΔBar`. -/
theorem finalDelta_le_ΔBar : crit.finalDelta ≤ ΔBar := min_le_right _ _

/-- Positivity of `crit.finalDelta`. -/
theorem finalDelta_pos : 0 < crit.finalDelta :=
  lt_of_lt_of_le (crit.δ_pos (Fin.last crit.J)) crit.δ_last_le_finalDelta

/-- The final normal step remains compatible for `crit.finalDelta`. -/
theorem finalNormalStep_compatible :
    IsCompatibleNormalStep C.cDelta C.cMu C.μ νTr crit.finalDelta (crit.nStep (Fin.last crit.J)) :=
  (crit.hcomp (Fin.last crit.J)).of_le C.hcDelta_pos.le C.hcMu_pos.le C.hμ_pos.le
    (crit.δ_pos (Fin.last crit.J)).le crit.δ_last_le_finalDelta

/-- Lower bound `min (B * χ_J) ΔBar ≤ finalDelta` from Eq. `(3.2)` (`.tex:1514`). -/
theorem min_B_chi_le_finalDelta : min (C.B * crit.finalChi) ΔBar ≤ crit.finalDelta :=
  min_le_min_right ΔBar (le_max_right _ _)

/-- When the routine exits via `δ_J ≤ M χ_J` (not `BREAK`), `finalDelta / M ≤ finalChi`. -/
theorem finalDelta_div_M_le_finalChi {c : ℝ} (hν : IsEquivNorm c νProb)
    (hnot : crit.exitedByBreak = false) :
    crit.finalDelta / C.M ≤ crit.finalChi := by
  have hδM : crit.δ (Fin.last crit.J) ≤ C.M * crit.finalChi := by
    rcases crit.hexit with ⟨_, h⟩ | ⟨hbrk, _⟩
    · exact h
    · rw [hnot] at hbrk; exact absurd hbrk (by decide)
  have hBM : C.B * crit.finalChi ≤ C.M * crit.finalChi :=
    mul_le_mul_of_nonneg_right C.hB_lt_M.le (crit.finalChi_nonneg hν)
  have hle : crit.finalDelta ≤ C.M * crit.finalChi :=
    (min_le_left _ _).trans (max_le hδM hBM)
  exact (div_le_iff₀ C.hM_pos).mpr (by linarith)

/-- When the routine exits via `BREAK`, `finalDelta = δ_J`. -/
theorem finalDelta_eq_δ_last_of_break {c : ℝ} (hν : IsEquivNorm c νProb)
    (hbrk : crit.exitedByBreak = true) :
    crit.finalDelta = crit.δ (Fin.last crit.J) := by
  have hMlt : C.M * crit.finalChi < crit.δ (Fin.last crit.J) := by
    rcases crit.hexit with ⟨hnot, _⟩ | ⟨_, hlt, _⟩
    · rw [hbrk] at hnot; exact absurd hnot (by decide)
    · exact hlt
  have hBle : C.B * crit.finalChi ≤ crit.δ (Fin.last crit.J) :=
    (mul_le_mul_of_nonneg_right C.hB_lt_M.le (crit.finalChi_nonneg hν)).trans hMlt.le
  rw [crit.finalDelta_def, max_eq_left hBle, min_eq_left (crit.δ_le_ΔBar (Fin.last crit.J))]

/-- When constraint violation is small relative to `α * finalDelta`, the routine cannot `BREAK`. -/
theorem not_exitedByBreak_of_infeasibility_small {c : ℝ} (hν : IsEquivNorm c νProb)
    (hθ_le : prob.infeasibility x ≤ C.δn)
    (hsmall : C.cUbn * prob.infeasibility x ≤
      C.cDelta * (C.α * crit.finalDelta) * min 1 (C.cMu * (C.α * crit.finalDelta) ^ C.μ)) :
    crit.exitedByBreak = false := by
  by_contra hne
  have hbrk : crit.exitedByBreak = true := Bool.eq_true_of_not_eq_false hne
  have hEq : crit.finalDelta = crit.δ (Fin.last crit.J) :=
    crit.finalDelta_eq_δ_last_of_break hν hbrk
  rcases crit.hexit with ⟨hnot, _⟩ | ⟨_, _, mhNext, mgNext, hno, hex⟩
  · exact hne hnot
  · obtain ⟨nNext, hnNext, hbd⟩ := (assNormalStepExistsBounded_iff ..).mp hex hθ_le
    rw [hEq] at hsmall
    exact hno nNext hnNext ((isCompatibleNormalStep_iff ..).mpr (hbd.trans hsmall))

end CriticalityRoutineFinite

/-- An infinite execution of the Criticality Routine at fixed iterate `x` and preliminary radius
`ΔBar > 0`. -/
structure CriticalityRoutineInfinite (n K M P : ℕ) [NeZero K]
    (C : AlgorithmConstants) (x : EuclideanSpace ℝ (Fin n)) (ΔBar : ℝ)
    (νTr νProb : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) where
  hΔBar_pos : 0 < ΔBar
  /-- Infinite sequence of geometrically decreasing radii `δ_j = α^j ΔBar`. -/
  δ : ℕ → ℝ
  hδ0 : δ 0 = ΔBar
  hδ_step : ∀ j : ℕ, δ (j + 1) = C.α * δ j
  /-- Objective surrogate models at sub-iteration `j`. -/
  mf : ℕ → Fin K → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Inequality constraint surrogate models at sub-iteration `j`. -/
  mg : ℕ → Fin P → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Equality constraint surrogate models at sub-iteration `j`. -/
  mh : ℕ → Fin M → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Compatible normal step `n_j` at sub-iteration `j`. -/
  nStep : ℕ → EuclideanSpace ℝ (Fin n)
  hnorm : ∀ j, IsNormalStep (mh j) (mg j) x (nStep j)
  hcomp : ∀ j, IsCompatibleNormalStep C.cDelta C.cMu C.μ νTr (δ j) (nStep j)
  hloop_cond : ∀ j : ℕ,
    C.M * modCrit (critVal (mf j) (x + nStep j)
      (approxLinearizedFeasibleSet (mh j) (mg j) x) νProb) < δ j

namespace CriticalityRoutineInfinite

variable {n K M P : ℕ} [NeZero K] {C : AlgorithmConstants}
  {x : EuclideanSpace ℝ (Fin n)} {ΔBar : ℝ}
  {νTr νProb : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
  (crit : CriticalityRoutineInfinite n K M P C x ΔBar νTr νProb)

/-- Modified criticality measure `χ_j` at loop step `j`. -/
noncomputable def chi (j : ℕ) : ℝ :=
  modCrit (critVal (crit.mf j) (x + crit.nStep j)
    (approxLinearizedFeasibleSet (crit.mh j) (crit.mg j) x) νProb)
lemma chi_def (j : ℕ) :
    crit.chi j = modCrit (critVal (crit.mf j) (x + crit.nStep j)
      (approxLinearizedFeasibleSet (crit.mh j) (crit.mg j) x) νProb) := by rfl
@[simp, grind =] lemma chi_apply (j : ℕ) :
    crit.chi j = modCrit (critVal (crit.mf j) (x + crit.nStep j)
      (approxLinearizedFeasibleSet (crit.mh j) (crit.mg j) x) νProb) := by rfl

/-- Nonnegativity of `crit.chi j` when `νProb` is norm-equivalent. -/
theorem chi_nonneg {c : ℝ} (hν : IsEquivNorm c νProb) (j : ℕ) : 0 ≤ crit.chi j :=
  modCrit_nonneg (critVal_nonneg (crit.hnorm j).mem hν)

/-- Closed-form geometric formula `δ_j = α^j * ΔBar`. -/
theorem δ_eq_pow (j : ℕ) : crit.δ j = C.α ^ j * ΔBar := by
  induction j with
  | zero => simp [crit.hδ0]
  | succ j ih => rw [crit.hδ_step j, ih, pow_succ', mul_assoc]

/-- Positivity of every loop radius `δ_j`. -/
theorem δ_pos (j : ℕ) : 0 < crit.δ j := by
  rw [crit.δ_eq_pow j]; exact mul_pos (pow_pos C.hα_pos j) crit.hΔBar_pos

/-- Upper bound `δ_j ≤ ΔBar` for every loop step `j`. -/
theorem δ_le_ΔBar (j : ℕ) : crit.δ j ≤ ΔBar := by
  rw [crit.δ_eq_pow j]
  exact mul_le_of_le_one_left crit.hΔBar_pos.le (pow_le_one₀ C.hα_pos.le C.hα_lt_one.le)

/-- In an infinite Criticality Routine run, `δ_j → 0`. -/
theorem tendsto_δ_zero : Tendsto crit.δ atTop (𝓝 0) := by
  have hEq : crit.δ = fun j ↦ C.α ^ j * ΔBar := funext crit.δ_eq_pow
  rw [hEq]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one C.hα_pos.le C.hα_lt_one).mul_const ΔBar

/-- In an infinite Criticality Routine run, `χ_j → 0` when `νProb` is norm-equivalent. -/
theorem tendsto_chi_zero {c : ℝ} (hν : IsEquivNorm c νProb) : Tendsto crit.chi atTop (𝓝 0) := by
  refine squeeze_zero (crit.chi_nonneg hν) (fun j ↦ ?_)
    (by simpa using crit.tendsto_δ_zero.div_const C.M)
  have hlt := crit.hloop_cond j
  rw [← crit.chi_def j] at hlt
  exact (le_div_iff₀ C.hM_pos).mpr (by linarith)

/-- Under norm equivalence `IsEquivNorm c νTr`, the normal steps converge to `0`. -/
theorem tendsto_nStep_zero {c : ℝ} (hν : IsEquivNorm c νTr) :
    Tendsto crit.nStep atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun j ↦ norm_nonneg _)
    (fun j ↦ ?_) (by simpa using crit.tendsto_δ_zero.const_mul (c * C.cDelta)))
  calc ‖crit.nStep j‖ ≤ c * νTr (crit.nStep j) := hν.norm_le_mul (crit.nStep j)
    _ ≤ c * (C.cDelta * crit.δ j) := mul_le_mul_of_nonneg_left
        ((crit.hcomp j).le_mul C.hcDelta_pos.le (crit.δ_pos j).le) hν.pos.le
    _ = c * C.cDelta * crit.δ j := by ring

end CriticalityRoutineInfinite

end CriticalityRoutine

/-! ### 4. Trust-Region Filter Algorithm Run and Loop Invariants -/

section AlgorithmRun

/-- An execution trace of the multi-objective trust-region filter algorithm applied to `prob` with
constants `C`, assuming the Criticality Routine terminates finitely and restoration succeeds at
every iteration. Standing problem assumptions are kept outside and passed explicitly to theorems. -/
structure TrustRegionFilterRun (n K M P : ℕ) [NeZero K]
    (prob : MultiobjectiveProblem n K M P) (C : AlgorithmConstants) where
  /-- Sequence of outer iterates `x^(k)`. -/
  xSeq : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Sequence of normal steps `n^(k)`. -/
  nSeq : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Sequence of tangential descent directions `d^(k)`. -/
  dSeq : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Sequence of tangential step-sizes `σ_k`. -/
  σSeq : ℕ → ℝ
  /-- Sequence of preliminary trust-region radii `Δ̄_k`. -/
  ΔBarSeq : ℕ → ℝ
  /-- Sequence of final trust-region radii `Δ_k` after the Criticality Routine. -/
  ΔSeq : ℕ → ℝ
  /-- Iteration-dependent trust-region norms `‖·‖_{tr,k}`. -/
  νTr : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin n))
  /-- Iteration-dependent tangential subproblem norms `‖·‖_k`. -/
  νProb : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin n))
  /-- Objective surrogate models `f̂^(k)`. -/
  mf : ℕ → Fin K → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Inequality constraint surrogate models `ĝ^(k)`. -/
  mg : ℕ → Fin P → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Equality constraint surrogate models `ĥ^(k)`. -/
  mh : ℕ → Fin M → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Sequence of multi-objective filters `F_k`. -/
  filterSeq : ℕ → Finset (ℝ × ℝ)
  /-- Set `R` of restoration iteration indices. -/
  restoreIndices : Set ℕ
  /-- Set `A` of successful (accepted non-restoration) iteration indices. -/
  acceptIndices : Set ℕ
  /-- Set `Z` of filter-updating iteration indices. -/
  filterIndices : Set ℕ
  /-- Set of iterations at which the Criticality Routine exited via `BREAK`. -/
  critBreakIndices : Set ℕ
  /-- Tentative equality constraint models witnessing `BREAK` in the Criticality Routine. -/
  critBreakMh : ℕ → Fin M → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Tentative inequality constraint models witnessing `BREAK` in the Criticality Routine. -/
  critBreakMg : ℕ → Fin P → EuclideanSpace ℝ (Fin n) → ℝ
  hF0 : filterSeq 0 = ∅
  hΔBar0 : ΔBarSeq 0 = C.ΔInit
  hΔ_pos : ∀ k, 0 < ΔSeq k
  hΔ_le_ΔBar : ∀ k, ΔSeq k ≤ ΔBarSeq k
  hΔBar_le_ΔMax : ∀ k, ΔBarSeq k ≤ C.ΔMax
  hrestore_subset_filter : restoreIndices ⊆ filterIndices
  hrestore_disjoint_accept : Disjoint restoreIndices acceptIndices
  hrestore_step : ∀ k ∈ restoreIndices,
    ΔSeq k = ΔBarSeq k ∧
    filterSeq (k + 1) = addToFilter C.γθ (filterSeq k)
      (prob.infeasibility (xSeq k)) (prob.maxScalar (xSeq k)) ∧
    IsAcceptablePair C.γθ (filterSeq (k + 1))
      (prob.infeasibility (xSeq (k + 1))) (prob.maxScalar (xSeq (k + 1))) ∧
    k + 1 ∉ restoreIndices ∧
    ∀ nCand, IsNormalStep (mh k) (mg k) (xSeq k) nCand →
      ¬ IsCompatibleNormalStep C.cDelta C.cMu C.μ (νTr k) (ΔBarSeq k) nCand
  hnonrestore_normal : ∀ k ∉ restoreIndices,
    IsNormalStep (mh k) (mg k) (xSeq k) (nSeq k) ∧
    IsCompatibleNormalStep C.cDelta C.cMu C.μ (νTr k) (ΔSeq k) (nSeq k)
  hnonrestore_tangent : ∀ k ∉ restoreIndices,
    IsTangentialMinimizer (mf k) (xSeq k + nSeq k)
      (approxLinearizedFeasibleSet (mh k) (mg k) (xSeq k)) (νProb k) (dSeq k)
  hnonrestore_step_mem : ∀ k ∉ restoreIndices,
    0 < σSeq k ∧
    xSeq k + (nSeq k + σSeq k • dSeq k) ∈
      approxLinearizedFeasibleSet (mh k) (mg k) (xSeq k) ∩
        trustRegionBall (νTr k) (xSeq k) (ΔSeq k)
  hnonrestore_crit_radius : ∀ k ∉ restoreIndices,
    min (C.B * modCrit (critVal (mf k) (xSeq k + nSeq k)
      (approxLinearizedFeasibleSet (mh k) (mg k) (xSeq k)) (νProb k))) (ΔBarSeq k) ≤ ΔSeq k
  hcrit_break_imp : ∀ k ∈ critBreakIndices,
    k ∉ restoreIndices ∧ prob.infeasibility (xSeq k) < C.εθ ∧
    ∀ nB, IsNormalStep (critBreakMh k) (critBreakMg k) (xSeq k) nB →
      ¬ IsCompatibleNormalStep C.cDelta C.cMu C.μ (νTr k) (C.α * ΔSeq k) nB
  hnonrestore_crit_test : ∀ k ∉ restoreIndices,
    prob.infeasibility (xSeq k) < C.εθ → k ∉ critBreakIndices →
      min C.εχ (ΔSeq k / C.M) ≤
        modCrit (critVal (mf k) (xSeq k + nSeq k)
          (approxLinearizedFeasibleSet (mh k) (mg k) (xSeq k)) (νProb k))
  hnonrestore_accept_iff : ∀ k ∉ restoreIndices,
    k ∈ acceptIndices ↔
      IsAcceptablePair C.γθ
        (insert (prob.infeasibility (xSeq k), prob.maxScalar (xSeq k)) (filterSeq k))
        (prob.infeasibility (xSeq k + (nSeq k + σSeq k • dSeq k)))
        (prob.maxScalar (xSeq k + (nSeq k + σSeq k • dSeq k))) ∧
      (C.κθ * (prob.infeasibility (xSeq k)) ^ C.ψ ≤
          maxScalar (mf k) (xSeq k) -
            maxScalar (mf k) (xSeq k + (nSeq k + σSeq k • dSeq k)) →
        C.ν₁ ≤
          (prob.maxScalar (xSeq k) -
            prob.maxScalar (xSeq k + (nSeq k + σSeq k • dSeq k))) /
          (maxScalar (mf k) (xSeq k) -
            maxScalar (mf k) (xSeq k + (nSeq k + σSeq k • dSeq k))))
  hnonrestore_reject : ∀ k ∉ restoreIndices, k ∉ acceptIndices →
    xSeq (k + 1) = xSeq k ∧ k ∉ filterIndices ∧ filterSeq (k + 1) = filterSeq k ∧
    C.γ₀ * ΔSeq k ≤ ΔBarSeq (k + 1) ∧ ΔBarSeq (k + 1) ≤ C.γ₁ * ΔSeq k
  hnonrestore_accept : ∀ k ∈ acceptIndices,
    xSeq (k + 1) = xSeq k + (nSeq k + σSeq k • dSeq k) ∧
    (k ∈ filterIndices ↔
      maxScalar (mf k) (xSeq k) - maxScalar (mf k) (xSeq k + (nSeq k + σSeq k • dSeq k)) <
        C.κθ * (prob.infeasibility (xSeq k)) ^ C.ψ) ∧
    (k ∈ filterIndices → filterSeq (k + 1) = addToFilter C.γθ (filterSeq k)
        (prob.infeasibility (xSeq k)) (prob.maxScalar (xSeq k))) ∧
    (k ∉ filterIndices → filterSeq (k + 1) = filterSeq k) ∧
    ((prob.maxScalar (xSeq k) -
        prob.maxScalar (xSeq k + (nSeq k + σSeq k • dSeq k))) /
      (maxScalar (mf k) (xSeq k) -
        maxScalar (mf k) (xSeq k + (nSeq k + σSeq k • dSeq k))) < C.ν₀ →
      C.γ₀ * ΔSeq k ≤ ΔBarSeq (k + 1) ∧ ΔBarSeq (k + 1) ≤ C.γ₁ * ΔSeq k) ∧
    (C.ν₀ ≤ (prob.maxScalar (xSeq k) -
        prob.maxScalar (xSeq k + (nSeq k + σSeq k • dSeq k))) /
      (maxScalar (mf k) (xSeq k) -
        maxScalar (mf k) (xSeq k + (nSeq k + σSeq k • dSeq k))) →
      ΔSeq k ≤ ΔBarSeq (k + 1) ∧ ΔBarSeq (k + 1) ≤ min (C.γ₂ * ΔSeq k) C.ΔMax)

namespace TrustRegionFilterRun

variable {n K M P : ℕ} [NeZero K] {prob : MultiobjectiveProblem n K M P}
  {C : AlgorithmConstants} (run : TrustRegionFilterRun n K M P prob C)

/-- Normal-step shifted point `x_n^k = x^k + n^k`. -/
def xN (k : ℕ) : EuclideanSpace ℝ (Fin n) := run.xSeq k + run.nSeq k
lemma xN_def (k : ℕ) : run.xN k = run.xSeq k + run.nSeq k := by rfl
@[simp, grind =] lemma xN_apply (k : ℕ) : run.xN k = run.xSeq k + run.nSeq k := by rfl

/-- Composite trial step `s^k = n^k + σ_k d^k`. -/
def sSeq (k : ℕ) : EuclideanSpace ℝ (Fin n) := run.nSeq k + run.σSeq k • run.dSeq k
lemma sSeq_def (k : ℕ) : run.sSeq k = run.nSeq k + run.σSeq k • run.dSeq k := by rfl
@[simp, grind =] lemma sSeq_apply (k : ℕ) :
    run.sSeq k = run.nSeq k + run.σSeq k • run.dSeq k := by rfl

/-- Trial iterate `x_+^k = x^k + s^k`. -/
def xTrial (k : ℕ) : EuclideanSpace ℝ (Fin n) := run.xSeq k + run.sSeq k
lemma xTrial_def (k : ℕ) : run.xTrial k = run.xSeq k + run.sSeq k := by rfl
@[simp, grind =] lemma xTrial_apply (k : ℕ) : run.xTrial k = run.xSeq k + run.sSeq k := by rfl

/-- Associativity identity `x_n^k + σ_k d^k = x_+^k`. -/
lemma xN_add_smul_dSeq (k : ℕ) : run.xN k + run.σSeq k • run.dSeq k = run.xTrial k := by
  rw [run.xN_def, run.xTrial_def, run.sSeq_def, add_assoc]

/-- Approximate linearized feasible set `L̂_k` at iteration `k`. -/
def linFeas (k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  approxLinearizedFeasibleSet (run.mh k) (run.mg k) (run.xSeq k)
lemma linFeas_def (k : ℕ) :
    run.linFeas k = approxLinearizedFeasibleSet (run.mh k) (run.mg k) (run.xSeq k) := by rfl
@[grind =] lemma mem_linFeas_iff (k : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ run.linFeas k ↔
      (∀ i, run.mh k i (run.xSeq k) + ⟪gradient (run.mh k i) (run.xSeq k), y - run.xSeq k⟫_ℝ = 0) ∧
      (∀ j, run.mg k j (run.xSeq k) + ⟪gradient (run.mg k j) (run.xSeq k), y - run.xSeq k⟫_ℝ ≤ 0) :=
  mem_approxLinearizedFeasibleSet_iff (run.mh k) (run.mg k)

/-- Constraint violation `θ_k = θ(x^k)`. -/
def θ (k : ℕ) : ℝ := prob.infeasibility (run.xSeq k)
lemma θ_def (k : ℕ) : run.θ k = prob.infeasibility (run.xSeq k) := by rfl
@[simp, grind =] lemma θ_apply (k : ℕ) : run.θ k = prob.infeasibility (run.xSeq k) := by rfl

/-- True maximum scalarization `Φ_k = Φ[f](x^k)`. -/
def Φ (k : ℕ) : ℝ := prob.maxScalar (run.xSeq k)
lemma Φ_def (k : ℕ) : run.Φ k = prob.maxScalar (run.xSeq k) := by rfl
@[simp, grind =] lemma Φ_apply (k : ℕ) : run.Φ k = prob.maxScalar (run.xSeq k) := by rfl

/-- Surrogate maximum scalarization `Φ^k(x) = Φ[m_f^k](x)`. -/
def ΦModel (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := maxScalar (run.mf k) x
lemma ΦModel_def (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    run.ΦModel k x = maxScalar (run.mf k) x := by rfl
@[simp, grind =] lemma ΦModel_apply (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    run.ΦModel k x = maxScalar (run.mf k) x := by rfl

/-- Tangential criticality value `ω_k` in the iteration problem norm `νProb k`. -/
noncomputable def ω (k : ℕ) : ℝ := critVal (run.mf k) (run.xN k) (run.linFeas k) (run.νProb k)
lemma ω_def (k : ℕ) :
    run.ω k = critVal (run.mf k) (run.xN k) (run.linFeas k) (run.νProb k) := by rfl
@[simp, grind =] lemma ω_apply (k : ℕ) :
    run.ω k = critVal (run.mf k) (run.xN k) (run.linFeas k) (run.νProb k) := by rfl

/-- Tangential criticality value `ω_{2,k}` in the Euclidean norm. -/
noncomputable def ωTwo (k : ℕ) : ℝ :=
  critVal (run.mf k) (run.xN k) (run.linFeas k) (normTwoSeminorm n)
lemma ωTwo_def (k : ℕ) :
    run.ωTwo k = critVal (run.mf k) (run.xN k) (run.linFeas k) (normTwoSeminorm n) := by rfl
@[simp, grind =] lemma ωTwo_apply (k : ℕ) :
    run.ωTwo k = critVal (run.mf k) (run.xN k) (run.linFeas k) (normTwoSeminorm n) := by rfl

/-- Modified criticality measure `χ_k = min 1 ω_k`. -/
noncomputable def χ (k : ℕ) : ℝ := modCrit (run.ω k)
lemma χ_def (k : ℕ) : run.χ k = modCrit (run.ω k) := by rfl
@[simp, grind =] lemma χ_apply (k : ℕ) : run.χ k = modCrit (run.ω k) := by rfl

/-- Modified Euclidean criticality measure `χ_{2,k} = min 1 ω_{2,k}`. -/
noncomputable def χTwo (k : ℕ) : ℝ := modCrit (run.ωTwo k)
lemma χTwo_def (k : ℕ) : run.χTwo k = modCrit (run.ωTwo k) := by rfl
@[simp, grind =] lemma χTwo_apply (k : ℕ) : run.χTwo k = modCrit (run.ωTwo k) := by rfl

/-- Actual-to-predicted reduction ratio `ρ^k`. -/
noncomputable def ρ (k : ℕ) : ℝ :=
  (prob.maxScalar (run.xSeq k) - prob.maxScalar (run.xTrial k)) /
    (maxScalar (run.mf k) (run.xSeq k) - maxScalar (run.mf k) (run.xTrial k))
lemma ρ_def (k : ℕ) :
    run.ρ k = (prob.maxScalar (run.xSeq k) - prob.maxScalar (run.xTrial k)) /
      (maxScalar (run.mf k) (run.xSeq k) - maxScalar (run.mf k) (run.xTrial k)) := by rfl
@[simp, grind =] lemma ρ_apply (k : ℕ) :
    run.ρ k = (prob.maxScalar (run.xSeq k) - prob.maxScalar (run.xTrial k)) /
      (maxScalar (run.mf k) (run.xSeq k) - maxScalar (run.mf k) (run.xTrial k)) := by rfl

/-- A posteriori covering set `⋃ k, B_{νTr k}(x^k; ΔBar_k)` of `run`. -/
def covering : Set (EuclideanSpace ℝ (Fin n)) := coveringSet run.xSeq run.νTr run.ΔBarSeq
lemma covering_def : run.covering = coveringSet run.xSeq run.νTr run.ΔBarSeq := by rfl
@[grind =] lemma mem_covering_iff (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ run.covering ↔ ∃ k : ℕ, run.νTr k (y - run.xSeq k) ≤ run.ΔBarSeq k :=
  mem_coveringSet_iff run.xSeq run.νTr run.ΔBarSeq y

/-- Whether iteration `k` exited the Criticality Routine via `BREAK`. -/
def critExitedByBreak (k : ℕ) : Prop := k ∈ run.critBreakIndices
lemma critExitedByBreak_def (k : ℕ) :
    run.critExitedByBreak k = (k ∈ run.critBreakIndices) := by rfl
@[simp, grind =] lemma critExitedByBreak_iff (k : ℕ) :
    run.critExitedByBreak k ↔ k ∈ run.critBreakIndices := Iff.rfl

/-- Run-level normal-step existence and bound: at every iteration `k`, `AssNormalStepExistsBounded`
holds for `(mh k, mg k)` and, when exiting the Criticality Routine via `BREAK`, for
`(critBreakMh k, critBreakMg k)`. -/
def NormalStepsBounded : Prop :=
  ∀ k, AssNormalStepExistsBounded prob C.δn C.cUbn (run.xSeq k) (run.νTr k) (run.mh k) (run.mg k) ∧
    (run.critExitedByBreak k →
      AssNormalStepExistsBounded prob C.δn C.cUbn (run.xSeq k) (run.νTr k)
        (run.critBreakMh k) (run.critBreakMg k))
lemma normalStepsBounded_def :
    run.NormalStepsBounded =
      (∀ k, AssNormalStepExistsBounded prob C.δn C.cUbn (run.xSeq k) (run.νTr k)
          (run.mh k) (run.mg k) ∧
        (run.critExitedByBreak k →
          AssNormalStepExistsBounded prob C.δn C.cUbn (run.xSeq k) (run.νTr k)
            (run.critBreakMh k) (run.critBreakMg k))) := by rfl
@[grind =] lemma normalStepsBounded_iff :
    run.NormalStepsBounded ↔
      ∀ k, AssNormalStepExistsBounded prob C.δn C.cUbn (run.xSeq k) (run.νTr k)
          (run.mh k) (run.mg k) ∧
        (run.critExitedByBreak k →
          AssNormalStepExistsBounded prob C.δn C.cUbn (run.xSeq k) (run.νTr k)
            (run.critBreakMh k) (run.critBreakMg k)) := Iff.rfl

/-- Under `NormalStepsBounded`, every non-restoration normal step with `θ_k ≤ δ_n` satisfies
`νTr k (n^k) ≤ c_ubn * θ_k`. -/
theorem normalStep_seminorm_le (hnorm : run.NormalStepsBounded) {k : ℕ}
    (hkR : k ∉ run.restoreIndices) (hθ : run.θ k ≤ C.δn) :
    run.νTr k (run.nSeq k) ≤ C.cUbn * run.θ k := by
  obtain ⟨nCand, hnCand, hbd⟩ :=
    (assNormalStepExistsBounded_iff ..).mp ((run.normalStepsBounded_iff.mp hnorm k).1) hθ
  rw [(run.hnonrestore_normal k hkR).1.unique hnCand]; exact hbd

/-- Positivity of every preliminary radius `ΔBar_k`. -/
lemma ΔBar_pos (k : ℕ) : 0 < run.ΔBarSeq k := lt_of_lt_of_le (run.hΔ_pos k) (run.hΔ_le_ΔBar k)

/-- Normal-step compatibility with `Δ_k` on non-restoration iterations. -/
lemma normalStep_compatible_Δ {k : ℕ} (hkR : k ∉ run.restoreIndices) :
    IsCompatibleNormalStep C.cDelta C.cMu C.μ (run.νTr k) (run.ΔSeq k) (run.nSeq k) :=
  (run.hnonrestore_normal k hkR).2

/-- Normal-step compatibility with `ΔBar_k` on non-restoration iterations. -/
theorem normalStep_compatible_ΔBar {k : ℕ} (hkR : k ∉ run.restoreIndices) :
    IsCompatibleNormalStep C.cDelta C.cMu C.μ (run.νTr k) (run.ΔBarSeq k) (run.nSeq k) :=
  (run.hnonrestore_normal k hkR).2.of_le C.hcDelta_pos.le C.hcMu_pos.le C.hμ_pos.le
    (run.hΔ_pos k).le (run.hΔ_le_ΔBar k)

/-- Radii of `run` satisfy `HasCoveringRadii (C.ΔMax + 1)` for `FullyLinear.lean`. -/
theorem hasCoveringRadii : HasCoveringRadii (C.ΔMax + 1) run.ΔSeq run.ΔBarSeq := by
  rw [hasCoveringRadii_def]
  exact ⟨by linarith [C.hΔMax_pos],
    fun k ↦ ⟨run.hΔ_pos k, run.hΔ_le_ΔBar k, lt_of_le_of_lt (run.hΔBar_le_ΔMax k) (lt_add_one _)⟩⟩

/-- Every iterate `x^k` belongs to `run.covering`. -/
theorem iterate_mem_covering (k : ℕ) : run.xSeq k ∈ run.covering := by
  rw [run.covering_def]
  exact iterate_mem_coveringSet run.xSeq run.νTr run.ΔSeq run.ΔBarSeq run.hasCoveringRadii k

/-- Every main trust-region ball `B_{νTr k}(x^k; Δ_k)` is contained in `run.covering`. -/
theorem trustRegionBall_subset_covering (k : ℕ) :
    trustRegionBall (run.νTr k) (run.xSeq k) (run.ΔSeq k) ⊆ run.covering := by
  rw [run.covering_def]
  exact trustRegionBall_subset_coveringSet run.xSeq run.νTr run.ΔSeq run.ΔBarSeq
    run.hasCoveringRadii k

/-- Filter update equation on filter-update iterations `k ∈ filterIndices`. -/
theorem filterSeq_add {k : ℕ} (hk : k ∈ run.filterIndices) :
    run.filterSeq (k + 1) = addToFilter C.γθ (run.filterSeq k) (run.θ k) (run.Φ k) := by
  by_cases hkR : k ∈ run.restoreIndices
  · exact (run.hrestore_step k hkR).2.1
  · by_cases hkA : k ∈ run.acceptIndices
    · exact (run.hnonrestore_accept k hkA).2.2.1 hk
    · exact absurd hk (run.hnonrestore_reject k hkR hkA).2.1

/-- Filter preservation equation on non-filter iterations `k ∉ filterIndices`. -/
theorem filterSeq_keep {k : ℕ} (hk : k ∉ run.filterIndices) :
    run.filterSeq (k + 1) = run.filterSeq k := by
  have hkR : k ∉ run.restoreIndices := fun h ↦ hk (run.hrestore_subset_filter h)
  by_cases hkA : k ∈ run.acceptIndices
  · exact (run.hnonrestore_accept k hkA).2.2.2.1 hk
  · exact (run.hnonrestore_reject k hkR hkA).2.2.1

/-- Loop invariant: at every iteration `k`, `(θ_k, Φ_k)` is acceptable for `F_k`. -/
theorem isAcceptablePair_seq :
    ∀ k, IsAcceptablePair C.γθ (run.filterSeq k) (run.θ k) (run.Φ k) := by
  refine isAcceptablePair_seq_of_step (Z := run.filterIndices) run.hF0
    (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · by_cases hkR : k ∈ run.restoreIndices
    · exact (run.hrestore_step k hkR).2.2.1
    · have hkA : k ∈ run.acceptIndices := by
        by_contra hnotA; exact (run.hnonrestore_reject k hkR hnotA).2.1 hk
      have hacc_ins := ((run.hnonrestore_accept_iff k hkR).mp hkA).1
      rw [run.filterSeq_add hk, run.θ_def (k + 1), run.Φ_def (k + 1), run.θ_def k, run.Φ_def k,
        (run.hnonrestore_accept k hkA).1]
      exact isAcceptablePair_mono (addToFilter_subset_insert C.γθ (run.filterSeq k) _ _) hacc_ins
  · refine ⟨run.filterSeq_keep hk, ?_⟩
    have hkR : k ∉ run.restoreIndices := fun h ↦ hk (run.hrestore_subset_filter h)
    by_cases hkA : k ∈ run.acceptIndices
    · right
      have hacc_ins := ((run.hnonrestore_accept_iff k hkR).mp hkA).1
      rw [run.θ_def (k + 1), run.Φ_def (k + 1), (run.hnonrestore_accept k hkA).1]
      exact (isAcceptablePair_insert_iff ..).mp hacc_ins |>.2
    · left
      have hx := (run.hnonrestore_reject k hkR hkA).1
      exact ⟨by rw [run.θ_def, run.θ_def, hx], by rw [run.Φ_def, run.Φ_def, hx]⟩

/-- Every entry `p ∈ run.filterSeq k` originates from a strictly earlier filter iteration
`i ∈ run.filterIndices` (`i < k`). -/
theorem mem_filterSeq_of_mem_filterIndices {k : ℕ} {p : ℝ × ℝ} (hp : p ∈ run.filterSeq k) :
    ∃ i ∈ run.filterIndices, i < k ∧ p = (run.θ i, run.Φ i) := by
  induction k with
  | zero => rw [run.hF0] at hp; exact absurd hp (Finset.notMem_empty p)
  | succ k ih =>
    by_cases hk : k ∈ run.filterIndices
    · rw [run.filterSeq_add hk] at hp
      have hsub := addToFilter_subset_insert C.γθ (run.filterSeq k) (run.θ k) (run.Φ k) hp
      rcases Finset.mem_insert.mp hsub with rfl | hp'
      · exact ⟨k, hk, Nat.lt_succ_self k, rfl⟩
      · obtain ⟨i, hiZ, hik, rfl⟩ := ih hp'
        exact ⟨i, hiZ, hik.trans (Nat.lt_succ_self k), rfl⟩
    · rw [run.filterSeq_keep hk] at hp
      obtain ⟨i, hiZ, hik, rfl⟩ := ih hp
      exact ⟨i, hiZ, hik.trans (Nat.lt_succ_self k), rfl⟩

/-- No feasible iterate is ever added to the filter: under `NormalStepsBounded`,
`AssSufficientDecrease`, and uniform norm equivalence, every filter iteration has `0 < θ_k`. -/
theorem infeasibility_pos_of_mem_filterIndices {c : ℝ}
    (hnorm : run.NormalStepsBounded)
    (hsd : AssSufficientDecrease run.mf run.mg run.mh run.xSeq run.nSeq run.dSeq
      run.σSeq run.ΔSeq run.restoreIndices C.cSd C.W)
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    {k : ℕ} (hk : k ∈ run.filterIndices) : 0 < run.θ k := by
  refine lt_of_le_of_ne (prob.infeasibility_nonneg (run.xSeq k)) fun h0 ↦ ?_
  have hθ0 : run.θ k = 0 := h0.symm
  by_cases hkR : k ∈ run.restoreIndices
  · obtain ⟨nCand, hnCand, hbd⟩ :=
      (assNormalStepExistsBounded_iff ..).mp ((run.normalStepsBounded_iff.mp hnorm k).1)
        (by rw [← run.θ_def, hθ0]; exact C.hδn_pos.le)
    rw [← run.θ_def, hθ0, mul_zero] at hbd
    have hcomp : IsCompatibleNormalStep C.cDelta C.cMu C.μ (run.νTr k) (run.ΔBarSeq k) nCand := by
      rw [isCompatibleNormalStep_iff]
      refine hbd.trans (mul_nonneg (mul_nonneg C.hcDelta_pos.le (run.ΔBar_pos k).le) ?_)
      exact le_min zero_le_one
        (mul_nonneg C.hcMu_pos.le (Real.rpow_nonneg (run.ΔBar_pos k).le C.μ))
    exact (run.hrestore_step k hkR).2.2.2.2 nCand hnCand hcomp
  · have hkA : k ∈ run.acceptIndices := by
      by_contra hnotA; exact (run.hnonrestore_reject k hkR hnotA).2.1 hk
    have hn0 : run.nSeq k = 0 :=
      ((run.normalStepsBounded_iff.mp hnorm k).1).eq_zero_of_feasible C.hδn_pos.le hθ0
        (hnorms.tr k) (run.hnonrestore_normal k hkR).1
    have hdec := (assSufficientDecrease_iff ..).mp hsd k hkR
    dsimp only at hdec
    have hω_nn : 0 ≤ run.ωTwo k :=
      critVal_nonneg (run.hnonrestore_normal k hkR).1.mem (isEquivNorm_normTwoSeminorm n)
    have hlhs_nn : 0 ≤ C.cSd * run.ωTwo k * min (run.ωTwo k / C.W) (min (run.ΔSeq k) 1) :=
      mul_nonneg (mul_nonneg C.hcSd_pos.le hω_nn)
        (le_min (div_nonneg hω_nn C.hW_pos.le) (le_min (run.hΔ_pos k).le zero_le_one))
    rw [run.ωTwo_def, run.xN_def, run.linFeas_def] at hlhs_nn
    have hle0 : 0 ≤ maxScalar (run.mf k) (run.xSeq k + run.nSeq k) -
        maxScalar (run.mf k) (run.xSeq k + run.nSeq k + run.σSeq k • run.dSeq k) :=
      hlhs_nn.trans hdec
    have hmodel_nn : 0 ≤ maxScalar (run.mf k) (run.xSeq k) -
        maxScalar (run.mf k) (run.xSeq k + (run.nSeq k + run.σSeq k • run.dSeq k)) := by
      rw [add_assoc] at hle0
      simpa only [hn0, add_zero] using hle0
    have hlt := ((run.hnonrestore_accept k hkA).2.1.mp hk)
    rw [← run.θ_def, hθ0, Real.zero_rpow C.hψ_pos.ne', mul_zero] at hlt
    linarith

/-- On every non-filter iteration `k ∉ filterIndices`, either the iterate is unchanged (rejected)
or the true scalarization decreases by at least `ν₁ * κ_θ * θ_k ^ ψ` (accepted `f`-iteration). -/
theorem nonFilter_step_eq_or_decrease {k : ℕ} (hk : k ∉ run.filterIndices) :
    (run.θ (k + 1) = run.θ k ∧ run.Φ (k + 1) = run.Φ k) ∨
      C.ν₁ * C.κθ * (run.θ k) ^ C.ψ ≤ run.Φ k - run.Φ (k + 1) := by
  have hkR : k ∉ run.restoreIndices := fun h ↦ hk (run.hrestore_subset_filter h)
  by_cases hkA : k ∈ run.acceptIndices
  · right
    have hacc := run.hnonrestore_accept k hkA
    have hmod_ge : C.κθ * (run.θ k) ^ C.ψ ≤
        maxScalar (run.mf k) (run.xSeq k) - maxScalar (run.mf k) (run.xTrial k) := by
      have hnot := mt hacc.2.1.mpr hk
      push Not at hnot
      simpa [run.θ_def, run.xTrial_def, run.sSeq_def] using hnot
    have hρ_ge : C.ν₁ ≤ (run.Φ k - run.Φ (k + 1)) /
        (maxScalar (run.mf k) (run.xSeq k) - maxScalar (run.mf k) (run.xTrial k)) := by
      have hrat := ((run.hnonrestore_accept_iff k hkR).mp hkA).2
      simpa [run.Φ_def, run.θ_def, run.xTrial_def, run.sSeq_def, hacc.1] using hrat hmod_ge
    set D : ℝ := maxScalar (run.mf k) (run.xSeq k) - maxScalar (run.mf k) (run.xTrial k)
    have hD_nn : 0 ≤ D :=
      (mul_nonneg C.hκθ_pos.le (Real.rpow_nonneg (prob.infeasibility_nonneg _) C.ψ)).trans hmod_ge
    have hD_pos : 0 < D := lt_of_le_of_ne hD_nn fun hD0 ↦ by
      rw [← hD0, div_zero] at hρ_ge; linarith [C.hν₁_pos]
    have hnum_ge : C.ν₁ * D ≤ run.Φ k - run.Φ (k + 1) := (le_div_iff₀ hD_pos).mp hρ_ge
    calc C.ν₁ * C.κθ * (run.θ k) ^ C.ψ = C.ν₁ * (C.κθ * (run.θ k) ^ C.ψ) := by ring
      _ ≤ C.ν₁ * D := mul_le_mul_of_nonneg_left hmod_ge C.hν₁_pos.le
      _ ≤ run.Φ k - run.Φ (k + 1) := hnum_ge
  · left
    have hx := (run.hnonrestore_reject k hkR hkA).1
    exact ⟨by rw [run.θ_def, run.θ_def, hx], by rw [run.Φ_def, run.Φ_def, hx]⟩

/-- Lower bound `γ₀ * Δ_k ≤ ΔBar_{k+1}` on every non-restoration iteration. -/
theorem γ₀_mul_Δ_le_ΔBar_succ {k : ℕ} (hkR : k ∉ run.restoreIndices) :
    C.γ₀ * run.ΔSeq k ≤ run.ΔBarSeq (k + 1) := by
  by_cases hkA : k ∈ run.acceptIndices
  · have hacc := run.hnonrestore_accept k hkA
    by_cases hρ : run.ρ k < C.ν₀
    · exact (hacc.2.2.2.2.1 (by simpa [run.ρ_def, run.xTrial_def, run.sSeq_def] using hρ)).1
    · push Not at hρ
      have hge := (hacc.2.2.2.2.2 (by simpa [run.ρ_def, run.xTrial_def, run.sSeq_def] using hρ)).1
      exact (mul_le_of_le_one_left (run.hΔ_pos k).le C.hγ₀_lt_one.le).trans hge
  · exact (run.hnonrestore_reject k hkR hkA).2.2.2.1

/-- Equivalent division form `Δ_k ≤ ΔBar_{k+1} / γ₀` on every non-restoration iteration. -/
theorem Δ_le_ΔBar_next_div_γ₀ {k : ℕ} (hkR : k ∉ run.restoreIndices) :
    run.ΔSeq k ≤ run.ΔBarSeq (k + 1) / C.γ₀ :=
  (le_div_iff₀ C.hγ₀_pos).mpr (by linarith [run.γ₀_mul_Δ_le_ΔBar_succ hkR])

/-- Under `NormalStepsBounded`, sufficiently small `θ_k` relative to `ΔBar_k` prevents
restoration. -/
theorem not_mem_restoreIndices_of_θ_small (hnorm : run.NormalStepsBounded) {k : ℕ}
    (hθ : run.θ k ≤ C.δn)
    (hsmall : C.cUbn * run.θ k ≤
      C.cDelta * run.ΔBarSeq k * min 1 (C.cMu * (run.ΔBarSeq k) ^ C.μ)) :
    k ∉ run.restoreIndices := by
  intro hkR
  obtain ⟨nCand, hnCand, hbd⟩ :=
    (assNormalStepExistsBounded_iff ..).mp ((run.normalStepsBounded_iff.mp hnorm k).1) hθ
  exact (run.hrestore_step k hkR).2.2.2.2 nCand hnCand
    ((isCompatibleNormalStep_iff ..).mpr (hbd.trans hsmall))

/-- Under `NormalStepsBounded`, sufficiently small `θ_k` relative to `α * Δ_k` prevents the
Criticality Routine from exiting via `BREAK`. -/
theorem not_critExitedByBreak_of_θ_small (hnorm : run.NormalStepsBounded) {k : ℕ}
    (hsmall : C.cUbn * run.θ k ≤
      C.cDelta * (C.α * run.ΔSeq k) * min 1 (C.cMu * (C.α * run.ΔSeq k) ^ C.μ)) :
    ¬ run.critExitedByBreak k := by
  intro hbrk
  obtain ⟨_, hθ_lt, hno⟩ := run.hcrit_break_imp k hbrk
  obtain ⟨nB, hnB, hbd⟩ := (assNormalStepExistsBounded_iff ..).mp
    ((run.normalStepsBounded_iff.mp hnorm k).2 hbrk) (hθ_lt.le.trans C.hεθ_le_δn)
  exact hno nB hnB ((isCompatibleNormalStep_iff ..).mpr (hbd.trans hsmall))

/-- Under `NormalStepsBounded`, on a non-restoration iteration with `θ_k < ε_θ` and `θ_k` small
relative to `α * Δ_k`, the criticality measure satisfies `min ε_χ (Δ_k / M) ≤ χ_k`. -/
theorem min_εχ_div_M_le_χ_of_θ_small (hnorm : run.NormalStepsBounded) {k : ℕ}
    (hkR : k ∉ run.restoreIndices) (hθ : run.θ k < C.εθ)
    (hsmall : C.cUbn * run.θ k ≤
      C.cDelta * (C.α * run.ΔSeq k) * min 1 (C.cMu * (C.α * run.ΔSeq k) ^ C.μ)) :
    min C.εχ (run.ΔSeq k / C.M) ≤ run.χ k :=
  run.hnonrestore_crit_test k hkR hθ (run.not_critExitedByBreak_of_θ_small hnorm hsmall)

/-- Equivalence between `run.χ k` and `run.χTwo k` under uniform norm equivalence on
non-restoration iterations. -/
theorem chiTwo_equiv_chi {c : ℝ} (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    {k : ℕ} (hkR : k ∉ run.restoreIndices) :
    (1 / c) * run.χ k ≤ run.χTwo k ∧ run.χTwo k ≤ c * run.χ k := by
  rw [run.χ_def, run.χTwo_def, run.ω_def, run.ωTwo_def, run.xN_def, run.linFeas_def]
  have heq := critVal_equiv_normTwo_sharp (mf := run.mf k) (run.hnonrestore_normal k hkR).1.mem
    (convex_approxLinearizedFeasibleSet (run.mh k) (run.mg k) (run.xSeq k)) (hnorms.prob k)
  exact modCrit_equiv hnorms.one_le heq.1 heq.2

/-- Nonnegativity of `run.χTwo k` on non-restoration iterations. -/
theorem chiTwo_nonneg {k : ℕ} (hkR : k ∉ run.restoreIndices) : 0 ≤ run.χTwo k := by
  rw [run.χTwo_def, run.ωTwo_def, run.xN_def, run.linFeas_def]
  exact modCrit_nonneg
    (critVal_nonneg (run.hnonrestore_normal k hkR).1.mem (isEquivNorm_normTwoSeminorm n))

/-- Nonnegativity of `run.χ k` on non-restoration iterations when `run.νProb k` is
norm-equivalent. -/
theorem chi_nonneg {k : ℕ} {c : ℝ} (hν : IsEquivNorm c (run.νProb k))
    (hkR : k ∉ run.restoreIndices) : 0 ≤ run.χ k := by
  rw [run.χ_def, run.ω_def, run.xN_def, run.linFeas_def]
  exact modCrit_nonneg (critVal_nonneg (run.hnonrestore_normal k hkR).1.mem hν)

end TrustRegionFilterRun

/-- Every finite subset `T ⊆ ℕ` is avoided on a tail `[k₀, ∞)`. -/
theorem exists_tail_outside_finite {T : Set ℕ} (hT : T.Finite) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, k ∉ T := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ _ h ↦ h⟩
  · refine ⟨hT.toFinset.max' (hT.toFinset_nonempty.mpr hne) + 1, fun k hk hkT ↦ ?_⟩
    have hle := hT.toFinset.le_max' k (hT.mem_toFinset.mpr hkT)
    omega

/-- When `run.filterIndices` is finite, there exists a tail `k ≥ k₀` with no filter or
restoration steps and constant filter `run.filterSeq k = run.filterSeq k₀`. -/
theorem TrustRegionFilterRun.exists_filterIndices_tail {n K M P : ℕ} [NeZero K]
    {prob : MultiobjectiveProblem n K M P} {C : AlgorithmConstants}
    (run : TrustRegionFilterRun n K M P prob C) (hZ : run.filterIndices.Finite) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      k ∉ run.filterIndices ∧ k ∉ run.restoreIndices ∧ run.filterSeq k = run.filterSeq k₀ := by
  obtain ⟨k₀, hk₀⟩ := exists_tail_outside_finite hZ
  refine ⟨k₀, fun k hk ↦ ⟨hk₀ k hk, fun hkR ↦ hk₀ k hk (run.hrestore_subset_filter hkR), ?_⟩⟩
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [run.filterSeq_keep (hk₀ m hm), ih]

end AlgorithmRun

end Papers.arxiv_2208_12094
