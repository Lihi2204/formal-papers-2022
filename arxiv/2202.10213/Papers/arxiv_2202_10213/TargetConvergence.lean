module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Ferrandi, Michiel E. Hochstenbach,
   Natasa Krejic, "A harmonic framework for stepsize selection in gradient methods",
   arXiv:2202.10213, https://arxiv.org/abs/2202.10213. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10213.Defs
public import Papers.arxiv_2202_10213.Convergence

import Papers.arxiv_2202_10213.SecantRegularization
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Target-Strategy Convergence Corollaries and Algorithm 1 Termination

This module formalizes the target-strategy R-linear convergence corollaries from Sections 3.7,
4.3, and 5 of Ferrandi, Hochstenbach, and Krejić (`arXiv:2202.10213`), together with eventual
satisfaction of the Algorithm 1 relative gradient stopping criterion (`quadStoppingPred`):

- `quadTBBInvStep_nonpos_target_bounds`: spectral bounds for nonpositive targets `τ ≤ 0`.
- `cotTarget_nonpos`, `convexCombTarget_nonpos`: nonpositivity of `COT` and `CON` targets.
- `quadTBBInvStep_posTarget_bounds_all`, `quadTBBInvStep_iterTarget_bounds_all`: spectral bounds
  for `IBB2 ρ` (`ρ > 1`) and `ITER` valid for all nonzero steps `s ≠ 0`.
- `nonposTarget_satisfiesConvAssumption`, `cotTarget_rLinear_convergence`,
  `posTarget_rLinear_convergence` (`ρ > 2`, `remark1`), `iterTarget_rLinear_convergence` (`k ≥ 3`).
- `quadTBBState_rLinear_convergence_of_nonpos`, `quadTBBState_err_rLinear_convergence_of_nonpos`,
  `quadTBBState_tendsto_uniqueMin_of_nonpos`, and `quadTBBState_stopping_eventually` (Algorithm 1).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Real

namespace Papers.arxiv_2202_10213

section TargetStrategyCorollaries

variable {n : ℕ}

private theorem repr_matOp_target {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (s : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (sortedEigenvectorBasis hA).repr (matOp A s) i =
      sortedEigenvalues hA i * (sortedEigenvectorBasis hA).repr s i := by
  rw [OrthonormalBasis.repr_apply_apply, ← (matOp_isSelfAdjoint hA).adjoint_eq,
    ContinuousLinearMap.adjoint_inner_right, matOp_sortedEigenvectorBasis,
    inner_smul_left, conj_trivial, OrthonormalBasis.repr_apply_apply]

private theorem inner_eq_sum_repr_target {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ =
      ∑ i : Fin n, (sortedEigenvectorBasis hA).repr u i * (sortedEigenvectorBasis hA).repr v i := by
  rw [← (sortedEigenvectorBasis hA).repr.inner_map_map u v, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private theorem quadBB2InvStep_le_lambdaMax_of_ne_zero {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) [NeZero n] {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) :
    quadBB2InvStep A s ≤ lambdaMax hA := by
  have hsAs : 0 < ⟪s, matOp A s⟫_ℝ := (matOp_isSPD hA).inner_pos hs
  rw [quadBB2InvStep_def, div_le_iff₀ hsAs,
    inner_eq_sum_repr_target hA.isHermitian (matOp A s) (matOp A s),
    inner_eq_sum_repr_target hA.isHermitian s (matOp A s), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [repr_matOp_target]
  have hle := sortedEigenvalues_le_lambdaMax hA i
  have hpos := (sortedEigenvalues_pos hA i).le
  set x := (sortedEigenvectorBasis hA.isHermitian).repr s i
  set l := sortedEigenvalues hA.isHermitian i
  have hdiff : 0 ≤ (lambdaMax hA - l) * l * x ^ 2 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hle) hpos) (sq_nonneg x)
  have hid : lambdaMax hA * (x * (l * x)) - l * x * (l * x) =
      (lambdaMax hA - l) * l * x ^ 2 := by
    ring
  linarith only [hdiff, hid]

/-- Spectral bounds for nonpositive targets `τ ≤ 0` (Sections 3.6–3.7, 4.3, 5): for all
`s ≠ 0`, `λ₁ ≤ α^{BB1}(s) ≤ α(s, τ) ≤ α^{BB2}(s) ≤ λₙ`. -/
theorem quadTBBInvStep_nonpos_target_bounds {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) {τ : ℝ} (hτ : τ ≤ 0) :
    quadBB1InvStep A s ≤ quadTBBInvStep A s τ ∧
    quadTBBInvStep A s τ ≤ quadBB2InvStep A s ∧
    lambdaMin hA ≤ quadTBBInvStep A s τ ∧
    quadTBBInvStep A s τ ≤ lambdaMax hA := by
  have hss : 0 < ⟪s, s⟫_ℝ := real_inner_self_pos.mpr hs
  have hsAs : 0 < ⟪s, matOp A s⟫_ℝ := (matOp_isSPD hA).inner_pos hs
  have hden : 0 < ⟪s, matOp A s⟫_ℝ - τ * ⟪s, s⟫_ℝ := by
    nlinarith only [hsAs, hτ, hss]
  have hcs : ⟪s, matOp A s⟫_ℝ ^ 2 ≤ ⟪s, s⟫_ℝ * ⟪matOp A s, matOp A s⟫_ℝ := by
    rw [sq]; exact real_inner_mul_inner_self_le s (matOp A s)
  have hcomm : ⟪matOp A s, s⟫_ℝ = ⟪s, matOp A s⟫_ℝ := real_inner_comm s (matOp A s)
  have h1 : quadBB1InvStep A s ≤ quadTBBInvStep A s τ := by
    rw [quadBB1InvStep_def, quadTBBInvStep_eq_shifted_quad, div_le_div_iff₀ hss hden, hcomm]
    nlinarith only [hcs]
  have h2 : quadTBBInvStep A s τ ≤ quadBB2InvStep A s := by
    rw [quadTBBInvStep_eq_shifted_quad, quadBB2InvStep_def, div_le_div_iff₀ hden hsAs, hcomm]
    have hnonneg : 0 ≤ (-τ) * (⟪s, s⟫_ℝ * ⟪matOp A s, matOp A s⟫_ℝ - ⟪s, matOp A s⟫_ℝ ^ 2) :=
      mul_nonneg (by linarith only [hτ]) (by linarith only [hcs])
    linarith only [hnonneg]
  exact ⟨h1, h2, le_trans (lambdaMin_le_quadBB1InvStep hA hs) h1,
    le_trans h2 (quadBB2InvStep_le_lambdaMax_of_ne_zero hA hs)⟩

/-- The cotangent-family target `cotTarget` (Section 4.3, Eq. (16)) is always nonpositive for SPD
`A`. -/
theorem cotTarget_nonpos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (s : EuclideanSpace ℝ (Fin n)) (q r : ℝ) :
    cotTarget s (matOp A s) q r ≤ 0 := by
  rw [cotTarget_def, neg_nonpos]
  have hsin : 0 ≤ Real.sin (InnerProductGeometry.angle s (matOp A s)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _)
  have hcos : 0 ≤ Real.cos (InnerProductGeometry.angle s (matOp A s)) := by
    rw [InnerProductGeometry.cos_angle]
    have hinner : 0 ≤ ⟪s, matOp A s⟫_ℝ := by
      by_cases hs : s = 0
      · simp [hs]
      · exact ((matOp_isSPD hA).inner_pos hs).le
    exact div_nonneg hinner (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact div_nonneg (Real.rpow_nonneg hcos q) (Real.rpow_nonneg hsin r)

/-- For `ζ ∈ [0, 1)`, the convex combination target `convexCombTarget` (Section 3.7, Eq. (13)) is
nonpositive for SPD `A`. -/
theorem convexCombTarget_nonpos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (s : EuclideanSpace ℝ (Fin n)) {ζ : ℝ} (hζ : ζ ∈ Set.Ico (0 : ℝ) 1) :
    convexCombTarget s (matOp A s) ζ ≤ 0 := by
  rw [convexCombTarget_def, bb2InvStep_def]
  have hbb2 : 0 ≤ ⟪matOp A s, matOp A s⟫_ℝ / ⟪s, matOp A s⟫_ℝ := by
    by_cases hs : s = 0
    · simp [hs]
    · exact div_nonneg real_inner_self_nonneg ((matOp_isSPD hA).inner_pos hs).le
  have hcoef : 0 ≤ ζ / (1 - ζ) := div_nonneg hζ.1 (sub_pos.mpr hζ.2).le
  nlinarith

/-- Positive target `posTarget` (`IBB2 ρ`, `ρ > 1`, Section 3.7, Eq. (14)) bounds for ALL
`s ≠ 0` (covering both non-eigenvectors and eigenvectors). -/
theorem quadTBBInvStep_posTarget_bounds_all {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) {ρ : ℝ} (hρ : 1 < ρ) :
    ((ρ - 1) / ρ) * quadBB1InvStep A s ≤ quadTBBInvStep A s (posTarget s (matOp A s) ρ) ∧
    ((ρ - 1) / ρ) * lambdaMin hA ≤ quadTBBInvStep A s (posTarget s (matOp A s) ρ) ∧
    quadTBBInvStep A s (posTarget s (matOp A s) ρ) ≤ lambdaMax hA := by
  have hb := quadTBBInvStep_posTarget_eq_and_bounds hA hs hρ
  exact ⟨hb.2.1, hb.2.2.2.1, hb.2.2.2.2⟩

/-- Iteration-dependent target `iterTarget` (`ITER`, `1 < ρ ≤ k`, Section 3.7, Eq. (15)) bounds
for ALL `s ≠ 0`. -/
theorem quadTBBInvStep_iterTarget_bounds_all {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) {ρ : ℝ} (hρ : 1 < ρ)
    {k : ℕ} (hk : ρ ≤ (k : ℝ)) :
    ((ρ - 1) / ρ) * quadBB1InvStep A s ≤ quadTBBInvStep A s (iterTarget s (matOp A s) k) ∧
    ((ρ - 1) / ρ) * lambdaMin hA ≤ quadTBBInvStep A s (iterTarget s (matOp A s) k) ∧
    quadTBBInvStep A s (iterTarget s (matOp A s) k) ≤ lambdaMax hA := by
  exact quadTBBInvStep_iterTarget_bounds hA hs hρ hk

/-- Nonpositive target sequences (`τ (k + 1) ≤ 0`) satisfy `SatisfiesConvAssumption` (`assumption`)
with `ξlow = 1`, `ξup = 1`, `M₂ = 2`, and therefore converge R-linearly (Section 5). -/
theorem nonposTarget_satisfiesConvAssumption {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] {b x₀ : EuclideanSpace ℝ (Fin n)} {β α τ : ℕ → ℝ}
    (hβ : ∀ k, β k = (α k)⁻¹)
    (hα0 : lambdaMin hA ≤ α 0 ∧ α 0 ≤ lambdaMax hA)
    (hτ : ∀ k, τ (k + 1) ≤ 0)
    (hstep : ∀ k,
      (quadGradSeq A b x₀ β k ≠ 0 →
        α (k + 1) = quadTBBInvStep A (-β k • quadGradSeq A b x₀ β k) (τ (k + 1))) ∧
      (quadGradSeq A b x₀ β k = 0 → lambdaMin hA ≤ α (k + 1) ∧ α (k + 1) ≤ lambdaMax hA)) :
    SatisfiesConvAssumption hA b x₀ β α 1 1 2 ∧
      Optimization.ConvergesRLinearlyTo (quadGradSeq A b x₀ β) 0 := by
  have hglobal : ∀ k, 1 * lambdaMin hA ≤ α k ∧ α k ≤ 1 * lambdaMax hA := fun k ↦ by
    induction k with
    | zero => simpa using hα0
    | succ k ih =>
      by_cases hg : quadGradSeq A b x₀ β k = 0
      · simpa using (hstep k).2 hg
      · have hα_pos : 0 < α k := lt_of_lt_of_le (lambdaMin_pos hA) (by simpa using ih.1)
        have hβ_ne : β k ≠ 0 := by rw [hβ k]; exact inv_ne_zero hα_pos.ne'
        have hs_ne : -β k • quadGradSeq A b x₀ β k ≠ 0 := smul_ne_zero (neg_ne_zero.mpr hβ_ne) hg
        have hb := quadTBBInvStep_nonpos_target_bounds hA hs_ne (hτ k)
        rw [(hstep k).1 hg, one_mul, one_mul]
        exact ⟨hb.2.2.1, hb.2.2.2⟩
  have hbb1 : ∀ k, quadGradSeq A b x₀ β k ≠ 0 →
      1 * quadBB1InvStep A (-β k • quadGradSeq A b x₀ β k) ≤ α (k + 1) := fun k hg ↦ by
    have hα_pos : 0 < α k := lt_of_lt_of_le (lambdaMin_pos hA) (by simpa using (hglobal k).1)
    have hβ_ne : β k ≠ 0 := by rw [hβ k]; exact inv_ne_zero hα_pos.ne'
    have hs_ne : -β k • quadGradSeq A b x₀ β k ≠ 0 := smul_ne_zero (neg_ne_zero.mpr hβ_ne) hg
    have hb := quadTBBInvStep_nonpos_target_bounds hA hs_ne (hτ k)
    rw [(hstep k).1 hg, one_mul]
    exact hb.1
  have hconv0 := satisfiesConvAssumption_of_tbb_bounds hA (ξlow := 1) (ξup := 1)
    ⟨by norm_num, le_rfl⟩ le_rfl hβ hglobal hbb1
  rw [show ((1 : ℝ) - 1 / 2)⁻¹ = 2 by norm_num] at hconv0
  exact ⟨hconv0, tbb_quad_rLinearConverges hA hconv0⟩

/-- Cotangent-family (`COT`, Section 4.3) TBB iteration converges R-linearly for any `q, r : ℝ`. -/
theorem cotTarget_rLinear_convergence {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {b x₀ : EuclideanSpace ℝ (Fin n)} {β α : ℕ → ℝ} (q r : ℝ)
    (hβ : ∀ k, β k = (α k)⁻¹)
    (hα0 : lambdaMin hA ≤ α 0 ∧ α 0 ≤ lambdaMax hA)
    (hstep : ∀ k,
      (quadGradSeq A b x₀ β k ≠ 0 →
        let sk := -β k • quadGradSeq A b x₀ β k
        α (k + 1) = quadTBBInvStep A sk (cotTarget sk (matOp A sk) q r)) ∧
      (quadGradSeq A b x₀ β k = 0 → lambdaMin hA ≤ α (k + 1) ∧ α (k + 1) ≤ lambdaMax hA)) :
    SatisfiesConvAssumption hA b x₀ β α 1 1 2 ∧
      Optimization.ConvergesRLinearlyTo (quadGradSeq A b x₀ β) 0 :=
  nonposTarget_satisfiesConvAssumption hA hβ hα0
    (τ := fun k ↦ match k with
      | 0 => 0
      | k + 1 =>
        let sk := -β k • quadGradSeq A b x₀ β k
        cotTarget sk (matOp A sk) q r)
    (fun _ ↦ cotTarget_nonpos hA _ q r) hstep

/-- Positive target `IBB2 ρ` (`posTarget` with `ρ > 2`, Section 3.7 & Section 5) satisfies
`SatisfiesConvAssumption` (`assumption`) and converges R-linearly. -/
theorem posTarget_rLinear_convergence {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {b x₀ : EuclideanSpace ℝ (Fin n)} {β α : ℕ → ℝ} {ρ : ℝ} (hρ : 2 < ρ)
    (hβ : ∀ k, β k = (α k)⁻¹)
    (hα0 : ((ρ - 1) / ρ) * lambdaMin hA ≤ α 0 ∧ α 0 ≤ lambdaMax hA)
    (hstep : ∀ k,
      (quadGradSeq A b x₀ β k ≠ 0 →
        let sk := -β k • quadGradSeq A b x₀ β k
        α (k + 1) = quadTBBInvStep A sk (posTarget sk (matOp A sk) ρ)) ∧
      (quadGradSeq A b x₀ β k = 0 →
        ((ρ - 1) / ρ) * lambdaMin hA ≤ α (k + 1) ∧ α (k + 1) ≤ lambdaMax hA)) :
    SatisfiesConvAssumption hA b x₀ β α ((ρ - 1) / ρ) 1 ((((ρ - 1) / ρ) - 1 / 2)⁻¹) ∧
      Optimization.ConvergesRLinearlyTo (quadGradSeq A b x₀ β) 0 := by
  let ξlow : ℝ := (ρ - 1) / ρ
  have hρ_pos : 0 < ρ := by linarith
  have hξ_gt : 1 / 2 < ξlow := by dsimp [ξlow]; rw [lt_div_iff₀ hρ_pos]; linarith
  have hξ_le : ξlow ≤ 1 := by dsimp [ξlow]; rw [div_le_one hρ_pos]; linarith
  have hglobal : ∀ k, ξlow * lambdaMin hA ≤ α k ∧ α k ≤ 1 * lambdaMax hA := fun k ↦ by
    induction k with
    | zero => simpa [ξlow] using hα0
    | succ k ih =>
      by_cases hg : quadGradSeq A b x₀ β k = 0
      · simpa [ξlow] using (hstep k).2 hg
      · have hα_pos : 0 < α k := lt_of_lt_of_le (mul_pos (by linarith) (lambdaMin_pos hA)) ih.1
        have hβ_ne : β k ≠ 0 := by rw [hβ k]; exact inv_ne_zero hα_pos.ne'
        have hs_ne : -β k • quadGradSeq A b x₀ β k ≠ 0 := smul_ne_zero (neg_ne_zero.mpr hβ_ne) hg
        have hb := quadTBBInvStep_posTarget_bounds_all hA hs_ne (ρ := ρ) (by linarith)
        rw [(hstep k).1 hg, one_mul]
        exact ⟨hb.2.1, hb.2.2⟩
  have hbb1 : ∀ k, quadGradSeq A b x₀ β k ≠ 0 →
      ξlow * quadBB1InvStep A (-β k • quadGradSeq A b x₀ β k) ≤ α (k + 1) := fun k hg ↦ by
    have hα_pos : 0 < α k := lt_of_lt_of_le
      (mul_pos (by linarith) (lambdaMin_pos hA)) (hglobal k).1
    have hβ_ne : β k ≠ 0 := by rw [hβ k]; exact inv_ne_zero hα_pos.ne'
    have hs_ne : -β k • quadGradSeq A b x₀ β k ≠ 0 := smul_ne_zero (neg_ne_zero.mpr hβ_ne) hg
    have hb := quadTBBInvStep_posTarget_bounds_all hA hs_ne (ρ := ρ) (by linarith)
    rw [(hstep k).1 hg]
    exact hb.1
  have hconv := satisfiesConvAssumption_of_tbb_bounds hA ⟨hξ_gt, hξ_le⟩ le_rfl hβ hglobal hbb1
  exact ⟨hconv, tbb_quad_rLinearConverges hA hconv⟩

private theorem quadIterates_shift {A : Matrix (Fin n) (Fin n) ℝ}
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (k₀ k : ℕ) :
    quadIterates A b x₀ β (k + k₀) =
      quadIterates A b (quadIterates A b x₀ β k₀) (fun j ↦ β (j + k₀)) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + k₀ = k + k₀ + 1 by ring, quadIterates_succ, quadIterates_succ, ih]

private theorem quadGradSeq_shift {A : Matrix (Fin n) (Fin n) ℝ}
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (k₀ k : ℕ) :
    quadGradSeq A b x₀ β (k + k₀) =
      quadGradSeq A b (quadIterates A b x₀ β k₀) (fun j ↦ β (j + k₀)) k := by
  simp only [quadGradSeq_def, quadIterates_shift]

/-- Iteration-dependent target `ITER` (`τ_k = k α^{BB2}_k`, Section 3.7 & Section 5): once `k ≥ 3`
(where `ρ = 3 > 2`), the shifted tail satisfies `SatisfiesConvAssumption` (`assumption`) with
`ξlow = 2 / 3`, `ξup = 1`, `M₂ = 6`, so the full gradient sequence converges R-linearly. -/
theorem iterTarget_rLinear_convergence {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {b x₀ : EuclideanSpace ℝ (Fin n)} {β α : ℕ → ℝ}
    (hβ : ∀ k, β k = (α k)⁻¹)
    (hα2 : α 2 ≠ 0)
    (hstep : ∀ k : ℕ, 2 ≤ k →
      (quadGradSeq A b x₀ β k ≠ 0 →
        let sk := -β k • quadGradSeq A b x₀ β k
        α (k + 1) = quadTBBInvStep A sk (iterTarget sk (matOp A sk) (k + 1))) ∧
      (quadGradSeq A b x₀ β k = 0 →
        (2 / 3 : ℝ) * lambdaMin hA ≤ α (k + 1) ∧ α (k + 1) ≤ lambdaMax hA)) :
    Optimization.ConvergesRLinearlyTo (quadGradSeq A b x₀ β) 0 := by
  let x₃ := quadIterates A b x₀ β 3
  let β' : ℕ → ℝ := fun j ↦ β (j + 3)
  let α' : ℕ → ℝ := fun j ↦ α (j + 3)
  have hβ' : ∀ j, β' j = (α' j)⁻¹ := fun j ↦ hβ (j + 3)
  have h23 : ((3 : ℝ) - 1) / 3 = 2 / 3 := by norm_num
  have hα3 : (2 / 3 : ℝ) * lambdaMin hA ≤ α' 0 ∧ α' 0 ≤ lambdaMax hA := by
    dsimp [α']
    by_cases hg2 : quadGradSeq A b x₀ β 2 = 0
    · exact (hstep 2 le_rfl).2 hg2
    · have hβ2_ne : β 2 ≠ 0 := by rw [hβ 2]; exact inv_ne_zero hα2
      have hs2 : -β 2 • quadGradSeq A b x₀ β 2 ≠ 0 := smul_ne_zero (neg_ne_zero.mpr hβ2_ne) hg2
      have hb := quadTBBInvStep_iterTarget_bounds_all hA hs2 (ρ := 3) (by norm_num) (k := 3)
        (by norm_num)
      rw [h23] at hb
      rw [(hstep 2 le_rfl).1 hg2]
      exact ⟨hb.2.1, hb.2.2⟩
  have hglobal' : ∀ j, (2 / 3 : ℝ) * lambdaMin hA ≤ α' j ∧ α' j ≤ 1 * lambdaMax hA := fun j ↦ by
    induction j with
    | zero => simpa using hα3
    | succ j ih =>
      dsimp [α']
      by_cases hg : quadGradSeq A b x₀ β (j + 3) = 0
      · simpa [add_assoc] using (hstep (j + 3) (by omega)).2 hg
      · have hα_pos : 0 < α (j + 3) :=
          lt_of_lt_of_le (mul_pos (by norm_num) (lambdaMin_pos hA)) ih.1
        have hβ_ne : β (j + 3) ≠ 0 := by rw [hβ (j + 3)]; exact inv_ne_zero hα_pos.ne'
        have hs_ne : -β (j + 3) • quadGradSeq A b x₀ β (j + 3) ≠ 0 :=
          smul_ne_zero (neg_ne_zero.mpr hβ_ne) hg
        have hb := quadTBBInvStep_iterTarget_bounds_all hA hs_ne (ρ := 3) (by norm_num)
          (k := j + 3 + 1) (by exact_mod_cast (by omega : 3 ≤ j + 3 + 1))
        rw [h23] at hb
        rw [show j + 1 + 3 = j + 3 + 1 by ring, (hstep (j + 3) (by omega)).1 hg, one_mul]
        exact ⟨hb.2.1, hb.2.2⟩
  have hbb1' : ∀ j, quadGradSeq A b x₃ β' j ≠ 0 →
      (2 / 3 : ℝ) * quadBB1InvStep A (-β' j • quadGradSeq A b x₃ β' j) ≤ α' (j + 1) := fun j hj ↦ by
    have hj' : quadGradSeq A b x₀ β (j + 3) ≠ 0 := by
      simpa [x₃, β', quadGradSeq_shift] using hj
    have hα_pos : 0 < α' j :=
      lt_of_lt_of_le (mul_pos (by norm_num) (lambdaMin_pos hA)) (hglobal' j).1
    have hβ_ne : β' j ≠ 0 := by rw [hβ' j]; exact inv_ne_zero hα_pos.ne'
    have hs_ne : -β (j + 3) • quadGradSeq A b x₀ β (j + 3) ≠ 0 :=
      smul_ne_zero (neg_ne_zero.mpr hβ_ne) hj'
    have hb := quadTBBInvStep_iterTarget_bounds_all hA hs_ne (ρ := 3) (by norm_num)
      (k := j + 3 + 1) (by exact_mod_cast (by omega : 3 ≤ j + 3 + 1))
    rw [h23] at hb
    dsimp [α', β']
    rw [show j + 1 + 3 = j + 3 + 1 by ring, (hstep (j + 3) (by omega)).1 hj',
      ← quadGradSeq_shift b x₀ β 3 j]
    exact hb.1
  have hconv' := satisfiesConvAssumption_of_tbb_bounds hA (ξlow := 2 / 3) (ξup := 1)
    ⟨by norm_num, by norm_num⟩ le_rfl hβ' hglobal' hbb1'
  have hshift : Optimization.ConvergesRLinearlyTo (fun j ↦ quadGradSeq A b x₀ β (j + 3)) 0 := by
    have heq : (fun j ↦ quadGradSeq A b x₀ β (j + 3)) = quadGradSeq A b x₃ β' := by
      funext j; exact quadGradSeq_shift b x₀ β 3 j
    rw [heq]
    exact tbb_quad_rLinearConverges hA hconv'
  exact convergesRLinearlyTo_shift (quadGradSeq A b x₀ β) 0 3 hshift

/-- First projection of Algorithm 1 (`quadTBBState`) agrees with `quadIterates` using the
second-projection stepsizes `β k := (quadTBBState A b x₀ β₀ τ k).2`. -/
theorem quadTBBState_fst_eq_quadIterates (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β₀ : ℝ) (τ : ℕ → ℝ) (k : ℕ) :
    (quadTBBState A b x₀ β₀ τ k).1 =
      quadIterates A b x₀ (fun j ↦ (quadTBBState A b x₀ β₀ τ j).2) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (quadTBBState A b x₀ β₀ τ k).1 +
        (-(quadTBBState A b x₀ β₀ τ k).2 • quadGrad A b (quadTBBState A b x₀ β₀ τ k).1) =
      quadIterates A b x₀ (fun j ↦ (quadTBBState A b x₀ β₀ τ j).2) k -
        (quadTBBState A b x₀ β₀ τ k).2 •
          quadGrad A b (quadIterates A b x₀ (fun j ↦ (quadTBBState A b x₀ β₀ τ j).2) k)
    rw [ih, neg_smul, sub_eq_add_neg]

private theorem convergesRLinearlyTo_of_exists_zero {A : Matrix (Fin n) (Fin n) ℝ}
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ)
    (hex : ∃ k : ℕ, quadGradSeq A b x₀ β k = 0) :
    Optimization.ConvergesRLinearlyTo (quadGradSeq A b x₀ β) 0 := by
  rcases hex with ⟨k₀, hk₀⟩
  refine Optimization.convergesRLinearlyTo_of_eventually_le (C := 0) (μ := 1 / 2)
    (by norm_num) (by norm_num) ?_
  rw [eventually_atTop]
  refine ⟨k₀, fun k hk ↦ ?_⟩
  rw [dist_zero_right, quadGradSeq_eq_zero_of_le b x₀ β hk₀ hk, norm_zero, zero_mul]

private theorem quadTBBStep_pos_and_inv_of_nonpos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) {τ : ℝ} (hτ : τ ≤ 0) :
    0 < quadTBBStep A s τ ∧ (quadTBBStep A s τ)⁻¹ = quadTBBInvStep A s τ := by
  have hden1 : 0 < ⟪s, matOp A s - τ • s⟫_ℝ := by
    rw [inner_sub_right, inner_smul_right]
    linarith [(matOp_isSPD hA).inner_pos hs,
      mul_nonpos_of_nonpos_of_nonneg hτ (real_inner_self_nonneg (x := s))]
  have hAx : matOp A s ≠ 0 := fun h0 ↦ by
    have h := (matOp_isSPD hA).inner_pos hs
    rw [h0, inner_zero_right] at h
    exact lt_irrefl 0 h
  have hden2 : 0 < ⟪matOp A s, matOp A s - τ • s⟫_ℝ := by
    rw [inner_sub_right, inner_smul_right]
    have h2 : τ * ⟪matOp A s, s⟫_ℝ ≤ 0 := by
      rw [real_inner_comm]
      exact mul_nonpos_of_nonpos_of_nonneg hτ ((matOp_isSPD hA).inner_pos hs).le
    linarith [real_inner_self_pos.mpr hAx]
  refine ⟨div_pos hden1 hden2,
    inv_eq_of_mul_eq_one_right (tbbStep_mul_tbbInvStep hden1.ne' hden2.ne')⟩

private theorem quadTBBState_rLinear_convergence_of_mem_Icc {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) [NeZero n] (b x₀ : EuclideanSpace ℝ (Fin n)) {β₀ : ℝ}
    (hβ₀ : (lambdaMax hA)⁻¹ ≤ β₀ ∧ β₀ ≤ (lambdaMin hA)⁻¹)
    {τ : ℕ → ℝ} (hτ : ∀ k, τ (k + 1) ≤ 0) :
    Optimization.ConvergesRLinearlyTo (fun k ↦ quadGrad A b (quadTBBState A b x₀ β₀ τ k).1) 0 := by
  let β : ℕ → ℝ := fun k ↦ (quadTBBState A b x₀ β₀ τ k).2
  have hseq_eq : (fun k ↦ quadGrad A b (quadTBBState A b x₀ β₀ τ k).1) =
      quadGradSeq A b x₀ β := by
    funext k; rw [quadGradSeq_def, quadTBBState_fst_eq_quadIterates]
  rw [hseq_eq]
  by_cases hex : ∃ k : ℕ, quadGradSeq A b x₀ β k = 0
  · exact convergesRLinearlyTo_of_exists_zero b x₀ β hex
  · push Not at hex
    let α : ℕ → ℝ := fun k ↦ (β k)⁻¹
    have hβ_succ : ∀ k, β k ≠ 0 →
        β (k + 1) = quadTBBStep A (-β k • quadGradSeq A b x₀ β k) (τ (k + 1)) := fun k hβk ↦ by
      have hgk1 : quadGrad A b ((quadTBBState A b x₀ β₀ τ k).1 +
          (-β k • quadGrad A b (quadTBBState A b x₀ β₀ τ k).1)) ≠ 0 := by
        have heq : quadGrad A b (quadTBBState A b x₀ β₀ τ (k + 1)).1 =
            quadGrad A b ((quadTBBState A b x₀ β₀ τ k).1 +
              (-β k • quadGrad A b (quadTBBState A b x₀ β₀ τ k).1)) := rfl
        rw [← heq, congr_fun hseq_eq (k + 1)]
        exact hex (k + 1)
      have hnot : ¬(quadGrad A b ((quadTBBState A b x₀ β₀ τ k).1 +
          (-β k • quadGrad A b (quadTBBState A b x₀ β₀ τ k).1)) = 0 ∨ β k = 0) :=
        not_or.mpr ⟨hgk1, hβk⟩
      change (if quadGrad A b ((quadTBBState A b x₀ β₀ τ k).1 +
          (-β k • quadGrad A b (quadTBBState A b x₀ β₀ τ k).1)) = 0 ∨ β k = 0
        then β k else quadTBBStep A (-β k • quadGrad A b (quadTBBState A b x₀ β₀ τ k).1)
          (τ (k + 1))) = quadTBBStep A (-β k • quadGradSeq A b x₀ β k) (τ (k + 1))
      simp only [hnot, ↓reduceIte]
      rw [quadGradSeq_def, quadTBBState_fst_eq_quadIterates]
    have hβ_pos : ∀ k, 0 < β k := fun k ↦ by
      induction k with
      | zero => exact lt_of_lt_of_le (inv_pos.mpr (lambdaMax_pos hA)) hβ₀.1
      | succ k ih =>
        rw [hβ_succ k ih.ne']
        exact (quadTBBStep_pos_and_inv_of_nonpos hA
          (smul_ne_zero (neg_ne_zero.mpr ih.ne') (hex k)) (hτ k)).1
    have hα0 : lambdaMin hA ≤ α 0 ∧ α 0 ≤ lambdaMax hA := by
      have hβ0_eq : α 0 = β₀⁻¹ := rfl
      have hβ0_pos : 0 < β₀ := lt_of_lt_of_le (inv_pos.mpr (lambdaMax_pos hA)) hβ₀.1
      rw [hβ0_eq]
      exact ⟨by simpa using inv_anti₀ hβ0_pos hβ₀.2,
        by simpa using inv_anti₀ (inv_pos.mpr (lambdaMax_pos hA)) hβ₀.1⟩
    have hstep : ∀ k,
        (quadGradSeq A b x₀ β k ≠ 0 →
          α (k + 1) = quadTBBInvStep A (-β k • quadGradSeq A b x₀ β k) (τ (k + 1))) ∧
        (quadGradSeq A b x₀ β k = 0 → lambdaMin hA ≤ α (k + 1) ∧ α (k + 1) ≤ lambdaMax hA) :=
      fun k ↦ ⟨fun _ ↦ by
        change (β (k + 1))⁻¹ = _
        rw [hβ_succ k (hβ_pos k).ne']
        exact (quadTBBStep_pos_and_inv_of_nonpos hA
          (smul_ne_zero (neg_ne_zero.mpr (hβ_pos k).ne') (hex k)) (hτ k)).2,
        fun hk0 ↦ absurd hk0 (hex k)⟩
    exact (nonposTarget_satisfiesConvAssumption hA (fun k ↦ (inv_inv (β k)).symm) hα0 hτ hstep).2

private theorem quadTBBState_shift_one {A : Matrix (Fin n) (Fin n) ℝ}
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β₀ : ℝ) (τ : ℕ → ℝ) (k : ℕ) :
    quadTBBState A b x₀ β₀ τ (k + 1) =
      quadTBBState A b (quadTBBState A b x₀ β₀ τ 1).1 (quadTBBState A b x₀ β₀ τ 1).2
        (fun j ↦ τ (j + 1)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (let st := quadTBBState A b x₀ β₀ τ (k + 1)
      let sk := -st.2 • quadGrad A b st.1
      let xnext := st.1 + sk
      let βnext := if quadGrad A b xnext = 0 ∨ st.2 = 0 then st.2
        else quadTBBStep A sk (τ (k + 1 + 1))
      (xnext, βnext)) =
      (let st := quadTBBState A b (quadTBBState A b x₀ β₀ τ 1).1
          (quadTBBState A b x₀ β₀ τ 1).2 (fun j ↦ τ (j + 1)) k
      let sk := -st.2 • quadGrad A b st.1
      let xnext := st.1 + sk
      let βnext := if quadGrad A b xnext = 0 ∨ st.2 = 0 then st.2
        else quadTBBStep A sk (τ (k + 1 + 1))
      (xnext, βnext))
    rw [ih]

/-- Algorithm 1 (`quadTBBState`) converges R-linearly for any nonpositive target sequence
`τ (k + 1) ≤ 0` and any positive initial stepsize `0 < β₀` (Algorithm 1, Section 3.3 & Section 5).
-/
theorem quadTBBState_rLinear_convergence_of_nonpos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] (b x₀ : EuclideanSpace ℝ (Fin n)) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    {τ : ℕ → ℝ} (hτ : ∀ k, τ (k + 1) ≤ 0) :
    Optimization.ConvergesRLinearlyTo
      (fun k ↦ quadGrad A b (quadTBBState A b x₀ β₀ τ k).1) 0 := by
  let st := quadTBBState A b x₀ β₀ τ
  let β : ℕ → ℝ := fun k ↦ (st k).2
  have hseq_eq : (fun k ↦ quadGrad A b (st k).1) = quadGradSeq A b x₀ β := by
    funext k; rw [quadGradSeq_def, quadTBBState_fst_eq_quadIterates]
  by_cases hg1 : quadGrad A b (st 1).1 = 0
  · rw [hseq_eq]
    refine convergesRLinearlyTo_of_exists_zero b x₀ β ⟨1, ?_⟩
    simpa [← congr_fun hseq_eq 1] using hg1
  · have hg0 : quadGrad A b x₀ ≠ 0 := by
      intro h0
      apply hg1
      change quadGrad A b (x₀ + (-β₀ • quadGrad A b x₀)) = 0
      rw [h0, smul_zero, add_zero, h0]
    have hs0 : -β₀ • quadGrad A b x₀ ≠ 0 := smul_ne_zero (neg_ne_zero.mpr hβ₀.ne') hg0
    have hnot : ¬(quadGrad A b (x₀ + (-β₀ • quadGrad A b x₀)) = 0 ∨ β₀ = 0) :=
      not_or.mpr ⟨hg1, hβ₀.ne'⟩
    have hβ1_eq : (st 1).2 = quadTBBStep A (-β₀ • quadGrad A b x₀) (τ 1) := by
      change (if quadGrad A b (x₀ + (-β₀ • quadGrad A b x₀)) = 0 ∨ β₀ = 0
        then β₀ else quadTBBStep A (-β₀ • quadGrad A b x₀) (τ 1)) = _
      simp only [hnot, ↓reduceIte]
    have hpos_inv := quadTBBStep_pos_and_inv_of_nonpos hA hs0 (hτ 0)
    have hbounds := quadTBBInvStep_nonpos_target_bounds hA hs0 (hτ 0)
    have hβ1_pos : 0 < (st 1).2 := by rw [hβ1_eq]; exact hpos_inv.1
    have hβ1_inv : ((st 1).2)⁻¹ = quadTBBInvStep A (-β₀ • quadGrad A b x₀) (τ 1) := by
      rw [hβ1_eq]; exact hpos_inv.2
    have hβ1_Icc : (lambdaMax hA)⁻¹ ≤ (st 1).2 ∧ (st 1).2 ≤ (lambdaMin hA)⁻¹ := by
      refine ⟨?_, ?_⟩
      · have h1 : (lambdaMax hA)⁻¹ ≤ (((st 1).2)⁻¹)⁻¹ :=
          inv_anti₀ (by rw [hβ1_inv]; exact lt_of_lt_of_le (lambdaMin_pos hA) hbounds.2.2.1)
            (by rw [hβ1_inv]; exact hbounds.2.2.2)
        simpa using h1
      · have h2 : (((st 1).2)⁻¹)⁻¹ ≤ (lambdaMin hA)⁻¹ :=
          inv_anti₀ (lambdaMin_pos hA) (by rw [hβ1_inv]; exact hbounds.2.2.1)
        simpa using h2
    have hshift := quadTBBState_rLinear_convergence_of_mem_Icc hA b (st 1).1 hβ1_Icc
      (τ := fun j ↦ τ (j + 1)) (fun j ↦ hτ (j + 1))
    have hshift_eq : (fun k ↦ quadGrad A b (st (k + 1)).1) =
        fun k ↦ quadGrad A b (quadTBBState A b (st 1).1 (st 1).2 (fun j ↦ τ (j + 1)) k).1 := by
      funext k
      dsimp [st]
      rw [quadTBBState_shift_one]
    rw [← hshift_eq] at hshift
    exact convergesRLinearlyTo_shift (fun k ↦ quadGrad A b (st k).1) 0 1 hshift

/-- Eventual satisfaction of the relative stopping criterion `‖g_k‖ ≤ tol * ‖g_0‖` whenever the
gradient sequence converges R-linearly and `tol > 0` (Algorithm 1, Line 4). -/
theorem quadStoppingPred_eventually_of_rLinearConverges {A : Matrix (Fin n) (Fin n) ℝ}
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ)
    (hconv : Optimization.ConvergesRLinearlyTo (quadGradSeq A b x₀ β) 0)
    {tol : ℝ} (htol : 0 < tol) :
    ∀ᶠ k in atTop, quadStoppingPred A b x₀ β tol k := by
  by_cases hg0 : quadGradSeq A b x₀ β 0 = 0
  · refine Eventually.of_forall fun k ↦ ?_
    change ‖quadGradSeq A b x₀ β k‖ ≤ tol * ‖quadGradSeq A b x₀ β 0‖
    rw [quadGradSeq_eq_zero_of_le b x₀ β hg0 (Nat.zero_le k), hg0, norm_zero, mul_zero]
  · have hpos : 0 < tol * ‖quadGradSeq A b x₀ β 0‖ := mul_pos htol (norm_pos_iff.mpr hg0)
    have hnorm : Tendsto (fun k ↦ ‖quadGradSeq A b x₀ β k‖) atTop (nhds 0) := by
      simpa only [dist_zero_right] using hconv.tendsto_dist_zero
    filter_upwards [hnorm.eventually (Iio_mem_nhds hpos)] with k hk
    exact hk.le

/-- Eventual termination under the Algorithm 1 relative gradient stopping criterion for any
nonpositive target sequence `τ (k + 1) ≤ 0`, `0 < β₀`, and `tol > 0`. -/
theorem quadTBBState_stopping_eventually {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] (b x₀ : EuclideanSpace ℝ (Fin n)) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    {τ : ℕ → ℝ} (hτ : ∀ k, τ (k + 1) ≤ 0) {tol : ℝ} (htol : 0 < tol) :
    ∀ᶠ k in atTop,
      quadStoppingPred A b x₀ (fun j ↦ (quadTBBState A b x₀ β₀ τ j).2) tol k := by
  have hconv := quadTBBState_rLinear_convergence_of_nonpos hA b x₀ hβ₀ hτ
  have heq : (fun k ↦ quadGrad A b (quadTBBState A b x₀ β₀ τ k).1) =
      quadGradSeq A b x₀ (fun j ↦ (quadTBBState A b x₀ β₀ τ j).2) := by
    funext k
    rw [quadGradSeq_def, quadTBBState_fst_eq_quadIterates]
  rw [heq] at hconv
  exact quadStoppingPred_eventually_of_rLinearConverges b x₀ _ hconv htol

/-- R-linear iterate convergence `(quadTBBState ... k).1 → A⁻¹ b` for Algorithm 1 under any
nonpositive target sequence `τ (k + 1) ≤ 0` and any `0 < β₀`. -/
theorem quadTBBState_err_rLinear_convergence_of_nonpos {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) [NeZero n] (b x₀ : EuclideanSpace ℝ (Fin n)) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    {τ : ℕ → ℝ} (hτ : ∀ k, τ (k + 1) ≤ 0) :
    Optimization.ConvergesRLinearlyTo
      (fun k ↦ (quadTBBState A b x₀ β₀ τ k).1) (quadUniqueMin A b) := by
  let β : ℕ → ℝ := fun j ↦ (quadTBBState A b x₀ β₀ τ j).2
  have hconv := quadTBBState_rLinear_convergence_of_nonpos hA b x₀ hβ₀ hτ
  have heq : (fun k ↦ quadGrad A b (quadTBBState A b x₀ β₀ τ k).1) = quadGradSeq A b x₀ β := by
    funext k
    rw [quadGradSeq_def, quadTBBState_fst_eq_quadIterates]
  rw [heq] at hconv
  rcases Optimization.convergesRLinearlyTo_iff_exists_norm_le.mp hconv with
    ⟨q, hq, C, _, k₀, hbound⟩
  refine Optimization.convergesRLinearlyTo_of_eventually_le (C := (lambdaMin hA)⁻¹ * C) hq.1 hq.2 ?_
  rw [eventually_atTop]
  refine ⟨k₀, fun k hk ↦ ?_⟩
  rw [dist_eq_norm, quadTBBState_fst_eq_quadIterates]
  calc
    ‖quadIterates A b x₀ β k - quadUniqueMin A b‖
        ≤ (lambdaMin hA)⁻¹ * ‖quadGradSeq A b x₀ β k‖ :=
      norm_sub_quadUniqueMin_le_inv_lambdaMin_mul_norm_grad hA b x₀ β k
    _ ≤ (lambdaMin hA)⁻¹ * (C * q ^ k) := by
      have hk0 : ‖quadGradSeq A b x₀ β k - 0‖ ≤ C * q ^ k := hbound k hk
      rw [sub_zero] at hk0
      exact mul_le_mul_of_nonneg_left hk0 (inv_nonneg.mpr (lambdaMin_pos hA).le)
    _ = ((lambdaMin hA)⁻¹ * C) * q ^ k := by ring

/-- Iterate convergence `(quadTBBState ... k).1 → A⁻¹ b` for Algorithm 1 under any nonpositive
target sequence `τ (k + 1) ≤ 0` and any `0 < β₀`. -/
theorem quadTBBState_tendsto_uniqueMin_of_nonpos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] (b x₀ : EuclideanSpace ℝ (Fin n)) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    {τ : ℕ → ℝ} (hτ : ∀ k, τ (k + 1) ≤ 0) :
    Tendsto (fun k ↦ (quadTBBState A b x₀ β₀ τ k).1) atTop (nhds (quadUniqueMin A b)) :=
  (quadTBBState_err_rLinear_convergence_of_nonpos hA b x₀ hβ₀ hτ).tendsto

end TargetStrategyCorollaries

end Papers.arxiv_2202_10213

end
