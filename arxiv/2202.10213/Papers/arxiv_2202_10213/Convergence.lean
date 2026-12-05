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
public import PaperLib.Optimization.FirstOrder.DiscreteKLRate

import Papers.arxiv_2202_10213.SecantRegularization

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergence Analysis of the Quadratic TBB Method

This module formalizes Section 5 of Ferrandi, Hochstenbach, and Krejić (`arXiv:2202.10213`):

- **Spectral gradient and error decompositions**: eigenbasis coordinates `gradComp` (`γ_i^k`) and
  `errComp` (`δ_i^k`), gradient recurrence `gradComp_succ`, error recurrence `errComp_succ`, and
  spectral quotient formulas for `quadBB1InvStep` and `quadTBBInvStep`.
- **Convergence assumption and TBB verification (`assumption`, `lemma:propertyA`)**: prefix
  spectral energy `prefixGradEnergy`, `SatisfiesConvAssumption`, verification from bounded TBB
  inverse stepsizes, and contraction of `γ_{ℓ+1}` whenever the lower spectral modes are relatively
  small.
- **First and remaining component bounds (`lemma:first-component`, `lemma:other-components`)**:
  monotonic geometric decay of `|γ_1^k|` to zero and uniform step-wise growth bound `c₂ > 1` for
  all spectral components.
- **R-linear convergence (`thm:dai`)**: canonical `Optimization.ConvergesRLinearlyTo`
  (`PaperLib.Optimization.FirstOrder.DiscreteKLRate`), inductive uniform-horizon decay of all
  leading spectral energies `G(k + m_ℓ, ℓ)`, global R-linear gradient convergence
  `tbb_quad_rLinear_convergence`, and error convergence to `quadUniqueMin A b = A⁻¹ b`
  (`tbb_quad_err_rLinear_convergence`, `tbb_quad_tendsto_uniqueMin`).
- Target-strategy convergence corollaries and Algorithm 1 termination are proved in
  `Papers.arxiv_2202_10213.TargetConvergence`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Real

namespace Papers.arxiv_2202_10213

section SpectralDecomposition

variable {n : ℕ}

private theorem repr_matOp {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (s : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (sortedEigenvectorBasis hA).repr (matOp A s) i =
      sortedEigenvalues hA i * (sortedEigenvectorBasis hA).repr s i := by
  rw [OrthonormalBasis.repr_apply_apply, ← (matOp_isSelfAdjoint hA).adjoint_eq,
    ContinuousLinearMap.adjoint_inner_right, matOp_sortedEigenvectorBasis,
    inner_smul_left, conj_trivial, OrthonormalBasis.repr_apply_apply]

private theorem inner_eq_sum_repr {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ =
      ∑ i : Fin n, (sortedEigenvectorBasis hA).repr u i * (sortedEigenvectorBasis hA).repr v i := by
  rw [← (sortedEigenvectorBasis hA).repr.inner_map_map u v, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Spectral coordinate `γ_i^k = ⟪v_i, g_k⟫` of the quadratic gradient iterate `g_k` in the
sorted orthonormal eigenbasis of `A` (Section 5). -/
noncomputable def gradComp {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (k : ℕ) (i : Fin n) : ℝ :=
  (sortedEigenvectorBasis hA).repr (quadGradSeq A b x₀ β k) i

theorem gradComp_def {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (k : ℕ) (i : Fin n) :
    gradComp hA b x₀ β k i = (sortedEigenvectorBasis hA).repr (quadGradSeq A b x₀ β k) i := by
  unfold gradComp
  rfl

/-- Spectral expansion `g_k = ∑ i, γ_i^k v_i` (Section 5). -/
theorem quadGradSeq_eq_sum_gradComp {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (k : ℕ) :
    quadGradSeq A b x₀ β k =
      ∑ i : Fin n, gradComp hA b x₀ β k i • sortedEigenvectorBasis hA i := by
  simpa [gradComp_def] using
    ((sortedEigenvectorBasis hA).sum_repr (quadGradSeq A b x₀ β k)).symm

/-- Parseval identity `‖g_k‖² = ∑ i, (γ_i^k)²` (Section 5). -/
theorem norm_sq_quadGradSeq_eq_sum {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (k : ℕ) :
    ‖quadGradSeq A b x₀ β k‖ ^ 2 = ∑ i : Fin n, gradComp hA b x₀ β k i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_repr hA]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gradComp_def, sq]

/-- Coordinate recurrence `γ_i^{k+1} = (1 - β_k λ_i) γ_i^k` (Section 5, Eq. (20)). -/
theorem gradComp_succ {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (k : ℕ) (i : Fin n) :
    gradComp hA b x₀ β (k + 1) i =
      (1 - β k * sortedEigenvalues hA i) * gradComp hA b x₀ β k i := by
  rw [gradComp_def, quadGradSeq_succ, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, repr_matOp, ← gradComp_def]
  ring

/-- Spectral representation of `α^{BB1}_A(s)` for any vector `s`. -/
theorem quadBB1InvStep_eq_sum_repr {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (s : EuclideanSpace ℝ (Fin n)) :
    quadBB1InvStep A s =
      (∑ i : Fin n, (sortedEigenvectorBasis hA).repr s i ^ 2 * sortedEigenvalues hA i) /
        (∑ i : Fin n, (sortedEigenvectorBasis hA).repr s i ^ 2) := by
  rw [quadBB1InvStep_def, inner_eq_sum_repr hA s (matOp A s), inner_eq_sum_repr hA s s]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [repr_matOp]; ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Spectral representation of `α_A(s, τ)` for any vector `s`. -/
theorem quadTBBInvStep_eq_sum_repr {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (s : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    quadTBBInvStep A s τ =
      (∑ i : Fin n, (sortedEigenvectorBasis hA).repr s i ^ 2 * sortedEigenvalues hA i *
          (sortedEigenvalues hA i - τ)) /
        (∑ i : Fin n, (sortedEigenvectorBasis hA).repr s i ^ 2 *
          (sortedEigenvalues hA i - τ)) := by
  rw [quadTBBInvStep_def, inner_eq_sum_repr hA (matOp A s) (matOp A s - τ • s),
    inner_eq_sum_repr hA s (matOp A s - τ • s)]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, repr_matOp]; ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, repr_matOp]; ring

private theorem quadBB1InvStep_smul {A : Matrix (Fin n) (Fin n) ℝ} (c : ℝ) (hc : c ≠ 0)
    (s : EuclideanSpace ℝ (Fin n)) :
    quadBB1InvStep A (c • s) = quadBB1InvStep A s := by
  rw [quadBB1InvStep_def, quadBB1InvStep_def, map_smul, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc, ← mul_assoc]
  exact mul_div_mul_left _ _ (mul_ne_zero hc hc)

private theorem quadTBBInvStep_smul {A : Matrix (Fin n) (Fin n) ℝ} (c : ℝ) (hc : c ≠ 0)
    (s : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    quadTBBInvStep A (c • s) τ = quadTBBInvStep A s τ := by
  have hsub : matOp A (c • s) - τ • (c • s) = c • (matOp A s - τ • s) := by
    rw [map_smul, smul_sub, smul_comm τ c s]
  rw [quadTBBInvStep_def, quadTBBInvStep_def, hsub, map_smul, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc, ← mul_assoc]
  exact mul_div_mul_left _ _ (mul_ne_zero hc hc)

/-- Spectral quotient formula for `α^{BB1}_A(-β_k g_k)` (Section 5). -/
theorem quadBB1InvStep_gradSeq_eq_sum {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) {k : ℕ} (hβ : β k ≠ 0) :
    quadBB1InvStep A (-β k • quadGradSeq A b x₀ β k) =
      (∑ i : Fin n, gradComp hA b x₀ β k i ^ 2 * sortedEigenvalues hA i) /
        (∑ i : Fin n, gradComp hA b x₀ β k i ^ 2) := by
  rw [quadBB1InvStep_smul (-β k) (neg_ne_zero.mpr hβ), quadBB1InvStep_eq_sum_repr hA]
  simp only [gradComp_def]

/-- Spectral quotient formula for `α_A(-β_k g_k, τ)` (Section 5). -/
theorem quadTBBInvStep_gradSeq_eq_sum {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) {k : ℕ} (hβ : β k ≠ 0) (τ : ℝ) :
    quadTBBInvStep A (-β k • quadGradSeq A b x₀ β k) τ =
      (∑ i : Fin n, gradComp hA b x₀ β k i ^ 2 * sortedEigenvalues hA i *
          (sortedEigenvalues hA i - τ)) /
        (∑ i : Fin n, gradComp hA b x₀ β k i ^ 2 * (sortedEigenvalues hA i - τ)) := by
  rw [quadTBBInvStep_smul (-β k) (neg_ne_zero.mpr hβ), quadTBBInvStep_eq_sum_repr hA]
  simp only [gradComp_def]

/-- Spectral error coordinate `δ_i^k = ⟪v_i, x_k - x_*⟫` relative to a solution `x_*` of
`A x_* = b` (Section 5). -/
noncomputable def errComp {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b x₀ xStar : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (k : ℕ) (i : Fin n) : ℝ :=
  (sortedEigenvectorBasis hA).repr (quadIterates A b x₀ β k - xStar) i

theorem errComp_def {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b x₀ xStar : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (k : ℕ) (i : Fin n) :
    errComp hA b x₀ xStar β k i =
      (sortedEigenvectorBasis hA).repr (quadIterates A b x₀ β k - xStar) i := by
  unfold errComp
  rfl

/-- Relation `γ_i^k = λ_i δ_i^k` when `A x_* = b` (Section 5). -/
theorem gradComp_eq_eig_mul_errComp {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b x₀ xStar : EuclideanSpace ℝ (Fin n)) (hxStar : matOp A xStar = b) (β : ℕ → ℝ)
    (k : ℕ) (i : Fin n) :
    gradComp hA b x₀ β k i = sortedEigenvalues hA i * errComp hA b x₀ xStar β k i := by
  have hgrad : quadGradSeq A b x₀ β k = matOp A (quadIterates A b x₀ β k - xStar) := by
    rw [quadGradSeq_def, quadGrad_def, map_sub, hxStar]
  rw [gradComp_def, hgrad, repr_matOp, errComp_def]

/-- Error coordinate recurrence `δ_i^{k+1} = (1 - β_k λ_i) δ_i^k` when `A x_* = b`
(Section 5). -/
theorem errComp_succ {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b x₀ xStar : EuclideanSpace ℝ (Fin n)) (hxStar : matOp A xStar = b) (β : ℕ → ℝ)
    (k : ℕ) (i : Fin n) :
    errComp hA b x₀ xStar β (k + 1) i =
      (1 - β k * sortedEigenvalues hA i) * errComp hA b x₀ xStar β k i := by
  have hdiff : quadIterates A b x₀ β (k + 1) - xStar =
      (quadIterates A b x₀ β k - xStar) - β k • quadGradSeq A b x₀ β k := by
    rw [quadIterates_succ, quadGradSeq_def]
    abel
  rw [errComp_def, hdiff, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    ← errComp_def, ← gradComp_def, gradComp_eq_eig_mul_errComp hA b x₀ xStar hxStar]
  ring

/-- Error-coordinate formula for `α^{BB1}_A(-β_k g_k)` when `A x_* = b` (Section 5). -/
theorem quadBB1InvStep_gradSeq_eq_errComp_sum {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b x₀ xStar : EuclideanSpace ℝ (Fin n)) (hxStar : matOp A xStar = b) (β : ℕ → ℝ)
    {k : ℕ} (hβ : β k ≠ 0) :
    quadBB1InvStep A (-β k • quadGradSeq A b x₀ β k) =
      (∑ i : Fin n, errComp hA b x₀ xStar β k i ^ 2 * sortedEigenvalues hA i ^ 3) /
        (∑ i : Fin n, errComp hA b x₀ xStar β k i ^ 2 * sortedEigenvalues hA i ^ 2) := by
  rw [quadBB1InvStep_gradSeq_eq_sum hA b x₀ β hβ]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gradComp_eq_eig_mul_errComp hA b x₀ xStar hxStar]; ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gradComp_eq_eig_mul_errComp hA b x₀ xStar hxStar]; ring

/-- Error-coordinate formula for `α_A(-β_k g_k, τ)` when `A x_* = b` (Section 5). -/
theorem quadTBBInvStep_gradSeq_eq_errComp_sum {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b x₀ xStar : EuclideanSpace ℝ (Fin n)) (hxStar : matOp A xStar = b) (β : ℕ → ℝ)
    {k : ℕ} (hβ : β k ≠ 0) (τ : ℝ) :
    quadTBBInvStep A (-β k • quadGradSeq A b x₀ β k) τ =
      (∑ i : Fin n, errComp hA b x₀ xStar β k i ^ 2 * sortedEigenvalues hA i ^ 3 *
          (sortedEigenvalues hA i - τ)) /
        (∑ i : Fin n, errComp hA b x₀ xStar β k i ^ 2 * sortedEigenvalues hA i ^ 2 *
          (sortedEigenvalues hA i - τ)) := by
  rw [quadTBBInvStep_gradSeq_eq_sum hA b x₀ β hβ τ]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gradComp_eq_eig_mul_errComp hA b x₀ xStar hxStar]; ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gradComp_eq_eig_mul_errComp hA b x₀ xStar hxStar]; ring

end SpectralDecomposition

section AssumptionOne

variable {n : ℕ}

/-- Prefix spectral energy `∑_{i ≤ ℓ} (γ_i^k)²` of the first `ℓ + 1` gradient coordinates
(Section 5). -/
noncomputable def prefixGradEnergy {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (k ℓ : ℕ) : ℝ :=
  ∑ i : Fin n, if i.1 ≤ ℓ then gradComp hA b x₀ β k i ^ 2 else 0

theorem prefixGradEnergy_def {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (k ℓ : ℕ) :
    prefixGradEnergy hA b x₀ β k ℓ =
      ∑ i : Fin n, if i.1 ≤ ℓ then gradComp hA b x₀ β k i ^ 2 else 0 := by
  unfold prefixGradEnergy
  rfl

theorem prefixGradEnergy_nonneg {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (k ℓ : ℕ) :
    0 ≤ prefixGradEnergy hA b x₀ β k ℓ := by
  rw [prefixGradEnergy_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs <;> positivity

theorem prefixGradEnergy_zero {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) [NeZero n]
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (k : ℕ) :
    prefixGradEnergy hA b x₀ β k 0 = gradComp hA b x₀ β k ⟨0, NeZero.pos n⟩ ^ 2 := by
  rw [prefixGradEnergy_def]
  refine (Finset.sum_eq_single ⟨0, NeZero.pos n⟩ ?_ ?_).trans (by simp)
  · intro i _ hi
    have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [Nat.not_le.mpr (Nat.pos_of_ne_zero hi0)]
  · simp

theorem prefixGradEnergy_succ {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (k : ℕ) {ℓ : ℕ} (hℓ : ℓ + 1 < n) :
    prefixGradEnergy hA b x₀ β k (ℓ + 1) =
      prefixGradEnergy hA b x₀ β k ℓ + gradComp hA b x₀ β k ⟨ℓ + 1, hℓ⟩ ^ 2 := by
  rw [prefixGradEnergy_def, prefixGradEnergy_def]
  let idx : Fin n := ⟨ℓ + 1, hℓ⟩
  rw [← Finset.add_sum_erase Finset.univ
    (fun i : Fin n ↦ if i.1 ≤ ℓ + 1 then gradComp hA b x₀ β k i ^ 2 else 0) (Finset.mem_univ idx),
    ← Finset.add_sum_erase Finset.univ
    (fun i : Fin n ↦ if i.1 ≤ ℓ then gradComp hA b x₀ β k i ^ 2 else 0) (Finset.mem_univ idx)]
  have h1 : idx.1 ≤ ℓ + 1 := le_rfl
  have h0 : ¬(idx.1 ≤ ℓ) := by simp [idx]
  simp only [h1, h0, ↓reduceIte, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : i.1 ≠ ℓ + 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
  by_cases hle : i.1 ≤ ℓ
  · have hle1 : i.1 ≤ ℓ + 1 := Nat.le_succ_of_le hle
    simp [hle, hle1]
  · have hnot1 : ¬(i.1 ≤ ℓ + 1) := by omega
    simp [hle, hnot1]

theorem prefixGradEnergy_top {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (k : ℕ) :
    prefixGradEnergy hA b x₀ β k (n - 1) = ‖quadGradSeq A b x₀ β k‖ ^ 2 := by
  rw [prefixGradEnergy_def, norm_sq_quadGradSeq_eq_sum hA]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i.1 ≤ n - 1 := Nat.le_sub_one_of_lt i.2
  simp [hi]

theorem prefixGradEnergy_le_norm_sq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (k ℓ : ℕ) :
    prefixGradEnergy hA b x₀ β k ℓ ≤ ‖quadGradSeq A b x₀ β k‖ ^ 2 := by
  rw [prefixGradEnergy_def, norm_sq_quadGradSeq_eq_sum hA]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

/-- Convergence assumption (`assumption`, Section 5): inverse stepsizes `α k = (β k)⁻¹` lie in
`[ξlow λ₁, ξup λₙ]` with `ξlow ∈ (1/2, 1]`, `1 ≤ ξup`, and whenever the prefix energy up to
index `ℓ` is at most `ε` while `(γ_{ℓ+1}^k)² ≥ M₂ ε`, the next inverse stepsize `α (k + 1)`
satisfies `α (k + 1) ≥ (ξlow / (ξlow + 1 / 2)) λ_{ℓ+1}`. -/
def SatisfiesConvAssumption {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β α : ℕ → ℝ) (ξlow ξup M₂ : ℝ) : Prop :=
  ξlow ∈ Set.Ioc (1 / 2 : ℝ) 1 ∧
  1 ≤ ξup ∧
  0 < M₂ ∧
  (∀ k, β k = (α k)⁻¹) ∧
  (∀ k, ξlow * lambdaMin hA ≤ α k ∧ α k ≤ ξup * lambdaMax hA) ∧
  (∀ (k ℓ : ℕ) (hℓ : ℓ < n - 1) (ε : ℝ),
    0 < ε →
    prefixGradEnergy hA.isHermitian b x₀ β k ℓ ≤ ε →
    M₂ * ε ≤ gradComp hA.isHermitian b x₀ β k ⟨ℓ + 1, by omega⟩ ^ 2 →
    (ξlow / (ξlow + 1 / 2)) * sortedEigenvalues hA.isHermitian ⟨ℓ + 1, by omega⟩ ≤ α (k + 1))

theorem satisfiesConvAssumption_iff {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β α : ℕ → ℝ) (ξlow ξup M₂ : ℝ) :
    SatisfiesConvAssumption hA b x₀ β α ξlow ξup M₂ ↔
      ξlow ∈ Set.Ioc (1 / 2 : ℝ) 1 ∧
      1 ≤ ξup ∧
      0 < M₂ ∧
      (∀ k, β k = (α k)⁻¹) ∧
      (∀ k, ξlow * lambdaMin hA ≤ α k ∧ α k ≤ ξup * lambdaMax hA) ∧
      (∀ (k ℓ : ℕ) (hℓ : ℓ < n - 1) (ε : ℝ),
        0 < ε →
        prefixGradEnergy hA.isHermitian b x₀ β k ℓ ≤ ε →
        M₂ * ε ≤ gradComp hA.isHermitian b x₀ β k ⟨ℓ + 1, by omega⟩ ^ 2 →
        (ξlow / (ξlow + 1 / 2)) * sortedEigenvalues hA.isHermitian ⟨ℓ + 1, by omega⟩ ≤
          α (k + 1)) := by
  unfold SatisfiesConvAssumption
  exact Iff.rfl

private theorem bb1InvStep_grad_lower_of_prefix {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {b x₀ : EuclideanSpace ℝ (Fin n)} {β : ℕ → ℝ} {ξlow : ℝ}
    (hξlow : 1 / 2 < ξlow) (hβ : ∀ k, β k ≠ 0) {k ℓ : ℕ} (hℓ : ℓ < n - 1) {ε : ℝ}
    (hε : 0 < ε) (hpref : prefixGradEnergy hA.isHermitian b x₀ β k ℓ ≤ ε)
    (hcomp : (ξlow - 1 / 2)⁻¹ * ε ≤ gradComp hA.isHermitian b x₀ β k ⟨ℓ + 1, by omega⟩ ^ 2) :
    (1 / (ξlow + 1 / 2)) * sortedEigenvalues hA.isHermitian ⟨ℓ + 1, by omega⟩ ≤
      quadBB1InvStep A (-β k • quadGradSeq A b x₀ β k) := by
  let γ := gradComp hA.isHermitian b x₀ β k
  let eig := sortedEigenvalues hA.isHermitian
  have hξ_sub : 0 < ξlow - 1 / 2 := by linarith
  have hξ_add : 0 < ξlow + 1 / 2 := by linarith
  let S₁ : ℝ := ∑ i : Fin n, if i.1 ≤ ℓ then γ i ^ 2 else 0
  let S₂ : ℝ := ∑ i : Fin n, if ℓ < i.1 then γ i ^ 2 else 0
  have hS_split : ∑ i : Fin n, γ i ^ 2 = S₁ + S₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i.1 ≤ ℓ
    · simp [h, show ¬(ℓ < i.1) by omega]
    · simp [h, show ℓ < i.1 by omega]
  have hcomp_le_S₂ : γ ⟨ℓ + 1, by omega⟩ ^ 2 ≤ S₂ := by
    have hsingle := Finset.single_le_sum (fun i _ ↦ show 0 ≤ if ℓ < i.1 then γ i ^ 2 else 0 by
      split_ifs <;> positivity) (Finset.mem_univ (⟨ℓ + 1, by omega⟩ : Fin n))
    simpa [show ℓ < (⟨ℓ + 1, by omega⟩ : Fin n).1 by simp] using hsingle
  have hM₂_S₂ : (ξlow - 1 / 2)⁻¹ * ε ≤ S₂ := le_trans hcomp hcomp_le_S₂
  have hS₂_pos : 0 < S₂ := lt_of_lt_of_le (mul_pos (inv_pos.mpr hξ_sub) hε) hM₂_S₂
  have hS₁_nonneg : 0 ≤ S₁ := Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity
  have htot_pos : 0 < ∑ i : Fin n, γ i ^ 2 := by rw [hS_split]; linarith
  have hnum_ge : eig ⟨ℓ + 1, by omega⟩ * S₂ ≤ ∑ i : Fin n, γ i ^ 2 * eig i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hlt : ℓ < i.1
    · simp only [hlt, ↓reduceIte]
      have hle : eig ⟨ℓ + 1, by omega⟩ ≤ eig i :=
        sortedEigenvalues_monotone hA.isHermitian
          (by simpa [Fin.le_def] using Nat.succ_le_of_lt hlt)
      nlinarith [sq_nonneg (γ i)]
    · simp only [hlt, ↓reduceIte, mul_zero]
      exact mul_nonneg (sq_nonneg _) (sortedEigenvalues_pos hA i).le
  have hS₁_le_prod : S₁ ≤ (ξlow - 1 / 2) * S₂ := by
    have h1 : (ξlow - 1 / 2) * ((ξlow - 1 / 2)⁻¹ * ε) ≤ (ξlow - 1 / 2) * S₂ :=
      mul_le_mul_of_nonneg_left hM₂_S₂ hξ_sub.le
    rw [← mul_assoc, mul_inv_cancel₀ hξ_sub.ne', one_mul] at h1
    exact le_trans hpref h1
  have hkey : S₁ + S₂ ≤ (ξlow + 1 / 2) * S₂ := by linarith
  rw [quadBB1InvStep_gradSeq_eq_sum hA.isHermitian b x₀ β (hβ k), one_div_mul_eq_div,
    div_le_div_iff₀ hξ_add htot_pos, hS_split]
  have heig_pos : 0 < eig ⟨ℓ + 1, by omega⟩ := sortedEigenvalues_pos hA _
  calc
    eig ⟨ℓ + 1, by omega⟩ * (S₁ + S₂)
        ≤ eig ⟨ℓ + 1, by omega⟩ * ((ξlow + 1 / 2) * S₂) :=
      mul_le_mul_of_nonneg_left hkey heig_pos.le
    _ = (ξlow + 1 / 2) * (eig ⟨ℓ + 1, by omega⟩ * S₂) := by ring
    _ ≤ (ξlow + 1 / 2) * ∑ i : Fin n, γ i ^ 2 * eig i :=
      mul_le_mul_of_nonneg_left hnum_ge hξ_add.le
    _ = (∑ i : Fin n, γ i ^ 2 * eig i) * (ξlow + 1 / 2) := mul_comm _ _

/-- `lemma:propertyA` (Part 1, Section 5): inverse stepsizes bounded below by
`ξlow * α^{BB1}_k` (with `ξlow ∈ (1/2, 1]`) and globally in `[ξlow λ₁, ξup λₙ]` satisfy
`SatisfiesConvAssumption` with `M₂ = (ξlow - 1 / 2)⁻¹`. -/
theorem satisfiesConvAssumption_of_tbb_bounds {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] {b x₀ : EuclideanSpace ℝ (Fin n)} {β α : ℕ → ℝ} {ξlow ξup : ℝ}
    (hξlow : ξlow ∈ Set.Ioc (1 / 2 : ℝ) 1) (hξup : 1 ≤ ξup)
    (hβ : ∀ k, β k = (α k)⁻¹)
    (hglobal : ∀ k, ξlow * lambdaMin hA ≤ α k ∧ α k ≤ ξup * lambdaMax hA)
    (hbb1 : ∀ k, quadGradSeq A b x₀ β k ≠ 0 →
      ξlow * quadBB1InvStep A (-β k • quadGradSeq A b x₀ β k) ≤ α (k + 1)) :
    SatisfiesConvAssumption hA b x₀ β α ξlow ξup ((ξlow - 1 / 2)⁻¹) := by
  have hξ_sub : 0 < ξlow - 1 / 2 := sub_pos.mpr hξlow.1
  have hβ_ne : ∀ k, β k ≠ 0 := fun k ↦ by
    rw [hβ k]
    exact inv_ne_zero (lt_of_lt_of_le (mul_pos (by linarith [hξlow.1]) (lambdaMin_pos hA))
      (hglobal k).1).ne'
  refine ⟨hξlow, hξup, inv_pos.mpr hξ_sub, hβ, hglobal, ?_⟩
  intro k ℓ hℓ ε hε hpref hcomp
  have hg_ne : quadGradSeq A b x₀ β k ≠ 0 := by
    intro hg0
    have hcomp0 : gradComp hA.isHermitian b x₀ β k ⟨ℓ + 1, by omega⟩ = 0 := by
      simp [gradComp_def, hg0]
    rw [hcomp0] at hcomp
    linarith [mul_pos (inv_pos.mpr hξ_sub) hε]
  have hlow := bb1InvStep_grad_lower_of_prefix hA hξlow.1 hβ_ne hℓ hε hpref hcomp
  have hmul : (ξlow / (ξlow + 1 / 2)) * sortedEigenvalues hA.isHermitian ⟨ℓ + 1, by omega⟩ ≤
      ξlow * quadBB1InvStep A (-β k • quadGradSeq A b x₀ β k) := by
    rw [show (ξlow / (ξlow + 1 / 2)) * sortedEigenvalues hA.isHermitian ⟨ℓ + 1, by omega⟩ =
      ξlow * ((1 / (ξlow + 1 / 2)) * sortedEigenvalues hA.isHermitian ⟨ℓ + 1, by omega⟩) by ring]
    exact mul_le_mul_of_nonneg_left hlow (by linarith [hξlow.1])
  exact le_trans hmul (hbb1 k hg_ne)

/-- Non-terminating variant of `lemma:propertyA` (Section 5): when all gradients `g_k` are
nonzero, `ξlow λ₁ ≤ α₀ ≤ ξup λₙ` together with `ξlow α^{BB1}_k ≤ α_k ≤ ξup λₙ` for `k ≥ 1`
implies `SatisfiesConvAssumption` with `M₂ = (ξlow - 1 / 2)⁻¹`. -/
theorem satisfiesConvAssumption_of_tbb_bounds_of_ne_zero {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) [NeZero n] {b x₀ : EuclideanSpace ℝ (Fin n)} {β α : ℕ → ℝ} {ξlow ξup : ℝ}
    (hξlow : ξlow ∈ Set.Ioc (1 / 2 : ℝ) 1) (hξup : 1 ≤ ξup)
    (hβ : ∀ k, β k = (α k)⁻¹)
    (hg : ∀ k, quadGradSeq A b x₀ β k ≠ 0)
    (hα0 : ξlow * lambdaMin hA ≤ α 0 ∧ α 0 ≤ ξup * lambdaMax hA)
    (hstep : ∀ k, ξlow * quadBB1InvStep A (-β k • quadGradSeq A b x₀ β k) ≤ α (k + 1) ∧
      α (k + 1) ≤ ξup * lambdaMax hA) :
    SatisfiesConvAssumption hA b x₀ β α ξlow ξup ((ξlow - 1 / 2)⁻¹) := by
  have hξ_pos : 0 < ξlow := by linarith [hξlow.1]
  have hglobal : ∀ k, ξlow * lambdaMin hA ≤ α k ∧ α k ≤ ξup * lambdaMax hA := by
    intro k
    induction k with
    | zero => exact hα0
    | succ k ih =>
      have hα_pos : 0 < α k := lt_of_lt_of_le (mul_pos hξ_pos (lambdaMin_pos hA)) ih.1
      have hβ_ne : β k ≠ 0 := by rw [hβ k]; exact inv_ne_zero hα_pos.ne'
      have hs_ne : -β k • quadGradSeq A b x₀ β k ≠ 0 :=
        smul_ne_zero (neg_ne_zero.mpr hβ_ne) (hg k)
      exact ⟨le_trans (mul_le_mul_of_nonneg_left (lambdaMin_le_quadBB1InvStep hA hs_ne) hξ_pos.le)
        (hstep k).1, (hstep k).2⟩
  exact satisfiesConvAssumption_of_tbb_bounds hA hξlow hξup hβ hglobal (fun k _ ↦ (hstep k).1)

/-- `lemma:propertyA` (Part 2, Section 5): under `SatisfiesConvAssumption`, whenever
the prefix energy at step `k` is at most `ε` and `(γ_{ℓ+1}^k)² ≥ M₂ ε`, the next update
contracts `|γ_{ℓ+1}^{k+2}| ≤ c |γ_{ℓ+1}^{k+1}|` with uniform `c ∈ (0, 1)`. -/
theorem gradComp_contraction_of_convAssumption {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] {b x₀ : EuclideanSpace ℝ (Fin n)} {β α : ℕ → ℝ} {ξlow ξup M₂ : ℝ}
    (hconv : SatisfiesConvAssumption hA b x₀ β α ξlow ξup M₂)
    (ℓ : ℕ) (hℓ : ℓ < n - 1) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (k : ℕ) (ε : ℝ), 0 < ε →
        prefixGradEnergy hA.isHermitian b x₀ β k ℓ ≤ ε →
        M₂ * ε ≤ gradComp hA.isHermitian b x₀ β k ⟨ℓ + 1, by omega⟩ ^ 2 →
        |gradComp hA.isHermitian b x₀ β (k + 2) ⟨ℓ + 1, by omega⟩| ≤
          c * |gradComp hA.isHermitian b x₀ β (k + 1) ⟨ℓ + 1, by omega⟩| := by
  rcases hconv with ⟨hξlow, hξup, _, hβ, hglobal, hassump⟩
  let lam : ℝ := sortedEigenvalues hA.isHermitian ⟨ℓ + 1, by omega⟩
  have hlam_pos : 0 < lam := sortedEigenvalues_pos hA _
  let c : ℝ := max (1 / (2 * ξlow)) (1 - lam / (ξup * lambdaMax hA))
  have hξ_pos : 0 < ξlow := by linarith [hξlow.1]
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hc_lt : c < 1 := by
    refine max_lt ((div_lt_one (by linarith)).mpr (by linarith [hξlow.1])) ?_
    have hden_pos : 0 < ξup * lambdaMax hA := mul_pos (by linarith) (lambdaMax_pos hA)
    linarith [div_pos hlam_pos hden_pos]
  refine ⟨c, ⟨hc_pos, hc_lt⟩, fun k ε hε hpref hcomp ↦ ?_⟩
  have hα_low := hassump k ℓ hℓ ε hε hpref hcomp
  have hα_high := (hglobal (k + 1)).2
  have hlow_pos : 0 < (ξlow / (ξlow + 1 / 2)) * lam :=
    mul_pos (div_pos hξ_pos (by linarith)) hlam_pos
  have hβ_low : (ξup * lambdaMax hA)⁻¹ ≤ β (k + 1) := by
    rw [hβ (k + 1)]
    exact inv_anti₀ (lt_of_lt_of_le hlow_pos hα_low) hα_high
  have hβ_high : β (k + 1) ≤ ((ξlow / (ξlow + 1 / 2)) * lam)⁻¹ := by
    rw [hβ (k + 1)]
    exact inv_anti₀ hlow_pos hα_low
  have hprod_low : lam / (ξup * lambdaMax hA) ≤ β (k + 1) * lam := by
    rw [div_eq_mul_inv, mul_comm lam _]
    exact mul_le_mul_of_nonneg_right hβ_low hlam_pos.le
  have hprod_high : β (k + 1) * lam ≤ 1 + 1 / (2 * ξlow) := by
    have hrhs : ((ξlow / (ξlow + 1 / 2)) * lam)⁻¹ * lam = 1 + 1 / (2 * ξlow) := by
      field_simp [hξ_pos.ne', hlam_pos.ne']
    calc
      β (k + 1) * lam ≤ ((ξlow / (ξlow + 1 / 2)) * lam)⁻¹ * lam :=
        mul_le_mul_of_nonneg_right hβ_high hlam_pos.le
      _ = 1 + 1 / (2 * ξlow) := hrhs
  have habs : |1 - β (k + 1) * lam| ≤ c := by
    rw [abs_le]
    refine ⟨?_, le_trans (by linarith) (le_max_right _ _)⟩
    have h2 : -c ≤ -(1 / (2 * ξlow)) := neg_le_neg (le_max_left _ _)
    linarith
  rw [gradComp_succ, abs_mul]
  exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)

/-- Shifted index form of `lemma:propertyA` (Section 5): for `1 ≤ k`, when the convergence
assumption premise holds at step `k - 1`, `|γ_{ℓ+1}^{k+1}| ≤ c |γ_{ℓ+1}^k|`. -/
theorem gradComp_succ_le_of_convAssumption {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] {b x₀ : EuclideanSpace ℝ (Fin n)} {β α : ℕ → ℝ} {ξlow ξup M₂ : ℝ}
    (hconv : SatisfiesConvAssumption hA b x₀ β α ξlow ξup M₂)
    (ℓ : ℕ) (hℓ : ℓ < n - 1) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (k : ℕ) (hk : 1 ≤ k) (ε : ℝ), 0 < ε →
        prefixGradEnergy hA.isHermitian b x₀ β (k - 1) ℓ ≤ ε →
        M₂ * ε ≤ gradComp hA.isHermitian b x₀ β (k - 1) ⟨ℓ + 1, by omega⟩ ^ 2 →
        |gradComp hA.isHermitian b x₀ β (k + 1) ⟨ℓ + 1, by omega⟩| ≤
          c * |gradComp hA.isHermitian b x₀ β k ⟨ℓ + 1, by omega⟩| := by
  rcases gradComp_contraction_of_convAssumption hA hconv ℓ hℓ with ⟨c, hc, hbound⟩
  refine ⟨c, hc, fun k hk ε hε hpref hcomp ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa [Nat.add_sub_cancel, Nat.add_assoc] using hbound m ε hε hpref hcomp

/-- Combined statement of `lemma:propertyA` (Section 5) from TBB bounds. -/
theorem tbb_bounds_satisfiesConvAssumption_and_contraction {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) [NeZero n] {b x₀ : EuclideanSpace ℝ (Fin n)} {β α : ℕ → ℝ} {ξlow ξup : ℝ}
    (hξlow : ξlow ∈ Set.Ioc (1 / 2 : ℝ) 1) (hξup : 1 ≤ ξup)
    (hβ : ∀ k, β k = (α k)⁻¹)
    (hglobal : ∀ k, ξlow * lambdaMin hA ≤ α k ∧ α k ≤ ξup * lambdaMax hA)
    (hbb1 : ∀ k, quadGradSeq A b x₀ β k ≠ 0 →
      ξlow * quadBB1InvStep A (-β k • quadGradSeq A b x₀ β k) ≤ α (k + 1)) :
    SatisfiesConvAssumption hA b x₀ β α ξlow ξup ((ξlow - 1 / 2)⁻¹) ∧
      ∀ (ℓ : ℕ) (hℓ : ℓ < n - 1), ∃ c ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (k : ℕ) (ε : ℝ), 0 < ε →
          prefixGradEnergy hA.isHermitian b x₀ β k ℓ ≤ ε →
          (ξlow - 1 / 2)⁻¹ * ε ≤ gradComp hA.isHermitian b x₀ β k ⟨ℓ + 1, by omega⟩ ^ 2 →
          |gradComp hA.isHermitian b x₀ β (k + 2) ⟨ℓ + 1, by omega⟩| ≤
            c * |gradComp hA.isHermitian b x₀ β (k + 1) ⟨ℓ + 1, by omega⟩| := by
  have hconv := satisfiesConvAssumption_of_tbb_bounds hA hξlow hξup hβ hglobal hbb1
  exact ⟨hconv, fun ℓ hℓ ↦ gradComp_contraction_of_convAssumption hA hconv ℓ hℓ⟩

end AssumptionOne

section ComponentBounds

variable {n : ℕ}

/-- Explicit contraction factor `max (ξlow⁻¹ - 1) (1 - (κ(A) ξup)⁻¹)` for the smallest
eigenmode `γ_0^k` (Lemma `lemma:first-component`, Section 5). -/
theorem gradComp_zero_succ_le_raw {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {b x₀ : EuclideanSpace ℝ (Fin n)} {β α : ℕ → ℝ} {ξlow ξup M₂ : ℝ}
    (hconv : SatisfiesConvAssumption hA b x₀ β α ξlow ξup M₂) (k : ℕ) :
    |gradComp hA.isHermitian b x₀ β (k + 1) ⟨0, NeZero.pos n⟩| ≤
      max (ξlow⁻¹ - 1) (1 - (A.l2CondNumber * ξup)⁻¹) *
        |gradComp hA.isHermitian b x₀ β k ⟨0, NeZero.pos n⟩| := by
  rcases hconv with ⟨hξlow, _, _, hβ, hglobal, _⟩
  have hξ_pos : 0 < ξlow := by linarith [hξlow.1]
  have hmin_pos : 0 < lambdaMin hA := lambdaMin_pos hA
  have hmax_pos : 0 < lambdaMax hA := lambdaMax_pos hA
  have hlow_pos : 0 < ξlow * lambdaMin hA := mul_pos hξ_pos hmin_pos
  have hβ_low : (ξup * lambdaMax hA)⁻¹ ≤ β k := by
    rw [hβ k]; exact inv_anti₀ (lt_of_lt_of_le hlow_pos (hglobal k).1) (hglobal k).2
  have hβ_high : β k ≤ (ξlow * lambdaMin hA)⁻¹ := by
    rw [hβ k]; exact inv_anti₀ hlow_pos (hglobal k).1
  have hprod_low : (A.l2CondNumber * ξup)⁻¹ ≤ β k * lambdaMin hA := by
    rw [show (A.l2CondNumber * ξup)⁻¹ = (ξup * lambdaMax hA)⁻¹ * lambdaMin hA by
      rw [l2CondNumber_eq_lambdaMax_div_lambdaMin hA]; field_simp [hmin_pos.ne', hmax_pos.ne']]
    exact mul_le_mul_of_nonneg_right hβ_low hmin_pos.le
  have hprod_high : β k * lambdaMin hA ≤ ξlow⁻¹ := by
    calc
      β k * lambdaMin hA ≤ (ξlow * lambdaMin hA)⁻¹ * lambdaMin hA :=
        mul_le_mul_of_nonneg_right hβ_high hmin_pos.le
      _ = ξlow⁻¹ := by field_simp [hξ_pos.ne', hmin_pos.ne']
  have habs : |1 - β k * lambdaMin hA| ≤ max (ξlow⁻¹ - 1) (1 - (A.l2CondNumber * ξup)⁻¹) := by
    rw [abs_le]
    exact ⟨by linarith [neg_le_neg (le_max_left (ξlow⁻¹ - 1) (1 - (A.l2CondNumber * ξup)⁻¹))],
      le_trans (by linarith) (le_max_right _ _)⟩
  have heig0 : sortedEigenvalues hA.isHermitian ⟨0, NeZero.pos n⟩ = lambdaMin hA :=
    (lambdaMin_eq_sortedEigenvalues hA).symm
  rw [gradComp_succ, heig0, abs_mul]
  exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)

/-- First component Q-linear decay (`lemma:first-component`, Section 5): `∃ c₁ ∈ (0, 1)` such that
`|γ_0^{k+1}| ≤ c₁ |γ_0^k|` for all `k`. -/
theorem gradComp_zero_succ_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {b x₀ : EuclideanSpace ℝ (Fin n)} {β α : ℕ → ℝ} {ξlow ξup M₂ : ℝ}
    (hconv : SatisfiesConvAssumption hA b x₀ β α ξlow ξup M₂) :
    ∃ c₁ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ k : ℕ,
        |gradComp hA.isHermitian b x₀ β (k + 1) ⟨0, NeZero.pos n⟩| ≤
          c₁ * |gradComp hA.isHermitian b x₀ β k ⟨0, NeZero.pos n⟩| := by
  have hξlow := hconv.1
  have hξup := hconv.2.1
  let c₀ : ℝ := max (ξlow⁻¹ - 1) (1 - (A.l2CondNumber * ξup)⁻¹)
  let c₁ : ℝ := max (1 / 2 : ℝ) c₀
  have hξ_pos : 0 < ξlow := by linarith [hξlow.1]
  have hc₀_lt : c₀ < 1 := by
    refine max_lt ?_ ?_
    · have hinv : ξlow⁻¹ < 2 := (inv_lt_iff_one_lt_mul₀ hξ_pos).mpr (by linarith [hξlow.1])
      linarith
    · have hpos : 0 < (A.l2CondNumber * ξup)⁻¹ :=
        inv_pos.mpr (mul_pos (by linarith [Matrix.one_le_l2CondNumber hA.isUnit]) (by linarith))
      linarith
  refine ⟨c₁, ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) hc₀_lt⟩,
    fun k ↦ le_trans (gradComp_zero_succ_le_raw hA hconv k)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩

theorem gradComp_zero_pow_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {b x₀ : EuclideanSpace ℝ (Fin n)} {β α : ℕ → ℝ} {ξlow ξup M₂ : ℝ}
    (hconv : SatisfiesConvAssumption hA b x₀ β α ξlow ξup M₂) :
    ∃ c₁ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ k j : ℕ,
        |gradComp hA.isHermitian b x₀ β (k + j) ⟨0, NeZero.pos n⟩| ≤
          c₁ ^ j * |gradComp hA.isHermitian b x₀ β k ⟨0, NeZero.pos n⟩| := by
  rcases gradComp_zero_succ_le hA hconv with ⟨c₁, hc₁, hstep⟩
  refine ⟨c₁, hc₁, fun k j ↦ ?_⟩
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, pow_succ' c₁ j, mul_assoc]
    exact le_trans (hstep (k + j)) (mul_le_mul_of_nonneg_left ih hc₁.1.le)

/-- Corollary of `lemma:first-component` (Section 5): `γ_0^k → 0` as `k → ∞`. -/
theorem gradComp_zero_tendsto_zero {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {b x₀ : EuclideanSpace ℝ (Fin n)} {β α : ℕ → ℝ} {ξlow ξup M₂ : ℝ}
    (hconv : SatisfiesConvAssumption hA b x₀ β α ξlow ξup M₂) :
    Tendsto (fun k ↦ gradComp hA.isHermitian b x₀ β k ⟨0, NeZero.pos n⟩) atTop (nhds 0) := by
  rcases gradComp_zero_pow_le hA hconv with ⟨c₁, hc₁, hpow⟩
  have hlim : Tendsto (fun k : ℕ ↦ c₁ ^ k * |gradComp hA.isHermitian b x₀ β 0 ⟨0, NeZero.pos n⟩|)
      atTop (nhds (0 * |gradComp hA.isHermitian b x₀ β 0 ⟨0, NeZero.pos n⟩|)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc₁.1.le hc₁.2).mul_const _
  rw [zero_mul] at hlim
  exact squeeze_zero_norm' (Eventually.of_forall fun k ↦ by simpa [Real.norm_eq_abs] using hpow 0 k)
    hlim

/-- Explicit step-wise growth bound `max (ξlow⁻¹ κ(A) - 1) (1 - (κ(A) ξup)⁻¹)` for every
eigenmode `γ_i^k` (`lemma:other-components`, Section 5). -/
theorem gradComp_succ_le_raw {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {b x₀ : EuclideanSpace ℝ (Fin n)} {β α : ℕ → ℝ} {ξlow ξup M₂ : ℝ}
    (hconv : SatisfiesConvAssumption hA b x₀ β α ξlow ξup M₂) (k : ℕ) (i : Fin n) :
    |gradComp hA.isHermitian b x₀ β (k + 1) i| ≤
      max (ξlow⁻¹ * A.l2CondNumber - 1) (1 - (A.l2CondNumber * ξup)⁻¹) *
        |gradComp hA.isHermitian b x₀ β k i| := by
  rcases hconv with ⟨hξlow, hξup, _, hβ, hglobal, _⟩
  have hξ_pos : 0 < ξlow := by linarith [hξlow.1]
  have hmin_pos : 0 < lambdaMin hA := lambdaMin_pos hA
  have hmax_pos : 0 < lambdaMax hA := lambdaMax_pos hA
  have hlow_pos : 0 < ξlow * lambdaMin hA := mul_pos hξ_pos hmin_pos
  have hlam_pos : 0 < sortedEigenvalues hA.isHermitian i := sortedEigenvalues_pos hA i
  have hβ_low : (ξup * lambdaMax hA)⁻¹ ≤ β k := by
    rw [hβ k]; exact inv_anti₀ (lt_of_lt_of_le hlow_pos (hglobal k).1) (hglobal k).2
  have hβ_high : β k ≤ (ξlow * lambdaMin hA)⁻¹ := by
    rw [hβ k]; exact inv_anti₀ hlow_pos (hglobal k).1
  have hprod_low : (A.l2CondNumber * ξup)⁻¹ ≤ β k * sortedEigenvalues hA.isHermitian i := by
    rw [show (A.l2CondNumber * ξup)⁻¹ = (ξup * lambdaMax hA)⁻¹ * lambdaMin hA by
      rw [l2CondNumber_eq_lambdaMax_div_lambdaMin hA]; field_simp [hmin_pos.ne', hmax_pos.ne']]
    exact le_trans (mul_le_mul_of_nonneg_left (lambdaMin_le_sortedEigenvalues hA i)
      (inv_nonneg.mpr (mul_pos (by linarith) hmax_pos).le))
      (mul_le_mul_of_nonneg_right hβ_low hlam_pos.le)
  have hprod_high : β k * sortedEigenvalues hA.isHermitian i ≤ ξlow⁻¹ * A.l2CondNumber := by
    rw [show ξlow⁻¹ * A.l2CondNumber = (ξlow * lambdaMin hA)⁻¹ * lambdaMax hA by
      rw [l2CondNumber_eq_lambdaMax_div_lambdaMin hA]; field_simp [hξ_pos.ne', hmin_pos.ne']]
    exact le_trans (mul_le_mul_of_nonneg_right hβ_high hlam_pos.le)
      (mul_le_mul_of_nonneg_left (sortedEigenvalues_le_lambdaMax hA i) (inv_nonneg.mpr hlow_pos.le))
  have habs : |1 - β k * sortedEigenvalues hA.isHermitian i| ≤
      max (ξlow⁻¹ * A.l2CondNumber - 1) (1 - (A.l2CondNumber * ξup)⁻¹) := by
    rw [abs_le]
    exact ⟨by linarith [neg_le_neg (le_max_left (ξlow⁻¹ * A.l2CondNumber - 1)
      (1 - (A.l2CondNumber * ξup)⁻¹))], le_trans (by linarith) (le_max_right _ _)⟩
  rw [gradComp_succ, abs_mul]
  exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)

/-- Uniform step-wise growth bound (`lemma:other-components`, Section 5): `∃ c₂ > 1` (hence
`c₂ > 0`) such that `|γ_i^{k+1}| ≤ c₂ |γ_i^k|` for every `k` and every eigenmode `i`. -/
theorem gradComp_succ_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {b x₀ : EuclideanSpace ℝ (Fin n)} {β α : ℕ → ℝ} {ξlow ξup M₂ : ℝ}
    (hconv : SatisfiesConvAssumption hA b x₀ β α ξlow ξup M₂) :
    ∃ c₂ : ℝ, 1 < c₂ ∧
      ∀ (k : ℕ) (i : Fin n),
        |gradComp hA.isHermitian b x₀ β (k + 1) i| ≤ c₂ * |gradComp hA.isHermitian b x₀ β k i| := by
  let c₂ : ℝ := max 2 (max (ξlow⁻¹ * A.l2CondNumber - 1) (1 - (A.l2CondNumber * ξup)⁻¹))
  refine ⟨c₂, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun k i ↦
    le_trans (gradComp_succ_le_raw hA hconv k i)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩

end ComponentBounds

section RLinearConvergence

variable {n : ℕ}

theorem quadGradSeq_eq_zero_of_le {A : Matrix (Fin n) (Fin n) ℝ} (b x₀ : EuclideanSpace ℝ (Fin n))
    (β : ℕ → ℝ) {k r : ℕ} (hk : quadGradSeq A b x₀ β k = 0) (hle : k ≤ r) :
    quadGradSeq A b x₀ β r = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction m with
  | zero => simpa using hk
  | succ m ih => rw [← add_assoc, quadGradSeq_succ, ih (Nat.le_add_right k m)]; simp

theorem norm_quadGradSeq_succ_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {b x₀ : EuclideanSpace ℝ (Fin n)} {β α : ℕ → ℝ} {ξlow ξup M₂ : ℝ}
    (hconv : SatisfiesConvAssumption hA b x₀ β α ξlow ξup M₂) :
    ∃ c₂ : ℝ, 1 < c₂ ∧
      ∀ k : ℕ, ‖quadGradSeq A b x₀ β (k + 1)‖ ≤ c₂ * ‖quadGradSeq A b x₀ β k‖ := by
  rcases gradComp_succ_le hA hconv with ⟨c₂, hc₂, hcomp⟩
  refine ⟨c₂, hc₂, fun k ↦ ?_⟩
  have hsq : ‖quadGradSeq A b x₀ β (k + 1)‖ ^ 2 ≤ (c₂ * ‖quadGradSeq A b x₀ β k‖) ^ 2 := by
    rw [norm_sq_quadGradSeq_eq_sum hA.isHermitian, mul_pow,
      norm_sq_quadGradSeq_eq_sum hA.isHermitian, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hcomp k i) 2
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).mp hsq

private theorem convergesRLinearlyTo_of_periodic_contraction
    (g : ℕ → EuclideanSpace ℝ (Fin n)) {M : ℕ} (hM : 0 < M) {c₂ : ℝ} (hc₂ : 1 < c₂)
    (hstep : ∀ k : ℕ, ‖g (k + 1)‖ ≤ c₂ * ‖g k‖)
    (hper : ∀ k : ℕ, ‖g (k + M)‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖g k‖ ^ 2) :
    Optimization.ConvergesRLinearlyTo g 0 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let q : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / (2 * (M : ℝ)))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hq_pow : q ^ (2 * M) = (1 / 2 : ℝ) := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : ((1 : ℝ) / (2 * (M : ℝ))) * ((2 * M : ℕ) : ℝ) = 1 := by
      push_cast; field_simp [hM_pos.ne']
    rw [hexp, Real.rpow_one]
  have hinit : ∀ r : ℕ, r ≤ M → ‖g r‖ ≤ c₂ ^ M * ‖g 0‖ := fun r hr ↦ by
    have hpow : ∀ t : ℕ, ‖g t‖ ≤ c₂ ^ t * ‖g 0‖ := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ' c₂ t, mul_assoc]
        exact le_trans (hstep t) (mul_le_mul_of_nonneg_left ih (by linarith))
    exact le_trans (hpow r)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc₂.le hr) (norm_nonneg _))
  have hdiv : ∀ (t r : ℕ), ‖g (t * M + r)‖ ^ 2 ≤ (1 / 2 : ℝ) ^ t * ‖g r‖ ^ 2 := fun t r ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show (t + 1) * M + r = (t * M + r) + M by ring, pow_succ' (1 / 2 : ℝ) t, mul_assoc]
      exact le_trans (hper (t * M + r)) (mul_le_mul_of_nonneg_left ih (by norm_num))
  refine Optimization.convergesRLinearlyTo_of_eventually_le
    (C := 2 * c₂ ^ M * ‖g 0‖) hq_pos hq_lt (Eventually.of_forall fun k ↦ ?_)
  rw [dist_zero_right]
  let t : ℕ := k / M
  let r : ℕ := k % M
  have hk_eq : t * M + r = k := by dsimp [t, r]; rw [mul_comm, Nat.div_add_mod]
  have hr_lt : r < M := Nat.mod_lt k hM
  have hk_lt : k < (t + 1) * M := by linarith [Nat.add_lt_add_left hr_lt (t * M)]
  have hhalf_le : (1 / 2 : ℝ) ^ t ≤ 2 * (q ^ k) ^ 2 := by
    have hpow_le : q ^ (2 * ((t + 1) * M)) ≤ q ^ (2 * k) :=
      pow_le_pow_of_le_one hq_pos.le hq_lt.le (by omega)
    have hhalf_pow : (1 / 2 : ℝ) ^ (t + 1) = q ^ (2 * ((t + 1) * M)) := by
      rw [← hq_pow, ← pow_mul]; congr 1; ring
    have hq2k : q ^ (2 * k) = (q ^ k) ^ 2 := by rw [← pow_mul, mul_comm 2 k]
    rw [pow_succ' (1 / 2 : ℝ) t] at hhalf_pow
    linarith
  have hgr_sq : ‖g r‖ ^ 2 ≤ (c₂ ^ M * ‖g 0‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hinit r hr_lt.le) 2
  have hsq : ‖g k‖ ^ 2 ≤ (2 * c₂ ^ M * ‖g 0‖ * q ^ k) ^ 2 := by
    calc
      ‖g k‖ ^ 2 = ‖g (t * M + r)‖ ^ 2 := by rw [hk_eq]
      _ ≤ (1 / 2 : ℝ) ^ t * ‖g r‖ ^ 2 := hdiv t r
      _ ≤ (2 * (q ^ k) ^ 2) * (c₂ ^ M * ‖g 0‖) ^ 2 :=
        mul_le_mul hhalf_le hgr_sq (sq_nonneg _) (by positivity)
      _ ≤ (4 * (q ^ k) ^ 2) * (c₂ ^ M * ‖g 0‖) ^ 2 := by
        have hnn : 0 ≤ (q ^ k) ^ 2 * (c₂ ^ M * ‖g 0‖) ^ 2 := by positivity
        nlinarith only [hnn]
      _ = (2 * c₂ ^ M * ‖g 0‖ * q ^ k) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Shift invariance for `Optimization.ConvergesRLinearlyTo`. -/
theorem convergesRLinearlyTo_shift {H : Type*} [NormedAddCommGroup H]
    (x : ℕ → H) (xStar : H) (k₀ : ℕ)
    (hshift : Optimization.ConvergesRLinearlyTo (fun k ↦ x (k + k₀)) xStar) :
    Optimization.ConvergesRLinearlyTo x xStar := by
  rcases Optimization.convergesRLinearlyTo_iff_exists_norm_le.mp hshift with
    ⟨q, hq, C, _, m₀, hbound⟩
  refine Optimization.convergesRLinearlyTo_of_eventually_le (C := C / q ^ k₀) hq.1 hq.2 ?_
  rw [eventually_atTop]
  refine ⟨m₀ + k₀, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (Nat.le_add_left k₀ m₀) hk)
  have hm : m₀ ≤ m := by omega
  calc
    ‖x (m + k₀) - xStar‖ ≤ C * q ^ m := hbound m hm
    _ = (C / q ^ k₀) * q ^ (m + k₀) := by
      rw [pow_add]; field_simp [(pow_pos hq.1 k₀).ne']

private theorem exists_prefixGradEnergy_decay {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] {b x₀ : EuclideanSpace ℝ (Fin n)} {β α : ℕ → ℝ} {ξlow ξup M₂ : ℝ}
    (hconv : SatisfiesConvAssumption hA b x₀ β α ξlow ξup M₂) :
    ∀ ℓ : ℕ, ℓ < n → ∀ η : ℝ, 0 < η →
      ∃ m : ℕ, ∀ (k j : ℕ), m ≤ j →
        prefixGradEnergy hA.isHermitian b x₀ β (k + j) ℓ ≤ η * ‖quadGradSeq A b x₀ β k‖ ^ 2 := by
  have hM₂_pos : 0 < M₂ := hconv.2.2.1
  rcases gradComp_succ_le hA hconv with ⟨c₂, hc₂, hcomp_other⟩
  let δ₂ : ℝ := c₂ ^ 2
  have hδ₂_gt : 1 < δ₂ := one_lt_pow₀ hc₂ (by decide)
  have hδ₂_nonneg : 0 ≤ δ₂ := zero_le_one.trans hδ₂_gt.le
  have hδ₂_sq_ge : (1 : ℝ) ≤ δ₂ ^ 2 := one_le_pow₀ hδ₂_gt.le
  have hδ₂_le_sq : δ₂ ≤ δ₂ ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_left hδ₂_nonneg hδ₂_gt.le
  have hother_pow : ∀ (i : Fin n) (r t : ℕ),
      gradComp hA.isHermitian b x₀ β (r + t) i ^ 2 ≤
        δ₂ ^ t * gradComp hA.isHermitian b x₀ β r i ^ 2 := fun i r t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← add_assoc, pow_succ' δ₂ t, mul_assoc]
      have hstep : gradComp hA.isHermitian b x₀ β (r + t + 1) i ^ 2 ≤
          δ₂ * gradComp hA.isHermitian b x₀ β (r + t) i ^ 2 := by
        simpa [sq_abs, mul_pow, δ₂] using pow_le_pow_left₀ (abs_nonneg _) (hcomp_other (r + t) i) 2
      exact le_trans hstep (mul_le_mul_of_nonneg_left ih hδ₂_nonneg)
  intro ℓ
  induction ℓ with
  | zero =>
    intro _ η hη
    rcases gradComp_zero_pow_le hA hconv with ⟨c₁, hc₁, hpow0⟩
    let δ₁ : ℝ := c₁ ^ 2
    have hδ₁_pos : 0 < δ₁ := sq_pos_of_pos hc₁.1
    have hδ₁_lt : δ₁ < 1 := by dsimp [δ₁]; nlinarith only [hc₁.1, hc₁.2]
    rcases exists_pow_lt_of_lt_one hη hδ₁_lt with ⟨m, hm⟩
    refine ⟨m, fun k j hj ↦ ?_⟩
    rw [prefixGradEnergy_zero]
    have h1 : gradComp hA.isHermitian b x₀ β (k + j) ⟨0, NeZero.pos n⟩ ^ 2 ≤
        δ₁ ^ j * gradComp hA.isHermitian b x₀ β k ⟨0, NeZero.pos n⟩ ^ 2 := by
      simpa [sq_abs, mul_pow, ← pow_mul, mul_comm 2 j, δ₁] using
        pow_le_pow_left₀ (abs_nonneg _) (hpow0 k j) 2
    have h2 : δ₁ ^ j ≤ η := le_trans (pow_le_pow_of_le_one hδ₁_pos.le hδ₁_lt.le hj) hm.le
    have hcomp_le : gradComp hA.isHermitian b x₀ β k ⟨0, NeZero.pos n⟩ ^ 2 ≤
        ‖quadGradSeq A b x₀ β k‖ ^ 2 := by
      rw [norm_sq_quadGradSeq_eq_sum hA.isHermitian]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg _)
        (Finset.mem_univ (⟨0, NeZero.pos n⟩ : Fin n))
    exact le_trans h1 (mul_le_mul h2 hcomp_le (sq_nonneg _) hη.le)
  | succ ℓ ih =>
    intro hℓ1 η hη
    have hℓ_lt : ℓ < n := Nat.lt_of_succ_lt hℓ1
    rcases gradComp_contraction_of_convAssumption hA hconv ℓ (by omega) with ⟨c, hc, hcontract⟩
    let δ : ℝ := c ^ 2
    have hδ_pos : 0 < δ := sq_pos_of_pos hc.1
    have hδ_lt : δ < 1 := by dsimp [δ]; nlinarith only [hc.1, hc.2]
    let ε_ℓ : ℝ := min (η / 2) ((η / 2) / (M₂ * δ₂ ^ 2))
    have hε_ℓ_pos : 0 < ε_ℓ := lt_min (by positivity) (by positivity)
    have hε_ℓ_le : ε_ℓ ≤ η / 2 := min_le_left _ _
    have hM₂ε_le : M₂ * δ₂ ^ 2 * ε_ℓ ≤ η / 2 :=
      (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
    rcases ih hℓ_lt ε_ℓ hε_ℓ_pos with ⟨m_ℓ, hm_ℓ⟩
    rcases exists_pow_lt_of_lt_one (by positivity : 0 < (M₂ * ε_ℓ) / (δ * δ₂ ^ (m_ℓ + 1))) hδ_lt
      with ⟨Δ, hΔ⟩
    have hΔ_bound : δ ^ (Δ + 1) * δ₂ ^ (m_ℓ + 1) ≤ M₂ * ε_ℓ := by
      have h1 := (lt_div_iff₀ (by positivity)).mp hΔ
      rw [pow_succ δ Δ]
      linarith only [h1]
    let m' : ℕ := m_ℓ + Δ + 2
    refine ⟨m', fun k j hj ↦ ?_⟩
    have hpref_j : prefixGradEnergy hA.isHermitian b x₀ β (k + j) ℓ ≤
        (η / 2) * ‖quadGradSeq A b x₀ β k‖ ^ 2 :=
      le_trans (hm_ℓ k j (by omega)) (mul_le_mul_of_nonneg_right hε_ℓ_le (sq_nonneg _))
    by_cases hg0 : quadGradSeq A b x₀ β k = 0
    · have hgj0 := quadGradSeq_eq_zero_of_le b x₀ β hg0 (Nat.le_add_right k j)
      rw [prefixGradEnergy_succ hA.isHermitian b x₀ β (k + j) hℓ1]
      have hcomp0 : gradComp hA.isHermitian b x₀ β (k + j) ⟨ℓ + 1, hℓ1⟩ = 0 := by
        simp [gradComp_def, hgj0]
      rw [hcomp0, zero_pow two_ne_zero, add_zero]
      rw [hg0, norm_zero, zero_pow two_ne_zero, mul_zero] at hpref_j ⊢
      exact hpref_j
    · have hnorm_pos : 0 < ‖quadGradSeq A b x₀ β k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg0)
      let ε : ℝ := ε_ℓ * ‖quadGradSeq A b x₀ β k‖ ^ 2
      let T : ℝ := M₂ * ε
      have hε_pos : 0 < ε := mul_pos hε_ℓ_pos hnorm_pos
      let γ : ℕ → ℝ := fun r ↦ gradComp hA.isHermitian b x₀ β r ⟨ℓ + 1, hℓ1⟩
      have hstep_contr : ∀ r : ℕ, m_ℓ ≤ r → T ≤ γ (k + r) ^ 2 →
          γ (k + r + 2) ^ 2 ≤ δ * γ (k + r + 1) ^ 2 := fun r hr hTr ↦ by
        simpa [γ, sq_abs, mul_pow, δ, add_assoc] using
          pow_le_pow_left₀ (abs_nonneg _) (hcontract (k + r) ε hε_pos (hm_ℓ k r hr) hTr) 2
      have hexists_j₀ : ∃ j₀ : ℕ, m_ℓ ≤ j₀ ∧ j₀ ≤ m' ∧ γ (k + j₀) ^ 2 ≤ T := by
        by_cases hhit : ∃ j₀ ∈ Finset.Icc m_ℓ (m_ℓ + Δ), γ (k + j₀) ^ 2 ≤ T
        · rcases hhit with ⟨j₀, hj₀, hleT⟩
          rcases Finset.mem_Icc.mp hj₀ with ⟨hj₀_1, hj₀_2⟩
          exact ⟨j₀, hj₀_1, by omega, hleT⟩
        · push Not at hhit
          have hchain : ∀ t : ℕ, t ≤ Δ + 1 →
              γ (k + m_ℓ + 1 + t) ^ 2 ≤ δ ^ t * γ (k + m_ℓ + 1) ^ 2 := fun t ht ↦ by
            induction t with
            | zero => simp
            | succ t iht =>
              have hr_mem : m_ℓ + t ∈ Finset.Icc m_ℓ (m_ℓ + Δ) :=
                Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, by omega⟩
              have hcon := hstep_contr (m_ℓ + t) (Nat.le_add_right _ _) (hhit (m_ℓ + t) hr_mem).le
              rw [show k + (m_ℓ + t) + 2 = k + m_ℓ + 1 + (t + 1) by ring,
                show k + (m_ℓ + t) + 1 = k + m_ℓ + 1 + t by ring] at hcon
              rw [pow_succ' δ t, mul_assoc]
              exact le_trans hcon (mul_le_mul_of_nonneg_left (iht (Nat.le_of_succ_le ht)) hδ_pos.le)
          have htail := hchain (Δ + 1) le_rfl
          rw [show k + m_ℓ + 1 + (Δ + 1) = k + m' by dsimp [m']; ring] at htail
          have hgrow : γ (k + m_ℓ + 1) ^ 2 ≤ δ₂ ^ (m_ℓ + 1) * γ k ^ 2 := by
            simpa [add_assoc] using hother_pow ⟨ℓ + 1, hℓ1⟩ k (m_ℓ + 1)
          have hγk_le : γ k ^ 2 ≤ ‖quadGradSeq A b x₀ β k‖ ^ 2 := by
            rw [norm_sq_quadGradSeq_eq_sum hA.isHermitian]
            exact Finset.single_le_sum
              (fun i _ ↦ sq_nonneg (gradComp hA.isHermitian b x₀ β k i))
              (Finset.mem_univ (⟨ℓ + 1, hℓ1⟩ : Fin n))
          have hfin : γ (k + m') ^ 2 ≤ T := calc
            γ (k + m') ^ 2 ≤ δ ^ (Δ + 1) * γ (k + m_ℓ + 1) ^ 2 := htail
            _ ≤ δ ^ (Δ + 1) * (δ₂ ^ (m_ℓ + 1) * γ k ^ 2) :=
              mul_le_mul_of_nonneg_left hgrow (pow_nonneg hδ_pos.le _)
            _ ≤ (δ ^ (Δ + 1) * δ₂ ^ (m_ℓ + 1)) * ‖quadGradSeq A b x₀ β k‖ ^ 2 := by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hγk_le (by positivity)
            _ ≤ (M₂ * ε_ℓ) * ‖quadGradSeq A b x₀ β k‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hΔ_bound hnorm_pos.le
            _ = T := by dsimp [T, ε]; ring
          exact ⟨m', by omega, le_rfl, hfin⟩
      rcases hexists_j₀ with ⟨j₀, hj₀_ge, hj₀_le, hj₀_T⟩
      let S : Finset ℕ := (Finset.Icc j₀ j).filter (fun r ↦ γ (k + r) ^ 2 ≤ T)
      have hS_ne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨le_rfl, le_trans hj₀_le hj⟩, hj₀_T⟩⟩
      let j₁ : ℕ := S.max' hS_ne
      have hj₁_mem : j₁ ∈ S := Finset.max'_mem S hS_ne
      have hj₁_ge : j₀ ≤ j₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₁_mem).1).1
      have hj₁_le : j₁ ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₁_mem).1).2
      have hj₁_T : γ (k + j₁) ^ 2 ≤ T := (Finset.mem_filter.mp hj₁_mem).2
      have hT_nonneg : 0 ≤ T := by positivity
      have hγj_bound : γ (k + j) ^ 2 ≤ δ₂ ^ 2 * T := by
        by_cases h0 : j = j₁
        · rw [h0]
          calc
            γ (k + j₁) ^ 2 ≤ T := hj₁_T
            _ = 1 * T := (one_mul T).symm
            _ ≤ δ₂ ^ 2 * T := mul_le_mul_of_nonneg_right hδ₂_sq_ge hT_nonneg
        · by_cases h1 : j = j₁ + 1
          · have hgrow : γ (k + j₁ + 1) ^ 2 ≤ δ₂ * γ (k + j₁) ^ 2 := by
              simpa [pow_one] using hother_pow ⟨ℓ + 1, hℓ1⟩ (k + j₁) 1
            rw [show k + j = k + j₁ + 1 by omega]
            exact le_trans hgrow
              (le_trans (mul_le_mul_of_nonneg_left hj₁_T hδ₂_nonneg)
                (mul_le_mul_of_nonneg_right hδ₂_le_sq hT_nonneg))
          · by_cases h2 : j = j₁ + 2
            · have hgrow : γ (k + j₁ + 2) ^ 2 ≤ δ₂ ^ 2 * γ (k + j₁) ^ 2 := by
                simpa [add_assoc] using hother_pow ⟨ℓ + 1, hℓ1⟩ (k + j₁) 2
              rw [show k + j = k + j₁ + 2 by omega]
              exact le_trans hgrow (mul_le_mul_of_nonneg_left hj₁_T (sq_nonneg _))
            · have habove : ∀ r : ℕ, j₁ < r → r ≤ j → T < γ (k + r) ^ 2 := fun r hr1 hr2 ↦ by
                by_contra hle; push Not at hle
                have hr_le := Finset.le_max' S r (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
                  ⟨le_trans hj₁_ge hr1.le, hr2⟩, hle⟩)
                omega
              have hdec : ∀ t : ℕ, t ≤ j - (j₁ + 2) →
                  γ (k + j₁ + 2 + t) ^ 2 ≤ γ (k + j₁ + 2) ^ 2 := fun t ht ↦ by
                induction t with
                | zero => simp
                | succ t iht =>
                  have hTr := (habove (j₁ + 1 + t) (by omega) (by omega)).le
                  have hcon := hstep_contr (j₁ + 1 + t) (by omega) hTr
                  have hle1 : δ * γ (k + (j₁ + 1 + t) + 1) ^ 2 ≤
                      γ (k + (j₁ + 1 + t) + 1) ^ 2 :=
                    mul_le_of_le_one_left (sq_nonneg _) hδ_lt.le
                  rw [show k + (j₁ + 1 + t) + 2 = k + j₁ + 2 + (t + 1) by ring,
                    show k + (j₁ + 1 + t) + 1 = k + j₁ + 2 + t by ring] at hcon
                  rw [show k + (j₁ + 1 + t) + 1 = k + j₁ + 2 + t by ring] at hle1
                  exact le_trans (le_trans hcon hle1) (iht (Nat.le_of_succ_le ht))
              have hfin := hdec (j - (j₁ + 2)) le_rfl
              rw [show k + j₁ + 2 + (j - (j₁ + 2)) = k + j by omega] at hfin
              have hgrow : γ (k + j₁ + 2) ^ 2 ≤ δ₂ ^ 2 * γ (k + j₁) ^ 2 := by
                simpa [add_assoc] using hother_pow ⟨ℓ + 1, hℓ1⟩ (k + j₁) 2
              exact le_trans hfin
                (le_trans hgrow (mul_le_mul_of_nonneg_left hj₁_T (sq_nonneg _)))
      have hcomp_j : gradComp hA.isHermitian b x₀ β (k + j) ⟨ℓ + 1, hℓ1⟩ ^ 2 ≤
          (η / 2) * ‖quadGradSeq A b x₀ β k‖ ^ 2 := calc
        gradComp hA.isHermitian b x₀ β (k + j) ⟨ℓ + 1, hℓ1⟩ ^ 2 ≤ δ₂ ^ 2 * T := hγj_bound
        _ = (M₂ * δ₂ ^ 2 * ε_ℓ) * ‖quadGradSeq A b x₀ β k‖ ^ 2 := by dsimp [T, ε]; ring
        _ ≤ (η / 2) * ‖quadGradSeq A b x₀ β k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hM₂ε_le hnorm_pos.le
      rw [prefixGradEnergy_succ hA.isHermitian b x₀ β (k + j) hℓ1]
      linarith only [hpref_j, hcomp_j]

/-- Stronger direct form of Theorem 16 (`thm:dai`, Section 5): under `SatisfiesConvAssumption`,
the gradient sequence converges R-linearly (in particular, if `g_k = 0` for some `k`, all later
gradients vanish so R-linear convergence still holds). -/
theorem tbb_quad_rLinearConverges {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {b x₀ : EuclideanSpace ℝ (Fin n)} {β α : ℕ → ℝ} {ξlow ξup M₂ : ℝ}
    (hconv : SatisfiesConvAssumption hA b x₀ β α ξlow ξup M₂) :
    Optimization.ConvergesRLinearlyTo (quadGradSeq A b x₀ β) 0 := by
  have hn : n - 1 < n := Nat.sub_lt (NeZero.pos n) Nat.one_pos
  rcases exists_prefixGradEnergy_decay hA hconv (n - 1) hn (1 / 2) (by norm_num) with ⟨m, hm⟩
  rcases norm_quadGradSeq_succ_le hA hconv with ⟨c₂, hc₂, hstep⟩
  let M : ℕ := max 1 m
  refine convergesRLinearlyTo_of_periodic_contraction (quadGradSeq A b x₀ β) (M := M)
    (lt_of_lt_of_le Nat.one_pos (le_max_left 1 m)) hc₂ hstep fun k ↦ ?_
  simpa [prefixGradEnergy_top hA.isHermitian b x₀ β (k + M)] using hm k M (le_max_right 1 m)

/-- Theorem 16 (`thm:dai`, Section 5): under `SatisfiesConvAssumption`, either `g_k = 0` for some
finite `k`, or `‖g_k‖` converges to zero R-linearly. -/
theorem tbb_quad_rLinear_convergence {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {b x₀ : EuclideanSpace ℝ (Fin n)} {β α : ℕ → ℝ} {ξlow ξup M₂ : ℝ}
    (hconv : SatisfiesConvAssumption hA b x₀ β α ξlow ξup M₂) :
    (∃ k : ℕ, quadGradSeq A b x₀ β k = 0) ∨
      Optimization.ConvergesRLinearlyTo (quadGradSeq A b x₀ β) 0 :=
  Or.inr (tbb_quad_rLinearConverges hA hconv)

/-- Unique minimizer `x_* = A⁻¹ b` of the strictly convex quadratic
`f(x) = (1 / 2) xᵀ A x - bᵀ x` (Section 1 & Theorem `thm:dai`). -/
noncomputable def quadUniqueMin (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  matOp (A⁻¹) b

theorem quadUniqueMin_def (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    quadUniqueMin A b = matOp (A⁻¹) b := by
  unfold quadUniqueMin
  rfl

/-- `A x_* = b` for `x_* = quadUniqueMin A b` when `A` is SPD. -/
theorem matOp_quadUniqueMin {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ (Fin n)) :
    matOp A (quadUniqueMin A b) = b := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  rw [quadUniqueMin_def]
  apply WithLp.ofLp_injective 2
  change A.mulVec (A⁻¹.mulVec b.ofLp) = b.ofLp
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdetA, Matrix.one_mulVec]

/-- Uniqueness of the global minimizer of `quadObj A b`: `IsMinOn (quadObj A b) Set.univ x` iff
`x = quadUniqueMin A b` (Section 1 & Theorem `thm:dai`). -/
theorem isMinOn_quadObj_iff_eq_quadUniqueMin {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (quadObj A b) Set.univ x ↔ x = quadUniqueMin A b := by
  change IsMinOn (Optimization.quadraticEnergy (matOp A) b) Set.univ x ↔ x = quadUniqueMin A b
  rw [Optimization.isMinOn_quadraticEnergy_iff_eq (matOp_isSPD hA)]
  constructor
  · intro hx
    exact (matOp_isSPD hA).injective (hx.trans (matOp_quadUniqueMin hA b).symm)
  · intro hx
    rw [hx, matOp_quadUniqueMin hA b]

/-- Error norm bound `‖x_k - A⁻¹ b‖ ≤ λ₁⁻¹ ‖g_k‖` for any SPD matrix `A`. -/
theorem norm_sub_quadUniqueMin_le_inv_lambdaMin_mul_norm_grad {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) [NeZero n] (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (k : ℕ) :
    ‖quadIterates A b x₀ β k - quadUniqueMin A b‖ ≤
      (lambdaMin hA)⁻¹ * ‖quadGradSeq A b x₀ β k‖ := by
  have hxStar : matOp A (quadUniqueMin A b) = b := matOp_quadUniqueMin hA b
  have hmin_pos : 0 < lambdaMin hA := lambdaMin_pos hA
  have hsq_err : ‖quadIterates A b x₀ β k - quadUniqueMin A b‖ ^ 2 =
      ∑ i : Fin n, errComp hA.isHermitian b x₀ (quadUniqueMin A b) β k i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_sum_repr hA.isHermitian]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [errComp_def, sq]
  have hsq : ‖quadIterates A b x₀ β k - quadUniqueMin A b‖ ^ 2 ≤
      ((lambdaMin hA)⁻¹ * ‖quadGradSeq A b x₀ β k‖) ^ 2 := by
    rw [hsq_err, mul_pow, norm_sq_quadGradSeq_eq_sum hA.isHermitian, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlam_pos : 0 < sortedEigenvalues hA.isHermitian i := sortedEigenvalues_pos hA i
    have hinv_le : (sortedEigenvalues hA.isHermitian i)⁻¹ ≤ (lambdaMin hA)⁻¹ :=
      inv_anti₀ hmin_pos (lambdaMin_le_sortedEigenvalues hA i)
    have hgrad_eq : gradComp hA.isHermitian b x₀ β k i =
        sortedEigenvalues hA.isHermitian i *
          errComp hA.isHermitian b x₀ (quadUniqueMin A b) β k i :=
      gradComp_eq_eig_mul_errComp hA.isHermitian b x₀ (quadUniqueMin A b) hxStar β k i
    have herr_eq : errComp hA.isHermitian b x₀ (quadUniqueMin A b) β k i =
        (sortedEigenvalues hA.isHermitian i)⁻¹ * gradComp hA.isHermitian b x₀ β k i := by
      rw [hgrad_eq, ← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
    rw [herr_eq, mul_pow]
    have hinv_sq : ((sortedEigenvalues hA.isHermitian i)⁻¹) ^ 2 ≤ ((lambdaMin hA)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hlam_pos.le) hinv_le 2
    exact mul_le_mul_of_nonneg_right hinv_sq (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hmin_pos.le) (norm_nonneg _))).mp
    hsq

/-- R-linear convergence of the iterate sequence `x_k` to `x_* = A⁻¹ b` under
`SatisfiesConvAssumption` (Theorem `thm:dai`, Section 5). -/
theorem tbb_quad_err_rLinearConverges {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {b x₀ : EuclideanSpace ℝ (Fin n)} {β α : ℕ → ℝ} {ξlow ξup M₂ : ℝ}
    (hconv : SatisfiesConvAssumption hA b x₀ β α ξlow ξup M₂) :
    Optimization.ConvergesRLinearlyTo (quadIterates A b x₀ β) (quadUniqueMin A b) := by
  rcases Optimization.convergesRLinearlyTo_iff_exists_norm_le.mp
      (tbb_quad_rLinearConverges hA hconv) with ⟨q, hq, C, _, k₀, hbound⟩
  refine Optimization.convergesRLinearlyTo_of_eventually_le (C := (lambdaMin hA)⁻¹ * C) hq.1 hq.2 ?_
  rw [eventually_atTop]
  refine ⟨k₀, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  calc
    ‖quadIterates A b x₀ β k - quadUniqueMin A b‖
        ≤ (lambdaMin hA)⁻¹ * ‖quadGradSeq A b x₀ β k‖ :=
      norm_sub_quadUniqueMin_le_inv_lambdaMin_mul_norm_grad hA b x₀ β k
    _ ≤ (lambdaMin hA)⁻¹ * (C * q ^ k) := by
      have hk0 : ‖quadGradSeq A b x₀ β k - 0‖ ≤ C * q ^ k := hbound k hk
      rw [sub_zero] at hk0
      exact mul_le_mul_of_nonneg_left hk0 (inv_nonneg.mpr (lambdaMin_pos hA).le)
    _ = ((lambdaMin hA)⁻¹ * C) * q ^ k := by ring

/-- Iterate convergence `x_k → x_* = A⁻¹ b` under `SatisfiesConvAssumption` (Section 5). -/
theorem tbb_quad_tendsto_uniqueMin {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {b x₀ : EuclideanSpace ℝ (Fin n)} {β α : ℕ → ℝ} {ξlow ξup M₂ : ℝ}
    (hconv : SatisfiesConvAssumption hA b x₀ β α ξlow ξup M₂) :
    Tendsto (quadIterates A b x₀ β) atTop (nhds (quadUniqueMin A b)) :=
  (tbb_quad_err_rLinearConverges hA hconv).tendsto

/-- Error-sequence disjunction for Theorem 16 (`thm:dai`, Section 5): either `x_k = A⁻¹ b` for
some finite `k`, or `x_k` converges R-linearly to `A⁻¹ b`. -/
theorem tbb_quad_err_rLinear_convergence {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {b x₀ : EuclideanSpace ℝ (Fin n)} {β α : ℕ → ℝ} {ξlow ξup M₂ : ℝ}
    (hconv : SatisfiesConvAssumption hA b x₀ β α ξlow ξup M₂) :
    (∃ k : ℕ, quadIterates A b x₀ β k = quadUniqueMin A b) ∨
      Optimization.ConvergesRLinearlyTo (quadIterates A b x₀ β) (quadUniqueMin A b) :=
  Or.inr (tbb_quad_err_rLinearConverges hA hconv)

end RLinearConvergence

end Papers.arxiv_2202_10213

end
