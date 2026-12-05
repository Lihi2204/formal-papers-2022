/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Frommer, Daniel B. Szyld, "On the
   Convergence of Randomized and Greedy Relaxation Schemes for Solving Nonsingular Linear
   Systems of Equations", arXiv:2209.03757, https://arxiv.org/abs/2209.03757, DOI:
   https://doi.org/10.1007/s11075-022-01431-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedL1
public import PaperLib.NumericalAnalysis.LinearAlgebra.Kaczmarz
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Core Definitions for Randomized, Greedy, and Sequential Relaxation Schemes

Paper-specific definitions, algorithms, and `@[simp]` API for Andreas Frommer and Daniel B. Szyld,
*On the Convergence of Randomized and Greedy Relaxation Schemes for Solving Nonsingular Linear
Systems of Equations* (`arXiv:2209.03757`).

## Main declarations

* `Papers.arxiv_2209_03757.vecResidual`, `Papers.arxiv_2209_03757.precondResidual`,
  `Papers.arxiv_2209_03757.relaxStep`: residuals and single-coordinate relaxation step.
* `Papers.arxiv_2209_03757.seqRelaxIndex`, `Papers.arxiv_2209_03757.seqRelaxIter`: Algorithm 1
  sequential coordinate relaxation.
* `Papers.arxiv_2209_03757.IsRelaxSeq`, `Papers.arxiv_2209_03757.IsWeightedResidualGreedy`,
  `Papers.arxiv_2209_03757.IsStandardResidualGreedy`,
  `Papers.arxiv_2209_03757.IsWeightedPrecondGreedy`,
  `Papers.arxiv_2209_03757.greedyResidualSeq`, `Papers.arxiv_2209_03757.greedyPrecondSeq`:
  Algorithm 2 greedy pick predicates and canonical greedy sequences.
* `Papers.arxiv_2209_03757.probVecPMF`, `Papers.arxiv_2209_03757.randChoiceMeasure`,
  `Papers.arxiv_2209_03757.randRelaxEval`, `Papers.arxiv_2209_03757.randRelaxIter`,
  `Papers.arxiv_2209_03757.relaxPrefixFiltration`: Algorithm 3 i.i.d. product measure and
  randomized relaxation iterates.
* `Papers.arxiv_2209_03757.relaxedJacobiM`, `Papers.arxiv_2209_03757.relaxedJacobiN`,
  `Papers.arxiv_2209_03757.relaxedJacobiIter`: relaxed Jacobi splitting and iteration matrix.
* `Papers.arxiv_2209_03757.diagSqrt`, `Papers.arxiv_2209_03757.diagInvSqrt`,
  `Papers.arxiv_2209_03757.hpdGSWProb`, `Papers.arxiv_2209_03757.kaczmarzRelaxStep`.
-/

public section

namespace Papers.arxiv_2209_03757

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Matrix NNReal ENNReal

/-! ### 1. Linear and preconditioned residuals and single-coordinate relaxation -/

section ResidualsAndRelaxStep

variable {ι R : Type*}

/-- Vector residual `b - A *ᵥ x` of the linear system `A *ᵥ x = b`. -/
@[expose] def vecResidual [Fintype ι] [NonUnitalNonAssocRing R] (A : Matrix ι ι R)
    (b x : ι → R) : ι → R :=
  b - A *ᵥ x

/-- Definitional expansion of `vecResidual`. -/
theorem vecResidual_def [Fintype ι] [NonUnitalNonAssocRing R] (A : Matrix ι ι R)
    (b x : ι → R) : vecResidual A b x = b - A *ᵥ x := rfl

@[simp, grind =]
theorem vecResidual_apply [Fintype ι] [NonUnitalNonAssocRing R] (A : Matrix ι ι R)
    (b x : ι → R) (i : ι) : vecResidual A b x i = b i - (A *ᵥ x) i := rfl

/-- Preconditioned residual `c - (1 - H) *ᵥ x` associated with `x^{m+1} = H *ᵥ x^m + c`. -/
@[expose] def precondResidual [Fintype ι] [DecidableEq ι] [Ring R] (H : Matrix ι ι R)
    (c x : ι → R) : ι → R :=
  c - (1 - H) *ᵥ x

/-- Definitional expansion of `precondResidual`. -/
theorem precondResidual_def [Fintype ι] [DecidableEq ι] [Ring R] (H : Matrix ι ι R)
    (c x : ι → R) : precondResidual H c x = c - (1 - H) *ᵥ x := rfl

@[simp, grind =]
theorem precondResidual_apply [Fintype ι] [DecidableEq ι] [Ring R] (H : Matrix ι ι R)
    (c x : ι → R) (i : ι) : precondResidual H c x i = c i - ((1 - H) *ᵥ x) i := rfl

/-- Single-coordinate relaxation update for `x^{m+1} = H *ᵥ x^m + c` at coordinate `i`:
updates entry `i` to `(H *ᵥ x + c) i` and leaves all other entries unchanged. -/
@[expose] def relaxStep [Fintype ι] [DecidableEq ι] [NonUnitalNonAssocSemiring R]
    (H : Matrix ι ι R) (c : ι → R) (i : ι) (x : ι → R) : ι → R :=
  Function.update x i ((H *ᵥ x + c) i)

/-- Definitional expansion of `relaxStep`. -/
theorem relaxStep_def [Fintype ι] [DecidableEq ι] [NonUnitalNonAssocSemiring R]
    (H : Matrix ι ι R) (c : ι → R) (i : ι) (x : ι → R) :
    relaxStep H c i x = Function.update x i ((H *ᵥ x + c) i) := rfl

@[simp, grind =]
theorem relaxStep_apply_self [Fintype ι] [DecidableEq ι] [NonUnitalNonAssocSemiring R]
    (H : Matrix ι ι R) (c : ι → R) (i : ι) (x : ι → R) :
    relaxStep H c i x i = (H *ᵥ x) i + c i := by
  simp [relaxStep_def]

@[simp, grind =]
theorem relaxStep_apply_ne [Fintype ι] [DecidableEq ι] [NonUnitalNonAssocSemiring R]
    (H : Matrix ι ι R) (c : ι → R) {i l : ι} (hli : l ≠ i) (x : ι → R) :
    relaxStep H c i x l = x l := by
  simp [relaxStep_def, hli]

end ResidualsAndRelaxStep

/-! ### 2. Algorithm 1: Sequential relaxation -/

section SequentialRelaxation

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]

/-- Cyclic coordinate index `k ↦ i ∈ ι` in the increasing order of `ι` at global step `k`. -/
@[expose] def seqRelaxIndex (k : ℕ) : ι :=
  (monoEquivOfFin ι (rfl : Fintype.card ι = Fintype.card ι))
    ⟨k % Fintype.card ι, Nat.mod_lt k Fintype.card_pos⟩

/-- Definitional expansion of `seqRelaxIndex`. -/
theorem seqRelaxIndex_def (k : ℕ) :
    seqRelaxIndex (ι := ι) k =
      (monoEquivOfFin ι (rfl : Fintype.card ι = Fintype.card ι))
        ⟨k % Fintype.card ι, Nat.mod_lt k Fintype.card_pos⟩ := rfl

/-- Sequential relaxation iteration: applies one `relaxStep` per step `k` cycling through the
coordinates of `ι` in increasing order. -/
@[expose] def seqRelaxIter {R : Type*} [Ring R] (H : Matrix ι ι R) (c x₀ : ι → R) : ℕ → ι → R
  | 0 => x₀
  | k + 1 => relaxStep H c (seqRelaxIndex k) (seqRelaxIter H c x₀ k)

@[simp, grind =]
theorem seqRelaxIter_zero {R : Type*} [Ring R] (H : Matrix ι ι R) (c x₀ : ι → R) :
    seqRelaxIter H c x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem seqRelaxIter_succ {R : Type*} [Ring R] (H : Matrix ι ι R) (c x₀ : ι → R) (k : ℕ) :
    seqRelaxIter H c x₀ (k + 1) = relaxStep H c (seqRelaxIndex k) (seqRelaxIter H c x₀ k) := rfl

end SequentialRelaxation

/-! ### 3. Algorithm 2: Greedy relaxation predicates and canonical trajectories -/

section GreedyRelaxation

variable {ι R : Type*} [Fintype ι]

/-- Sequence recurrence for an arbitrary coordinate schedule `idx : ℕ → ι`:
`x (k + 1) = relaxStep H c (idx k) (x k)`. -/
@[expose] def IsRelaxSeq [DecidableEq ι] [NonUnitalNonAssocSemiring R]
    (H : Matrix ι ι R) (c : ι → R) (idx : ℕ → ι) (x : ℕ → ι → R) : Prop :=
  ∀ k, x (k + 1) = relaxStep H c (idx k) (x k)

/-- Definitional expansion of `IsRelaxSeq`. -/
theorem isRelaxSeq_def [DecidableEq ι] [NonUnitalNonAssocSemiring R]
    (H : Matrix ι ι R) (c : ι → R) (idx : ℕ → ι) (x : ℕ → ι → R) :
    IsRelaxSeq H c idx x ↔ ∀ k, x (k + 1) = relaxStep H c (idx k) (x k) := Iff.rfl

/-- Weighted greedy pick rule on the original residual `r^k = b - A *ᵥ x^k`:
`β (idx k) * ‖r^k (idx k)‖ = max_j β j * ‖r^k j‖` at every step `k`. -/
@[expose] def IsWeightedResidualGreedy [Norm R] [NonUnitalNonAssocRing R] (A : Matrix ι ι R)
    (b : ι → R) (β : ι → ℝ) (idx : ℕ → ι) (x : ℕ → ι → R) : Prop :=
  ∀ k j, β j * ‖vecResidual A b (x k) j‖ ≤ β (idx k) * ‖vecResidual A b (x k) (idx k)‖

/-- Definitional expansion of `IsWeightedResidualGreedy`. -/
theorem isWeightedResidualGreedy_def [Norm R] [NonUnitalNonAssocRing R] (A : Matrix ι ι R)
    (b : ι → R) (β : ι → ℝ) (idx : ℕ → ι) (x : ℕ → ι → R) :
    IsWeightedResidualGreedy A b β idx x ↔
      ∀ k j, β j * ‖vecResidual A b (x k) j‖ ≤ β (idx k) * ‖vecResidual A b (x k) (idx k)‖ :=
  Iff.rfl

/-- Standard unweighted Gauss–Southwell pick rule `‖r^k (idx k)‖ = max_j ‖r^k j‖`. -/
@[expose] def IsStandardResidualGreedy [Norm R] [NonUnitalNonAssocRing R] (A : Matrix ι ι R)
    (b : ι → R) (idx : ℕ → ι) (x : ℕ → ι → R) : Prop :=
  IsWeightedResidualGreedy A b (fun _ ↦ 1) idx x

/-- Definitional expansion of `IsStandardResidualGreedy`. -/
theorem isStandardResidualGreedy_def [Norm R] [NonUnitalNonAssocRing R] (A : Matrix ι ι R)
    (b : ι → R) (idx : ℕ → ι) (x : ℕ → ι → R) :
    IsStandardResidualGreedy A b idx x ↔
      ∀ k j, ‖vecResidual A b (x k) j‖ ≤ ‖vecResidual A b (x k) (idx k)‖ := by
  simp [IsStandardResidualGreedy, isWeightedResidualGreedy_def]

/-- Weighted greedy pick rule on the preconditioned residual `r̂^k = c - (1 - H) *ᵥ x^k`:
`β (idx k) * ‖r̂^k (idx k)‖ = max_j β j * ‖r̂^k j‖` at every step `k`. -/
@[expose] def IsWeightedPrecondGreedy [DecidableEq ι] [Norm R] [Ring R] (H : Matrix ι ι R)
    (c : ι → R) (β : ι → ℝ) (idx : ℕ → ι) (x : ℕ → ι → R) : Prop :=
  ∀ k j, β j * ‖precondResidual H c (x k) j‖ ≤ β (idx k) * ‖precondResidual H c (x k) (idx k)‖

/-- Definitional expansion of `IsWeightedPrecondGreedy`. -/
theorem isWeightedPrecondGreedy_def [DecidableEq ι] [Norm R] [Ring R] (H : Matrix ι ι R)
    (c : ι → R) (β : ι → ℝ) (idx : ℕ → ι) (x : ℕ → ι → R) :
    IsWeightedPrecondGreedy H c β idx x ↔
      ∀ k j, β j * ‖precondResidual H c (x k) j‖ ≤
        β (idx k) * ‖precondResidual H c (x k) (idx k)‖ := Iff.rfl

variable [Nonempty ι]

/-- Canonical greedy index selector for `β_i * ‖vecResidual A b x i‖` on a nonempty index type. -/
@[expose] noncomputable def greedyResidualStep [Norm R] [NonUnitalNonAssocRing R]
    (A : Matrix ι ι R) (b : ι → R) (β : ι → ℝ) (x : ι → R) : ι :=
  Classical.choose
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ β i * ‖vecResidual A b x i‖))

/-- Definitional expansion of `greedyResidualStep`. -/
theorem greedyResidualStep_def [Norm R] [NonUnitalNonAssocRing R]
    (A : Matrix ι ι R) (b : ι → R) (β : ι → ℝ) (x : ι → R) :
    greedyResidualStep A b β x = Classical.choose
      (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ β i * ‖vecResidual A b x i‖)) := rfl

/-- Canonical greedy relaxation sequence using `greedyResidualStep`. -/
@[expose] noncomputable def greedyResidualSeq [DecidableEq ι] [Norm R] [Ring R] (A : Matrix ι ι R)
    (H : Matrix ι ι R) (b c : ι → R) (β : ι → ℝ) (x₀ : ι → R) : ℕ → ι → R
  | 0 => x₀
  | k + 1 =>
    relaxStep H c (greedyResidualStep A b β (greedyResidualSeq A H b c β x₀ k))
      (greedyResidualSeq A H b c β x₀ k)

@[simp, grind =]
theorem greedyResidualSeq_zero [DecidableEq ι] [Norm R] [Ring R] (A H : Matrix ι ι R)
    (b c : ι → R) (β : ι → ℝ) (x₀ : ι → R) : greedyResidualSeq A H b c β x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem greedyResidualSeq_succ [DecidableEq ι] [Norm R] [Ring R] (A H : Matrix ι ι R)
    (b c : ι → R) (β : ι → ℝ) (x₀ : ι → R) (k : ℕ) :
    greedyResidualSeq A H b c β x₀ (k + 1) =
      relaxStep H c (greedyResidualStep A b β (greedyResidualSeq A H b c β x₀ k))
        (greedyResidualSeq A H b c β x₀ k) := rfl

/-- Canonical greedy index selector for `β_i * ‖precondResidual H c x i‖`. -/
@[expose] noncomputable def greedyPrecondStep [DecidableEq ι] [Norm R] [Ring R] (H : Matrix ι ι R)
    (c : ι → R) (β : ι → ℝ) (x : ι → R) : ι :=
  Classical.choose
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ β i * ‖precondResidual H c x i‖))

/-- Definitional expansion of `greedyPrecondStep`. -/
theorem greedyPrecondStep_def [DecidableEq ι] [Norm R] [Ring R] (H : Matrix ι ι R)
    (c : ι → R) (β : ι → ℝ) (x : ι → R) :
    greedyPrecondStep H c β x = Classical.choose
      (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ β i * ‖precondResidual H c x i‖)) :=
  rfl

/-- Canonical greedy relaxation sequence using `greedyPrecondStep`. -/
@[expose] noncomputable def greedyPrecondSeq [DecidableEq ι] [Norm R] [Ring R] (H : Matrix ι ι R)
    (c : ι → R) (β : ι → ℝ) (x₀ : ι → R) : ℕ → ι → R
  | 0 => x₀
  | k + 1 =>
    relaxStep H c (greedyPrecondStep H c β (greedyPrecondSeq H c β x₀ k))
      (greedyPrecondSeq H c β x₀ k)

@[simp, grind =]
theorem greedyPrecondSeq_zero [DecidableEq ι] [Norm R] [Ring R] (H : Matrix ι ι R)
    (c : ι → R) (β : ι → ℝ) (x₀ : ι → R) : greedyPrecondSeq H c β x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem greedyPrecondSeq_succ [DecidableEq ι] [Norm R] [Ring R] (H : Matrix ι ι R)
    (c : ι → R) (β : ι → ℝ) (x₀ : ι → R) (k : ℕ) :
    greedyPrecondSeq H c β x₀ (k + 1) =
      relaxStep H c (greedyPrecondStep H c β (greedyPrecondSeq H c β x₀ k))
        (greedyPrecondSeq H c β x₀ k) := rfl

end GreedyRelaxation

/-! ### 4. Algorithm 3: Randomized relaxation stochastic setup -/

section RandomizedRelaxation

/-- Probability mass function on a finite type `ι` induced by nonnegative weights summing to `1`. -/
@[expose] noncomputable def probVecPMF {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) : PMF ι :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (p i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1, ENNReal.ofReal_one])

@[simp, grind =]
theorem probVecPMF_apply {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (i : ι) : probVecPMF p hp0 hp1 i = ENNReal.ofReal (p i) := rfl

theorem toReal_probVecPMF_apply {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (i : ι) : (probVecPMF p hp0 hp1 i).toReal = p i :=
  ENNReal.toReal_ofReal (hp0 i)

/-- Canonical i.i.d. sequence measure on `ℕ → ι` induced by a probability vector `p`. -/
@[expose] noncomputable def randChoiceMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) : Measure (ℕ → ι) :=
  Measure.infinitePi (fun _ : ℕ ↦ (probVecPMF p hp0 hp1).toMeasure)

/-- `randChoiceMeasure` is a probability measure. -/
instance isProbabilityMeasure_randChoiceMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    IsProbabilityMeasure (randChoiceMeasure p hp0 hp1) := by
  dsimp [randChoiceMeasure]; infer_instance

/-- Deterministic evaluation of `k` relaxation steps along a finite choice tuple `Fin k → ι`. -/
@[expose] def randRelaxEval {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (H : Matrix ι ι R) (c x₀ : ι → R) : ∀ k, (Fin k → ι) → (ι → R)
  | 0, _ => x₀
  | k + 1, v => relaxStep H c (v (Fin.last k)) (randRelaxEval H c x₀ k (v ∘ Fin.castSucc))

@[simp, grind =]
theorem randRelaxEval_zero {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (H : Matrix ι ι R) (c x₀ : ι → R) (v : Fin 0 → ι) :
    randRelaxEval H c x₀ 0 v = x₀ := rfl

@[simp, grind =]
theorem randRelaxEval_succ {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (H : Matrix ι ι R) (c x₀ : ι → R) (k : ℕ) (v : Fin (k + 1) → ι) :
    randRelaxEval H c x₀ (k + 1) v =
      relaxStep H c (v (Fin.last k)) (randRelaxEval H c x₀ k (v ∘ Fin.castSucc)) := rfl

/-- Randomized relaxation iterate `X_k(ω)` driven by coordinate choices `ξ : ℕ → Ω → ι`. -/
@[expose] def randRelaxIter {ι R Ω : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (H : Matrix ι ι R) (c : ι → R) (ξ : ℕ → Ω → ι) (x₀ : ι → R) : ℕ → Ω → ι → R
  | 0, _ => x₀
  | k + 1, ω => relaxStep H c (ξ k ω) (randRelaxIter H c ξ x₀ k ω)

@[simp, grind =]
theorem randRelaxIter_zero {ι R Ω : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (H : Matrix ι ι R) (c : ι → R) (ξ : ℕ → Ω → ι) (x₀ : ι → R) (ω : Ω) :
    randRelaxIter H c ξ x₀ 0 ω = x₀ := rfl

@[simp, grind =]
theorem randRelaxIter_succ {ι R Ω : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (H : Matrix ι ι R) (c : ι → R) (ξ : ℕ → Ω → ι) (x₀ : ι → R) (k : ℕ) (ω : Ω) :
    randRelaxIter H c ξ x₀ (k + 1) ω = relaxStep H c (ξ k ω) (randRelaxIter H c ξ x₀ k ω) := rfl

/-- Natural prefix sigma-algebra generated by the first `k` random choices `ξ 0, ..., ξ (k - 1)`.
-/
@[instance_reducible]
def relaxPrefixFiltration {ι Ω : Type*} [MeasurableSpace ι] (ξ : ℕ → Ω → ι) (k : ℕ) :
    MeasurableSpace Ω :=
  ⨆ j : Fin k, MeasurableSpace.comap (ξ j.1) inferInstance

/-- Definitional expansion of `relaxPrefixFiltration`. -/
theorem relaxPrefixFiltration_def {ι Ω : Type*} [MeasurableSpace ι] (ξ : ℕ → Ω → ι) (k : ℕ) :
    relaxPrefixFiltration ξ k = ⨆ j : Fin k, MeasurableSpace.comap (ξ j.1) inferInstance := by
  unfold relaxPrefixFiltration
  rfl

/-- The prefix sigma-algebra `relaxPrefixFiltration ξ k` is a sub-sigma-algebra of `mΩ`. -/
theorem relaxPrefixFiltration_le {ι Ω : Type*} [MeasurableSpace ι] {_mΩ : MeasurableSpace Ω}
    {ξ : ℕ → Ω → ι} (hξ : ∀ k, Measurable (ξ k)) (k : ℕ) :
    relaxPrefixFiltration ξ k ≤ _mΩ :=
  iSup_le fun j ↦ (hξ j.1).comap_le

end RandomizedRelaxation

/-! ### 5. Relaxed Jacobi splitting, diagonal scaling, Gauss–Southwell weights, and Kaczmarz -/

section SplittingScalingAndKaczmarz

/-- Preconditioner `M_ω = ω⁻¹ • D` of the relaxed Jacobi splitting. -/
@[expose] def relaxedJacobiM {ι K : Type*} [DecidableEq ι] [DivisionRing K]
    (A : Matrix ι ι K) (ω : K) : Matrix ι ι K :=
  ω⁻¹ • A.diagPart

theorem relaxedJacobiM_def {ι K : Type*} [DecidableEq ι] [DivisionRing K]
    (A : Matrix ι ι K) (ω : K) : relaxedJacobiM A ω = ω⁻¹ • A.diagPart := rfl

/-- Remainder `N_ω = (ω⁻¹ - 1) • D + B` of the relaxed Jacobi splitting `A = M_ω - N_ω`. -/
@[expose] def relaxedJacobiN {ι K : Type*} [DecidableEq ι] [Field K]
    (A : Matrix ι ι K) (ω : K) : Matrix ι ι K :=
  (ω⁻¹ - 1) • A.diagPart + A.jacobiOffDiag

theorem relaxedJacobiN_def {ι K : Type*} [DecidableEq ι] [Field K]
    (A : Matrix ι ι K) (ω : K) :
    relaxedJacobiN A ω = (ω⁻¹ - 1) • A.diagPart + A.jacobiOffDiag := rfl

/-- Relaxed Jacobi iteration matrix `H_ω = (1 - ω) • 1 + ω • A.jacobiIter`. -/
@[expose] def relaxedJacobiIter {ι K : Type*} [DecidableEq ι] [DivisionRing K]
    (A : Matrix ι ι K) (ω : K) : Matrix ι ι K :=
  (1 - ω) • (1 : Matrix ι ι K) + ω • A.jacobiIter

theorem relaxedJacobiIter_def {ι K : Type*} [DecidableEq ι] [DivisionRing K]
    (A : Matrix ι ι K) (ω : K) :
    relaxedJacobiIter A ω = (1 - ω) • (1 : Matrix ι ι K) + ω • A.jacobiIter := rfl

@[simp, grind =]
theorem relaxedJacobiIter_one {ι K : Type*} [DecidableEq ι] [DivisionRing K]
    (A : Matrix ι ι K) : relaxedJacobiIter A 1 = A.jacobiIter := by
  simp [relaxedJacobiIter_def]

/-- Induced normalized inverse-squared-weight probabilities
`π i = (β i ^ 2)⁻¹ / ∑ j, (β j ^ 2)⁻¹` for weighted Gauss–Southwell. -/
@[expose] noncomputable def hpdGSWProb {ι : Type*} [Fintype ι] (β : ι → ℝ) (i : ι) : ℝ :=
  (β i ^ 2)⁻¹ / ∑ j : ι, (β j ^ 2)⁻¹

theorem hpdGSWProb_def {ι : Type*} [Fintype ι] (β : ι → ℝ) (i : ι) :
    hpdGSWProb β i = (β i ^ 2)⁻¹ / ∑ j : ι, (β j ^ 2)⁻¹ := rfl

@[simp, grind =]
theorem hpdGSWProb_apply {ι : Type*} [Fintype ι] (β : ι → ℝ) (i : ι) :
    hpdGSWProb β i = (β i ^ 2)⁻¹ / ∑ j : ι, (β j ^ 2)⁻¹ := rfl

/-- Diagonal square root matrix `D^{1/2} = diag(√(Re(A_{ii})))`. -/
@[expose] noncomputable def diagSqrt {ι 𝕜 : Type*} [DecidableEq ι] [RCLike 𝕜]
    (A : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  diagonal fun i ↦ (Real.sqrt (RCLike.re (A i i)) : 𝕜)

theorem diagSqrt_def {ι 𝕜 : Type*} [DecidableEq ι] [RCLike 𝕜] (A : Matrix ι ι 𝕜) :
    diagSqrt A = diagonal fun i ↦ (Real.sqrt (RCLike.re (A i i)) : 𝕜) := rfl

@[simp, grind =]
theorem diagSqrt_apply_self {ι 𝕜 : Type*} [DecidableEq ι] [RCLike 𝕜] (A : Matrix ι ι 𝕜)
    (i : ι) : diagSqrt A i i = (Real.sqrt (RCLike.re (A i i)) : 𝕜) :=
  diagonal_apply_eq _ i

@[simp, grind =]
theorem diagSqrt_apply_ne {ι 𝕜 : Type*} [DecidableEq ι] [RCLike 𝕜] (A : Matrix ι ι 𝕜)
    {i j : ι} (hij : i ≠ j) : diagSqrt A i j = 0 :=
  diagonal_apply_ne _ hij

/-- Diagonal inverse square root matrix `D^{-1/2} = diag((√(Re(A_{ii})))⁻¹)`. -/
@[expose] noncomputable def diagInvSqrt {ι 𝕜 : Type*} [DecidableEq ι] [RCLike 𝕜]
    (A : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  diagonal fun i ↦ ((Real.sqrt (RCLike.re (A i i)))⁻¹ : 𝕜)

theorem diagInvSqrt_def {ι 𝕜 : Type*} [DecidableEq ι] [RCLike 𝕜] (A : Matrix ι ι 𝕜) :
    diagInvSqrt A = diagonal fun i ↦ ((Real.sqrt (RCLike.re (A i i)))⁻¹ : 𝕜) := rfl

@[simp, grind =]
theorem diagInvSqrt_apply_self {ι 𝕜 : Type*} [DecidableEq ι] [RCLike 𝕜] (A : Matrix ι ι 𝕜)
    (i : ι) : diagInvSqrt A i i = ((Real.sqrt (RCLike.re (A i i)))⁻¹ : 𝕜) :=
  diagonal_apply_eq _ i

@[simp, grind =]
theorem diagInvSqrt_apply_ne {ι 𝕜 : Type*} [DecidableEq ι] [RCLike 𝕜] (A : Matrix ι ι 𝕜)
    {i j : ι} (hij : i ≠ j) : diagInvSqrt A i j = 0 :=
  diagonal_apply_ne _ hij

/-- Single Kaczmarz row-projection step for `A *ᵥ x = b` at row `i` over `RCLike 𝕜`:
`x^{k+1} = x^k + ((b_i - a_i^* x^k) / ‖a_i^*‖_2^2) a_i`, where `a_i^* = A i` is the `i`-th row of
`A` and `a_i = star (A i)` is the corresponding conjugate-transpose column vector. -/
@[expose] def kaczmarzRelaxStep {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (A : Matrix ι ι 𝕜)
    (b : ι → 𝕜) (i : ι) (x : ι → 𝕜) : ι → 𝕜 :=
  x + ((b i - A i ⬝ᵥ x) / (A i ⬝ᵥ star (A i))) • star (A i)

theorem kaczmarzRelaxStep_def {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (A : Matrix ι ι 𝕜)
    (b : ι → 𝕜) (i : ι) (x : ι → 𝕜) :
    kaczmarzRelaxStep A b i x =
      x + ((b i - A i ⬝ᵥ x) / (A i ⬝ᵥ star (A i))) • star (A i) := rfl

/-- Over `ℝ`, `kaczmarzRelaxStep` coincides with `Matrix.kaczmarzStep (A i) (b i) x`. -/
theorem kaczmarzRelaxStep_real_eq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (i : ι) (x : ι → ℝ) :
    kaczmarzRelaxStep A b i x = Matrix.kaczmarzStep (A i) (b i) x := by
  ext j
  simp only [kaczmarzRelaxStep_def, Matrix.kaczmarzStep_def, star_trivial, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end SplittingScalingAndKaczmarz

end Papers.arxiv_2209_03757
