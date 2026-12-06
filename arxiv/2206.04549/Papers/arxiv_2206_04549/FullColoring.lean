module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Ashwin Sah, Mehtaab Sawhney,
   "Spencer's theorem in nearly input-sparsity time", arXiv:2206.04549 (v1),
   https://arxiv.org/abs/2206.04549. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04549.FullColoringStep

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Full Sign Coloring Theorem (`thm:full-coloring`)

This module completes Theorem 2.1 (`thm:full-coloring`) of `arXiv:2206.04549v1` on top of
`FullColoringStep.lean` under standard Lean axioms:

1. **Full coloring distribution & operation budget (`fullColoring`, `fullColoringAlg`,
   `instIsProbabilityMeasureFullColoring`, `fullColoringOps`, `fullColoringOps_le`)**: handles
   $n < N_{\mathrm{fc}}$, $m > n^2$, $m < n / (\log n)^2$ via `sparseColoring`, and
   $n / (\log n)^2 \le m \le n^2$ via `fullColoringLoop` + `fullColoringRound` in
   $\tilde{O}(\mathrm{nnz}(A) + n^2)$ operations (linking `fullColoringAlg.maxOps`).
2. **Main branch & all-dimension Theorem 2.1 (`fullColoring_prob_spec`, `fullColoring_spec`,
   `fullColoring_spec_with_ops`, `fullColoring_witnessMatrix_spec`)**: tracks `PhaseInv` over
   $O(\log \log n)$ phases, finishes $< n / (\log n)^2$ unfixed coordinates via independent
   Bernstein-bounded rounding, proves the $98/100$ and $1/2$ discrepancy guarantees, and
   instantiates the theorem on `witnessMatrix`.

## Main declarations

- `Papers.arxiv_2206_04549.fullColoring`, `Papers.arxiv_2206_04549.fullColoringAlg`:
  randomized full sign coloring distribution and `MeasRandAlg` wrapper.
- `Papers.arxiv_2206_04549.instIsProbabilityMeasureFullColoring`: Borel probability measure
  instance for `fullColoring A`.
- `Papers.arxiv_2206_04549.fullColoringOps`, `Papers.arxiv_2206_04549.fullColoringOps_le`,
  `Papers.arxiv_2206_04549.fullColoringAlg_maxOps_le`: worst-case
  $\tilde{O}(\mathrm{nnz}(A) + n^2)$ arithmetic operation budget.
- `Papers.arxiv_2206_04549.fullColoring_prob_spec`: $98/100$ high-probability full coloring
  bound for all $m, n \in \mathbb{N}$.
- `Papers.arxiv_2206_04549.fullColoring_spec`,
  `Papers.arxiv_2206_04549.fullColoring_spec_with_ops`: Theorem 2.1 (`thm:full-coloring`).
- `Papers.arxiv_2206_04549.fullColoring_witnessMatrix_spec`: concrete non-vacuity witness on
  `witnessMatrix`.

## Source correspondence

`arXiv:2206.04549v1` (`main.tex`), Section 2 and Appendix A:
Theorem 2.1 (`thm:full-coloring`, lines 233--235 and proof at lines 743--772).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2206_04549

/-! ### Section 1: Full Coloring Algorithm and Operation Budget -/

section FullColoringAlgorithm

/-- **Full sign coloring distribution for Theorem 2.1 (`thm:full-coloring`)**:
- When $n < N_{\mathrm{fc}}$, returns $\delta_{\mathbf{1}}$.
- When $m > n^2$, samples uniformly from $\{\pm 1\}^n$.
- When $m < n / (\log n)^2$, delegates to `sparseColoring A`.
- When $N_{\mathrm{fc}} \le n$ and $n / (\log n)^2 \le m \le n^2$, runs `fcMaxPhases n`
  boosted `partialColoring` phases from $v_0 = 0$ until $< n / (\log n)^2$ unfixed coordinates
  remain, then completes the coloring via independent rounding (`fullColoringRound`). -/
noncomputable def fullColoring {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Measure (Fin n → ℝ) :=
  if fcThreshold ≤ n then
    if n ^ 2 < m then
      (RandAlg.uniformSignVec n).dist.toMeasure
    else if (m : ℝ) < (n : ℝ) / (Real.log (n : ℝ)) ^ 2 then
      (sparseColoring A).dist.toMeasure
    else
      (fullColoringLoop A (fcMaxPhases n)).bind fullColoringRound
  else
    Measure.dirac (fun _ ↦ 1)

lemma fullColoring_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    fullColoring A =
      if fcThreshold ≤ n then
        if n ^ 2 < m then
          (RandAlg.uniformSignVec n).dist.toMeasure
        else if (m : ℝ) < (n : ℝ) / (Real.log (n : ℝ)) ^ 2 then
          (sparseColoring A).dist.toMeasure
        else
          (fullColoringLoop A (fcMaxPhases n)).bind fullColoringRound
      else
        Measure.dirac (fun _ ↦ 1) := by rfl

lemma hasCountableSupport_fullColoring {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    HasCountableSupport (fullColoring A) := by
  have := measurableSingletonClass_finReal n
  rw [fullColoring_def]
  split_ifs
  · exact .of_pmf _
  · exact .of_pmf _
  · exact (hasCountableSupport_fullColoringLoop A _).bind hasCountableSupport_fullColoringRound
  · exact .dirac _

/-- `fullColoring A` is always a Borel probability measure on $\mathrm{Fin}\,n \to \mathbb{R}$. -/
instance instIsProbabilityMeasureFullColoring {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsProbabilityMeasure (fullColoring A) := by
  have := measurableSingletonClass_finReal n
  rw [fullColoring_def]
  split_ifs
  · infer_instance
  · infer_instance
  · have := isProbabilityMeasure_fullColoringLoop A (fcMaxPhases n)
    exact MeasureTheory.isProbabilityMeasure_bind
      (HasCountableSupport.aemeasurable (hasCountableSupport_fullColoringLoop A _) _)
      (.of_forall fun v ↦ isProbabilityMeasure_fullColoringRound v)
  · infer_instance

/-- Worst-case arithmetic operation count budget for `fullColoring`. -/
noncomputable def fullColoringOps (m n nnz : ℕ) : ℕ :=
  if fcThreshold ≤ n then
    if n ^ 2 < m then
      2 * n
    else if (m : ℝ) < (n : ℝ) / (Real.log (n : ℝ)) ^ 2 then
      7 * nnz + 4 * n
    else
      fcMaxPhases n * fcBoostTrials n *
          ((10 ^ 20 + 10) * (nnz + n ^ 2 + 1) * (Nat.log2 (n + 2) + 2) ^ 28 +
            4 * nnz + 8 * n + 4) +
        (7 * nnz + 8 * n)
  else
    n + 1

/-- `MeasRandAlg` packaging `fullColoring A` with its verified operation budget. -/
noncomputable def fullColoringAlg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    MeasRandAlg (Fin n → ℝ) :=
  if fcThreshold ≤ n then
    if n ^ 2 < m then
      MeasRandAlg.ofRandAlg (RandAlg.uniformSignVec n)
    else if (m : ℝ) < (n : ℝ) / (Real.log (n : ℝ)) ^ 2 then
      MeasRandAlg.ofRandAlg (sparseColoring A)
    else
      (fullColoringLoopAlg A (fcMaxPhases n)).bind
        (fun v ↦ fullColoringRoundAlg v)
        (by
          have := measurableSingletonClass_finReal n
          rw [fullColoringLoopAlg_dist]
          exact (hasCountableSupport_fullColoringLoop A _).aemeasurable _)
  else
    MeasRandAlg.dirac (fun _ ↦ 1) (n + 1)

@[simp] lemma fullColoringAlg_dist {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (fullColoringAlg A).dist = fullColoring A := by
  rw [fullColoringAlg, fullColoring_def]
  split_ifs
  · rfl
  · rfl
  · simp [MeasRandAlg.bind_dist]
  · rfl

/-- Worst-case operation count of `fullColoringAlg A` is bounded by
`fullColoringOps m n (matrixNnz A)`. -/
theorem fullColoringAlg_maxOps_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (fullColoringAlg A).maxOps ≤ fullColoringOps m n (matrixNnz A) := by
  rw [fullColoringAlg, fullColoringOps]
  split_ifs
  · simp
  · simpa using sparseColoring_maxOps_le A
  · refine (MeasRandAlg.bind_maxOps_le _ _ _ (8 * n) fun v ↦
      fullColoringRoundAlg_maxOps_le v).trans ?_
    have hloop := fullColoringLoopAlg_maxOps_le A (fcMaxPhases n)
    exact Nat.add_le_add hloop (by omega)
  · simp

/-- Operation-count bound for `fullColoring`: $\tilde{O}(\mathrm{nnz}(A) + n^2)$ across all
dimensions $m, n \in \mathbb{N}$. -/
theorem fullColoringOps_le :
    ∃ K_fc : ℕ, ∀ m n nnz : ℕ,
      fullColoringOps m n nnz ≤
        K_fc * (nnz + n ^ 2 + 1) * (Nat.log2 (n + 2) + 2) ^ 30 := by
  let M : ℕ := Nat.ceil (4 * fcCpc) + 1
  let B_tr : ℕ := Nat.ceil (4 * fcCpc) + 20
  let K_fc : ℕ := (2 * M) * B_tr * (10 ^ 20 + 26) + 10
  refine ⟨K_fc, fun m n nnz ↦ ?_⟩
  let H : ℕ := Nat.log2 (n + 2) + 2
  have hH1 : 1 ≤ H := by dsimp [H]; omega
  have hH30 : 1 ≤ H ^ 30 := Nat.one_le_pow 30 H hH1
  have hn_le_n2 : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  by_cases hn : fcThreshold ≤ n
  · by_cases hm_hi : n ^ 2 < m
    · simp only [fullColoringOps, hn, hm_hi, ↓reduceIte]
      have h1 : 2 * n ≤ K_fc * (nnz + n ^ 2 + 1) := by
        have hK2 : 2 ≤ K_fc := by dsimp [K_fc]; omega
        nlinarith only [hn_le_n2, hK2]
      exact h1.trans (Nat.le_mul_of_pos_right _ hH30)
    · by_cases hm_lo : (m : ℝ) < (n : ℝ) / (Real.log (n : ℝ)) ^ 2
      · simp only [fullColoringOps, hn, hm_hi, hm_lo, ↓reduceIte]
        have h1 : 7 * nnz + 4 * n ≤ K_fc * (nnz + n ^ 2 + 1) := by
          have hK7 : 7 ≤ K_fc := by dsimp [K_fc]; omega
          nlinarith only [hn_le_n2, hK7]
        exact h1.trans (Nat.le_mul_of_pos_right _ hH30)
      · simp only [fullColoringOps, hn, hm_hi, hm_lo, ↓reduceIte]
        have hPh : fcMaxPhases n ≤ 2 * M * H := fcMaxPhases_le hn
        have hTr : fcBoostTrials n ≤ B_tr * H := by
          rw [fcBoostTrials_def]
          have h1 : 2 * Nat.log2 (n + 2) ≤ B_tr * Nat.log2 (n + 2) :=
            Nat.mul_le_mul_right _ (by dsimp [B_tr]; omega)
          have h2 : Nat.ceil (4 * fcCpc) + 20 ≤ 2 * B_tr := by dsimp [B_tr]; omega
          calc 2 * Nat.log2 (n + 2) + Nat.ceil (4 * fcCpc) + 20
              ≤ B_tr * Nat.log2 (n + 2) + 2 * B_tr := by omega
            _ = B_tr * H := by dsimp [H]; ring
        have hPc : (10 ^ 20 + 10) * (nnz + n ^ 2 + 1) * H ^ 28 + 4 * nnz + 8 * n + 4 ≤
            (10 ^ 20 + 26) * (nnz + n ^ 2 + 1) * H ^ 28 := by
          have hpow28 : 1 ≤ H ^ 28 := Nat.one_le_pow 28 H hH1
          have hlin : 4 * nnz + 8 * n + 4 ≤ 16 * (nnz + n ^ 2 + 1) := by
            nlinarith only [hn_le_n2]
          have hlin2 : 16 * (nnz + n ^ 2 + 1) ≤ 16 * (nnz + n ^ 2 + 1) * H ^ 28 :=
            Nat.le_mul_of_pos_right _ hpow28
          have hsum : (10 ^ 20 + 10) * (nnz + n ^ 2 + 1) * H ^ 28 +
              16 * (nnz + n ^ 2 + 1) * H ^ 28 =
              (10 ^ 20 + 26) * (nnz + n ^ 2 + 1) * H ^ 28 := by ring
          linarith only [hlin, hlin2, hsum]
        have hmain : fcMaxPhases n * fcBoostTrials n *
            ((10 ^ 20 + 10) * (nnz + n ^ 2 + 1) * H ^ 28 + 4 * nnz + 8 * n + 4) ≤
            (2 * M * B_tr * (10 ^ 20 + 26)) * (nnz + n ^ 2 + 1) * H ^ 30 := by
          calc fcMaxPhases n * fcBoostTrials n *
                ((10 ^ 20 + 10) * (nnz + n ^ 2 + 1) * H ^ 28 + 4 * nnz + 8 * n + 4)
              ≤ (2 * M * H) * (B_tr * H) *
                  ((10 ^ 20 + 26) * (nnz + n ^ 2 + 1) * H ^ 28) :=
                Nat.mul_le_mul (Nat.mul_le_mul hPh hTr) hPc
            _ = (2 * M * B_tr * (10 ^ 20 + 26)) * (nnz + n ^ 2 + 1) * (H * H * H ^ 28) := by
                ring
            _ = (2 * M * B_tr * (10 ^ 20 + 26)) * (nnz + n ^ 2 + 1) * H ^ 30 := by
                rw [show H * H * H ^ 28 = H ^ 30 by ring]
        have hrem : 7 * nnz + 8 * n ≤ 10 * (nnz + n ^ 2 + 1) * H ^ 30 := by
          have h1 : 7 * nnz + 8 * n ≤ 10 * (nnz + n ^ 2 + 1) := by nlinarith only [hn_le_n2]
          exact h1.trans (Nat.le_mul_of_pos_right _ hH30)
        calc fcMaxPhases n * fcBoostTrials n *
              ((10 ^ 20 + 10) * (nnz + n ^ 2 + 1) * H ^ 28 + 4 * nnz + 8 * n + 4) +
                (7 * nnz + 8 * n)
            ≤ (2 * M * B_tr * (10 ^ 20 + 26)) * (nnz + n ^ 2 + 1) * H ^ 30 +
                10 * (nnz + n ^ 2 + 1) * H ^ 30 := Nat.add_le_add hmain hrem
          _ = K_fc * (nnz + n ^ 2 + 1) * H ^ 30 := by dsimp [K_fc]; ring
  · simp only [fullColoringOps, hn, ↓reduceIte]
    have h1 : n + 1 ≤ K_fc * (nnz + n ^ 2 + 1) := by
      have hK1 : 1 ≤ K_fc := by dsimp [K_fc]; omega
      nlinarith only [hn_le_n2, hK1]
    exact h1.trans (Nat.le_mul_of_pos_right _ hH30)

end FullColoringAlgorithm

/-! ### Section 2: Main Branch and Theorem 2.1 (`thm:full-coloring`) -/

section FullColoringTheorem

private def PhaseInv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ℓ : ℕ) (v : Fin n → ℝ) : Prop :=
  (∀ j, |v j| ≤ 1) ∧
    vecLinfNorm (matVec A v) ≤ ∑ k ∈ Finset.range ℓ, fcPhaseBound m n k ∧
    (((unfixedCoords v).card : ℝ) < (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ∨
      ((unfixedCoords v).card : ℝ) ≤ fcShrink ^ ℓ * (n : ℝ))

private lemma measurableSet_phaseInv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ℓ : ℕ) :
    MeasurableSet {v : Fin n → ℝ | PhaseInv A ℓ v} := by
  have h1 : MeasurableSet {v : Fin n → ℝ | ∀ j, |v j| ≤ 1} := by
    rw [show {v : Fin n → ℝ | ∀ j, |v j| ≤ 1} = ⋂ j : Fin n, {v | |v j| ≤ 1} by ext; simp]
    exact MeasurableSet.iInter fun j ↦
      (isClosed_le (continuous_abs.comp (continuous_apply j)) continuous_const).measurableSet
  let B : ℝ := ∑ k ∈ Finset.range ℓ, fcPhaseBound m n k
  have hB : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ fcPhaseBound_nonneg m n k
  have h2 : MeasurableSet {v : Fin n → ℝ | vecLinfNorm (matVec A v) ≤ B} := by
    rw [show {v : Fin n → ℝ | vecLinfNorm (matVec A v) ≤ B} =
        ⋂ i : Fin m, {v : Fin n → ℝ | |matVec A v i| ≤ B} by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_iInter, vecLinfNorm_le_iff _ hB]]
    refine MeasurableSet.iInter fun i ↦ ?_
    have hcont : Continuous fun v : Fin n → ℝ ↦ |matVec A v i| := by
      simp only [matVec_apply]; fun_prop
    exact (isClosed_le hcont continuous_const).measurableSet
  have hcard_meas : Measurable fun v : Fin n → ℝ ↦ ((unfixedCoords v).card : ℝ) := by
    have heq : (fun v : Fin n → ℝ ↦ ((unfixedCoords v).card : ℝ)) =
        fun v : Fin n → ℝ ↦ ∑ j : Fin n, if v j ≠ 1 ∧ v j ≠ -1 then (1 : ℝ) else 0 := by
      ext v
      simp only [unfixedCoords_def, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [heq]
    refine Finset.measurable_sum _ fun j _ ↦ Measurable.ite ?_ measurable_const measurable_const
    exact ((measurable_pi_apply j) (measurableSet_singleton 1)).compl.inter
      ((measurable_pi_apply j) (measurableSet_singleton (-1))).compl
  have h3 : MeasurableSet {v : Fin n → ℝ |
      ((unfixedCoords v).card : ℝ) < (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ∨
        ((unfixedCoords v).card : ℝ) ≤ fcShrink ^ ℓ * (n : ℝ)} :=
    (hcard_meas measurableSet_Iio).union (hcard_meas measurableSet_Iic)
  rw [show {v : Fin n → ℝ | PhaseInv A ℓ v} =
      ({v : Fin n → ℝ | ∀ j, |v j| ≤ 1} ∩ {v : Fin n → ℝ | vecLinfNorm (matVec A v) ≤ B}) ∩
        {v : Fin n → ℝ | ((unfixedCoords v).card : ℝ) < (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ∨
          ((unfixedCoords v).card : ℝ) ≤ fcShrink ^ ℓ * (n : ℝ)} by
    ext v; simp [PhaseInv, B, and_assoc]]
  exact (h1.inter h2).inter h3

/-- Measurability of the full-coloring target event set. -/
theorem measurableSet_fullColoringTarget {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (C_fc : ℝ) (hC : 0 ≤ C_fc) :
    MeasurableSet
      {v : Fin n → ℝ | Discrepancy.IsSignVector v ∧
        vecLinfNorm (matVec A v) ≤ C_fc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} := by
  have h1 : MeasurableSet {v : Fin n → ℝ | Discrepancy.IsSignVector v} := by
    rw [show {v : Fin n → ℝ | Discrepancy.IsSignVector v} =
        ⋂ j : Fin n, {v : Fin n → ℝ | v j = 1 ∨ v j = -1} by
      ext v; simp [Discrepancy.isSignVector_iff]]
    refine MeasurableSet.iInter fun j ↦ ?_
    exact ((measurable_pi_apply j) (measurableSet_singleton 1)).union
      ((measurable_pi_apply j) (measurableSet_singleton (-1)))
  have hlog : 0 ≤ Real.log ((m : ℝ) / (n : ℝ) + 2) := by
    refine Real.log_nonneg ?_; linarith only [show (0 : ℝ) ≤ (m : ℝ) / (n : ℝ) by positivity]
  let B : ℝ := C_fc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))
  have hB : 0 ≤ B := by positivity
  have h2 : MeasurableSet {v : Fin n → ℝ | vecLinfNorm (matVec A v) ≤ B} := by
    rw [show {v : Fin n → ℝ | vecLinfNorm (matVec A v) ≤ B} =
        ⋂ i : Fin m, {v : Fin n → ℝ | |matVec A v i| ≤ B} by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_iInter, vecLinfNorm_le_iff _ hB]]
    refine MeasurableSet.iInter fun i ↦ ?_
    have hcont : Continuous fun v : Fin n → ℝ ↦ |matVec A v i| := by
      simp only [matVec_apply]; fun_prop
    exact (isClosed_le hcont continuous_const).measurableSet
  rw [show {v : Fin n → ℝ | Discrepancy.IsSignVector v ∧ vecLinfNorm (matVec A v) ≤ B} =
      {v | Discrepancy.IsSignVector v} ∩ {v | vecLinfNorm (matVec A v) ≤ B} by ext; simp]
  exact h1.inter h2

private lemma fullColoring_main_branch {m n : ℕ} (hn : fcThreshold ≤ n)
    (hm_hi : ¬ n ^ 2 < m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : maxEntryNorm A ≤ 1)
    {C_fc : ℝ} (hC_fc : 24 * fcCpc ^ 2 + 20 ≤ C_fc) :
    (98 / 100 : ℝ) ≤ ((fullColoringLoop A (fcMaxPhases n)).bind fullColoringRound).real
      {v : Fin n → ℝ | Discrepancy.IsSignVector v ∧
        vecLinfNorm (matVec A v) ≤ C_fc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} := by
  have := measurableSingletonClass_finReal n
  obtain ⟨_, hn100, hlog100, hlogsq, htail16⟩ := fcThreshold_properties hn
  have hm : m ≤ n ^ 2 := not_lt.mp hm_hi
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog100]
  have hC_pos : 0 < C_fc := by
    have := fcCpc_ge
    nlinarith only [this, hC_fc]
  let p_step : ℝ := (1 / 2 : ℝ) ^ fcBoostTrials n
  have hp_nn : 0 ≤ p_step := by positivity
  have hstep_prob : ∀ ℓ : ℕ, ∀ v : Fin n → ℝ, PhaseInv A ℓ v →
      1 - p_step ≤ (fullColoringStep A v).real {w | PhaseInv A (ℓ + 1) w} := by
    intro ℓ v ⟨hv_box, hv_disc, hv_card⟩
    let G := unfixedCoords v
    by_cases hG : (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ (G.card : ℝ)
    · have h_go : (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ (G.card : ℝ) ∧ ∀ j, |v j| ≤ 1 :=
        ⟨hG, hv_box⟩
      have hG_shrink : (G.card : ℝ) ≤ fcShrink ^ ℓ * (n : ℝ) := by
        rcases hv_card with hlt | hle
        · exact absurd hG (not_le_of_gt hlt)
        · exact hle
      have hG_pos_r : (0 : ℝ) < (G.card : ℝ) := lt_of_lt_of_le (by positivity) hG
      have hG_pos : 1 ≤ G.card := by
        have : 0 < G.card := Nat.cast_pos.mp hG_pos_r
        omega
      have hG_le_n : G.card ≤ n := (Finset.card_le_univ G).trans_eq (Fintype.card_fin n)
      let A_G := colRestrict A G
      let Λ_G : Matrix (Fin G.card) (Fin G.card) ℝ :=
        Matrix.diagonal fun k ↦ 1 - |v (G.orderEmbOfFin rfl k)|
      let P_good : (Fin G.card → ℝ) → Prop := fun v' ↦
        (∀ k, |v' k| ≤ 1) ∧
        (G.card : ℝ) / fcCpc ≤
          ((Finset.univ.filter fun k : Fin G.card ↦ v' k = 1 ∨ v' k = -1).card : ℝ) ∧
        vecLinfNorm (matVec (A_G * Λ_G) v') ≤
          fcCpc * √((G.card : ℝ) * Real.log ((m : ℝ) / (G.card : ℝ) + 2))
      have hΛd : Λ_G.IsDiag := Matrix.isDiag_diagonal _
      have hΛn : maxEntryNorm Λ_G ≤ 1 := by
        rw [maxEntryNorm_le_iff _ zero_le_one]
        intro i k
        by_cases hik : i = k
        · subst hik; dsimp [Λ_G]; rw [Matrix.diagonal_apply_eq]
          have h1 := hv_box (G.orderEmbOfFin rfl i)
          rw [abs_of_nonneg (sub_nonneg.mpr h1)]
          linarith only [abs_nonneg (v (G.orderEmbOfFin rfl i))]
        · dsimp [Λ_G]; rw [Matrix.diagonal_apply_ne _ hik, abs_zero]; norm_num
      have hAn : maxEntryNorm A_G ≤ 1 := (maxEntryNorm_colRestrict_le A G).trans hA
      have hpartial := fcPartial_spec A_G Λ_G hΛd hΛn hAn
      have hP_meas : MeasurableSet {v' : Fin G.card → ℝ | P_good v'} :=
        measurableSet_partialColoringTarget (A_G * Λ_G) fcCpc fcCpc_pos.le
      have hboost_ge : 1 - p_step ≤
          (boostTrial (partialColoring A_G Λ_G) P_good (fcBoostTrials n)).real
            {v' | P_good v'} :=
        prob_boostTrial_ge (partialColoring A_G Λ_G) (.partialColoring A_G Λ_G) P_good hP_meas
          (by norm_num) (by linarith only [hpartial]) (fcBoostTrials n)
      have := isProbabilityMeasure_boostTrial (partialColoring A_G Λ_G)
        (.partialColoring A_G Λ_G) P_good (fcBoostTrials n)
      have hboost_cs : HasCountableSupport
          (boostTrial (partialColoring A_G Λ_G) P_good (fcBoostTrials n)) :=
        hasCountableSupport_boostTrial _ (.partialColoring A_G Λ_G) P_good (fcBoostTrials n)
      have hphase_meas := measurableSet_phaseInv A (ℓ + 1)
      have hstep_eq : fullColoringStep A v =
          (boostTrial (partialColoring A_G Λ_G) P_good (fcBoostTrials n)).bind
            fun v' ↦ Measure.dirac (updatePartialColoring v v') :=
        fullColoringStep_pos A v h_go
      rw [hstep_eq]
      have := measurableSingletonClass_finReal G.card
      rw [MeasureTheory.Measure.bind_apply_real (hboost_cs.aemeasurable _) hphase_meas
        (.of_forall fun _ ↦ measure_ne_top _ _)]
      have hint_ind : Integrable
          ({v' | P_good v'}.indicator fun _ : Fin G.card → ℝ ↦ (1 : ℝ))
          (boostTrial (partialColoring A_G Λ_G) P_good (fcBoostTrials n)) :=
        (integrable_const (1 : ℝ)).indicator hP_meas
      have hint_dir : Integrable
          (fun v' ↦ (Measure.dirac (updatePartialColoring v v')).real
            {w | PhaseInv A (ℓ + 1) w})
          (boostTrial (partialColoring A_G Λ_G) P_good (fcBoostTrials n)) := by
        refine Integrable.of_bound (hboost_cs.aemeasurable _).aestronglyMeasurable 1
          (.of_forall fun _ ↦ ?_)
        rw [Real.norm_of_nonneg MeasureTheory.measureReal_nonneg]
        exact MeasureTheory.measureReal_le_one
      have hpt : {v' | P_good v'}.indicator (fun _ ↦ (1 : ℝ)) ≤
          fun v' ↦ (Measure.dirac (updatePartialColoring v v')).real
            {w | PhaseInv A (ℓ + 1) w} := fun v' ↦ by
        by_cases hv' : P_good v'
        · rw [Set.indicator_of_mem hv']
          rcases hv' with ⟨hv'_box, hv'_card, hv'_disc⟩
          obtain ⟨hw_box, hw_card, hw_disc⟩ :=
            updatePartialColoring_spec A hv_box hv'_box hv'_card hv'_disc
          have hbd_le : fcCpc * √((G.card : ℝ) * Real.log ((m : ℝ) / (G.card : ℝ) + 2)) ≤
              fcPhaseBound m n ℓ := fcCpc_sqrt_phase_le hG_pos hG_le_n hG_shrink
          have hmv_le : vecLinfNorm (matVec A (updatePartialColoring v v')) ≤
              ∑ k ∈ Finset.range (ℓ + 1), fcPhaseBound m n k := by
            have hadd_eq : matVec A (updatePartialColoring v v') =
                matVec A v + (matVec A (updatePartialColoring v v') - matVec A v) := by ring
            have htri : vecLinfNorm (matVec A (updatePartialColoring v v')) ≤
                vecLinfNorm (matVec A v) +
                  vecLinfNorm (matVec A (updatePartialColoring v v') - matVec A v) := by
              conv_lhs => rw [hadd_eq]
              exact vecLinfNorm_add_le _ _
            rw [Finset.sum_range_succ]
            linarith only [htri, hv_disc, hw_disc, hbd_le]
          have hcard_le : ((unfixedCoords (updatePartialColoring v v')).card : ℝ) ≤
              fcShrink ^ (ℓ + 1) * (n : ℝ) := by
            have hsh0 : 0 ≤ fcShrink := by linarith only [fcShrink_bounds.1]
            calc ((unfixedCoords (updatePartialColoring v v')).card : ℝ)
                ≤ fcShrink * (G.card : ℝ) := hw_card
              _ ≤ fcShrink * (fcShrink ^ ℓ * (n : ℝ)) :=
                  mul_le_mul_of_nonneg_left hG_shrink hsh0
              _ = fcShrink ^ (ℓ + 1) * (n : ℝ) := by rw [pow_succ']; ring
          have hmem : updatePartialColoring v v' ∈ {w | PhaseInv A (ℓ + 1) w} :=
            ⟨hw_box, hmv_le, Or.inr hcard_le⟩
          dsimp only
          rw [measureReal_def, Measure.dirac_apply' _ hphase_meas, Set.indicator_of_mem hmem,
            Pi.one_apply, ENNReal.toReal_one]
        · rw [Set.indicator_of_notMem hv']; exact MeasureTheory.measureReal_nonneg
      have hmono := integral_mono hint_ind hint_dir hpt
      rw [integral_indicator hP_meas, setIntegral_const, smul_eq_mul, mul_one] at hmono
      exact hboost_ge.trans hmono
    · have hnot : ¬ ((n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ (G.card : ℝ) ∧ ∀ j, |v j| ≤ 1) :=
        fun h ↦ hG h.1
      rw [fullColoringStep_neg A v hnot]
      have hmv_le : vecLinfNorm (matVec A v) ≤ ∑ k ∈ Finset.range (ℓ + 1), fcPhaseBound m n k := by
        rw [Finset.sum_range_succ]
        linarith only [hv_disc, fcPhaseBound_nonneg m n ℓ]
      have hmem : v ∈ {w | PhaseInv A (ℓ + 1) w} :=
        ⟨hv_box, hmv_le, Or.inl (lt_of_not_ge hG)⟩
      rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_phaseInv A (ℓ + 1)),
        Set.indicator_of_mem hmem, Pi.one_apply, ENNReal.toReal_one]
      linarith only [hp_nn]
  have hloop_prob : ∀ ℓ : ℕ, 1 - (ℓ : ℝ) * p_step ≤
      (fullColoringLoop A ℓ).real {v | PhaseInv A ℓ v} := by
    intro ℓ; induction ℓ with
    | zero =>
      rw [fullColoringLoop_zero, Nat.cast_zero, zero_mul, sub_zero]
      have hmem0 : (0 : Fin n → ℝ) ∈ {v : Fin n → ℝ | PhaseInv A 0 v} := by
        refine ⟨fun _ ↦ by simp, ?_, Or.inr ?_⟩
        · rw [matVec_zero_vec, vecLinfNorm_zero, Finset.range_zero, Finset.sum_empty]
        · rw [pow_zero, one_mul]
          exact_mod_cast (Finset.card_le_univ (unfixedCoords (0 : Fin n → ℝ))).trans_eq
            (Fintype.card_fin n)
      rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_phaseInv A 0),
        Set.indicator_of_mem hmem0, Pi.one_apply, ENNReal.toReal_one]
    | succ ℓ ih =>
      have := isProbabilityMeasure_fullColoringLoop A ℓ
      have hbind := measureReal_bind_ge_one_sub (fullColoringLoop A ℓ)
        (hasCountableSupport_fullColoringLoop A ℓ) (fullColoringStep A)
        (isProbabilityMeasure_fullColoringStep A) (PhaseInv A ℓ) (PhaseInv A (ℓ + 1))
        (measurableSet_phaseInv A ℓ) (measurableSet_phaseInv A (ℓ + 1))
        (mul_nonneg (Nat.cast_nonneg ℓ) hp_nn) hp_nn ih (hstep_prob ℓ)
      rw [fullColoringLoop_succ]
      refine le_trans ?_ hbind
      push_cast; linarith only
  have hloop_main : 1 - (1 / 100 : ℝ) ≤
      (fullColoringLoop A (fcMaxPhases n)).real {v | PhaseInv A (fcMaxPhases n) v} := by
    have hunion := fc_boost_union_le hn
    linarith only [hloop_prob (fcMaxPhases n), hunion]
  have htarget_meas := measurableSet_fullColoringTarget A C_fc hC_pos.le
  have hround_prob : ∀ v : Fin n → ℝ, PhaseInv A (fcMaxPhases n) v →
      1 - (1 / 100 : ℝ) ≤ (fullColoringRound v).real
        {w : Fin n → ℝ | Discrepancy.IsSignVector w ∧
          vecLinfNorm (matVec A w) ≤ C_fc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} := by
    intro v ⟨hv_box, hv_disc, hv_card⟩
    let G := unfixedCoords v
    have hG_lt : (G.card : ℝ) < (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
      rcases hv_card with hlt | hle
      · exact hlt
      · exact hle.trans_lt (fcShrink_pow_lt hn)
    let v_G : Fin G.card → ℝ := fun k ↦ v (G.orderEmbOfFin rfl k)
    let extend : (Fin G.card → ℝ) → Fin n → ℝ := fun u j ↦
      if hj : j ∈ G then u ((G.orderIsoOfFin rfl).symm ⟨j, hj⟩) else v j
    have hvG_box : ∀ k, |v_G k| ≤ 1 := fun k ↦ hv_box _
    let t_r : ℝ := 10 * √(n : ℝ)
    have htr_nn : 0 ≤ t_r := by positivity
    have hpos_r : 0 < 2 * (G.card : ℝ) * 1 + 2 * t_r / 3 := by positivity
    have hA_G : ∀ (i : Fin m) (k : Fin G.card), |colRestrict A G i k| ≤ 1 := fun i k ↦
      (abs_apply_le_maxEntryNorm (colRestrict A G) i k).trans
        ((maxEntryNorm_colRestrict_le A G).trans hA)
    have hbern := prob_indepRoundSignVec_matVec_sub_gt_le v_G hvG_box Finset.univ
      zero_le_one le_rfl (fun k _ ↦ by linarith only [abs_nonneg (v_G k)])
      (colRestrict A G) hA_G htr_nn hpos_r
    have htail_le : 2 * (m : ℝ) *
        Real.exp (-t_r ^ 2 / (2 * (2 * (G.card : ℝ) * 1 + 2 * t_r / 3))) ≤ 1 / 100 := by
      have hm_le_r : (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hm
      have hden_le : 2 * (2 * (G.card : ℝ) * 1 + 2 * t_r / 3) ≤
          10 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
        have hsqrt_le : √(n : ℝ) ≤ (n : ℝ) / (100 * (Real.log (n : ℝ)) ^ 2) := by
          have h1 : √(n : ℝ) * (100 * (Real.log (n : ℝ)) ^ 2) ≤ √(n : ℝ) * √(n : ℝ) :=
            mul_le_mul_of_nonneg_left hlogsq (Real.sqrt_nonneg _)
          rw [Real.mul_self_sqrt hn_pos.le] at h1
          exact (le_div_iff₀ (by positivity)).mpr h1
        have htr_le : 2 * t_r / 3 ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
          have h1 : (20 : ℝ) / 3 * (√(n : ℝ)) ≤
              (20 / 3) * ((n : ℝ) / (100 * (Real.log (n : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
          have h2 : (20 / 3) * ((n : ℝ) / (100 * (Real.log (n : ℝ)) ^ 2)) =
              (1 / 15 : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by ring
          have h3 : (1 / 15 : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤
              (n : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
            mul_le_of_le_one_left (by positivity) (by norm_num)
          have htr_eq : 2 * t_r / 3 = (20 : ℝ) / 3 * √(n : ℝ) := by dsimp [t_r]; ring
          linarith only [h1, h2, h3, htr_eq]
        linarith only [hG_lt, htr_le, show 10 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 =
          2 * (2 * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) + (n : ℝ) / (Real.log (n : ℝ)) ^ 2) +
            4 * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) by ring,
          show (0 : ℝ) ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 2 by positivity]
      have hexp_le : -t_r ^ 2 / (2 * (2 * (G.card : ℝ) * 1 + 2 * t_r / 3)) ≤
          -(16 * Real.log (n : ℝ)) := by
        have hden_pos : 0 < 2 * (2 * (G.card : ℝ) * 1 + 2 * t_r / 3) := by linarith only [hpos_r]
        have htr2 : t_r ^ 2 = 100 * (n : ℝ) := by
          dsimp [t_r]; rw [mul_pow, Real.sq_sqrt hn_pos.le]; norm_num
        rw [show -t_r ^ 2 / (2 * (2 * (G.card : ℝ) * 1 + 2 * t_r / 3)) =
            -(t_r ^ 2 / (2 * (2 * (G.card : ℝ) * 1 + 2 * t_r / 3))) by ring,
          neg_le_neg_iff, le_div_iff₀ hden_pos]
        have h1 : 16 * Real.log (n : ℝ) * (2 * (2 * (G.card : ℝ) * 1 + 2 * t_r / 3)) ≤
            16 * Real.log (n : ℝ) * (10 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
        have h2 : 16 * Real.log (n : ℝ) * (10 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) =
            (160 / Real.log (n : ℝ)) * (n : ℝ) := by
          field_simp [hlog_pos.ne']; ring
        have h3 : 160 / Real.log (n : ℝ) ≤ 100 := by
          rw [div_le_iff₀ hlog_pos]; linarith only [hlog100]
        have h4 : (160 / Real.log (n : ℝ)) * (n : ℝ) ≤ 100 * (n : ℝ) :=
          mul_le_mul_of_nonneg_right h3 hn_pos.le
        linarith only [htr2, h1, h2, h4]
      calc 2 * (m : ℝ) * Real.exp (-t_r ^ 2 / (2 * (2 * (G.card : ℝ) * 1 + 2 * t_r / 3)))
          ≤ 2 * (n : ℝ) ^ 2 * Real.exp (-(16 : ℝ) * Real.log (n : ℝ)) :=
            mul_le_mul (by linarith only [hm_le_r])
              (Real.exp_le_exp.mpr (hexp_le.trans_eq (by ring)))
              (Real.exp_pos _).le (by positivity)
        _ ≤ 1 / 100 := htail16
    have hlog_mn_ge : (1 / 2 : ℝ) < Real.log ((m : ℝ) / (n : ℝ) + 2) := by
      have h12 : (1 / 2 : ℝ) < Real.log 2 := by
        have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
            rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
          nlinarith only [Real.exp_pos (1 / 2 : ℝ), hsq]
        exact (Real.lt_log_iff_exp_lt zero_lt_two).mpr hexp
      exact h12.trans_le (Real.log_le_log zero_lt_two
        (by linarith only [show (0 : ℝ) ≤ (m : ℝ) / (n : ℝ) by positivity]))
    have h10_sqrt : t_r ≤ 20 * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
      have h1 : (1 / 2 : ℝ) ≤ √(Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_le_sqrt (by linarith only [hlog_mn_ge])
      have h2 : √(n : ℝ) ≤ 2 * (√(n : ℝ) * √(Real.log ((m : ℝ) / (n : ℝ) + 2))) := by
        nlinarith only [h1, Real.sqrt_nonneg (n : ℝ)]
      rw [Real.sqrt_mul hn_pos.le]
      dsimp [t_r]; linarith only [h2]
    have hsum_bd := sum_fcPhaseBound_le m n (fcMaxPhases n)
    rw [fullColoringRound_def, measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
      htarget_meas]
    change 1 - (1 / 100 : ℝ) ≤
      ((RandAlg.indepRoundSignVec v_G Finset.univ).map extend (4 * n)).prob
        (fun w ↦ Discrepancy.IsSignVector w ∧
          vecLinfNorm (matVec A w) ≤ C_fc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)))
    rw [RandAlg.prob_map]
    have hsub : (RandAlg.indepRoundSignVec v_G Finset.univ).prob (fun u ↦
        (∀ k : Fin G.card, u k = 1 ∨ u k = -1) ∧
        ¬ ∃ i : Fin m,
          t_r ≤ |matVec (colRestrict A G) u i - matVec (colRestrict A G) v_G i|) ≤
        (RandAlg.indepRoundSignVec v_G Finset.univ).prob (fun u ↦
          Discrepancy.IsSignVector (extend u) ∧
          vecLinfNorm (matVec A (extend u)) ≤
            C_fc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))) := by
      refine (RandAlg.indepRoundSignVec v_G Finset.univ).prob_mono fun u ⟨hu_sign, hu_mat⟩ ↦ ?_
      push Not at hu_mat
      refine ⟨fun j ↦ ?_, ?_⟩
      · by_cases hj : j ∈ G
        · simp only [extend, hj, ↓reduceDIte]; exact hu_sign _
        · simp only [extend, hj, ↓reduceDIte]; exact (notMem_unfixedCoords_iff v j).mp hj
      · have hmv_diff : ∀ i : Fin m, matVec A (extend u) i - matVec A v i =
            matVec (colRestrict A G) u i - matVec (colRestrict A G) v_G i := fun i ↦ by
          rw [matVec_apply, matVec_apply, matVec_apply, matVec_apply, ← Finset.sum_sub_distrib,
            ← Finset.sum_sub_distrib]
          have hterm : ∑ j : Fin n, (A i j * extend u j - A i j * v j) =
              ∑ j ∈ G, A i j * (extend u j - v j) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j ∈ G)]
            have hz : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ∉ G),
                (A i j * extend u j - A i j * v j)) = 0 :=
              Finset.sum_eq_zero fun j hj ↦ by
                have hjG : j ∉ G := (Finset.mem_filter.mp hj).2
                simp only [extend, hjG, ↓reduceDIte, sub_self]
            rw [hz, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hterm, ← Finset.sum_coe_sort G,
            ← Equiv.sum_comp (G.orderIsoOfFin rfl).toEquiv
              (fun x : G ↦ A i x.1 * (extend u x.1 - v x.1))]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hcoe : (G.orderIsoOfFin rfl k : Fin n) = G.orderEmbOfFin rfl k :=
            G.coe_orderIsoOfFin_apply rfl k
          have hk_mem : G.orderEmbOfFin rfl k ∈ G := G.orderEmbOfFin_mem rfl k
          have hext : extend u (G.orderEmbOfFin rfl k) = u k := by
            simp only [extend, hk_mem, ↓reduceDIte]
            have hsub : (⟨G.orderEmbOfFin rfl k, hk_mem⟩ : G) = G.orderIsoOfFin rfl k :=
              Subtype.ext hcoe.symm
            rw [hsub, OrderIso.symm_apply_apply]
          simp only [RelIso.coe_fn_toEquiv, hcoe, hext, colRestrict_apply, v_G]
          ring
        have hdiff_le : vecLinfNorm (matVec A (extend u) - matVec A v) ≤ t_r := by
          rw [vecLinfNorm_le_iff _ htr_nn]
          intro i; rw [Pi.sub_apply, hmv_diff i]; exact (hu_mat i).le
        have hadd : matVec A (extend u) = matVec A v + (matVec A (extend u) - matVec A v) := by
          ring
        have htri : vecLinfNorm (matVec A (extend u)) ≤
            vecLinfNorm (matVec A v) + vecLinfNorm (matVec A (extend u) - matVec A v) := by
          conv_lhs => rw [hadd]
          exact vecLinfNorm_add_le _ _
        have hC_rad : (24 * fcCpc ^ 2 + 20) * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) ≤
            C_fc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_right hC_fc (Real.sqrt_nonneg _)
        linarith only [htri, hv_disc, hsum_bd, hdiff_le, h10_sqrt, hC_rad]
    refine le_trans ?_ hsub
    have hbad : (RandAlg.indepRoundSignVec v_G Finset.univ).prob (fun u ↦
        ¬ ((∀ k : Fin G.card, u k = 1 ∨ u k = -1) ∧
          ¬ ∃ i : Fin m,
            t_r ≤ |matVec (colRestrict A G) u i - matVec (colRestrict A G) v_G i|)) ≤
        (RandAlg.indepRoundSignVec v_G Finset.univ).prob (fun u ↦
          ¬ ∀ k : Fin G.card, u k = 1 ∨ u k = -1) +
        (RandAlg.indepRoundSignVec v_G Finset.univ).prob (fun u ↦
          ∃ i : Fin m,
            t_r ≤ |matVec (colRestrict A G) u i - matVec (colRestrict A G) v_G i|) := by
      calc _ ≤ (RandAlg.indepRoundSignVec v_G Finset.univ).prob (fun u ↦
              (¬ ∀ k : Fin G.card, u k = 1 ∨ u k = -1) ∨
              ∃ i : Fin m,
                t_r ≤ |matVec (colRestrict A G) u i - matVec (colRestrict A G) v_G i|) :=
            (RandAlg.indepRoundSignVec v_G Finset.univ).prob_mono fun _ h ↦ by tauto
        _ ≤ _ + _ := (RandAlg.indepRoundSignVec v_G Finset.univ).prob_union_le _ _
    have hround_all : (RandAlg.indepRoundSignVec v_G Finset.univ).prob
        (fun u ↦ ¬ ∀ k : Fin G.card, u k = 1 ∨ u k = -1) = 0 := by
      have h1 : (RandAlg.indepRoundSignVec v_G Finset.univ).prob
          (fun u ↦ ∀ k : Fin G.card, u k = 1 ∨ u k = -1) = 1 := by
        refine le_antisymm ((RandAlg.indepRoundSignVec v_G Finset.univ).prob_le_one _) ?_
        calc (1 : ℝ) = (RandAlg.indepRoundSignVec v_G Finset.univ).prob
              (fun u ↦ (∀ k ∈ Finset.univ, u k = 1 ∨ u k = -1) ∧
                (∀ k ∉ Finset.univ, u k = v_G k)) :=
            (RandAlg.prob_indepRoundSignVec_spec v_G Finset.univ).symm
          _ ≤ _ := (RandAlg.indepRoundSignVec v_G Finset.univ).prob_mono
              fun u ⟨hu, _⟩ k ↦ hu k (Finset.mem_univ k)
      rw [RandAlg.prob_compl, h1, sub_self]
    rw [RandAlg.prob_compl] at hbad
    linarith only [hbad, hround_all, hbern, htail_le]
  have := isProbabilityMeasure_fullColoringLoop A (fcMaxPhases n)
  have hfinal := measureReal_bind_ge_one_sub (fullColoringLoop A (fcMaxPhases n))
    (hasCountableSupport_fullColoringLoop A (fcMaxPhases n)) fullColoringRound
    isProbabilityMeasure_fullColoringRound (PhaseInv A (fcMaxPhases n))
    (fun w ↦ Discrepancy.IsSignVector w ∧
      vecLinfNorm (matVec A w) ≤ C_fc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)))
    (measurableSet_phaseInv A (fcMaxPhases n)) htarget_meas
    (by norm_num) (by norm_num) hloop_main hround_prob
  linarith only [hfinal]

/-- Strong high-probability guarantee for `fullColoring`: for all $m, n \in \mathbb{N}$ and
$A \in \mathbb{R}^{m \times n}$ with $\|A\|_{1 \to \infty} \le 1$, with probability at least
$98/100$, `fullColoring A` outputs a sign vector $v \in \{\pm 1\}^n$ with
$\|A v\|_\infty \le C_{\mathrm{fc}} \sqrt{n \log(m/n + 2)}$. -/
theorem fullColoring_prob_spec :
    ∃ C_fc : ℝ, 0 < C_fc ∧
      ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
        maxEntryNorm A ≤ 1 →
        (98 / 100 : ℝ) ≤ (fullColoring A).real
          {v : Fin n → ℝ | Discrepancy.IsSignVector v ∧
            vecLinfNorm (matVec A v) ≤ C_fc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} := by
  let C_fc : ℝ := max (2 * (fcThreshold : ℝ)) (24 * fcCpc ^ 2 + 20)
  have h200_fc : (200 : ℝ) ≤ 2 * (fcThreshold : ℝ) := by
    have h100_fc : 100 ≤ fcThreshold := by
      rw [fcThreshold_def]
      exact partialColoringThreshold_spec.1.trans (le_max_left _ _)
    exact_mod_cast (by omega : 200 ≤ 2 * fcThreshold)
  have hC_pos : 0 < C_fc := by
    have h2 : 2 * (fcThreshold : ℝ) ≤ C_fc := le_max_left _ _
    linarith only [h200_fc, h2]
  refine ⟨C_fc, hC_pos, fun {m n} A hA ↦ ?_⟩
  rw [fullColoring_def]
  split_ifs with hn hm_hi hm_lo
  · obtain ⟨_, hn100, _, _, _⟩ := fcThreshold_properties hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hC_ge16 : 16 ≤ C_fc :=
      by linarith only [h200_fc, le_max_left (2 * (fcThreshold : ℝ)) (24 * fcCpc ^ 2 + 20)]
    have hlog_mn : 0 ≤ Real.log ((m : ℝ) / (n : ℝ) + 2) := by
      refine Real.log_nonneg ?_; linarith only [show (0 : ℝ) ≤ (m : ℝ) / (n : ℝ) by positivity]
    have hrad_nn : 0 ≤ C_fc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by positivity
    rw [measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
      (measurableSet_fullColoringTarget A C_fc hC_pos.le)]
    change (98 / 100 : ℝ) ≤ (RandAlg.uniformSignVec n).prob
      (fun v ↦ Discrepancy.IsSignVector v ∧
        vecLinfNorm (matVec A v) ≤ C_fc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)))
    have hrow : ∀ i : Fin m, rowL2NormSq A i ≤ (n : ℝ) := fun i ↦ by
      rw [rowL2NormSq_apply]
      calc ∑ j : Fin n, (A i j) ^ 2
          ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
              ((abs_apply_le_maxEntryNorm A i j).trans hA) 2
        _ = (n : ℝ) := by simp
    have hhoeff := prob_uniformSignVec_matVec_gt_le A hrow hrad_nn
    set r : ℝ := (m : ℝ) / (n : ℝ) + 2
    have hm_r : (n : ℝ) ^ 2 < (m : ℝ) := by exact_mod_cast hm_hi
    have hn_lt_div : (n : ℝ) < (m : ℝ) / (n : ℝ) :=
      (lt_div_iff₀ hn_pos).mpr (by nlinarith only [hm_r])
    have hn_lt_r : (n : ℝ) < r := by dsimp [r]; linarith only [hn_lt_div]
    have hr_ge : (102 : ℝ) ≤ r := by
      have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
      dsimp [r]; linarith only [this, hn_lt_div]
    have hr_pos : 0 < r := by linarith only [hr_ge]
    have hlog_r_pos : 0 < Real.log r := Real.log_pos (by linarith only [hr_ge])
    have hsq_eq : (C_fc * √((n : ℝ) * Real.log r)) ^ 2 / (2 * (n : ℝ)) =
        (C_fc ^ 2 / 2) * Real.log r := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hn_pos.ne']
    have hcp2 : (128 : ℝ) ≤ C_fc ^ 2 / 2 := by nlinarith only [hC_ge16]
    have hexp_le : Real.exp (-((C_fc ^ 2 / 2) * Real.log r)) ≤ r ^ (-128 : ℝ) := by
      calc Real.exp (-((C_fc ^ 2 / 2) * Real.log r))
          ≤ Real.exp (-(128 * Real.log r)) :=
            Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hcp2 hlog_r_pos.le))
        _ = r ^ (-128 : ℝ) := by rw [Real.rpow_def_of_pos hr_pos]; congr 1; ring
    have hm_le_r2 : (m : ℝ) ≤ (n : ℝ) * r := by
      have h1 : (m : ℝ) / (n : ℝ) ≤ r := by dsimp [r]; linarith only
      exact (div_le_iff₀ hn_pos).mp h1 |>.trans_eq (mul_comm _ _)
    have hm_le_rsq : (m : ℝ) ≤ r ^ 2 := by nlinarith only [hm_le_r2, hn_lt_r]
    have hr126 : (200 : ℝ) ≤ r ^ (126 : ℕ) :=
      (by norm_num : (200 : ℝ) ≤ 102 ^ 126).trans (pow_le_pow_left₀ (by norm_num) hr_ge 126)
    have hcomb : (m : ℝ) * r ^ (-128 : ℝ) ≤ (r ^ (126 : ℕ))⁻¹ := by
      calc (m : ℝ) * r ^ (-128 : ℝ)
          ≤ r ^ 2 * r ^ (-128 : ℝ) := mul_le_mul_of_nonneg_right hm_le_rsq (by positivity)
        _ = r ^ ((2 : ℕ) : ℝ) * r ^ (-128 : ℝ) := by rw [Real.rpow_natCast]
        _ = r ^ ((2 : ℝ) + -128) := (Real.rpow_add hr_pos _ _).symm
        _ = r ^ (-(126 : ℕ) : ℝ) := by norm_num
        _ = (r ^ (126 : ℕ))⁻¹ := by rw [Real.rpow_neg hr_pos.le, Real.rpow_natCast]
    have htail : 2 * (m : ℝ) * Real.exp
        (-(C_fc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))) ^ 2 / (2 * (n : ℝ))) ≤
        1 / 100 := by
      have hneg : -(C_fc * √((n : ℝ) * Real.log r)) ^ 2 / (2 * (n : ℝ)) =
          -((C_fc ^ 2 / 2) * Real.log r) := by
        rw [neg_div, hsq_eq]
      change 2 * (m : ℝ) * Real.exp (-(C_fc * √((n : ℝ) * Real.log r)) ^ 2 / (2 * (n : ℝ))) ≤
        1 / 100
      rw [hneg]
      have hm_rpow : (m : ℝ) * Real.exp (-((C_fc ^ 2 / 2) * Real.log r)) ≤
          (m : ℝ) * r ^ (-128 : ℝ) :=
        mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg m)
      have hinv200 : (r ^ (126 : ℕ))⁻¹ ≤ 1 / 200 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) hr126
      calc 2 * (m : ℝ) * Real.exp (-((C_fc ^ 2 / 2) * Real.log r))
          = 2 * ((m : ℝ) * Real.exp (-((C_fc ^ 2 / 2) * Real.log r))) := by ring
        _ ≤ 2 * ((m : ℝ) * r ^ (-128 : ℝ)) := by linarith only [hm_rpow]
        _ ≤ 2 * (r ^ (126 : ℕ))⁻¹ := by linarith only [hcomb]
        _ ≤ 2 * (1 / 200 : ℝ) := by linarith only [hinv200]
        _ = 1 / 100 := by norm_num
    have hbad : (RandAlg.uniformSignVec n).prob (fun v ↦ ¬ (Discrepancy.IsSignVector v ∧
        vecLinfNorm (matVec A v) ≤ C_fc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)))) ≤
        (RandAlg.uniformSignVec n).prob (fun v ↦ ¬ Discrepancy.IsSignVector v) +
        (RandAlg.uniformSignVec n).prob (fun v ↦ ∃ i : Fin m,
          C_fc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) ≤ |matVec A v i|) := by
      calc _ ≤ (RandAlg.uniformSignVec n).prob (fun v ↦ ¬ Discrepancy.IsSignVector v ∨
              ∃ i : Fin m,
                C_fc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) ≤ |matVec A v i|) := by
            refine (RandAlg.uniformSignVec n).prob_mono fun v hv ↦ ?_
            by_contra hnot
            push Not at hnot
            apply hv
            refine ⟨hnot.1, ?_⟩
            rw [vecLinfNorm_le_iff _ hrad_nn]
            intro i; exact (hnot.2 i).le
        _ ≤ _ + _ := (RandAlg.uniformSignVec n).prob_union_le _ _
    have hsign0 : (RandAlg.uniformSignVec n).prob (fun v ↦ ¬ Discrepancy.IsSignVector v) = 0 := by
      rw [RandAlg.prob_compl, RandAlg.prob_uniformSignVec_isSignVector, sub_self]
    rw [RandAlg.prob_compl] at hbad
    linarith only [hbad, hsign0, hhoeff, htail]
  · obtain ⟨_, hn100, hlog100, _, _⟩ := fcThreshold_properties hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog100]
    have hC_ge24 : 24 ≤ C_fc :=
      by linarith only [h200_fc, le_max_left (2 * (fcThreshold : ℝ)) (24 * fcCpc ^ 2 + 20)]
    rw [measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
      (measurableSet_fullColoringTarget A C_fc hC_pos.le)]
    change (98 / 100 : ℝ) ≤ (sparseColoring A).prob
      (fun v ↦ Discrepancy.IsSignVector v ∧
        vecLinfNorm (matVec A v) ≤ C_fc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)))
    have hsp := sparseColoring_prob_spec A
    refine (by norm_num : (98 / 100 : ℝ) ≤ 99 / 100).trans
      (hsp.trans (RandAlg.prob_mono _ fun v ⟨hv_sign, hv_disc⟩ ↦ ⟨hv_sign, hv_disc.trans ?_⟩))
    have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog100]
      have h2 : (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := div_le_self hn_pos.le h1
      linarith only [hm_lo, h2]
    have hcol_le : maxColL2Norm A ≤ √(n : ℝ) / Real.log (n : ℝ) := by
      have h1 := maxColL2Norm_le_sqrt_mul_maxEntryNorm A
      have h2 : √(m : ℝ) * maxEntryNorm A ≤ √(m : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg (m : ℝ))
      have h3 : √(m : ℝ) ≤ √((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hm_lo.le
      have h4 : √((n : ℝ) / (Real.log (n : ℝ)) ^ 2) = √(n : ℝ) / Real.log (n : ℝ) := by
        rw [Real.sqrt_div hn_pos.le, Real.sqrt_sq hlog_pos.le]
      exact h1.trans (h2.trans (h3.trans_eq h4))
    have h400_le : 400 * (n : ℝ) + 4 ≤ (n : ℝ) ^ 3 := by
      have hn_r : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
      have hsq : (10000 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_r]
      have hcube : 10000 * (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith only [hn_r, hsq]
      linarith only [hn_r, hcube]
    have hlog4m : Real.log (400 * (m : ℝ) + 4) ≤ 3 * Real.log (n : ℝ) := by
      calc Real.log (400 * (m : ℝ) + 4)
          ≤ Real.log (400 * (n : ℝ) + 4) :=
            Real.log_le_log (by positivity) (by linarith only [hm_le_n])
        _ ≤ Real.log ((n : ℝ) ^ 3) := Real.log_le_log (by positivity) h400_le
        _ = 3 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
    have hlog4n : Real.log (400 * (n : ℝ) + 4) ≤ 3 * Real.log (n : ℝ) := by
      calc Real.log (400 * (n : ℝ) + 4)
          ≤ Real.log ((n : ℝ) ^ 3) := Real.log_le_log (by positivity) h400_le
        _ = 3 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
    have hlog4m_nn : 0 ≤ Real.log (400 * (m : ℝ) + 4) :=
      Real.log_nonneg (by linarith only [show (0 : ℝ) ≤ 400 * (m : ℝ) by positivity])
    have hlog4n_nn : 0 ≤ Real.log (400 * (n : ℝ) + 4) :=
      Real.log_nonneg (by linarith only [show (0 : ℝ) ≤ 400 * (n : ℝ) by positivity])
    have hsqrt_logs : √(Real.log (400 * (m : ℝ) + 4) * Real.log (400 * (n : ℝ) + 4)) ≤
        3 * Real.log (n : ℝ) := by
      have hprod : Real.log (400 * (m : ℝ) + 4) * Real.log (400 * (n : ℝ) + 4) ≤
          (3 * Real.log (n : ℝ)) ^ 2 :=
        (mul_le_mul hlog4m hlog4n hlog4n_nn (by positivity)).trans_eq (by ring)
      calc √(Real.log (400 * (m : ℝ) + 4) * Real.log (400 * (n : ℝ) + 4))
          ≤ √((3 * Real.log (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hprod
        _ = 3 * Real.log (n : ℝ) := Real.sqrt_sq (by positivity)
    have h12 : 4 * maxColL2Norm A * √(Real.log (400 * (m : ℝ) + 4) * Real.log (400 * (n : ℝ) + 4)) ≤
        12 * √(n : ℝ) := by
      calc 4 * maxColL2Norm A * √(Real.log (400 * (m : ℝ) + 4) * Real.log (400 * (n : ℝ) + 4))
          ≤ 4 * (√(n : ℝ) / Real.log (n : ℝ)) * (3 * Real.log (n : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcol_le (by norm_num)) hsqrt_logs
              (Real.sqrt_nonneg _) (by positivity)
        _ = 12 * √(n : ℝ) := by field_simp [hlog_pos.ne']; ring
    have hlog_mn_ge : (1 / 2 : ℝ) < Real.log ((m : ℝ) / (n : ℝ) + 2) := by
      have h12_2 : (1 / 2 : ℝ) < Real.log 2 := by
        have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
            rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
          nlinarith only [Real.exp_pos (1 / 2 : ℝ), hsq]
        exact (Real.lt_log_iff_exp_lt zero_lt_two).mpr hexp
      exact h12_2.trans_le (Real.log_le_log zero_lt_two
        (by linarith only [show (0 : ℝ) ≤ (m : ℝ) / (n : ℝ) by positivity]))
    have hsq_rad : (1 / 2 : ℝ) ≤ √(Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by linarith only [hlog_mn_ge])
    calc 4 * maxColL2Norm A * √(Real.log (400 * (m : ℝ) + 4) * Real.log (400 * (n : ℝ) + 4))
        ≤ 12 * √(n : ℝ) := h12
      _ ≤ 24 * (√(n : ℝ) * √(Real.log ((m : ℝ) / (n : ℝ) + 2))) := by
          nlinarith only [hsq_rad, Real.sqrt_nonneg (n : ℝ)]
      _ = 24 * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
          rw [Real.sqrt_mul hn_pos.le]
      _ ≤ C_fc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_right hC_ge24 (Real.sqrt_nonneg _)
  · exact fullColoring_main_branch hn hm_hi hA (le_max_right _ _)
  · have hn_lt : n < fcThreshold := not_le.mp hn
    have htarget_meas := measurableSet_fullColoringTarget A C_fc hC_pos.le
    have hmem : (fun _ : Fin n ↦ (1 : ℝ)) ∈
        {v : Fin n → ℝ | Discrepancy.IsSignVector v ∧
          vecLinfNorm (matVec A v) ≤ C_fc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} := by
      refine ⟨Discrepancy.isSignVector_const_one (Fin n), ?_⟩
      have hmv : vecLinfNorm (matVec A (fun _ : Fin n ↦ (1 : ℝ))) ≤ (n : ℝ) := by
        refine (vecLinfNorm_matVec_le_of_maxEntryNorm_le_one A _ hA).trans_eq ?_; simp
      have hn_le_C : (n : ℝ) ≤ C_fc * (1 / 2 : ℝ) := by
        have h1 : (n : ℝ) ≤ (fcThreshold : ℝ) := by exact_mod_cast hn_lt.le
        have h2 : 2 * (fcThreshold : ℝ) ≤ C_fc := le_max_left _ _
        linarith only [h1, h2]
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log ((m : ℝ) / (n : ℝ) + 2) := by
        have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
            have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
              rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
            nlinarith only [Real.exp_pos (1 / 2 : ℝ), hsq]
          exact (Real.lt_log_iff_exp_lt zero_lt_two).mpr hexp |>.le
        exact hhalf.trans (Real.log_le_log zero_lt_two
          (by linarith only [show (0 : ℝ) ≤ (m : ℝ) / (n : ℝ) by positivity]))
      rcases eq_or_ne n 0 with rfl | hn_ne
      · rw [Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero]; simpa using hmv
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn_ne
        have hsq : (1 / 2 : ℝ) ≤ √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact Real.sqrt_le_sqrt (by nlinarith only [hn1, hlog2])
        calc vecLinfNorm (matVec A (fun _ : Fin n ↦ (1 : ℝ)))
            ≤ (n : ℝ) := hmv
          _ ≤ C_fc * (1 / 2 : ℝ) := hn_le_C
          _ ≤ C_fc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_left hsq hC_pos.le
    rw [measureReal_def, Measure.dirac_apply' _ htarget_meas, Set.indicator_of_mem hmem,
      Pi.one_apply, ENNReal.toReal_one]
    norm_num

/-- **Theorem 2.1 (`thm:full-coloring`, `main.tex:233-235`)**: there exists an absolute
constant $C_{\mathrm{fc}} > 0$ such that for all $m, n \in \mathbb{N}$ and all matrices
$A \in \mathbb{R}^{m \times n}$ with $\|A\|_{1 \to \infty} \le 1$, `fullColoring A` is a Borel
probability measure on $\mathrm{Fin}\,n \to \mathbb{R}$ that with probability at least $1/2$
outputs $v \in \{\pm 1\}^n$ satisfying
$\|Av\|_\infty \le C_{\mathrm{fc}} \sqrt{n \log(m/n + 2)}$. -/
theorem fullColoring_spec :
    ∃ C_fc : ℝ, 0 < C_fc ∧
      ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
        maxEntryNorm A ≤ 1 →
        (1 / 2 : ℝ) ≤ (fullColoring A).real
          {v : Fin n → ℝ | Discrepancy.IsSignVector v ∧
            vecLinfNorm (matVec A v) ≤ C_fc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} := by
  obtain ⟨C_fc, hC_pos, hspec⟩ := fullColoring_prob_spec
  exact ⟨C_fc, hC_pos, fun A hA ↦ (by norm_num : (1 / 2 : ℝ) ≤ 98 / 100).trans (hspec A hA)⟩

/-- Combined operation-count and probabilistic guarantee for **Theorem 2.1
(`thm:full-coloring`)**. -/
theorem fullColoring_spec_with_ops :
    ∃ C_fc : ℝ, ∃ K_fc : ℕ, 0 < C_fc ∧
      ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
        maxEntryNorm A ≤ 1 →
        (fullColoringAlg A).dist = fullColoring A ∧
        (fullColoringAlg A).maxOps ≤ fullColoringOps m n (matrixNnz A) ∧
        fullColoringOps m n (matrixNnz A) ≤
          K_fc * (matrixNnz A + n ^ 2 + 1) * (Nat.log2 (n + 2) + 2) ^ 30 ∧
        (1 / 2 : ℝ) ≤ (fullColoringAlg A).dist.real
          {v : Fin n → ℝ | Discrepancy.IsSignVector v ∧
            vecLinfNorm (matVec A v) ≤
              C_fc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} := by
  obtain ⟨C_fc, hC_pos, hspec⟩ := fullColoring_spec
  obtain ⟨K_fc, hops⟩ := fullColoringOps_le
  refine ⟨C_fc, K_fc, hC_pos, fun {m n} A hA ↦ ?_⟩
  have hdist := fullColoringAlg_dist A
  exact ⟨hdist, fullColoringAlg_maxOps_le A, hops m n (matrixNnz A),
    by rw [hdist]; exact hspec A hA⟩

/-- Concrete non-vacuity witness instantiating `fullColoring_spec_with_ops` on
`witnessMatrix`. -/
theorem fullColoring_witnessMatrix_spec :
    maxEntryNorm witnessMatrix ≤ 1 ∧
      ∃ C_fc : ℝ, ∃ K_fc : ℕ, 0 < C_fc ∧
        (fullColoringAlg witnessMatrix).dist = fullColoring witnessMatrix ∧
        (fullColoringAlg witnessMatrix).maxOps ≤
          K_fc * (4 + 3 ^ 2 + 1) * (Nat.log2 (3 + 2) + 2) ^ 30 ∧
        (1 / 2 : ℝ) ≤ (fullColoringAlg witnessMatrix).dist.real
          {v : Fin 3 → ℝ | Discrepancy.IsSignVector v ∧
            vecLinfNorm (matVec witnessMatrix v) ≤
              C_fc * √((3 : ℝ) * Real.log ((2 : ℝ) / (3 : ℝ) + 2))} := by
  obtain ⟨C_fc, K_fc, hC_pos, hspec⟩ := fullColoring_spec_with_ops
  obtain ⟨hdist, hmax, hops, hprob⟩ := hspec witnessMatrix maxEntryNorm_witnessMatrix.le
  have htot := hmax.trans hops
  rw [matrixNnz_witnessMatrix] at htot
  exact ⟨maxEntryNorm_witnessMatrix.le, C_fc, K_fc, hC_pos, hdist, htot, hprob⟩

end FullColoringTheorem

attribute [nolint defsWithUnderscore] fullColoringOps fullColoringAlg fullColoring

end Papers.arxiv_2206_04549
