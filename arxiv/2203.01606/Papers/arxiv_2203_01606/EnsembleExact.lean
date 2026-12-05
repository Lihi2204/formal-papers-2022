module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannis Kurtz, "Ensemble Methods for Robust
   Support Vector Machines using Integer Programming", arXiv:2203.01606 (v1),
   https://arxiv.org/abs/2203.01606. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2203_01606.Preliminaries

import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm

/-!
# Robust Ensemble Majority Votes and the Exact Adversarial Problem

Majority-vote hyperplane ensembles, the two-dimensional $\ell_\infty$ separation phenomenon,
boosting sample weights, foolable-hyperplane filtering, the iterative ensemble training step, and
the mixed-integer programming formulation of the Exact Adversarial Problem from Jannis Kurtz,
*Ensemble Methods for Robust Support Vector Machines using Integer Programming*
(`arXiv:2203.01606v1`), formalized under standard Lean axioms.

## Main declarations

- **Majority vote & $\ell_\infty$ example**: `ensembleVoteSum`, `ensemblePredict`,
  `ensemblePredict_eq_of_majority`, `ensemblePredict_eq_neg_of_majority_neg`,
  `ensembleVoteSum_eq_zero_of_even_half`, `fig1Data`, `fig1Labels`, `isLinearlySeparable_fig1Data`,
  `not_exists_single_hyperplane_fig1`, `fig1EnsembleW`, `fig1EnsembleB`,
  `ensemblePredict_fig1_eq_labels`, `exists_three_hyperplanes_fig1`.
- **Boosting weights, foolability & iterative step**: `ensembleGamma`, `ensembleLambda`,
  `ensembleGamma_eq_two_mul_correctCard`, `ensembleGamma_mem_Icc`, `ensembleLambda_pos`,
  `ensembleLambda_mem_Icc`, `ensembleLambda_lt_ensembleLambda_iff`, `FoolsHyperplane`,
  `IsFoolable`, `isFoolable_iff_dualNorm_pos`, `foolableIndices`, `foolableSubW`, `foolableSubB`,
  `algPerturbation`, `algPerturbedData`, `algSampleWeights`, `robustEnsembleStep`,
  `isLeast_svmObjective_robustEnsembleStep`.
- **Exact Adversarial Problem, Big-$M$ MIP, counterexamples & repaired theorems**: `fooledCount`,
  `nonFooledCount`, `weakFooledCount`, `strictNonFooledCount`,
  `fooledCount_foolableSub_eq_fooledCount`, `FoolsEnsemble`, `FoolsEnsemble.ensemblePredict_eq_neg`,
  `exists_isGreatest_fooledCount`, `exists_isLeast_nonFooledCount`, `minNonFooledCount`,
  `maxEuclideanRadius`, `isGreatest_maxEuclideanRadius`, `exactAdvBigM`,
  `abs_signedScore_le_exactAdvBigM`, `IsExactAdvMipFeasible`, `exactAdvMipObj`,
  `exactAdvMip_boundary_counterexample_foolable`, `exactAdvMip_ensemble_fooling_counterexample`,
  `exists_isLeast_exactAdvMip`, `isLeast_exactAdvMip_iff_weakFooled`,
  `exactAdvMip_solves_exactAdv_of_strict_at_zero`,
  `exactAdvMip_solves_exactAdv_of_notMem_hyperplane`, `IsEpsExactAdvMipFeasible`,
  `isLeast_epsExactAdvMip_iff`, `exists_pos_eps_epsExactAdvMip_solves_exactAdv`,
  `minNonFooledCount_le_floor_iff_exists_foolsEnsemble`,
  `ceil_div_two_le_minNonFooledCount_iff_not_exists_foolsEnsemble`,
  `not_exists_foolsEnsemble_of_ceil_le_minNonFooledCount`, `minNonFooledCount_trichotomy`,
  `IsStrictSubsetAdvFeasible`, `isLeast_card_strictSubsetAdv_iff_fooledCount`,
  `IsWeakSubsetAdvFeasible`, `isLeast_card_weakSubsetAdv_iff_exactAdvMip`.

## Source correspondence

Source file: `main_paper.tex`, Section 3.0 and Section 3.1
(, , ,
, , ,
, , lines 208–412).

## Formalization Notes

In Section 3.1 (, lines 379–399 of `arXiv:2203.01606v1`),
when `y^j (w_iᵀ (x^j + δ^*) + b_i) = 0`, the constraint `y^j (w_iᵀ (x^j + δ^*) + b_i) ≤ M z_i`
permits `z_i^* = 0` even though `H_i` is not strictly fooled (`< 0` fails, and for `y^j = 1` the
convention `sgn(0) = 1` predicts `+1 = y^j`). Problem `\eqref{eq:adversarialProblem}` therefore
maximizes `weakFooledCount` (`≤ 0`) rather than `fooledCount` (`< 0`); see
`exactAdvMip_boundary_counterexample_foolable`, `exactAdvMip_ensemble_fooling_counterexample`,
`isLeast_exactAdvMip_iff_weakFooled`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2203_01606

open scoped NNReal ENNReal

private lemma filter_card_add_not_card {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] : (s.filter p).card + (s.filter (fun a ↦ ¬ p a)).card = s.card := by
  simpa using Finset.sum_filter_add_sum_filter_not s p (fun _ ↦ (1 : ℕ))

private lemma card_filter_compl {k : ℕ} (p q : Fin k → Prop) [DecidablePred p] [DecidablePred q]
    (hq : ∀ i, q i ↔ ¬ p i) : (Finset.univ.filter p).card + (Finset.univ.filter q).card = k := by
  have heq : Finset.univ.filter q = Finset.univ.filter (fun i ↦ ¬ p i) := by ext i; simp [hq i]
  rw [heq]; simpa using filter_card_add_not_card (Finset.univ : Finset (Fin k)) p

private lemma exists_isLeast_nat_of_bdd {α : Type*} {S : Set α} (hS : S.Nonempty) (f : α → ℕ)
    (k : ℕ) (hle : ∀ x ∈ S, f x ≤ k) : ∃ x ∈ S, IsLeast (f '' S) (f x) := by
  classical
  let M := (Finset.range (k + 1)).filter fun m ↦ ∃ x ∈ S, f x = m
  obtain ⟨x₀, hx₀⟩ := hS
  have hM : M.Nonempty := ⟨f x₀, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hle x₀ hx₀)), x₀, hx₀, rfl⟩⟩
  obtain ⟨_, x, hx, hfx⟩ := Finset.mem_filter.mp (Finset.min'_mem M hM)
  refine ⟨x, hx, ⟨x, hx, rfl⟩, fun _ ⟨y, hy, h⟩ ↦ h ▸ hfx ▸ Finset.min'_le M (f y) ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hle y hy)), y, hy, rfl⟩

private lemma exists_isGreatest_nat_of_bdd {α : Type*} {S : Set α} (hS : S.Nonempty) (f : α → ℕ)
    (k : ℕ) (hle : ∀ x ∈ S, f x ≤ k) : ∃ x ∈ S, IsGreatest (f '' S) (f x) := by
  obtain ⟨x, hx, _, hmin⟩ :=
    exists_isLeast_nat_of_bdd hS (fun y ↦ k - f y) k (fun _ _ ↦ Nat.sub_le _ _)
  refine ⟨x, hx, ⟨x, hx, rfl⟩, fun _ ⟨y, hy, h⟩ ↦ h ▸ ?_⟩
  have h1 : k - f x ≤ k - f y := hmin ⟨y, hy, rfl⟩
  have := hle x hx; have := hle y hy; omega

private lemma eval_score_two (w : Fin 2 → ℝ) (b : ℝ) (x : Fin 2 → ℝ) :
    hyperplaneScore w b x = w 0 * x 0 + w 1 * x 1 + b := by
  simp [hyperplaneScore_def, dotProduct, Fin.sum_univ_two]

private lemma hyperplanePredict_eq_neg_iff_ne {n : ℕ} {y : ℝ} (hy : IsBinaryLabel y)
    (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    hyperplanePredict w b x = -y ↔ hyperplanePredict w b x ≠ y := by
  rcases isBinaryLabel_iff.mp hy with rfl | rfl <;>
    rcases isBinaryLabel_iff.mp (isBinaryLabel_hyperplanePredict w b x) with h | h <;>
    simp [h] <;> norm_num

private lemma half_add_one_le_iff {k c : ℕ} : ((k : ℝ) + 1) / 2 ≤ (c : ℝ) ↔ k < 2 * c := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : ((k + 1 : ℕ) : ℝ) ≤ ((2 * c : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_le.mp h1; omega
  · have h1 : (k : ℝ) + 1 ≤ 2 * (c : ℝ) := by exact_mod_cast h
    linarith

private lemma le_sub_one_half_iff {k m : ℕ} : (m : ℝ) ≤ ((k : ℝ) - 1) / 2 ↔ 2 * m < k := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : ((2 * m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith
    have := Nat.cast_le.mp h1; omega
  · have h1 : 2 * (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
    linarith

private lemma subset_filter_iff {k : ℕ} (p : Fin k → Prop) [DecidablePred p] (S : Finset (Fin k)) :
    ((∀ i ∈ S, p i) ∧ ∀ i : Fin k, i ∉ S → ¬ p i) ↔ S = Finset.univ.filter p := by
  refine ⟨fun ⟨hin, hout⟩ ↦ ?_, fun hS ↦ ?_⟩
  · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hin i, fun hp ↦ by by_contra hni; exact hout i hni hp⟩
  · subst hS; exact ⟨fun i hi ↦ (Finset.mem_filter.mp hi).2,
      fun i hi hp ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)⟩

/-! ### Ensemble majority-vote classification -/

section MajorityVote

variable {k n : ℕ}

/-- Raw vote sum `∑ i : Fin k, sgn(w_iᵀ x + b_i)` of an ensemble of `k` hyperplanes at `x`. -/
noncomputable def ensembleVoteSum (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin k, hyperplanePredict (w i) (b i) x

theorem ensembleVoteSum_def (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (x : Fin n → ℝ) :
    ensembleVoteSum w b x = ∑ i : Fin k, hyperplanePredict (w i) (b i) x := by rfl

/-- Majority-vote class prediction `sgn(∑ i : Fin k, sgn(w_iᵀ x + b_i))` of `k` hyperplanes. -/
noncomputable def ensemblePredict (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (x : Fin n → ℝ) : ℝ :=
  binarySign (ensembleVoteSum w b x)

theorem ensemblePredict_def (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (x : Fin n → ℝ) :
    ensemblePredict w b x = binarySign (ensembleVoteSum w b x) := by rfl

/-- Every output of `ensemblePredict` is a binary label in `{-1, 1}`. -/
theorem isBinaryLabel_ensemblePredict (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (x : Fin n → ℝ) :
    IsBinaryLabel (ensemblePredict w b x) :=
  ensemblePredict_def w b x ▸ isBinaryLabel_binarySign _

/-- For a single hyperplane (`k = 1`), `ensemblePredict` agrees with `hyperplanePredict`. -/
theorem ensemblePredict_fin_one (w : Fin 1 → Fin n → ℝ) (b : Fin 1 → ℝ) (x : Fin n → ℝ) :
    ensemblePredict w b x = hyperplanePredict (w 0) (b 0) x := by
  rw [ensemblePredict_def, ensembleVoteSum_def, Fin.sum_univ_one]
  rcases isBinaryLabel_iff.mp (isBinaryLabel_hyperplanePredict (w 0) (b 0) x) with h | h
  · rw [h, binarySign_of_nonneg (by norm_num)]
  · rw [h, binarySign_of_neg (by norm_num)]

private lemma binary_sum_eq_two_mul_filter_sub (f : Fin k → ℝ)
    (hf : ∀ i : Fin k, IsBinaryLabel (f i)) :
    (∑ i : Fin k, f i) =
      2 * ((Finset.univ.filter fun i : Fin k ↦ f i = 1).card : ℝ) - (k : ℝ) := by
  have hpt : ∀ i : Fin k, f i = 2 * (if f i = 1 then (1 : ℝ) else 0) - 1 := fun i ↦ by
    rcases isBinaryLabel_iff.mp (hf i) with h | h <;> simp [h] <;> norm_num
  calc (∑ i : Fin k, f i) = ∑ i : Fin k, (2 * (if f i = 1 then (1 : ℝ) else 0) - 1) :=
        Finset.sum_congr rfl fun i _ ↦ hpt i
    _ = 2 * ((Finset.univ.filter fun i : Fin k ↦ f i = 1).card : ℝ) - (k : ℝ) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp

/-- Expresses `ensembleVoteSum` in terms of the number of hyperplanes predicting `+1`. -/
theorem ensembleVoteSum_eq_two_mul_posCard_sub (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ)
    (x : Fin n → ℝ) : ensembleVoteSum w b x =
      2 * ((Finset.univ.filter fun i : Fin k ↦
        hyperplanePredict (w i) (b i) x = 1).card : ℝ) - (k : ℝ) :=
  ensembleVoteSum_def w b x ▸
    binary_sum_eq_two_mul_filter_sub _ fun i ↦ isBinaryLabel_hyperplanePredict (w i) (b i) x

/-- For a binary label `y`, `y * ensembleVoteSum w b x` equals `2 * #{i | predict = y} - k`. -/
theorem mul_ensembleVoteSum_eq_two_mul_correctCard_sub {y : ℝ} (hy : IsBinaryLabel y)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (x : Fin n → ℝ) :
    y * ensembleVoteSum w b x =
      2 * ((Finset.univ.filter fun i : Fin k ↦
        hyperplanePredict (w i) (b i) x = y).card : ℝ) - (k : ℝ) := by
  rw [ensembleVoteSum_def, Finset.mul_sum]
  have hbin : ∀ i : Fin k, IsBinaryLabel (y * hyperplanePredict (w i) (b i) x) := fun i ↦ by
    rcases isBinaryLabel_iff.mp hy with rfl | rfl <;>
      rcases isBinaryLabel_iff.mp (isBinaryLabel_hyperplanePredict (w i) (b i) x) with h | h <;>
      simp [h]
  rw [binary_sum_eq_two_mul_filter_sub _ hbin]
  have hfilt : (Finset.univ.filter fun i : Fin k ↦ y * hyperplanePredict (w i) (b i) x = 1) =
      Finset.univ.filter fun i : Fin k ↦ hyperplanePredict (w i) (b i) x = y := by
    ext i; simp [hyperplanePredict_def, hy.mul_binarySign_eq_one_iff]
  rw [hfilt]

/-- For a binary label `y`, `y * ensembleVoteSum w b x` equals `k - 2 * #{i | predict ≠ y}`. -/
theorem mul_ensembleVoteSum_eq_sub_two_mul_wrongCard {y : ℝ} (hy : IsBinaryLabel y)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (x : Fin n → ℝ) :
    y * ensembleVoteSum w b x =
      (k : ℝ) - 2 * ((Finset.univ.filter fun i : Fin k ↦
        hyperplanePredict (w i) (b i) x ≠ y).card : ℝ) := by
  have hcast : ((Finset.univ.filter fun i : Fin k ↦
      hyperplanePredict (w i) (b i) x = y).card : ℝ) +
      ((Finset.univ.filter fun i : Fin k ↦
        hyperplanePredict (w i) (b i) x ≠ y).card : ℝ) = (k : ℝ) := by
    exact_mod_cast card_filter_compl _ _ fun _ ↦ Iff.rfl
  rw [mul_ensembleVoteSum_eq_two_mul_correctCard_sub hy]; linarith

/-- If strictly more than `k / 2` hyperplanes predict `y`, then `ensemblePredict w b x = y`. -/
theorem ensemblePredict_eq_of_majority {y : ℝ} (hy : IsBinaryLabel y)
    {w : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {x : Fin n → ℝ}
    (hmaj : k < 2 * (Finset.univ.filter fun i : Fin k ↦
      hyperplanePredict (w i) (b i) x = y).card) : ensemblePredict w b x = y := by
  have hcast : (k : ℝ) < 2 * ((Finset.univ.filter fun i : Fin k ↦
      hyperplanePredict (w i) (b i) x = y).card : ℝ) := by exact_mod_cast hmaj
  rw [ensemblePredict_def, ← hy.mul_binarySign_eq_one_iff]
  exact hy.mul_binarySign_of_mul_pos
    (by rw [mul_ensembleVoteSum_eq_two_mul_correctCard_sub hy]; linarith)

/-- If strictly more than `k / 2` hyperplanes predict `-y`, then `ensemblePredict w b x = -y`. -/
theorem ensemblePredict_eq_neg_of_majority_neg {y : ℝ} (hy : IsBinaryLabel y)
    {w : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {x : Fin n → ℝ}
    (hmaj : k < 2 * (Finset.univ.filter fun i : Fin k ↦
      hyperplanePredict (w i) (b i) x = -y).card) :
    ensemblePredict w b x = -y ∧ ensemblePredict w b x ≠ y := by
  have heq : ensemblePredict w b x = -y := ensemblePredict_eq_of_majority hy.neg hmaj
  exact ⟨heq, by rw [heq]; rcases isBinaryLabel_iff.mp hy with rfl | rfl <;> norm_num⟩

private lemma ensembleVoteSum_eq_zero_iff_two_mul_card_eq (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ)
    (x : Fin n → ℝ) : ensembleVoteSum w b x = 0 ↔
      2 * (Finset.univ.filter fun i : Fin k ↦ hyperplanePredict (w i) (b i) x = 1).card = k := by
  rw [ensembleVoteSum_eq_two_mul_posCard_sub]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact_mod_cast (by push_cast; linarith :
      ((2 * (Finset.univ.filter fun i : Fin k ↦
        hyperplanePredict (w i) (b i) x = 1).card : ℕ) : ℝ) = (k : ℝ))
  · have hcast : 2 * ((Finset.univ.filter fun i : Fin k ↦
        hyperplanePredict (w i) (b i) x = 1).card : ℝ) = (k : ℝ) := by exact_mod_cast h
    linarith

/-- When `Even k` and exactly `k / 2` hyperplanes predict `1`, `ensembleVoteSum w b x = 0`. -/
theorem ensembleVoteSum_eq_zero_of_even_half (hk : Even k) {w : Fin k → Fin n → ℝ}
    {b : Fin k → ℝ} {x : Fin n → ℝ}
    (hhalf : (Finset.univ.filter fun i : Fin k ↦
      hyperplanePredict (w i) (b i) x = 1).card = k / 2) : ensembleVoteSum w b x = 0 := by
  rw [ensembleVoteSum_eq_zero_iff_two_mul_card_eq, hhalf]; obtain ⟨m, rfl⟩ := hk; omega

/-- When `Even k` and exactly `k / 2` hyperplanes predict `1`, tie-breaking predicts `1`. -/
theorem ensemblePredict_eq_one_of_even_half (hk : Even k) {w : Fin k → Fin n → ℝ}
    {b : Fin k → ℝ} {x : Fin n → ℝ}
    (hhalf : (Finset.univ.filter fun i : Fin k ↦
      hyperplanePredict (w i) (b i) x = 1).card = k / 2) : ensemblePredict w b x = 1 := by
  rw [ensemblePredict_def, ensembleVoteSum_eq_zero_of_even_half hk hhalf, binarySign_zero]

end MajorityVote

/-! ### Two-dimensional $\ell_\infty$ separation by three-hyperplane majority vote -/

/-- Three two-dimensional training points `(-2, 0)`, `(0, 2)`, and `(1/2, -1/2)`. -/
noncomputable def fig1Data : Fin 3 → Fin 2 → ℝ := ![![-2, 0], ![0, 2], ![1 / 2, -1 / 2]]

theorem fig1Data_def : fig1Data = ![![-2, 0], ![0, 2], ![1 / 2, -1 / 2]] := by rfl

/-- Binary class labels `![1, 1, -1]` paired with `fig1Data`. -/
def fig1Labels : Fin 3 → ℝ := ![1, 1, -1]

theorem fig1Labels_def : fig1Labels = ![1, 1, -1] := by rfl

/-- All three entries of `fig1Labels` are binary labels in `{-1, 1}`. -/
theorem isBinaryLabel_fig1Labels (j : Fin 3) : IsBinaryLabel (fig1Labels j) := by
  fin_cases j <;> simp [fig1Labels_def]

/-- Without perturbations, `(fig1Data, fig1Labels)` is strictly linearly separable in `ℝ²`. -/
theorem isLinearlySeparable_fig1Data : IsLinearlySeparable fig1Data fig1Labels := by
  rw [isLinearlySeparable_def]; refine ⟨![-1, 1], -1 / 2, fun j ↦ ?_⟩
  fin_cases j <;> simp [fig1Data_def, fig1Labels_def, eval_score_two] <;> norm_num

private lemma mem_lpTop_two_ball_iff {δ : Fin 2 → ℝ} :
    δ ∈ uncertaintySet (lpSeminorm ∞ 2) 1 ↔ |δ 0| ≤ 1 ∧ |δ 1| ≤ 1 := by
  rw [mem_uncertaintySet, lpSeminorm_top_apply]
  refine ⟨fun h ↦ ⟨(Real.norm_eq_abs (δ 0)).symm ▸ (norm_le_pi_norm δ 0).trans h,
    (Real.norm_eq_abs (δ 1)).symm ▸ (norm_le_pi_norm δ 1).trans h⟩, fun ⟨h0, h1⟩ ↦
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_⟩
  fin_cases i <;> simpa [Real.norm_eq_abs]

/-- No single hyperplane in `ℝ²` can classify all $\ell_\infty$ radius-`1` perturbations of
`(fig1Data, fig1Labels)` correctly. -/
theorem not_exists_single_hyperplane_fig1 :
    ¬ ∃ (w : Fin 2 → ℝ) (b : ℝ), ∀ (j : Fin 3),
      ∀ δ ∈ uncertaintySet (lpSeminorm ∞ 2) 1,
        hyperplanePredict w b (fig1Data j + δ) = fig1Labels j := by
  rintro ⟨w, b, hsep⟩
  have hp₀ := hsep 0 ![1, -1 / 2] (by rw [mem_lpTop_two_ball_iff]; norm_num)
  have hp₁ := hsep 1 ![1 / 2, -1] (by rw [mem_lpTop_two_ball_iff]; norm_num)
  have hp₂ := hsep 2 ![-3 / 4, 3 / 4] (by rw [mem_lpTop_two_ball_iff]; norm_num)
  have hs₀ : 0 ≤ hyperplaneScore w b (fig1Data 0 + ![1, -1 / 2]) := by
    by_contra hlt
    rw [hyperplanePredict_def, binarySign_of_neg (not_le.mp hlt), fig1Labels_def] at hp₀
    norm_num at hp₀
  have hs₁ : 0 ≤ hyperplaneScore w b (fig1Data 1 + ![1 / 2, -1]) := by
    by_contra hlt
    rw [hyperplanePredict_def, binarySign_of_neg (not_le.mp hlt), fig1Labels_def] at hp₁
    norm_num at hp₁
  have hmid : hyperplaneScore w b (fig1Data 2 + ![-3 / 4, 3 / 4]) =
      (hyperplaneScore w b (fig1Data 0 + ![1, -1 / 2]) +
        hyperplaneScore w b (fig1Data 1 + ![1 / 2, -1])) / 2 := by
    simp only [eval_score_two, Pi.add_apply, fig1Data_def]; norm_num; ring
  rw [hyperplanePredict_def, binarySign_of_nonneg (by linarith), fig1Labels_def] at hp₂
  norm_num at hp₂

/-- Normal vectors `![![-1, 0], ![0, 1], ![-1, 1]]` for three-hyperplane majority-vote separation.
-/
def fig1EnsembleW : Fin 3 → Fin 2 → ℝ := ![![-1, 0], ![0, 1], ![-1, 1]]

theorem fig1EnsembleW_def : fig1EnsembleW = ![![-1, 0], ![0, 1], ![-1, 1]] := by rfl

/-- Bias vector `![-13 / 20, -13 / 20, 0]` (`-0.65 = -13 / 20`) paired with `fig1EnsembleW`. -/
noncomputable def fig1EnsembleB : Fin 3 → ℝ := ![-13 / 20, -13 / 20, 0]

theorem fig1EnsembleB_def : fig1EnsembleB = ![-13 / 20, -13 / 20, 0] := by rfl

/-- The three-hyperplane majority-vote classifier `(fig1EnsembleW, fig1EnsembleB)` classifies every
$\ell_\infty$ radius-`1` perturbation of `(fig1Data, fig1Labels)` correctly. -/
theorem ensemblePredict_fig1_eq_labels (j : Fin 3) {δ : Fin 2 → ℝ}
    (hδ : δ ∈ uncertaintySet (lpSeminorm ∞ 2) 1) :
    ensemblePredict fig1EnsembleW fig1EnsembleB (fig1Data j + δ) = fig1Labels j := by
  obtain ⟨h0, h1⟩ := mem_lpTop_two_ball_iff.mp hδ
  obtain ⟨h0l, h0u⟩ := abs_le.mp h0; obtain ⟨h1l, h1u⟩ := abs_le.mp h1
  fin_cases j <;>
    (rw [ensemblePredict_def, ensembleVoteSum_def, Fin.sum_univ_three]
     simp only [hyperplanePredict_def, binarySign_def, eval_score_two, Pi.add_apply,
       fig1EnsembleW_def, fig1EnsembleB_def, fig1Data_def, fig1Labels_def]
     norm_num; split_ifs <;> linarith)

/-- Existence of three hyperplanes in `ℝ²` classifying all $\ell_\infty$ radius-`1` perturbations
of `(fig1Data, fig1Labels)` correctly via majority vote. -/
theorem exists_three_hyperplanes_fig1 :
    ∃ (w : Fin 3 → Fin 2 → ℝ) (b : Fin 3 → ℝ), ∀ (j : Fin 3),
      ∀ δ ∈ uncertaintySet (lpSeminorm ∞ 2) 1,
        ensemblePredict w b (fig1Data j + δ) = fig1Labels j :=
  ⟨fig1EnsembleW, fig1EnsembleB, fun j _ hδ ↦ ensemblePredict_fig1_eq_labels j hδ⟩

/-! ### Boosting sample weights, foolable hyperplanes, and iterative training -/

section BoostingAndFoolable

variable {t m n : ℕ}

/-- Boosting agreement score `γ^t = t + y * ∑_{i=1}^t sgn(w_iᵀ x̄ + b_i)` after `t` hyperplanes. -/
noncomputable def ensembleGamma (y : ℝ) (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ)
    (xBar : Fin n → ℝ) : ℝ := (t : ℝ) + y * ensembleVoteSum w b xBar

theorem ensembleGamma_def (y : ℝ) (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ) (xBar : Fin n → ℝ) :
    ensembleGamma y w b xBar = (t : ℝ) + y * ensembleVoteSum w b xBar := by rfl

/-- Boosting sample weight `λ^t = 1 / (1 + γ^t)` assigned to perturbed sample `(x̄, y)`. -/
noncomputable def ensembleLambda (y : ℝ) (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ)
    (xBar : Fin n → ℝ) : ℝ := 1 / (1 + ensembleGamma y w b xBar)

theorem ensembleLambda_def (y : ℝ) (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ) (xBar : Fin n → ℝ) :
    ensembleLambda y w b xBar = 1 / (1 + ensembleGamma y w b xBar) := by rfl

/-- For a binary label `y`, `ensembleGamma` equals twice the count of hyperplanes predicting `y`. -/
theorem ensembleGamma_eq_two_mul_correctCard {y : ℝ} (hy : IsBinaryLabel y)
    (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ) (xBar : Fin n → ℝ) :
    ensembleGamma y w b xBar =
      2 * ((Finset.univ.filter fun i : Fin t ↦
        hyperplanePredict (w i) (b i) xBar = y).card : ℝ) := by
  rw [ensembleGamma_def, mul_ensembleVoteSum_eq_two_mul_correctCard_sub hy]; ring

/-- Expresses `ensembleGamma` in terms of the number of misclassifying hyperplanes. -/
theorem ensembleGamma_eq_two_mul_sub_wrongCard {y : ℝ} (hy : IsBinaryLabel y)
    (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ) (xBar : Fin n → ℝ) :
    ensembleGamma y w b xBar =
      2 * (t : ℝ) - 2 * ((Finset.univ.filter fun i : Fin t ↦
        hyperplanePredict (w i) (b i) xBar ≠ y).card : ℝ) := by
  rw [ensembleGamma_def, mul_ensembleVoteSum_eq_sub_two_mul_wrongCard hy]; ring

/-- For a binary label `y`, `ensembleGamma y w b xBar` lies in `[0, 2 * t]`. -/
theorem ensembleGamma_mem_Icc {y : ℝ} (hy : IsBinaryLabel y) (w : Fin t → Fin n → ℝ)
    (b : Fin t → ℝ) (xBar : Fin n → ℝ) :
    ensembleGamma y w b xBar ∈ Set.Icc (0 : ℝ) (2 * (t : ℝ)) := by
  rw [ensembleGamma_eq_two_mul_correctCard hy]
  have hle : (Finset.univ.filter fun i : Fin t ↦
      hyperplanePredict (w i) (b i) xBar = y).card ≤ t := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin t)) _
  have hcast : ((Finset.univ.filter fun i : Fin t ↦
      hyperplanePredict (w i) (b i) xBar = y).card : ℝ) ≤ (t : ℝ) := by exact_mod_cast hle
  exact ⟨by positivity, by linarith⟩

/-- `ensembleGamma y w b xBar = 0` holds iff all `t` hyperplanes misclassify `xBar` as `-y`. -/
theorem ensembleGamma_eq_zero_iff {y : ℝ} (hy : IsBinaryLabel y) (w : Fin t → Fin n → ℝ)
    (b : Fin t → ℝ) (xBar : Fin n → ℝ) :
    ensembleGamma y w b xBar = 0 ↔ ∀ i : Fin t, hyperplanePredict (w i) (b i) xBar = -y := by
  rw [ensembleGamma_eq_two_mul_correctCard hy, mul_eq_zero,
    or_iff_right (by norm_num : (2 : ℝ) ≠ 0), Nat.cast_eq_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  exact ⟨fun h i ↦ (hyperplanePredict_eq_neg_iff_ne hy _ _ _).mpr (h (Finset.mem_univ i)),
    fun h i _ ↦ (hyperplanePredict_eq_neg_iff_ne hy _ _ _).mp (h i)⟩

/-- `ensembleGamma y w b xBar = 2 * t` holds iff all `t` hyperplanes classify `xBar` as `y`. -/
theorem ensembleGamma_eq_two_mul_iff {y : ℝ} (hy : IsBinaryLabel y) (w : Fin t → Fin n → ℝ)
    (b : Fin t → ℝ) (xBar : Fin n → ℝ) :
    ensembleGamma y w b xBar = 2 * (t : ℝ) ↔
      ∀ i : Fin t, hyperplanePredict (w i) (b i) xBar = y := by
  rw [ensembleGamma_eq_two_mul_sub_wrongCard hy]
  have h0 : 2 * (t : ℝ) - 2 * ((Finset.univ.filter fun i : Fin t ↦
      hyperplanePredict (w i) (b i) xBar ≠ y).card : ℝ) = 2 * (t : ℝ) ↔
      (Finset.univ.filter fun i : Fin t ↦ hyperplanePredict (w i) (b i) xBar ≠ y).card = 0 :=
    ⟨fun h ↦ Nat.cast_eq_zero.mp (by linarith :
      ((Finset.univ.filter fun i : Fin t ↦ hyperplanePredict (w i) (b i) xBar ≠ y).card : ℝ) = 0),
      fun h ↦ by simp [h]⟩
  rw [h0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h i ↦ not_not.mp (h (Finset.mem_univ i)), fun h i _ ↦ not_not.mpr (h i)⟩

/-- For a binary label `y`, `ensembleLambda y w b xBar` is strictly positive. -/
theorem ensembleLambda_pos {y : ℝ} (hy : IsBinaryLabel y) (w : Fin t → Fin n → ℝ)
    (b : Fin t → ℝ) (xBar : Fin n → ℝ) : 0 < ensembleLambda y w b xBar :=
  ensembleLambda_def y w b xBar ▸
    one_div_pos.mpr (by linarith [(ensembleGamma_mem_Icc hy w b xBar).1])

/-- For a binary label `y`, `ensembleLambda y w b xBar` lies in `[1 / (1 + 2 * t), 1]`. -/
theorem ensembleLambda_mem_Icc {y : ℝ} (hy : IsBinaryLabel y) (w : Fin t → Fin n → ℝ)
    (b : Fin t → ℝ) (xBar : Fin n → ℝ) :
    ensembleLambda y w b xBar ∈ Set.Icc (1 / (1 + 2 * (t : ℝ))) 1 := by
  obtain ⟨h0, h2t⟩ := ensembleGamma_mem_Icc hy w b xBar; rw [ensembleLambda_def]
  exact ⟨one_div_le_one_div_of_le (by linarith) (by linarith),
    (div_le_one (by linarith)).mpr (by linarith)⟩

/-- Strict antitonicity of `ensembleLambda` in the number of hyperplanes classifying correctly. -/
theorem ensembleLambda_lt_ensembleLambda_iff {t₁ t₂ : ℕ} {y₁ y₂ : ℝ}
    (hy₁ : IsBinaryLabel y₁) (hy₂ : IsBinaryLabel y₂)
    (w₁ : Fin t₁ → Fin n → ℝ) (b₁ : Fin t₁ → ℝ) (xBar₁ : Fin n → ℝ)
    (w₂ : Fin t₂ → Fin n → ℝ) (b₂ : Fin t₂ → ℝ) (xBar₂ : Fin n → ℝ) :
    ensembleLambda y₁ w₁ b₁ xBar₁ < ensembleLambda y₂ w₂ b₂ xBar₂ ↔
      (Finset.univ.filter fun i : Fin t₂ ↦ hyperplanePredict (w₂ i) (b₂ i) xBar₂ = y₂).card <
        (Finset.univ.filter fun i : Fin t₁ ↦ hyperplanePredict (w₁ i) (b₁ i) xBar₁ = y₁).card := by
  have hg₁ := (ensembleGamma_mem_Icc hy₁ w₁ b₁ xBar₁).1
  have hg₂ := (ensembleGamma_mem_Icc hy₂ w₂ b₂ xBar₂).1
  rw [ensembleLambda_def, ensembleLambda_def, one_div_lt_one_div (by linarith) (by linarith),
    ensembleGamma_eq_two_mul_correctCard hy₁, ensembleGamma_eq_two_mul_correctCard hy₂]
  refine ⟨fun h ↦ Nat.cast_lt.mp (by linarith :
    ((Finset.univ.filter fun i : Fin t₂ ↦
      hyperplanePredict (w₂ i) (b₂ i) xBar₂ = y₂).card : ℝ) < _), fun h ↦ ?_⟩
  have hlt : ((Finset.univ.filter fun i : Fin t₂ ↦
      hyperplanePredict (w₂ i) (b₂ i) xBar₂ = y₂).card : ℝ) <
      ((Finset.univ.filter fun i : Fin t₁ ↦
        hyperplanePredict (w₁ i) (b₁ i) xBar₁ = y₁).card : ℝ) := by exact_mod_cast h
  linarith

/-- Perturbation `δ` *fools* hyperplane `(w, b)` on `(x, y)` when `y * (wᵀ (x + δ) + b) < 0`. -/
def FoolsHyperplane (y : ℝ) (x w : Fin n → ℝ) (b : ℝ) (δ : Fin n → ℝ) : Prop :=
  y * hyperplaneScore w b (x + δ) < 0

@[simp, grind =]
theorem foolsHyperplane_iff {y : ℝ} {x w : Fin n → ℝ} {b : ℝ} {δ : Fin n → ℝ} :
    FoolsHyperplane y x w b δ ↔ y * hyperplaneScore w b (x + δ) < 0 := by rfl

/-- If `δ` fools `(w, b)` on `(x, y)` for a binary label `y`, then `(w, b)` predicts `-y`. -/
theorem FoolsHyperplane.hyperplanePredict_eq_neg {y : ℝ} (hy : IsBinaryLabel y)
    {x w : Fin n → ℝ} {b : ℝ} {δ : Fin n → ℝ} (hf : FoolsHyperplane y x w b δ) :
    hyperplanePredict w b (x + δ) = -y := by
  rw [hyperplanePredict_def, ← hy.mul_binarySign_eq_neg_one_iff]
  exact hy.mul_binarySign_of_mul_neg (foolsHyperplane_iff.mp hf)

/-- Fooling `(w, b)` on `(x, y)` causes misclassification `hyperplanePredict w b (x + δ) ≠ y`. -/
theorem FoolsHyperplane.hyperplanePredict_ne {y : ℝ} (hy : IsBinaryLabel y)
    {x w : Fin n → ℝ} {b : ℝ} {δ : Fin n → ℝ} (hf : FoolsHyperplane y x w b δ) :
    hyperplanePredict w b (x + δ) ≠ y :=
  (hyperplanePredict_eq_neg_iff_ne hy w b (x + δ)).mp (hf.hyperplanePredict_eq_neg hy)

/-- Off `hyperplane w b`, `FoolsHyperplane` holds iff `hyperplanePredict w b (x + δ) ≠ y`. -/
theorem foolsHyperplane_iff_hyperplanePredict_ne_of_notMem_hyperplane {y : ℝ}
    (hy : IsBinaryLabel y) {x w : Fin n → ℝ} {b : ℝ} {δ : Fin n → ℝ}
    (hmem : x + δ ∉ hyperplane w b) :
    FoolsHyperplane y x w b δ ↔ hyperplanePredict w b (x + δ) ≠ y := by
  refine ⟨fun hf ↦ hf.hyperplanePredict_ne hy, fun hne ↦ ?_⟩
  rw [foolsHyperplane_iff]
  have hscore_ne : hyperplaneScore w b (x + δ) ≠ 0 := by simpa [mem_hyperplane] using hmem
  rcases isBinaryLabel_iff.mp hy with rfl | rfl
  · rw [one_mul]; by_contra hge
    exact hne (by rw [hyperplanePredict_def, binarySign_of_nonneg (not_lt.mp hge)])
  · have hgt : 0 < hyperplaneScore w b (x + δ) := by
      by_contra hle
      exact hne (by rw [hyperplanePredict_def,
        binarySign_of_neg (lt_of_le_of_ne (not_lt.mp hle) hscore_ne)])
    linarith

/-- Hyperplane `(w, b)` is *foolable* on `(x, y)` within `uncertaintySet N r`. -/
def IsFoolable (N : Seminorm ℝ (Fin n → ℝ)) (r y : ℝ) (x w : Fin n → ℝ) (b : ℝ) : Prop :=
  ∃ δ ∈ uncertaintySet N r, FoolsHyperplane y x w b δ

@[simp, grind =]
theorem isFoolable_iff {N : Seminorm ℝ (Fin n → ℝ)} {r y : ℝ} {x w : Fin n → ℝ} {b : ℝ} :
    IsFoolable N r y x w b ↔ ∃ δ ∈ uncertaintySet N r, FoolsHyperplane y x w b δ := by rfl

/-- Under `[IsDefinite N]`, `0 ≤ r`, and `IsBinaryLabel y`, `(w, b)` is foolable iff the supremum
of `-y * (wᵀ (x + δ) + b)` over `uncertaintySet N r` is strictly positive. -/
theorem isFoolable_iff_sSup_pos (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N] {r : ℝ} (hr : 0 ≤ r)
    {y : ℝ} (hy : IsBinaryLabel y) (x w : Fin n → ℝ) (b : ℝ) :
    IsFoolable N r y x w b ↔
      0 < sSup ((fun δ : Fin n → ℝ ↦ -y * hyperplaneScore w b (x + δ)) '' uncertaintySet N r) := by
  have hG := isGreatest_neg_signedScore_uncertaintySet N hr hy w b x
  rw [hG.csSup_eq]; obtain ⟨⟨δ₀, hδ₀, hδ₀_eq⟩, hmax⟩ := hG; dsimp only at hδ₀_eq
  refine ⟨fun ⟨δ, hδ, hf⟩ ↦ ?_, fun hpos ↦ ⟨δ₀, hδ₀, by rw [foolsHyperplane_iff]; linarith⟩⟩
  exact (by linarith [foolsHyperplane_iff.mp hf] :
    0 < -y * hyperplaneScore w b (x + δ)).trans_le (hmax ⟨δ, hδ, rfl⟩)

/-- Closed-form dual-norm criterion: `IsFoolable ↔ 0 < -y * hyperplaneScore w b x + r * dualNorm`.
-/
theorem isFoolable_iff_dualNorm_pos (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N] {r : ℝ}
    (hr : 0 ≤ r) {y : ℝ} (hy : IsBinaryLabel y) (x w : Fin n → ℝ) (b : ℝ) :
    IsFoolable N r y x w b ↔ 0 < -y * hyperplaneScore w b x + r * dualNorm N w := by
  rw [isFoolable_iff_sSup_pos N hr hy x w b, sSup_neg_signedScore_uncertaintySet N hr hy w b x]

/-- Subset of indices `i : Fin t` whose hyperplane `(w i, b i)` is foolable on `(x, y)`. -/
noncomputable def foolableIndices (N : Seminorm ℝ (Fin n → ℝ)) (r y : ℝ) (x : Fin n → ℝ)
    (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ) : Finset (Fin t) :=
  @Finset.filter (Fin t) (fun i ↦ IsFoolable N r y x (w i) (b i)) (Classical.decPred _) Finset.univ

@[simp, grind =]
theorem mem_foolableIndices {N : Seminorm ℝ (Fin n → ℝ)} {r y : ℝ} {x : Fin n → ℝ}
    {w : Fin t → Fin n → ℝ} {b : Fin t → ℝ} {i : Fin t} :
    i ∈ foolableIndices N r y x w b ↔ IsFoolable N r y x (w i) (b i) := by simp [foolableIndices]

/-- Normal vectors `(w_{i_1}, ..., w_{i_p})` of the filtered foolable sub-ensemble. -/
noncomputable def foolableSubW (N : Seminorm ℝ (Fin n → ℝ)) (r y : ℝ) (x : Fin n → ℝ)
    (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ) :
    Fin (foolableIndices N r y x w b).card → Fin n → ℝ :=
  fun l ↦ w ((foolableIndices N r y x w b).orderEmbOfFin rfl l)

/-- Bias terms `(b_{i_1}, ..., b_{i_p})` of the filtered foolable sub-ensemble. -/
noncomputable def foolableSubB (N : Seminorm ℝ (Fin n → ℝ)) (r y : ℝ) (x : Fin n → ℝ)
    (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ) :
    Fin (foolableIndices N r y x w b).card → ℝ :=
  fun l ↦ b ((foolableIndices N r y x w b).orderEmbOfFin rfl l)

/-- Adversarial perturbation `δ^j` returned at step `t` by applying `adv` to foolable hyperplanes.
-/
noncomputable def algPerturbation (N : Seminorm ℝ (Fin n → ℝ)) (r : Fin m → ℝ)
    (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (adv : ∀ s : ℕ, (Fin s → Fin n → ℝ) → (Fin s → ℝ) → Fin m → Fin n → ℝ)
    (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ) (j : Fin m) : Fin n → ℝ :=
  adv (foolableIndices N (r j) (y j) (x j) w b).card
    (foolableSubW N (r j) (y j) (x j) w b) (foolableSubB N (r j) (y j) (x j) w b) j

/-- Definitional unfolding of `algPerturbation`. -/
theorem algPerturbation_def (N : Seminorm ℝ (Fin n → ℝ)) (r : Fin m → ℝ)
    (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (adv : ∀ s : ℕ, (Fin s → Fin n → ℝ) → (Fin s → ℝ) → Fin m → Fin n → ℝ)
    (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ) (j : Fin m) :
    algPerturbation N r x y adv w b j =
      adv (foolableIndices N (r j) (y j) (x j) w b).card
        (foolableSubW N (r j) (y j) (x j) w b) (foolableSubB N (r j) (y j) (x j) w b) j := by rfl

/-- Perturbed training point `x̄^j = x^j + δ^j` constructed at step `t` for sample `j`. -/
noncomputable def algPerturbedData (N : Seminorm ℝ (Fin n → ℝ)) (r : Fin m → ℝ)
    (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (adv : ∀ s : ℕ, (Fin s → Fin n → ℝ) → (Fin s → ℝ) → Fin m → Fin n → ℝ)
    (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ) (j : Fin m) : Fin n → ℝ :=
  x j + algPerturbation N r x y adv w b j

/-- Definitional unfolding of `algPerturbedData`. -/
theorem algPerturbedData_def (N : Seminorm ℝ (Fin n → ℝ)) (r : Fin m → ℝ)
    (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (adv : ∀ s : ℕ, (Fin s → Fin n → ℝ) → (Fin s → ℝ) → Fin m → Fin n → ℝ)
    (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ) (j : Fin m) :
    algPerturbedData N r x y adv w b j = x j + algPerturbation N r x y adv w b j := by rfl

/-- Sample weight vector `λ_j^t = ensembleLambda (y j) w b x̄^j` passed to `(SVM)` at step `t`. -/
noncomputable def algSampleWeights (N : Seminorm ℝ (Fin n → ℝ)) (r : Fin m → ℝ)
    (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (adv : ∀ s : ℕ, (Fin s → Fin n → ℝ) → (Fin s → ℝ) → Fin m → Fin n → ℝ)
    (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ) (j : Fin m) : ℝ :=
  ensembleLambda (y j) w b (algPerturbedData N r x y adv w b j)

/-- Definitional unfolding of `algSampleWeights`. -/
theorem algSampleWeights_def (N : Seminorm ℝ (Fin n → ℝ)) (r : Fin m → ℝ)
    (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (adv : ∀ s : ℕ, (Fin s → Fin n → ℝ) → (Fin s → ℝ) → Fin m → Fin n → ℝ)
    (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ) (j : Fin m) :
    algSampleWeights N r x y adv w b j =
      ensembleLambda (y j) w b (algPerturbedData N r x y adv w b j) := by rfl

/-- All boosting sample weights `algSampleWeights` are strictly positive for binary labels `y`. -/
theorem algSampleWeights_pos (N : Seminorm ℝ (Fin n → ℝ)) (r : Fin m → ℝ)
    (x : Fin m → Fin n → ℝ) {y : Fin m → ℝ} (hy : ∀ j : Fin m, IsBinaryLabel (y j))
    (adv : ∀ s : ℕ, (Fin s → Fin n → ℝ) → (Fin s → ℝ) → Fin m → Fin n → ℝ)
    (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ) (j : Fin m) :
    0 < algSampleWeights N r x y adv w b j :=
  ensembleLambda_pos (hy j) w b (algPerturbedData N r x y adv w b j)

/-- Single boosting iteration of the Robust Ensemble Method: filters foolable hyperplanes, perturbs
each sample `x^j` to `x̄^j`, computes `λ_j^t`, and selects `(w_{t+1}, b_{t+1})` minimizing `(SVM)`.
-/
noncomputable def robustEnsembleStep (N : Seminorm ℝ (Fin n → ℝ)) (r : Fin m → ℝ)
    (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (adv : ∀ s : ℕ, (Fin s → Fin n → ℝ) → (Fin s → ℝ) → Fin m → Fin n → ℝ)
    (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ) : (Fin n → ℝ) × ℝ :=
  let c := algSampleWeights N r x y adv w b
  let xBar := algPerturbedData N r x y adv w b
  let P : ((Fin n → ℝ) × ℝ) → Prop := fun wb ↦
    IsLeast (Set.range fun p : (Fin n → ℝ) × ℝ ↦ svmObjective c xBar y p.1 p.2)
      (svmObjective c xBar y wb.1 wb.2)
  @dite _ (∃ wb, P wb) (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ (0, 0))

/-- For binary labels `y`, `robustEnsembleStep` returns a global minimizer of `svmObjective`. -/
theorem isLeast_svmObjective_robustEnsembleStep (N : Seminorm ℝ (Fin n → ℝ))
    (r : Fin m → ℝ) (x : Fin m → Fin n → ℝ) {y : Fin m → ℝ}
    (hy : ∀ j : Fin m, IsBinaryLabel (y j))
    (adv : ∀ s : ℕ, (Fin s → Fin n → ℝ) → (Fin s → ℝ) → Fin m → Fin n → ℝ)
    (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ) :
    IsLeast
      (Set.range fun p : (Fin n → ℝ) × ℝ ↦
        svmObjective (algSampleWeights N r x y adv w b)
          (algPerturbedData N r x y adv w b) y p.1 p.2)
      (svmObjective (algSampleWeights N r x y adv w b) (algPerturbedData N r x y adv w b) y
        (robustEnsembleStep N r x y adv w b).1 (robustEnsembleStep N r x y adv w b).2) := by
  have hc : ∀ j : Fin m, 0 ≤ algSampleWeights N r x y adv w b j := fun j ↦
    (algSampleWeights_pos N r x hy adv w b j).le
  have hex := exists_isLeast_svmObjective hc (algPerturbedData N r x y adv w b) y
  simp only [robustEnsembleStep, hex, ↓reduceDIte]; exact Classical.choose_spec hex

/-- Whenever `adv` returns perturbations in `uncertaintySet N (r j)`, `algPerturbedData - x` lies
in `uncertaintySet N (r j)`. -/
theorem algPerturbedData_sub_mem_uncertaintySet (N : Seminorm ℝ (Fin n → ℝ))
    (r : Fin m → ℝ) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    {adv : ∀ s : ℕ, (Fin s → Fin n → ℝ) → (Fin s → ℝ) → Fin m → Fin n → ℝ}
    (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ)
    (hadv : ∀ j : Fin m, algPerturbation N r x y adv w b j ∈ uncertaintySet N (r j))
    (j : Fin m) : algPerturbedData N r x y adv w b j - x j ∈ uncertaintySet N (r j) := by
  simpa [algPerturbedData] using hadv j

end BoostingAndFoolable

/-! ### Exact Adversarial Problem: counts, ensemble fooling, and Big-$M$ MIP -/

section ExactAdversarial

variable {k n : ℕ}

/-- Number of hyperplanes strictly fooled (`y * hyperplaneScore (w i) (b i) (x + δ) < 0`) by `δ`. -/
noncomputable def fooledCount (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) (δ : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ y * hyperplaneScore (w i) (b i) (x + δ) < 0).card

theorem fooledCount_def (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ)
    (δ : Fin n → ℝ) : fooledCount y x w b δ =
      (Finset.univ.filter fun i : Fin k ↦ y * hyperplaneScore (w i) (b i) (x + δ) < 0).card := by
  rfl

/-- Number of hyperplanes not fooled (`0 ≤ y * hyperplaneScore (w i) (b i) (x + δ)`) by `δ`. -/
noncomputable def nonFooledCount (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) (δ : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ 0 ≤ y * hyperplaneScore (w i) (b i) (x + δ)).card

theorem nonFooledCount_def (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ)
    (δ : Fin n → ℝ) : nonFooledCount y x w b δ =
      (Finset.univ.filter fun i : Fin k ↦ 0 ≤ y * hyperplaneScore (w i) (b i) (x + δ)).card := by
  rfl

private lemma card_predict_one_eq_nonFooled (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) (δ : Fin n → ℝ) :
    (Finset.univ.filter fun i : Fin k ↦ hyperplanePredict (w i) (b i) (x + δ) = 1).card =
      nonFooledCount 1 x w b δ := by
  rw [nonFooledCount_def]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_mul, hyperplanePredict_def,
    binarySign_def]
  split_ifs with h
  · simp [h]
  · simp [h]; norm_num

/-- Number of hyperplanes weakly fooled (`y * hyperplaneScore (w i) (b i) (x + δ) ≤ 0`) by `δ`. -/
noncomputable def weakFooledCount (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) (δ : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ y * hyperplaneScore (w i) (b i) (x + δ) ≤ 0).card

theorem weakFooledCount_def (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ)
    (δ : Fin n → ℝ) : weakFooledCount y x w b δ =
      (Finset.univ.filter fun i : Fin k ↦ y * hyperplaneScore (w i) (b i) (x + δ) ≤ 0).card := by
  rfl

/-- Number of hyperplanes with strictly positive signed score `0 < y * hyperplaneScore` at `x + δ`.
-/
noncomputable def strictNonFooledCount (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) (δ : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ 0 < y * hyperplaneScore (w i) (b i) (x + δ)).card

theorem strictNonFooledCount_def (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ)
    (δ : Fin n → ℝ) : strictNonFooledCount y x w b δ =
      (Finset.univ.filter fun i : Fin k ↦ 0 < y * hyperplaneScore (w i) (b i) (x + δ)).card := by
  rfl

/-- `fooledCount` and `nonFooledCount` partition the `k` hyperplanes. -/
theorem fooledCount_add_nonFooledCount (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) (δ : Fin n → ℝ) : fooledCount y x w b δ + nonFooledCount y x w b δ = k :=
  card_filter_compl _ _ fun _ ↦ not_lt.symm

/-- `weakFooledCount` and `strictNonFooledCount` partition the `k` hyperplanes. -/
theorem weakFooledCount_add_strictNonFooledCount (y : ℝ) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (δ : Fin n → ℝ) :
    weakFooledCount y x w b δ + strictNonFooledCount y x w b δ = k :=
  card_filter_compl _ _ fun _ ↦ not_le.symm

/-- Every strictly fooled hyperplane is weakly fooled: `fooledCount ≤ weakFooledCount`. -/
theorem fooledCount_le_weakFooledCount (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) (δ : Fin n → ℝ) : fooledCount y x w b δ ≤ weakFooledCount y x w b δ :=
  Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i,
    (Finset.mem_filter.mp hi).2.le⟩

/-- `strictNonFooledCount ≤ nonFooledCount` for every perturbation `δ`. -/
theorem strictNonFooledCount_le_nonFooledCount (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) (δ : Fin n → ℝ) :
    strictNonFooledCount y x w b δ ≤ nonFooledCount y x w b δ := by
  have := fooledCount_add_nonFooledCount y x w b δ
  have := weakFooledCount_add_strictNonFooledCount y x w b δ
  have := fooledCount_le_weakFooledCount y x w b δ; omega

/-- Pre-filtering to `(foolableSubW, foolableSubB)` preserves `fooledCount` on `uncertaintySet`. -/
theorem fooledCount_foolableSub_eq_fooledCount {t : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) (r y : ℝ)
    (x : Fin n → ℝ) (w : Fin t → Fin n → ℝ) (b : Fin t → ℝ) {δ : Fin n → ℝ}
    (hδ : δ ∈ uncertaintySet N r) :
    fooledCount y x (foolableSubW N r y x w b) (foolableSubB N r y x w b) δ =
      fooledCount y x w b δ := by
  rw [fooledCount_def, fooledCount_def]
  let S := foolableIndices N r y x w b
  rw [← Finset.card_map (S.orderEmbOfFin rfl).toEmbedding]
  congr 1; ext i; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding]
  refine ⟨fun ⟨l, hl, hli⟩ ↦ hli ▸ hl, fun hi ↦ ?_⟩
  have hiS : i ∈ (S : Set (Fin t)) := mem_foolableIndices.mpr ⟨δ, hδ, foolsHyperplane_iff.mpr hi⟩
  rw [← Finset.range_orderEmbOfFin S rfl] at hiS
  obtain ⟨l, rfl⟩ := hiS; exact ⟨l, hi, rfl⟩

/-- Perturbation `δ` *fools the ensemble model* when `k < 2 * fooledCount y x w b δ`. -/
def FoolsEnsemble (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ)
    (δ : Fin n → ℝ) : Prop := k < 2 * fooledCount y x w b δ

@[simp, grind =]
theorem foolsEnsemble_iff {y : ℝ} {x : Fin n → ℝ} {w : Fin k → Fin n → ℝ} {b : Fin k → ℝ}
    {δ : Fin n → ℝ} : FoolsEnsemble y x w b δ ↔ k < 2 * fooledCount y x w b δ := by rfl

/-- Ceiling-in-`ℤ` form of `FoolsEnsemble`: `(⌈((k : ℝ) + 1) / 2⌉ : ℤ) ≤ fooledCount`. -/
theorem foolsEnsemble_iff_intCeil_le {y : ℝ} {x : Fin n → ℝ} {w : Fin k → Fin n → ℝ}
    {b : Fin k → ℝ} {δ : Fin n → ℝ} :
    FoolsEnsemble y x w b δ ↔ (⌈((k : ℝ) + 1) / 2⌉ : ℤ) ≤ (fooledCount y x w b δ : ℤ) := by
  rw [foolsEnsemble_iff, Int.ceil_le, Int.cast_natCast, half_add_one_le_iff]

/-- Non-fooled floor form of `FoolsEnsemble`: `(nonFooledCount : ℤ) ≤ ⌊((k : ℝ) - 1) / 2⌋`. -/
theorem foolsEnsemble_iff_nonFooledCount_le_intFloor {y : ℝ} {x : Fin n → ℝ}
    {w : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {δ : Fin n → ℝ} :
    FoolsEnsemble y x w b δ ↔ (nonFooledCount y x w b δ : ℤ) ≤ ⌊((k : ℝ) - 1) / 2⌋ := by
  rw [foolsEnsemble_iff, Int.le_floor, Int.cast_natCast, le_sub_one_half_iff]
  have := fooledCount_add_nonFooledCount y x w b δ; omega

/-- Fooling the ensemble model forces majority-vote misclassification `ensemblePredict = -y`. -/
theorem FoolsEnsemble.ensemblePredict_eq_neg {y : ℝ} (hy : IsBinaryLabel y) {x : Fin n → ℝ}
    {w : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {δ : Fin n → ℝ} (hf : FoolsEnsemble y x w b δ) :
    ensemblePredict w b (x + δ) = -y := by
  have hle : fooledCount y x w b δ ≤
      (Finset.univ.filter fun i : Fin k ↦ hyperplanePredict (w i) (b i) (x + δ) = -y).card :=
    Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      (foolsHyperplane_iff.mpr (Finset.mem_filter.mp hi).2).hyperplanePredict_eq_neg hy⟩
  exact (ensemblePredict_eq_neg_of_majority_neg hy
    (lt_of_lt_of_le (foolsEnsemble_iff.mp hf) (Nat.mul_le_mul_left 2 hle))).1

/-- Fooling the ensemble model causes `ensemblePredict w b (x + δ) ≠ y`. -/
theorem FoolsEnsemble.ensemblePredict_ne {y : ℝ} (hy : IsBinaryLabel y) {x : Fin n → ℝ}
    {w : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {δ : Fin n → ℝ} (hf : FoolsEnsemble y x w b δ) :
    ensemblePredict w b (x + δ) ≠ y := by
  rw [hf.ensemblePredict_eq_neg hy]; rcases isBinaryLabel_iff.mp hy with rfl | rfl <;> norm_num

/-- When `0 ≤ r`, `fooledCount` attains its maximum on `uncertaintySet N r`. -/
theorem exists_isGreatest_fooledCount (N : Seminorm ℝ (Fin n → ℝ)) {r : ℝ} (hr : 0 ≤ r) (y : ℝ)
    (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    ∃ δ ∈ uncertaintySet N r,
      IsGreatest ((fooledCount y x w b) '' uncertaintySet N r) (fooledCount y x w b δ) :=
  exists_isGreatest_nat_of_bdd (nonempty_uncertaintySet N hr) (fooledCount y x w b) k fun δ _ ↦ by
    have := fooledCount_add_nonFooledCount y x w b δ; omega

/-- When `0 ≤ r`, `nonFooledCount` attains its minimum on `uncertaintySet N r`. -/
theorem exists_isLeast_nonFooledCount (N : Seminorm ℝ (Fin n → ℝ)) {r : ℝ} (hr : 0 ≤ r) (y : ℝ)
    (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    ∃ δ ∈ uncertaintySet N r,
      IsLeast ((nonFooledCount y x w b) '' uncertaintySet N r) (nonFooledCount y x w b δ) :=
  exists_isLeast_nat_of_bdd (nonempty_uncertaintySet N hr) (nonFooledCount y x w b) k fun δ _ ↦ by
    have := fooledCount_add_nonFooledCount y x w b δ; omega

/-- Minimum number of non-fooled hyperplanes over `uncertaintySet N r`. -/
noncomputable def minNonFooledCount (N : Seminorm ℝ (Fin n → ℝ)) (r y : ℝ) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) : ℕ :=
  sInf ((nonFooledCount y x w b) '' uncertaintySet N r)

/-- When `0 ≤ r`, `minNonFooledCount` is the least element of `nonFooledCount '' uncertaintySet`.
-/
theorem isLeast_minNonFooledCount (N : Seminorm ℝ (Fin n → ℝ)) {r : ℝ} (hr : 0 ≤ r) (y : ℝ)
    (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    IsLeast ((nonFooledCount y x w b) '' uncertaintySet N r)
      (minNonFooledCount N r y x w b) := by
  obtain ⟨δ₀, _, hL⟩ := exists_isLeast_nonFooledCount N hr y x w b
  rwa [minNonFooledCount, hL.csInf_eq]

/-- Maximum Euclidean norm `R = sup {‖δ‖₂ | δ ∈ uncertaintySet N r}` over `uncertaintySet N r`. -/
noncomputable def maxEuclideanRadius (N : Seminorm ℝ (Fin n → ℝ)) (r : ℝ) : ℝ :=
  sSup ((fun δ : Fin n → ℝ ↦ ‖WithLp.toLp 2 δ‖) '' uncertaintySet N r)

theorem maxEuclideanRadius_def (N : Seminorm ℝ (Fin n → ℝ)) (r : ℝ) :
    maxEuclideanRadius N r =
      sSup ((fun δ : Fin n → ℝ ↦ ‖WithLp.toLp 2 δ‖) '' uncertaintySet N r) := by rfl

/-- Under `[IsDefinite N]` and `0 ≤ r`, `maxEuclideanRadius N r` is attained on
`uncertaintySet N r`. -/
theorem isGreatest_maxEuclideanRadius (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N] {r : ℝ}
    (hr : 0 ≤ r) : IsGreatest ((fun δ : Fin n → ℝ ↦ ‖WithLp.toLp 2 δ‖) '' uncertaintySet N r)
      (maxEuclideanRadius N r) := by
  have hcont : Continuous (fun δ : Fin n → ℝ ↦ ‖WithLp.toLp 2 δ‖) := by
    rw [funext fun δ ↦ (lpSeminorm_apply 2 n δ).symm]; exact continuous_seminorm (lpSeminorm 2 n)
  obtain ⟨δ₀, hδ₀, hmax⟩ := (isCompact_uncertaintySet N r).exists_isMaxOn
    (nonempty_uncertaintySet N hr) hcont.continuousOn
  have hG : IsGreatest ((fun δ : Fin n → ℝ ↦ ‖WithLp.toLp 2 δ‖) '' uncertaintySet N r)
      ‖WithLp.toLp 2 δ₀‖ := ⟨⟨δ₀, hδ₀, rfl⟩, fun _ ⟨δ, hδ, h⟩ ↦ h ▸ hmax hδ⟩
  rwa [maxEuclideanRadius_def, hG.csSup_eq]

/-- Big-$M$ constant `M_i = ‖w‖₂ * (‖x‖₂ + maxEuclideanRadius N r) + |b|` for hyperplane `(w, b)`.
-/
noncomputable def exactAdvBigM (N : Seminorm ℝ (Fin n → ℝ)) (r : ℝ) (x w : Fin n → ℝ)
    (b : ℝ) : ℝ :=
  ‖WithLp.toLp 2 w‖ * (‖WithLp.toLp 2 x‖ + maxEuclideanRadius N r) + |b|

theorem exactAdvBigM_def (N : Seminorm ℝ (Fin n → ℝ)) (r : ℝ) (x w : Fin n → ℝ) (b : ℝ) :
    exactAdvBigM N r x w b =
      ‖WithLp.toLp 2 w‖ * (‖WithLp.toLp 2 x‖ + maxEuclideanRadius N r) + |b| := by rfl

/-- Validity bound `|y * hyperplaneScore w b (x + δ)| ≤ exactAdvBigM N r x w b` on `uncertaintySet`.
-/
theorem abs_signedScore_le_exactAdvBigM (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N] {r : ℝ}
    (hr : 0 ≤ r) {y : ℝ} (hy : IsBinaryLabel y) (x w : Fin n → ℝ) (b : ℝ) {δ : Fin n → ℝ}
    (hδ : δ ∈ uncertaintySet N r) :
    |y * hyperplaneScore w b (x + δ)| ≤ exactAdvBigM N r x w b := by
  rw [abs_mul, hy.abs_eq_one, one_mul, hyperplaneScore_def, exactAdvBigM_def]
  have hcs := ChanceConstrained.abs_dotProduct_le_piLp_norm_mul 2 2 w (x + δ)
  have htri : ‖WithLp.toLp 2 (x + δ)‖ ≤ ‖WithLp.toLp 2 x‖ + maxEuclideanRadius N r := by
    rw [WithLp.toLp_add]
    exact (norm_add_le _ _).trans
      (add_le_add_right ((isGreatest_maxEuclideanRadius N hr).2 ⟨δ, hδ, rfl⟩) _)
  have hmul := mul_le_mul_of_nonneg_left htri (norm_nonneg (WithLp.toLp 2 w))
  linarith [abs_add_le (dotProduct w (x + δ)) b]

/-- Feasibility predicate for the Big-$M$ mixed-integer program modeling the Adversarial Problem. -/
def IsExactAdvMipFeasible (N : Seminorm ℝ (Fin n → ℝ)) (r y : ℝ) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (δ : Fin n → ℝ) (z : Fin k → ℝ) : Prop :=
  δ ∈ uncertaintySet N r ∧ (∀ i : Fin k, z i = 0 ∨ z i = 1) ∧
    ∀ i : Fin k, y * hyperplaneScore (w i) (b i) (x + δ) ≤ exactAdvBigM N r x (w i) (b i) * z i

@[simp, grind =]
theorem isExactAdvMipFeasible_iff {N : Seminorm ℝ (Fin n → ℝ)} {r y : ℝ} {x : Fin n → ℝ}
    {w : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {δ : Fin n → ℝ} {z : Fin k → ℝ} :
    IsExactAdvMipFeasible N r y x w b δ z ↔
      δ ∈ uncertaintySet N r ∧ (∀ i : Fin k, z i = 0 ∨ z i = 1) ∧ ∀ i : Fin k,
        y * hyperplaneScore (w i) (b i) (x + δ) ≤ exactAdvBigM N r x (w i) (b i) * z i := by rfl

/-- Objective function `∑ i : Fin k, z i` of the Big-$M$ adversarial MIP. -/
def exactAdvMipObj (z : Fin k → ℝ) : ℝ := ∑ i : Fin k, z i

@[simp, grind =]
theorem exactAdvMipObj_apply (z : Fin k → ℝ) : exactAdvMipObj z = ∑ i : Fin k, z i := by rfl

end ExactAdversarial

/-! ### Boundary counterexamples on the unit $\ell_2$ ball -/

private lemma mem_lpTwo_two_ball_iff {δ : Fin 2 → ℝ} :
    δ ∈ uncertaintySet (lpSeminorm 2 2) 1 ↔ (δ 0) ^ 2 + (δ 1) ^ 2 ≤ 1 := by
  rw [mem_uncertaintySet]
  have hnn : 0 ≤ lpSeminorm 2 2 δ := apply_nonneg _ _
  have hsq := lpSeminorm_two_sq 2 δ; rw [Fin.sum_univ_two] at hsq
  refine ⟨fun h ↦ ?_, fun h ↦ by nlinarith⟩
  have h1 : (lpSeminorm 2 2 δ) ^ 2 ≤ 1 ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg hnn, abs_one]; exact h)
  linarith

/-- Boundary counterexample on the unit $\ell_2$ ball in `ℝ²` (`k = 2`, `x = 0`, `y = 1`,
`w = ![![1, 0], ![-1, 0]]`, `b = ![0, 0]`): both hyperplanes have nonzero normal vectors and are
foolable, yet `(0, 0)` is optimal for `IsExactAdvMipFeasible` and *every* MIP optimum has
`exactAdvMipObj = 0`, `fooledCount = 0`, and `hyperplanePredict = y`, whereas `![1, 0]` fools `1`
hyperplane and `minNonFooledCount = 1 ≠ 0`. -/
theorem exactAdvMip_boundary_counterexample_foolable :
    let N := lpSeminorm 2 2
    let x : Fin 2 → ℝ := 0
    let y : ℝ := 1
    let w : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![-1, 0]]
    let b : Fin 2 → ℝ := ![0, 0]
    IsBinaryLabel y ∧ (0 : ℝ) < 1 ∧ (∀ i : Fin 2, w i ≠ 0) ∧
      (∀ i : Fin 2, IsFoolable N 1 y x (w i) (b i)) ∧
      IsExactAdvMipFeasible N 1 y x w b 0 0 ∧
      IsLeast ((fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ exactAdvMipObj p.2) ''
        {p | IsExactAdvMipFeasible N 1 y x w b p.1 p.2}) 0 ∧
      (∀ δs zs : Fin 2 → ℝ, IsExactAdvMipFeasible N 1 y x w b δs zs →
        IsLeast ((fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ exactAdvMipObj p.2) ''
          {p | IsExactAdvMipFeasible N 1 y x w b p.1 p.2}) (exactAdvMipObj zs) →
        δs 0 = 0 ∧ exactAdvMipObj zs = 0 ∧ fooledCount y x w b δs = 0 ∧
          ∀ i : Fin 2, hyperplanePredict (w i) (b i) (x + δs) = y) ∧
      (![1, 0] ∈ uncertaintySet N 1 ∧ fooledCount y x w b ![1, 0] = 1) ∧
      minNonFooledCount N 1 y x w b = 1 := by
  intro N x y w b
  have hw_ne : ∀ i : Fin 2, w i ≠ 0 := fun i ↦ by
    fin_cases i <;> intro h <;> have h0 := congr_fun h 0 <;> simp [w] at h0
  have hfool : ∀ i : Fin 2, IsFoolable N 1 y x (w i) (b i) := fun i ↦ by
    fin_cases i
    · exact ⟨![-1, 0], by rw [mem_lpTwo_two_ball_iff]; norm_num,
        by simp [foolsHyperplane_iff, eval_score_two, w, b, x, y]⟩
    · exact ⟨![1, 0], by rw [mem_lpTwo_two_ball_iff]; norm_num,
        by simp [foolsHyperplane_iff, eval_score_two, w, b, x, y]⟩
  have hfeas0 : IsExactAdvMipFeasible N 1 y x w b 0 0 :=
    ⟨zero_mem_uncertaintySet N zero_le_one, fun _ ↦ Or.inl rfl, fun i ↦ by
      fin_cases i <;> simp [eval_score_two, x, b]⟩
  have hobj_nn : ∀ p : (Fin 2 → ℝ) × (Fin 2 → ℝ),
      IsExactAdvMipFeasible N 1 y x w b p.1 p.2 → 0 ≤ exactAdvMipObj p.2 := by
    rintro ⟨δ, z⟩ ⟨_, hbin, _⟩
    exact Finset.sum_nonneg fun i _ ↦ by rcases hbin i with hz | hz <;> linarith
  have hleast0 : IsLeast ((fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ exactAdvMipObj p.2) ''
      {p | IsExactAdvMipFeasible N 1 y x w b p.1 p.2}) 0 :=
    ⟨⟨(0, 0), hfeas0, by simp⟩, fun _ ⟨p, hp, hpv⟩ ↦ hpv ▸ hobj_nn p hp⟩
  have hopt_all : ∀ δs zs : Fin 2 → ℝ, IsExactAdvMipFeasible N 1 y x w b δs zs →
      IsLeast ((fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ exactAdvMipObj p.2) ''
        {p | IsExactAdvMipFeasible N 1 y x w b p.1 p.2}) (exactAdvMipObj zs) →
      δs 0 = 0 ∧ exactAdvMipObj zs = 0 ∧ fooledCount y x w b δs = 0 ∧
        ∀ i : Fin 2, hyperplanePredict (w i) (b i) (x + δs) = y := by
    intro δs zs hfeas hleast
    have hzs0 := le_antisymm (hleast.2 ⟨(0, 0), hfeas0, by simp⟩) (hobj_nn (δs, zs) hfeas)
    obtain ⟨_, hbin, hcon⟩ := hfeas
    have hsum2 : zs 0 + zs 1 = 0 := by simpa [Fin.sum_univ_two] using hzs0
    have hz00 : zs 0 = 0 := by
      rcases hbin 0 with h0 | h0 <;> rcases hbin 1 with h1 | h1 <;> linarith
    have hz01 : zs 1 = 0 := by
      rcases hbin 0 with h0 | h0 <;> rcases hbin 1 with h1 | h1 <;> linarith
    have hc0 : δs 0 ≤ 0 := by simpa [hz00, eval_score_two, w, b, x, y] using hcon 0
    have hc1 : -δs 0 ≤ 0 := by simpa [hz01, eval_score_two, w, b, x, y] using hcon 1
    have hδ0 : δs 0 = 0 := by linarith
    have hfc : fooledCount y x w b δs = 0 := by
      rw [fooledCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; fin_cases i <;> simp [eval_score_two, w, b, x, y, hδ0]
    exact ⟨hδ0, hzs0, hfc, fun i ↦ by
      fin_cases i <;> simp [hyperplanePredict_def, eval_score_two, w, b, x, y, hδ0]⟩
  have hδ1_mem : (![1, 0] : Fin 2 → ℝ) ∈ uncertaintySet N 1 := by
    rw [mem_lpTwo_two_ball_iff]; norm_num
  have hδ1_fc : fooledCount y x w b ![1, 0] = 1 := by
    rw [fooledCount_def, Finset.card_filter, Fin.sum_univ_two]
    norm_num [eval_score_two, Pi.add_apply, w, b, x, y]
  have hmin_nf : minNonFooledCount N 1 y x w b = 1 := by
    have hL := isLeast_minNonFooledCount N (zero_le_one : (0 : ℝ) ≤ 1) y x w b
    have hle1 : minNonFooledCount N 1 y x w b ≤ 1 := by
      have := fooledCount_add_nonFooledCount y x w b ![1, 0]
      exact (by omega : nonFooledCount y x w b ![1, 0] = 1) ▸ hL.2 ⟨![1, 0], hδ1_mem, rfl⟩
    obtain ⟨δm, _, hδm_eq⟩ := hL.1
    have hfc_le1 : fooledCount y x w b δm ≤ 1 := by
      rw [fooledCount_def, Finset.card_filter, Fin.sum_univ_two]
      simp only [eval_score_two, Pi.add_apply, w, b, x, y]; norm_num; split_ifs <;> linarith
    have := fooledCount_add_nonFooledCount y x w b δm; omega
  exact ⟨by simp [y], zero_lt_one, hw_ne, hfool, hfeas0, hleast0, hopt_all, ⟨hδ1_mem, hδ1_fc⟩,
    hmin_nf⟩

/-- Counterexample to the MIP ensemble-fooling deduction (`v* ≤ ⌊(k - 1) / 2⌋`): on the unit
$\ell_2$ ball in `ℝ²` (`k = 3`, `x = 0`, `y = 1`, `w = ![![1, 0], ![-1, 0], ![0, 1]]`,
`b = ![0, 0, 2]`), the optimal MIP value is `v* = 1 ≤ ⌊((3 : ℝ) - 1) / 2⌋`, yet no perturbation in
`uncertaintySet (lpSeminorm 2 2) 1` fools the ensemble and `ensemblePredict = y` everywhere. -/
theorem exactAdvMip_ensemble_fooling_counterexample :
    let N := lpSeminorm 2 2
    let x : Fin 2 → ℝ := 0
    let y : ℝ := 1
    let w : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![-1, 0], ![0, 1]]
    let b : Fin 3 → ℝ := ![0, 0, 2]
    IsLeast ((fun p : (Fin 2 → ℝ) × (Fin 3 → ℝ) ↦ exactAdvMipObj p.2) ''
      {p | IsExactAdvMipFeasible N 1 y x w b p.1 p.2}) 1 ∧
      (1 : ℤ) ≤ ⌊((3 : ℝ) - 1) / 2⌋ ∧
      ∀ δ ∈ uncertaintySet N 1,
        ¬ FoolsEnsemble y x w b δ ∧ ensemblePredict w b (x + δ) = y := by
  intro N x y w b
  have hy : IsBinaryLabel y := by simp [y]
  have hfeas1 : IsExactAdvMipFeasible N 1 y x w b 0 ![0, 0, 1] := by
    refine ⟨zero_mem_uncertaintySet N zero_le_one, fun i ↦ by fin_cases i <;> simp, fun i ↦ ?_⟩
    fin_cases i
    · simp [eval_score_two, w, b, x, y]
    · simp [eval_score_two, w, b, x, y]
    · dsimp only [Fin.reduceFinMk]
      simpa using (le_abs_self _).trans (abs_signedScore_le_exactAdvBigM N zero_le_one hy x
        (w 2) (b 2) (zero_mem_uncertaintySet N zero_le_one))
  have hleast1 : IsLeast ((fun p : (Fin 2 → ℝ) × (Fin 3 → ℝ) ↦ exactAdvMipObj p.2) ''
      {p | IsExactAdvMipFeasible N 1 y x w b p.1 p.2}) 1 := by
    refine ⟨⟨(0, ![0, 0, 1]), hfeas1, by simp [Fin.sum_univ_three]⟩, ?_⟩
    rintro _ ⟨⟨δ, z⟩, ⟨hδ, hbin, hcon⟩, rfl⟩; dsimp only at hδ hbin hcon ⊢
    have hδ_sq := mem_lpTwo_two_ball_iff.mp hδ
    have hδ1_ge : -1 ≤ δ 1 := by nlinarith [sq_nonneg (δ 0), sq_nonneg (δ 1 + 1)]
    have hz2 : z 2 = 1 := by
      rcases hbin 2 with hz2 | hz2
      · exfalso
        have hc2 : δ 1 + 2 ≤ 0 := by simpa [hz2, eval_score_two, w, b, x, y] using hcon 2
        linarith
      · exact hz2
    rw [exactAdvMipObj_apply, Fin.sum_univ_three, hz2]
    rcases hbin 0 with h0 | h0 <;> rcases hbin 1 with h1 | h1 <;> linarith
  refine ⟨hleast1, by rw [Int.le_floor]; norm_num, fun δ hδ ↦ ?_⟩
  have hδ_sq := mem_lpTwo_two_ball_iff.mp hδ
  have hδ1_ge : -1 ≤ δ 1 := by nlinarith [sq_nonneg (δ 0), sq_nonneg (δ 1 + 1)]
  have hnf_ge2 : 2 ≤ nonFooledCount y x w b δ := by
    rw [nonFooledCount_def, Finset.card_filter, Fin.sum_univ_three]
    simp only [eval_score_two, Pi.add_apply, w, b, x, y]; norm_num; split_ifs <;> linarith
  have hnot_fools : ¬ FoolsEnsemble y x w b δ := by
    rw [foolsEnsemble_iff]; have := fooledCount_add_nonFooledCount y x w b δ; omega
  refine ⟨hnot_fools, ensemblePredict_eq_of_majority hy ?_⟩
  change 3 < 2 * (Finset.univ.filter fun i : Fin 3 ↦ hyperplanePredict (w i) (b i) (x + δ) = 1).card
  rw [card_predict_one_eq_nonFooled]; dsimp [y] at hnf_ge2; omega

/-! ### Repaired characterization of the Big-$M$ MIP, trichotomy, and subset enumeration -/

section RepairedMipAndTrichotomy

variable {k n : ℕ}

/-- Strict $\varepsilon$-margin Big-$M$ MIP feasibility (`y * score + ε * (1 - z_i) ≤ M_i * z_i`).
-/
def IsEpsExactAdvMipFeasible (N : Seminorm ℝ (Fin n → ℝ)) (ε r y : ℝ) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (δ : Fin n → ℝ) (z : Fin k → ℝ) : Prop :=
  δ ∈ uncertaintySet N r ∧ (∀ i : Fin k, z i = 0 ∨ z i = 1) ∧
    ∀ i : Fin k, y * hyperplaneScore (w i) (b i) (x + δ) + ε * (1 - z i) ≤
      exactAdvBigM N r x (w i) (b i) * z i

@[simp, grind =]
theorem isEpsExactAdvMipFeasible_iff {N : Seminorm ℝ (Fin n → ℝ)} {ε r y : ℝ} {x : Fin n → ℝ}
    {w : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {δ : Fin n → ℝ} {z : Fin k → ℝ} :
    IsEpsExactAdvMipFeasible N ε r y x w b δ z ↔
      δ ∈ uncertaintySet N r ∧ (∀ i : Fin k, z i = 0 ∨ z i = 1) ∧ ∀ i : Fin k,
        y * hyperplaneScore (w i) (b i) (x + δ) + ε * (1 - z i) ≤
          exactAdvBigM N r x (w i) (b i) * z i := by rfl

/-- Number of hyperplanes fooled with margin at least `ε` (`y * score ≤ -ε`). -/
noncomputable def epsFooledCount (ε y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) (δ : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ y * hyperplaneScore (w i) (b i) (x + δ) ≤ -ε).card

/-- Definitional unfolding of `epsFooledCount`. -/
theorem epsFooledCount_def (ε y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ)
    (δ : Fin n → ℝ) : epsFooledCount ε y x w b δ =
      (Finset.univ.filter fun i : Fin k ↦ y * hyperplaneScore (w i) (b i) (x + δ) ≤ -ε).card := by
  rfl

/-- For `0 < ε`, every `z i = 0` in `IsEpsExactAdvMipFeasible` strictly fools hyperplane `i`. -/
theorem isEpsExactAdvMipFeasible_foolsHyperplane_of_eq_zero {N : Seminorm ℝ (Fin n → ℝ)}
    {ε r y : ℝ} (hε : 0 < ε) {x : Fin n → ℝ} {w : Fin k → Fin n → ℝ} {b : Fin k → ℝ}
    {δ : Fin n → ℝ} {z : Fin k → ℝ} (hfeas : IsEpsExactAdvMipFeasible N ε r y x w b δ z)
    {i : Fin k} (hzi : z i = 0) : FoolsHyperplane y x (w i) (b i) δ := by
  have hc := hfeas.2.2 i; rw [hzi, sub_zero, mul_one, mul_zero] at hc
  exact foolsHyperplane_iff.mpr (by linarith)

private noncomputable def epsIndicator (ε y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) (δ : Fin n → ℝ) (i : Fin k) : ℝ :=
  if -ε < y * hyperplaneScore (w i) (b i) (x + δ) then 1 else 0

private lemma isEpsExactAdvMipFeasible_epsIndicator (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N]
    (ε : ℝ) {r : ℝ} (hr : 0 ≤ r) {y : ℝ} (hy : IsBinaryLabel y) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) {δ : Fin n → ℝ} (hδ : δ ∈ uncertaintySet N r) :
    IsEpsExactAdvMipFeasible N ε r y x w b δ (epsIndicator ε y x w b δ) := by
  refine ⟨hδ, fun i ↦ by dsimp [epsIndicator]; split_ifs <;> simp, fun i ↦ ?_⟩
  dsimp [epsIndicator]; split_ifs with hgt
  · simpa using (le_abs_self _).trans (abs_signedScore_le_exactAdvBigM N hr hy x (w i) (b i) hδ)
  · linarith [not_lt.mp hgt]

private lemma exactAdvMipObj_epsIndicator (ε y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) (δ : Fin n → ℝ) :
    exactAdvMipObj (epsIndicator ε y x w b δ) = (k : ℝ) - (epsFooledCount ε y x w b δ : ℝ) := by
  rw [exactAdvMipObj_apply, epsFooledCount_def]
  have hcast : ((Finset.univ.filter fun i : Fin k ↦
      y * hyperplaneScore (w i) (b i) (x + δ) ≤ -ε).card : ℝ) +
      ((Finset.univ.filter fun i : Fin k ↦
        -ε < y * hyperplaneScore (w i) (b i) (x + δ)).card : ℝ) = (k : ℝ) := by
    exact_mod_cast card_filter_compl _ _ fun _ ↦ not_le.symm
  have hsum : (∑ i : Fin k, epsIndicator ε y x w b δ i) =
      ((Finset.univ.filter fun i : Fin k ↦
        -ε < y * hyperplaneScore (w i) (b i) (x + δ)).card : ℝ) := by simp [epsIndicator]
  linarith

private lemma epsIndicator_le_of_feasible {N : Seminorm ℝ (Fin n → ℝ)} {ε r y : ℝ} {x : Fin n → ℝ}
    {w : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {δ : Fin n → ℝ} {z : Fin k → ℝ}
    (hfeas : IsEpsExactAdvMipFeasible N ε r y x w b δ z) (i : Fin k) :
    epsIndicator ε y x w b δ i ≤ z i := by
  obtain ⟨_, hbin, hcon⟩ := hfeas; dsimp [epsIndicator]; split_ifs with hgt
  · rcases hbin i with hzi | hzi
    · exfalso; have hc := hcon i; rw [hzi, sub_zero, mul_one, mul_zero] at hc; linarith
    · linarith
  · rcases hbin i with hzi | hzi <;> linarith

/-- Exact characterization of optimal solutions `(δ*, z*)` to `IsEpsExactAdvMipFeasible`. -/
theorem isLeast_epsExactAdvMip_iff (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N] (ε : ℝ) {r : ℝ}
    (hr : 0 ≤ r) {y : ℝ} (hy : IsBinaryLabel y) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) (δs : Fin n → ℝ) (zs : Fin k → ℝ) :
    (IsEpsExactAdvMipFeasible N ε r y x w b δs zs ∧
      IsLeast ((fun p : (Fin n → ℝ) × (Fin k → ℝ) ↦ exactAdvMipObj p.2) ''
        {p | IsEpsExactAdvMipFeasible N ε r y x w b p.1 p.2}) (exactAdvMipObj zs)) ↔
      (δs ∈ uncertaintySet N r ∧
        IsGreatest ((epsFooledCount ε y x w b) '' uncertaintySet N r)
          (epsFooledCount ε y x w b δs) ∧
        ∀ i : Fin k, zs i = if -ε < y * hyperplaneScore (w i) (b i) (x + δs) then 1 else 0) := by
  constructor
  · rintro ⟨hfeas, hleast⟩
    have hδs := hfeas.1
    have hle1 : exactAdvMipObj zs ≤ exactAdvMipObj (epsIndicator ε y x w b δs) :=
      hleast.2 ⟨(δs, epsIndicator ε y x w b δs),
        isEpsExactAdvMipFeasible_epsIndicator N ε hr hy x w b hδs, rfl⟩
    have hle2 : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        epsIndicator ε y x w b δs i ≤ zs i := fun i _ ↦ epsIndicator_le_of_feasible hfeas i
    have hsum_eq : ∑ i : Fin k, epsIndicator ε y x w b δs i = ∑ i : Fin k, zs i :=
      le_antisymm (Finset.sum_le_sum hle2) hle1
    have hzs_eq : ∀ i : Fin k, zs i =
        if -ε < y * hyperplaneScore (w i) (b i) (x + δs) then 1 else 0 := fun i ↦
      ((Finset.sum_eq_sum_iff_of_le hle2).mp hsum_eq i (Finset.mem_univ i)).symm
    refine ⟨hδs, ⟨⟨δs, hδs, rfl⟩, ?_⟩, hzs_eq⟩; rintro _ ⟨δ, hδ, rfl⟩
    have hmin_δ : exactAdvMipObj zs ≤ exactAdvMipObj (epsIndicator ε y x w b δ) :=
      hleast.2 ⟨(δ, epsIndicator ε y x w b δ),
        isEpsExactAdvMipFeasible_epsIndicator N ε hr hy x w b hδ, rfl⟩
    have hzs_val : exactAdvMipObj zs = (k : ℝ) - (epsFooledCount ε y x w b δs : ℝ) :=
      (Finset.sum_congr rfl fun i _ ↦ hzs_eq i).trans (exactAdvMipObj_epsIndicator ε y x w b δs)
    rw [hzs_val, exactAdvMipObj_epsIndicator] at hmin_δ
    exact Nat.cast_le.mp (by linarith :
      (epsFooledCount ε y x w b δ : ℝ) ≤ (epsFooledCount ε y x w b δs : ℝ))
  · rintro ⟨hδs, hG, hzs_eq⟩
    have hzs_fun : zs = epsIndicator ε y x w b δs := funext hzs_eq; subst hzs_fun
    have hfeas := isEpsExactAdvMipFeasible_epsIndicator N ε hr hy x w b hδs
    refine ⟨hfeas, ⟨(δs, epsIndicator ε y x w b δs), hfeas, rfl⟩, ?_⟩
    rintro _ ⟨⟨δ, z⟩, hf, rfl⟩; dsimp only
    have hle_e : (epsFooledCount ε y x w b δ : ℝ) ≤ (epsFooledCount ε y x w b δs : ℝ) := by
      exact_mod_cast hG.2 ⟨δ, hf.1, rfl⟩
    have hz_le : exactAdvMipObj (epsIndicator ε y x w b δ) ≤ exactAdvMipObj z :=
      Finset.sum_le_sum fun i _ ↦ epsIndicator_le_of_feasible hf i
    rw [exactAdvMipObj_epsIndicator] at hz_le ⊢; linarith

private lemma isExactAdvMipFeasible_iff_eps_zero {N : Seminorm ℝ (Fin n → ℝ)} {r y : ℝ}
    {x : Fin n → ℝ} {w : Fin k → Fin n → ℝ} {b : Fin k → ℝ} {δ : Fin n → ℝ} {z : Fin k → ℝ} :
    IsExactAdvMipFeasible N r y x w b δ z ↔ IsEpsExactAdvMipFeasible N 0 r y x w b δ z := by
  simp

/-- Exact repaired characterization of optimal solutions `(δ*, z*)` to `IsExactAdvMipFeasible`:
`(δ*, z*)` is feasible and optimal iff `δ* ∈ uncertaintySet N r` maximizes `weakFooledCount` and
`z* i = if 0 < y * hyperplaneScore (w i) (b i) (x + δ*) then 1 else 0`. -/
theorem isLeast_exactAdvMip_iff_weakFooled (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N] {r : ℝ}
    (hr : 0 ≤ r) {y : ℝ} (hy : IsBinaryLabel y) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) (δs : Fin n → ℝ) (zs : Fin k → ℝ) :
    (IsExactAdvMipFeasible N r y x w b δs zs ∧
      IsLeast ((fun p : (Fin n → ℝ) × (Fin k → ℝ) ↦ exactAdvMipObj p.2) ''
        {p | IsExactAdvMipFeasible N r y x w b p.1 p.2}) (exactAdvMipObj zs)) ↔
      (δs ∈ uncertaintySet N r ∧
        IsGreatest ((weakFooledCount y x w b) '' uncertaintySet N r)
          (weakFooledCount y x w b δs) ∧
        ∀ i : Fin k, zs i = if 0 < y * hyperplaneScore (w i) (b i) (x + δs) then 1 else 0) := by
  have hset : {p : (Fin n → ℝ) × (Fin k → ℝ) | IsExactAdvMipFeasible N r y x w b p.1 p.2} =
      {p | IsEpsExactAdvMipFeasible N 0 r y x w b p.1 p.2} := by
    ext p; exact isExactAdvMipFeasible_iff_eps_zero
  have hwf : weakFooledCount y x w b = epsFooledCount 0 y x w b := by
    ext δ; simp [weakFooledCount_def, epsFooledCount_def]
  rw [isExactAdvMipFeasible_iff_eps_zero, hset, hwf, isLeast_epsExactAdvMip_iff N 0 hr hy x w b]
  simp

/-- Under `[IsDefinite N]`, `0 ≤ r`, and `IsBinaryLabel y`, `IsExactAdvMipFeasible` attains its
global minimum, equal to `strictNonFooledCount = k - max weakFooledCount`. -/
theorem exists_isLeast_exactAdvMip (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N] {r : ℝ}
    (hr : 0 ≤ r) {y : ℝ} (hy : IsBinaryLabel y) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (b : Fin k → ℝ) :
    ∃ (δs : Fin n → ℝ) (zs : Fin k → ℝ),
      IsExactAdvMipFeasible N r y x w b δs zs ∧
        IsLeast ((fun p : (Fin n → ℝ) × (Fin k → ℝ) ↦ exactAdvMipObj p.2) ''
          {p | IsExactAdvMipFeasible N r y x w b p.1 p.2}) (exactAdvMipObj zs) ∧
        exactAdvMipObj zs = (strictNonFooledCount y x w b δs : ℝ) ∧
        IsGreatest ((weakFooledCount y x w b) '' uncertaintySet N r)
          (weakFooledCount y x w b δs) := by
  obtain ⟨δs, hδs, hG⟩ := exists_isGreatest_nat_of_bdd (nonempty_uncertaintySet N hr)
    (weakFooledCount y x w b) k fun δ _ ↦ by
      have := weakFooledCount_add_strictNonFooledCount y x w b δ; omega
  let zs : Fin k → ℝ := fun i ↦ if 0 < y * hyperplaneScore (w i) (b i) (x + δs) then 1 else 0
  obtain ⟨hf, hl⟩ :=
    (isLeast_exactAdvMip_iff_weakFooled N hr hy x w b δs zs).mpr ⟨hδs, hG, fun _ ↦ rfl⟩
  exact ⟨δs, zs, hf, hl, by rw [exactAdvMipObj_apply, strictNonFooledCount_def]; simp [zs], hG⟩

/-- Whenever an optimal MIP solution `(δ*, z*)` has no boundary ties at `z* i = 0`, `δ*` solves the
strict Exact Adversarial Problem and `exactAdvMipObj z* = nonFooledCount y x w b δ*`. -/
theorem exactAdvMip_solves_exactAdv_of_strict_at_zero (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N]
    {r : ℝ} (hr : 0 ≤ r) {y : ℝ} (hy : IsBinaryLabel y) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) {δs : Fin n → ℝ} {zs : Fin k → ℝ}
    (hfeas : IsExactAdvMipFeasible N r y x w b δs zs)
    (hleast : IsLeast ((fun p : (Fin n → ℝ) × (Fin k → ℝ) ↦ exactAdvMipObj p.2) ''
      {p | IsExactAdvMipFeasible N r y x w b p.1 p.2}) (exactAdvMipObj zs))
    (hstrict : ∀ i : Fin k, zs i = 0 → FoolsHyperplane y x (w i) (b i) δs) :
    IsGreatest ((fooledCount y x w b) '' uncertaintySet N r) (fooledCount y x w b δs) ∧
      IsLeast ((nonFooledCount y x w b) '' uncertaintySet N r) (nonFooledCount y x w b δs) ∧
      exactAdvMipObj zs = (nonFooledCount y x w b δs : ℝ) := by
  obtain ⟨hδs, hG_weak, hzs_eq⟩ :=
    (isLeast_exactAdvMip_iff_weakFooled N hr hy x w b δs zs).mp ⟨hfeas, hleast⟩
  have hfc_eq : fooledCount y x w b δs = weakFooledCount y x w b δs := by
    refine le_antisymm (fooledCount_le_weakFooledCount y x w b δs)
      (Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩)
    exact foolsHyperplane_iff.mp
      (hstrict i (by rw [hzs_eq i]; simp [not_lt.mpr (Finset.mem_filter.mp hi).2]))
  have hnf_eq : nonFooledCount y x w b δs = strictNonFooledCount y x w b δs := by
    have := fooledCount_add_nonFooledCount y x w b δs
    have := weakFooledCount_add_strictNonFooledCount y x w b δs; omega
  have hG_strict : IsGreatest ((fooledCount y x w b) '' uncertaintySet N r)
      (fooledCount y x w b δs) := ⟨⟨δs, hδs, rfl⟩, fun _ ⟨δ, hδ, h⟩ ↦
    h ▸ (fooledCount_le_weakFooledCount y x w b δ).trans (hfc_eq ▸ hG_weak.2 ⟨δ, hδ, rfl⟩)⟩
  have hL_nf : IsLeast ((nonFooledCount y x w b) '' uncertaintySet N r)
      (nonFooledCount y x w b δs) := ⟨⟨δs, hδs, rfl⟩, fun _ ⟨δ, hδ, h⟩ ↦ h ▸ by
    have := hG_strict.2 ⟨δ, hδ, rfl⟩; have := fooledCount_add_nonFooledCount y x w b δs
    have := fooledCount_add_nonFooledCount y x w b δ; omega⟩
  exact ⟨hG_strict, hL_nf,
    (by rw [hnf_eq, strictNonFooledCount_def, exactAdvMipObj_apply, funext hzs_eq]; simp)⟩

/-- Geometric corollary: if an optimal MIP perturbation `δ*` avoids every hyperplane (`∀ i,
x + δ* ∉ hyperplane (w i) (b i)`), then `(δ*, z*)` solves the strict Exact Adversarial Problem. -/
theorem exactAdvMip_solves_exactAdv_of_notMem_hyperplane (N : Seminorm ℝ (Fin n → ℝ))
    [IsDefinite N] {r : ℝ} (hr : 0 ≤ r) {y : ℝ} (hy : IsBinaryLabel y) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) {δs : Fin n → ℝ} {zs : Fin k → ℝ}
    (hfeas : IsExactAdvMipFeasible N r y x w b δs zs)
    (hleast : IsLeast ((fun p : (Fin n → ℝ) × (Fin k → ℝ) ↦ exactAdvMipObj p.2) ''
      {p | IsExactAdvMipFeasible N r y x w b p.1 p.2}) (exactAdvMipObj zs))
    (hnotMem : ∀ i : Fin k, x + δs ∉ hyperplane (w i) (b i)) :
    IsGreatest ((fooledCount y x w b) '' uncertaintySet N r) (fooledCount y x w b δs) ∧
      IsLeast ((nonFooledCount y x w b) '' uncertaintySet N r) (nonFooledCount y x w b δs) ∧
      exactAdvMipObj zs = (nonFooledCount y x w b δs : ℝ) :=
  exactAdvMip_solves_exactAdv_of_strict_at_zero N hr hy x w b hfeas hleast fun i hzi ↦ by
    have hc := hfeas.2.2 i; rw [hzi, mul_zero] at hc
    exact foolsHyperplane_iff.mpr (lt_of_le_of_ne hc
      (mul_ne_zero hy.ne_zero (by simpa [mem_hyperplane] using hnotMem i)))

/-- For every definite uncertainty ball (`0 ≤ r`), there exists `ε₀ > 0` such that for every
`ε ∈ (0, ε₀]`, `IsEpsExactAdvMipFeasible` attains its minimum and *every* optimal `(δ*, z*)` solves
the strict Exact Adversarial Problem. -/
theorem exists_pos_eps_epsExactAdvMip_solves_exactAdv (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N]
    {r : ℝ} (hr : 0 ≤ r) {y : ℝ} (hy : IsBinaryLabel y) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (∃ δs zs, IsEpsExactAdvMipFeasible N ε r y x w b δs zs ∧
        IsLeast ((fun p : (Fin n → ℝ) × (Fin k → ℝ) ↦ exactAdvMipObj p.2) ''
          {p | IsEpsExactAdvMipFeasible N ε r y x w b p.1 p.2}) (exactAdvMipObj zs)) ∧
      ∀ δs zs, IsEpsExactAdvMipFeasible N ε r y x w b δs zs →
        IsLeast ((fun p : (Fin n → ℝ) × (Fin k → ℝ) ↦ exactAdvMipObj p.2) ''
          {p | IsEpsExactAdvMipFeasible N ε r y x w b p.1 p.2}) (exactAdvMipObj zs) →
        IsGreatest ((fooledCount y x w b) '' uncertaintySet N r) (fooledCount y x w b δs) ∧
          exactAdvMipObj zs = (nonFooledCount y x w b δs : ℝ) := by
  obtain ⟨δ₀, hδ₀, hG₀⟩ := exists_isGreatest_fooledCount N hr y x w b
  let F := Finset.univ.filter fun i : Fin k ↦ y * hyperplaneScore (w i) (b i) (x + δ₀) < 0
  let ε₀ : ℝ := if hF : F.Nonempty then
    F.inf' hF fun i ↦ -(y * hyperplaneScore (w i) (b i) (x + δ₀)) else 1
  have hε₀_pos : 0 < ε₀ := by
    dsimp [ε₀]; split_ifs with hF
    · exact (Finset.lt_inf'_iff hF).mpr fun i hi ↦ neg_pos.mpr (Finset.mem_filter.mp hi).2
    · exact zero_lt_one
  refine ⟨ε₀, hε₀_pos, fun ε hε hε_le ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨δm, hδm, hGm⟩ := exists_isGreatest_nat_of_bdd (nonempty_uncertaintySet N hr)
      (epsFooledCount ε y x w b) k fun δ _ ↦ by
        simpa [epsFooledCount_def] using Finset.card_filter_le (Finset.univ : Finset (Fin k)) _
    obtain ⟨hf, hl⟩ := (isLeast_epsExactAdvMip_iff N ε hr hy x w b δm
      (epsIndicator ε y x w b δm)).mpr ⟨hδm, hGm, fun _ ↦ rfl⟩
    exact ⟨δm, epsIndicator ε y x w b δm, hf, hl⟩
  · intro δs zs hfeas hleast
    obtain ⟨hδs, hG_eps, hzs_eq⟩ :=
      (isLeast_epsExactAdvMip_iff N ε hr hy x w b δs zs).mp ⟨hfeas, hleast⟩
    have heps_le_fc : ∀ δ : Fin n → ℝ, epsFooledCount ε y x w b δ ≤ fooledCount y x w b δ :=
      fun δ ↦ Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, by linarith [(Finset.mem_filter.mp hi).2]⟩
    have hδ₀_eq : epsFooledCount ε y x w b δ₀ = fooledCount y x w b δ₀ := by
      refine le_antisymm (heps_le_fc δ₀)
        (Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩)
      have hF_ne : F.Nonempty := ⟨i, hi⟩
      have hinf_le : ε₀ ≤ -(y * hyperplaneScore (w i) (b i) (x + δ₀)) := by
        simp only [ε₀, hF_ne, ↓reduceDIte]
        exact Finset.inf'_le (fun l ↦ -(y * hyperplaneScore (w l) (b l) (x + δ₀))) hi
      linarith
    have hle1 : fooledCount y x w b δ₀ ≤ epsFooledCount ε y x w b δs :=
      hδ₀_eq ▸ hG_eps.2 ⟨δ₀, hδ₀, rfl⟩
    have := heps_le_fc δs; have := hG₀.2 ⟨δs, hδs, rfl⟩
    have hfc_eq_δ₀ : fooledCount y x w b δs = fooledCount y x w b δ₀ := by omega
    have heps_eq_fc : epsFooledCount ε y x w b δs = fooledCount y x w b δs := by omega
    have hzs_val : exactAdvMipObj zs = (k : ℝ) - (epsFooledCount ε y x w b δs : ℝ) :=
      (Finset.sum_congr rfl fun i _ ↦ hzs_eq i).trans (exactAdvMipObj_epsIndicator ε y x w b δs)
    have hcast : (fooledCount y x w b δs : ℝ) + (nonFooledCount y x w b δs : ℝ) = (k : ℝ) := by
      exact_mod_cast fooledCount_add_nonFooledCount y x w b δs
    exact ⟨hfc_eq_δ₀ ▸ hG₀, by rw [hzs_val, heps_eq_fc]; linarith⟩

/-- `(minNonFooledCount : ℤ) ≤ ⌊((k : ℝ) - 1) / 2⌋` iff some `δ ∈ uncertaintySet N r` fools the
ensemble model. -/
theorem minNonFooledCount_le_floor_iff_exists_foolsEnsemble (N : Seminorm ℝ (Fin n → ℝ))
    {r : ℝ} (hr : 0 ≤ r) (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    (minNonFooledCount N r y x w b : ℤ) ≤ ⌊((k : ℝ) - 1) / 2⌋ ↔
      ∃ δ ∈ uncertaintySet N r, FoolsEnsemble y x w b δ := by
  have hL := isLeast_minNonFooledCount N hr y x w b
  obtain ⟨δ₀, hδ₀, hδ₀_eq⟩ := hL.1
  refine ⟨fun hle ↦ ⟨δ₀, hδ₀, foolsEnsemble_iff_nonFooledCount_le_intFloor.mpr
    (by exact_mod_cast hδ₀_eq.symm ▸ hle)⟩, fun ⟨δ, hδ, hf⟩ ↦ ?_⟩
  exact (by exact_mod_cast hL.2 ⟨δ, hδ, rfl⟩ :
    (minNonFooledCount N r y x w b : ℤ) ≤ _).trans
    (foolsEnsemble_iff_nonFooledCount_le_intFloor.mp hf)

/-- Exact negation characterization: `⌈(k : ℝ) / 2⌉ ≤ (minNonFooledCount : ℤ)` holds iff no
`δ ∈ uncertaintySet N r` fools the ensemble model. -/
theorem ceil_div_two_le_minNonFooledCount_iff_not_exists_foolsEnsemble (N : Seminorm ℝ (Fin n → ℝ))
    {r : ℝ} (hr : 0 ≤ r) (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    (⌈(k : ℝ) / 2⌉ : ℤ) ≤ (minNonFooledCount N r y x w b : ℤ) ↔
      ¬ ∃ δ ∈ uncertaintySet N r, FoolsEnsemble y x w b δ := by
  rw [← minNonFooledCount_le_floor_iff_exists_foolsEnsemble N hr y x w b, not_le,
    ← not_le, Int.le_floor, Int.ceil_le, Int.cast_natCast, le_sub_one_half_iff, not_lt]
  set m := minNonFooledCount N r y x w b
  refine ⟨fun h ↦ Nat.cast_le.mp (by push_cast; linarith : (k : ℝ) ≤ ((2 * m : ℕ) : ℝ)), fun h ↦ ?_⟩
  have hcast : (k : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h
  linarith

/-- If `⌈((k : ℝ) + 1) / 2⌉ ≤ (minNonFooledCount : ℤ)`, then strictly more than half of the
hyperplanes remain non-fooled on `uncertaintySet N r`, and no perturbation fools the ensemble. -/
theorem not_exists_foolsEnsemble_of_ceil_le_minNonFooledCount (N : Seminorm ℝ (Fin n → ℝ))
    {r : ℝ} (hr : 0 ≤ r) (y : ℝ) (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ)
    (hge : (⌈((k : ℝ) + 1) / 2⌉ : ℤ) ≤ (minNonFooledCount N r y x w b : ℤ)) :
    (∀ δ ∈ uncertaintySet N r, k < 2 * nonFooledCount y x w b δ) ∧
      ¬ ∃ δ ∈ uncertaintySet N r, FoolsEnsemble y x w b δ := by
  have hL := isLeast_minNonFooledCount N hr y x w b
  rw [Int.ceil_le, Int.cast_natCast, half_add_one_le_iff] at hge
  refine ⟨fun δ hδ ↦ lt_of_lt_of_le hge (Nat.mul_le_mul_left 2 (hL.2 ⟨δ, hδ, rfl⟩)), ?_⟩
  rw [← ceil_div_two_le_minNonFooledCount_iff_not_exists_foolsEnsemble N hr y x w b,
    Int.ceil_le, Int.cast_natCast]
  have hcast : (k : ℝ) < 2 * (minNonFooledCount N r y x w b : ℝ) := by exact_mod_cast hge
  linarith

/-- Exhaustive integer trichotomy for `minNonFooledCount`. -/
theorem minNonFooledCount_trichotomy (N : Seminorm ℝ (Fin n → ℝ)) (r y : ℝ) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) :
    (minNonFooledCount N r y x w b : ℤ) ≤ ⌊((k : ℝ) - 1) / 2⌋ ∨
      (Even k ∧ minNonFooledCount N r y x w b = k / 2) ∨
      (⌈((k : ℝ) + 1) / 2⌉ : ℤ) ≤ (minNonFooledCount N r y x w b : ℤ) := by
  set m := minNonFooledCount N r y x w b
  rcases lt_trichotomy (2 * m) k with hlt | heq | hgt
  · exact Or.inl (Int.le_floor.mpr (by rw [Int.cast_natCast]; exact le_sub_one_half_iff.mpr hlt))
  · exact Or.inr (Or.inl ⟨⟨m, by omega⟩, by omega⟩)
  · exact Or.inr (Or.inr
      (Int.ceil_le.mpr (by rw [Int.cast_natCast]; exact half_add_one_le_iff.mpr hgt)))

/-- Tie-breaking at `2 * nonFooledCount = k`: when `y = 1` or `x + δ*` avoids all hyperplanes,
`ensembleVoteSum = 0` and `ensemblePredict = 1` (fooling the classifier iff `y = -1`). -/
theorem ensembleVoteSum_eq_zero_and_predict_eq_one_of_two_mul_nonFooledCount_eq {y : ℝ}
    (hy : IsBinaryLabel y) {x : Fin n → ℝ} {w : Fin k → Fin n → ℝ} {b : Fin k → ℝ}
    {δs : Fin n → ℝ} (htie : 2 * nonFooledCount y x w b δs = k)
    (hbdry : y = 1 ∨ ∀ i : Fin k, x + δs ∉ hyperplane (w i) (b i)) :
    ensembleVoteSum w b (x + δs) = 0 ∧ ensemblePredict w b (x + δs) = 1 ∧
      (ensemblePredict w b (x + δs) ≠ y ↔ y = -1) := by
  have hv0 : ensembleVoteSum w b (x + δs) = 0 := by
    rw [ensembleVoteSum_eq_zero_iff_two_mul_card_eq]
    rcases isBinaryLabel_iff.mp hy with rfl | rfl
    · rwa [card_predict_one_eq_nonFooled]
    · have hnotMem := hbdry.resolve_left (by norm_num)
      have hfilt : (Finset.univ.filter fun i : Fin k ↦
          hyperplanePredict (w i) (b i) (x + δs) = 1) =
          Finset.univ.filter fun i : Fin k ↦
            (-1 : ℝ) * hyperplaneScore (w i) (b i) (x + δs) < 0 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← foolsHyperplane_iff,
          foolsHyperplane_iff_hyperplanePredict_ne_of_notMem_hyperplane hy (hnotMem i)]
        simpa using hyperplanePredict_eq_neg_iff_ne hy (w i) (b i) (x + δs)
      rw [hfilt, ← fooledCount_def]
      have := fooledCount_add_nonFooledCount (-1) x w b δs; omega
  have hp1 : ensemblePredict w b (x + δs) = 1 := by
    rw [ensemblePredict_def, hv0, binarySign_zero]
  exact ⟨hv0, hp1, by rw [hp1]; rcases isBinaryLabel_iff.mp hy with rfl | rfl <;> norm_num⟩

/-- Continuous feasibility system for subset enumeration of the strict Exact Adversarial Problem. -/
def IsStrictSubsetAdvFeasible (N : Seminorm ℝ (Fin n → ℝ)) (r y : ℝ) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (S : Finset (Fin k)) (δ : Fin n → ℝ) : Prop :=
  δ ∈ uncertaintySet N r ∧ (∀ i ∈ S, 0 ≤ y * hyperplaneScore (w i) (b i) (x + δ)) ∧
    ∀ i : Fin k, i ∉ S → y * hyperplaneScore (w i) (b i) (x + δ) < 0

/-- Continuous feasibility system from the $2^k$ subset-enumeration remark (`0 <` on `S`, `≤ 0`
outside `S`). -/
def IsWeakSubsetAdvFeasible (N : Seminorm ℝ (Fin n → ℝ)) (r y : ℝ) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (S : Finset (Fin k)) (δ : Fin n → ℝ) : Prop :=
  δ ∈ uncertaintySet N r ∧ (∀ i ∈ S, 0 < y * hyperplaneScore (w i) (b i) (x + δ)) ∧
    ∀ i : Fin k, i ∉ S → y * hyperplaneScore (w i) (b i) (x + δ) ≤ 0

private lemma isStrictSubsetAdvFeasible_iff_eq_filter (N : Seminorm ℝ (Fin n → ℝ)) (r y : ℝ)
    (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (S : Finset (Fin k))
    (δ : Fin n → ℝ) : IsStrictSubsetAdvFeasible N r y x w b S δ ↔
      δ ∈ uncertaintySet N r ∧
        S = Finset.univ.filter fun i : Fin k ↦ 0 ≤ y * hyperplaneScore (w i) (b i) (x + δ) := by
  simpa only [IsStrictSubsetAdvFeasible, ← not_le] using
    and_congr_right' (subset_filter_iff (fun i ↦ 0 ≤ y * hyperplaneScore (w i) (b i) (x + δ)) S)

private lemma subset_card_least_iff {U : Set (Fin n → ℝ)}
    {Feas : Finset (Fin k) → (Fin n → ℝ) → Prop} {p : (Fin n → ℝ) → Fin k → Prop}
    [∀ δ, DecidablePred (p δ)]
    (hiff : ∀ T δ, Feas T δ ↔ δ ∈ U ∧ T = Finset.univ.filter (p δ))
    {S : Finset (Fin k)} {δs : Fin n → ℝ} (hfeas : Feas S δs) :
    IsLeast (Finset.card '' {T | ∃ δ, Feas T δ}) S.card ↔
      ∀ δ ∈ U, S.card ≤ (Finset.univ.filter (p δ)).card := by
  refine ⟨fun hl δ hδ ↦ hl.2 ⟨_, ⟨δ, (hiff _ δ).mpr ⟨hδ, rfl⟩⟩, rfl⟩,
    fun hle ↦ ⟨⟨S, ⟨δs, hfeas⟩, rfl⟩, ?_⟩⟩
  rintro _ ⟨T, ⟨δ, hT⟩, rfl⟩; obtain ⟨hδ, rfl⟩ := (hiff T δ).mp hT; exact hle δ hδ

/-- Minimizing `S.card` over `IsStrictSubsetAdvFeasible` is equivalent to maximizing `fooledCount`.
-/
theorem isLeast_card_strictSubsetAdv_iff_fooledCount (N : Seminorm ℝ (Fin n → ℝ)) (r y : ℝ)
    (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (S : Finset (Fin k))
    (δs : Fin n → ℝ) :
    (IsStrictSubsetAdvFeasible N r y x w b S δs ∧
      IsLeast (Finset.card '' {T : Finset (Fin k) | ∃ δ, IsStrictSubsetAdvFeasible N r y x w b T δ})
        S.card) ↔
      (IsStrictSubsetAdvFeasible N r y x w b S δs ∧
        IsGreatest ((fooledCount y x w b) '' uncertaintySet N r) (fooledCount y x w b δs) ∧
        S.card = nonFooledCount y x w b δs) := by
  have hiff := fun T δ ↦ isStrictSubsetAdvFeasible_iff_eq_filter N r y x w b T δ
  refine ⟨fun ⟨hfeas, hleast⟩ ↦ ?_, fun ⟨hfeas, hG, hcard⟩ ↦ ⟨hfeas, ?_⟩⟩
  · obtain ⟨hδs, hS_eq⟩ := (hiff S δs).mp hfeas
    have hcard : S.card = nonFooledCount y x w b δs := by rw [hS_eq, ← nonFooledCount_def]
    have hmin := (subset_card_least_iff hiff hfeas).mp hleast
    refine ⟨hfeas, ⟨⟨δs, hδs, rfl⟩, ?_⟩, hcard⟩; rintro _ ⟨δ, hδ, rfl⟩
    have := hmin δ hδ; rw [hcard, ← nonFooledCount_def] at this
    have := fooledCount_add_nonFooledCount y x w b δs
    have := fooledCount_add_nonFooledCount y x w b δ; omega
  · refine (subset_card_least_iff hiff hfeas).mpr fun δ hδ ↦ ?_
    rw [hcard, ← nonFooledCount_def]
    have := hG.2 ⟨δ, hδ, rfl⟩; have := fooledCount_add_nonFooledCount y x w b δs
    have := fooledCount_add_nonFooledCount y x w b δ; omega

private lemma isWeakSubsetAdvFeasible_iff_eq_filter (N : Seminorm ℝ (Fin n → ℝ)) (r y : ℝ)
    (x : Fin n → ℝ) (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (S : Finset (Fin k))
    (δ : Fin n → ℝ) : IsWeakSubsetAdvFeasible N r y x w b S δ ↔
      δ ∈ uncertaintySet N r ∧
        S = Finset.univ.filter fun i : Fin k ↦ 0 < y * hyperplaneScore (w i) (b i) (x + δ) := by
  simpa only [IsWeakSubsetAdvFeasible, ← not_lt] using
    and_congr_right' (subset_filter_iff (fun i ↦ 0 < y * hyperplaneScore (w i) (b i) (x + δ)) S)

/-- Minimizing `(S.card : ℝ)` over `IsWeakSubsetAdvFeasible` is equivalent to minimizing
`exactAdvMipObj` in `IsExactAdvMipFeasible`. -/
theorem isLeast_card_weakSubsetAdv_iff_exactAdvMip (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N]
    {r : ℝ} (hr : 0 ≤ r) {y : ℝ} (hy : IsBinaryLabel y) (x : Fin n → ℝ)
    (w : Fin k → Fin n → ℝ) (b : Fin k → ℝ) (S : Finset (Fin k)) (δs : Fin n → ℝ) :
    (IsWeakSubsetAdvFeasible N r y x w b S δs ∧
      IsLeast (Finset.card '' {T : Finset (Fin k) | ∃ δ, IsWeakSubsetAdvFeasible N r y x w b T δ})
        S.card) ↔
      (IsWeakSubsetAdvFeasible N r y x w b S δs ∧
        IsExactAdvMipFeasible N r y x w b δs (fun i ↦ if i ∈ S then 1 else 0) ∧
        IsLeast ((fun p : (Fin n → ℝ) × (Fin k → ℝ) ↦ exactAdvMipObj p.2) ''
          {p | IsExactAdvMipFeasible N r y x w b p.1 p.2}) (S.card : ℝ)) := by
  have hiff := fun T δ ↦ isWeakSubsetAdvFeasible_iff_eq_filter N r y x w b T δ
  refine ⟨fun ⟨hfeas, hleast⟩ ↦ ?_, fun ⟨hfeas, hmip_feas, hmip_least⟩ ↦ ⟨hfeas, ?_⟩⟩
  · obtain ⟨hδs, hS_eq⟩ := (hiff S δs).mp hfeas
    have hcard_obj : (S.card : ℝ) =
        exactAdvMipObj (fun i : Fin k ↦ if i ∈ S then (1 : ℝ) else 0) := by
      rw [exactAdvMipObj_apply, hS_eq]; simp
    have hmin := (subset_card_least_iff hiff hfeas).mp hleast
    have hG_weak : IsGreatest ((weakFooledCount y x w b) '' uncertaintySet N r)
        (weakFooledCount y x w b δs) := ⟨⟨δs, hδs, rfl⟩, fun _ ⟨δ, hδ, h⟩ ↦ h ▸ by
      have hle := hmin δ hδ
      rw [hS_eq, ← strictNonFooledCount_def, ← strictNonFooledCount_def] at hle
      have := weakFooledCount_add_strictNonFooledCount y x w b δs
      have := weakFooledCount_add_strictNonFooledCount y x w b δ; omega⟩
    have hmip := (isLeast_exactAdvMip_iff_weakFooled N hr hy x w b δs
      (fun i ↦ if i ∈ S then (1 : ℝ) else 0)).mpr ⟨hδs, hG_weak, fun i ↦ by rw [hS_eq]; simp⟩
    exact ⟨hfeas, hmip.1, hcard_obj.symm ▸ hmip.2⟩
  · obtain ⟨hδs, hS_eq⟩ := (hiff S δs).mp hfeas
    have hcard_obj : exactAdvMipObj (fun i : Fin k ↦ if i ∈ S then (1 : ℝ) else 0) =
        (S.card : ℝ) := by rw [exactAdvMipObj_apply, hS_eq]; simp
    obtain ⟨_, hG_weak, _⟩ := (isLeast_exactAdvMip_iff_weakFooled N hr hy x w b δs
      (fun i ↦ if i ∈ S then (1 : ℝ) else 0)).mp ⟨hmip_feas, hcard_obj.symm ▸ hmip_least⟩
    refine (subset_card_least_iff hiff hfeas).mpr fun δ hδ ↦ ?_
    rw [hS_eq, ← strictNonFooledCount_def, ← strictNonFooledCount_def]
    have := hG_weak.2 ⟨δ, hδ, rfl⟩
    have := weakFooledCount_add_strictNonFooledCount y x w b δs
    have := weakFooledCount_add_strictNonFooledCount y x w b δ; omega

end RepairedMipAndTrichotomy

end Papers.arxiv_2203_01606
