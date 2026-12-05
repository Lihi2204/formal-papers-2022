module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonatan Carlos Carranza Alarcón, Sébastien
   Destercke, "Skeptical binary inferences in multi-label problems with sets of probabilities",
   arXiv:2205.00662 (v1), https://arxiv.org/abs/2205.00662. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00662.BinaryRelevance

import Mathlib.Data.Fin.VecNotation

/-!
# Minimax/Minimin Criteria, Boundary Counterexamples, and Decision Hierarchy under Binary Relevance

This module formalizes closed-form upper and lower expected Hamming losses over binary-relevance
credal sets $\mathcal{P}_{BR}$, the coordinatewise and lower-marginal characterizations of
$\Gamma$-minimax and $\Gamma$-minimin, their coincidence and partial-vector representability
under binary relevance vs. their separation on general convex credal sets, the two-label
counterexamples (`example6Credal` and its convex hull), the complete decision-rule implication
diagram, and an unconditional strict-interior non-vacuity witness from `arXiv:2205.00662v1`
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2205.00662».upperExp_hammingLoss_brCredal`,
  `Papers.«arxiv-2205.00662».lowerExp_hammingLoss_brCredal`: closed-form upper and lower expected
  Hamming losses over `brCredal pLow pHigh`.
- `Papers.«arxiv-2205.00662».mem_gammaMinimax_hammingLoss_brCredal_iff`,
  `Papers.«arxiv-2205.00662».mem_gammaMinimax_hammingLoss_brCredal_iff_marginal`,
  `Papers.«arxiv-2205.00662».mem_gammaMinimin_hammingLoss_brCredal_iff`,
  `Papers.«arxiv-2205.00662».gammaMinimax_hammingLoss_brCredal_eq_gammaMinimin`,
  `Papers.«arxiv-2205.00662».gammaMinimax_hammingLoss_brCredal_mem_partialVectorSets`,
  `Papers.«arxiv-2205.00662».gammaMinimax_hammingLoss_brCredal_subset_eAdmissible`,
  `Papers.«arxiv-2205.00662».brDecisionImplications`: $\Gamma$-minimax/$\Gamma$-minimin
  characterizations, partial-vector membership, coincidence, and decision-rule hierarchy over
  `brCredal pLow pHigh`.
- `Papers.«arxiv-2205.00662».example6Credal`,
  `Papers.«arxiv-2205.00662».example6_hammingLoss_bounds`,
  `Papers.«arxiv-2205.00662».maximality_hammingLoss_example6Credal`,
  `Papers.«arxiv-2205.00662».intervalDominance_hammingLoss_example6Credal`,
  `Papers.«arxiv-2205.00662».maximality_hammingLoss_example6Credal_ssubset_intervalDominance`,
  `Papers.«arxiv-2205.00662».eAdmissible_zeroOneLoss_example6Credal`,
  `Papers.«arxiv-2205.00662».maximality_zeroOneLoss_example6Credal`,
  `Papers.«arxiv-2205.00662».example6_zeroOneLoss_eAdmissible_ssubset_maximality`,
  `Papers.«arxiv-2205.00662».example6_zeroOneLoss_convexHull_eAdmissible_ssubset_maximality`:
  two-label boundary-marginal counterexample separating maximality from interval dominance under
  Hamming loss and separating E-admissibility from maximality under subset zero-one loss.
- `Papers.«arxiv-2205.00662».exists_gammaMinimax_ne_gammaMinimin`,
  `Papers.«arxiv-2205.00662».brCredal_interior_nonVacuity`: general convex credal separation of
  $\Gamma$-minimax from $\Gamma$-minimin and strict-interior binary-relevance witness.

## Source correspondence

- `appendix_proofs.tex`, `\label{prop:gammaminmax}`, Example 6, `\label{fig:decimplies}` (lines
  38–90, 255–299): `upperExp_hammingLoss_brCredal`, `lowerExp_hammingLoss_brCredal`,
  `mem_gammaMinimax_hammingLoss_brCredal_iff`,
  `mem_gammaMinimax_hammingLoss_brCredal_iff_marginal`,
  `mem_gammaMinimin_hammingLoss_brCredal_iff`,
  `gammaMinimax_hammingLoss_brCredal_eq_gammaMinimin`,
  `gammaMinimax_hammingLoss_brCredal_mem_partialVectorSets`, `brDecisionImplications`,
  `example6Credal`, `exists_gammaMinimax_ne_gammaMinimin`.
- `ML_BR_optimal.tex`, Remark 4 (lines 522–524):
  `example6_zeroOneLoss_eAdmissible_ssubset_maximality`,
  `example6_zeroOneLoss_convexHull_eAdmissible_ssubset_maximality`, `brCredal_interior_nonVacuity`.
-/

@[expose] public section

namespace Papers.arxiv_2205_00662

open ProbabilityTheory Set
open scoped BigOperators

/-! ### Expectation bounds, minimax/minimin, two-label example, and decision hierarchy -/

section MinimaxAndHierarchy

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {pLow pHigh : ι → ℝ}

private lemma csInf_eq_of_mem_lb_crit {s : Set ℝ} {a : ℝ} (ha : a ∈ s) (hlb : ∀ x ∈ s, a ≤ x) :
    sInf s = a :=
  le_antisymm (csInf_le ⟨a, hlb⟩ ha) (le_csInf ⟨a, ha⟩ hlb)

private lemma csSup_eq_of_mem_ub_crit {s : Set ℝ} {a : ℝ} (ha : a ∈ s) (hub : ∀ x ∈ s, x ≤ a) :
    sSup s = a :=
  le_antisymm (csSup_le ⟨a, ha⟩ hub) (le_csSup ⟨a, hub⟩ ha)

private lemma expectedLoss_hammingLoss_brDist {p : ι → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (y : ι → Bool) :
    (∑ z : ι → Bool, brDist p z * hammingLoss y z) =
      ∑ i : ι, if y i then 1 - p i else p i := by
  change expectedLoss hammingLoss (brDist p) y = _
  rw [(expectedLoss_hammingLoss_eq_sum_marginalProb (isProbDist_brDist hp) y).1]
  exact Finset.sum_congr rfl fun i _ ↦ by cases y i <;> simp

omit [DecidableEq ι] in
private lemma forall_sum_ite_le_iff (A B : ι → ℝ) {y : ι → Bool} :
    (∀ y' : ι → Bool, (∑ i : ι, if y i then A i else B i) ≤
        ∑ i : ι, if y' i then A i else B i) ↔
      (∀ i, y i = true → A i ≤ B i) ∧ (∀ i, y i = false → B i ≤ A i) := by
  classical
  constructor
  · intro hmin
    have hcoord : ∀ i : ι, (if y i then A i else B i) ≤ if !y i then A i else B i := fun i ↦ by
      have hi := hmin (Function.update y i (!y i))
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hi
      conv_rhs at hi => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have herase : (∑ j ∈ Finset.univ.erase i,
          if Function.update y i (!y i) j then A j else B j) =
          ∑ j ∈ Finset.univ.erase i, if y j then A j else B j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      rw [herase] at hi; simp only [Function.update_self] at hi; linarith
    exact ⟨fun i hyt ↦ by simpa [hyt] using hcoord i, fun i hyf ↦ by simpa [hyf] using hcoord i⟩
  · rintro ⟨ht, hf⟩ y'
    refine Finset.sum_le_sum fun i _ ↦ ?_
    cases hyi : y i <;> cases hy'i : y' i <;> simp only [Bool.false_eq_true, ↓reduceIte, le_rfl]
    · exact hf i hyi
    · exact ht i hyi

/-- Closed-form upper expected Hamming loss over `brCredal pLow pHigh`. -/
theorem upperExp_hammingLoss_brCredal
    (h0 : ∀ i, 0 ≤ pLow i) (hle : ∀ i, pLow i ≤ pHigh i) (h1 : ∀ i, pHigh i ≤ 1) (y : ι → Bool) :
    upperExp (brCredal pLow pHigh) (hammingLoss y) =
      ∑ i : ι, if y i then 1 - pLow i else pHigh i := by
  let pStar : ι → ℝ := fun i ↦ if y i then pLow i else pHigh i
  have hpStar : ∀ i, pStar i ∈ Icc (pLow i) (pHigh i) := fun i ↦ by
    cases hyi : y i <;> simp [pStar, hyi, hle i]
  refine csSup_eq_of_mem_ub_crit ⟨brDist pStar, ⟨pStar, hpStar, rfl⟩, ?_⟩ ?_
  · dsimp only; rw [expectedLoss_hammingLoss_brDist
      (fun i ↦ ⟨(h0 i).trans (hpStar i).1, (hpStar i).2.trans (h1 i)⟩)]
    exact Finset.sum_congr rfl fun i _ ↦ by cases hyi : y i <;> simp [pStar, hyi]
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; dsimp only
    rw [expectedLoss_hammingLoss_brDist (fun i ↦ ⟨(h0 i).trans (hp i).1, (hp i).2.trans (h1 i)⟩)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    cases y i <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact (hp i).2
    · linarith [(hp i).1]

/-- Closed-form lower expected Hamming loss over `brCredal pLow pHigh`. -/
theorem lowerExp_hammingLoss_brCredal
    (h0 : ∀ i, 0 ≤ pLow i) (hle : ∀ i, pLow i ≤ pHigh i) (h1 : ∀ i, pHigh i ≤ 1) (y : ι → Bool) :
    lowerExp (brCredal pLow pHigh) (hammingLoss y) =
      ∑ i : ι, if y i then 1 - pHigh i else pLow i := by
  let pStar : ι → ℝ := fun i ↦ if y i then pHigh i else pLow i
  have hpStar : ∀ i, pStar i ∈ Icc (pLow i) (pHigh i) := fun i ↦ by
    cases hyi : y i <;> simp [pStar, hyi, hle i]
  refine csInf_eq_of_mem_lb_crit ⟨brDist pStar, ⟨pStar, hpStar, rfl⟩, ?_⟩ ?_
  · dsimp only; rw [expectedLoss_hammingLoss_brDist
      (fun i ↦ ⟨(h0 i).trans (hpStar i).1, (hpStar i).2.trans (h1 i)⟩)]
    exact Finset.sum_congr rfl fun i _ ↦ by cases hyi : y i <;> simp [pStar, hyi]
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; dsimp only
    rw [expectedLoss_hammingLoss_brDist (fun i ↦ ⟨(h0 i).trans (hp i).1, (hp i).2.trans (h1 i)⟩)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    cases y i <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact (hp i).1
    · linarith [(hp i).2]

/-- Coordinatewise characterization of $\Gamma$-minimax under Hamming loss over `brCredal`. -/
theorem mem_gammaMinimax_hammingLoss_brCredal_iff
    (h0 : ∀ i, 0 ≤ pLow i) (hle : ∀ i, pLow i ≤ pHigh i) (h1 : ∀ i, pHigh i ≤ 1) {y : ι → Bool} :
    y ∈ gammaMinimax hammingLoss (brCredal pLow pHigh) ↔
      (∀ i, y i = true → 1 ≤ pLow i + pHigh i) ∧ (∀ i, y i = false → pLow i + pHigh i ≤ 1) := by
  simp only [mem_gammaMinimax_iff, upperExp_hammingLoss_brCredal h0 hle h1, forall_sum_ite_le_iff]
  exact ⟨fun ⟨ht, hf⟩ ↦ ⟨fun i h ↦ by linarith [ht i h], fun i h ↦ by linarith [hf i h]⟩,
    fun ⟨ht, hf⟩ ↦ ⟨fun i h ↦ by linarith [ht i h], fun i h ↦ by linarith [hf i h]⟩⟩

/-- Lower-marginal comparison characterization of $\Gamma$-minimax under Hamming loss over
`brCredal`: $y_i = 1$ implies $\underline{P}(Y_i = 0) \le \underline{P}(Y_i = 1)$ and
$y_i = 0$ implies $\underline{P}(Y_i = 1) \le \underline{P}(Y_i = 0)$. -/
theorem mem_gammaMinimax_hammingLoss_brCredal_iff_marginal
    (h0 : ∀ i, 0 ≤ pLow i) (hle : ∀ i, pLow i ≤ pHigh i) (h1 : ∀ i, pHigh i ≤ 1) {y : ι → Bool} :
    y ∈ gammaMinimax hammingLoss (brCredal pLow pHigh) ↔
      (∀ i, y i = true →
        lowerMarginalProb (brCredal pLow pHigh) i false ≤
          lowerMarginalProb (brCredal pLow pHigh) i true) ∧
      (∀ i, y i = false →
        lowerMarginalProb (brCredal pLow pHigh) i true ≤
          lowerMarginalProb (brCredal pLow pHigh) i false) := by
  rw [mem_gammaMinimax_hammingLoss_brCredal_iff h0 hle h1]
  simp only [lowerMarginalProb_brCredal_true hle, lowerMarginalProb_brCredal_false hle]
  exact ⟨fun ⟨ht, hf⟩ ↦ ⟨fun i h ↦ by linarith [ht i h], fun i h ↦ by linarith [hf i h]⟩,
    fun ⟨ht, hf⟩ ↦ ⟨fun i h ↦ by linarith [ht i h], fun i h ↦ by linarith [hf i h]⟩⟩

/-- Coordinatewise characterization of $\Gamma$-minimin under Hamming loss over `brCredal`. -/
theorem mem_gammaMinimin_hammingLoss_brCredal_iff
    (h0 : ∀ i, 0 ≤ pLow i) (hle : ∀ i, pLow i ≤ pHigh i) (h1 : ∀ i, pHigh i ≤ 1) {y : ι → Bool} :
    y ∈ gammaMinimin hammingLoss (brCredal pLow pHigh) ↔
      (∀ i, y i = true → 1 ≤ pLow i + pHigh i) ∧ (∀ i, y i = false → pLow i + pHigh i ≤ 1) := by
  simp only [mem_gammaMinimin_iff, lowerExp_hammingLoss_brCredal h0 hle h1, forall_sum_ite_le_iff]
  exact ⟨fun ⟨ht, hf⟩ ↦ ⟨fun i h ↦ by linarith [ht i h], fun i h ↦ by linarith [hf i h]⟩,
    fun ⟨ht, hf⟩ ↦ ⟨fun i h ↦ by linarith [ht i h], fun i h ↦ by linarith [hf i h]⟩⟩

/-- Over `brCredal`, $\Gamma$-minimax and $\Gamma$-minimin coincide under Hamming loss. -/
theorem gammaMinimax_hammingLoss_brCredal_eq_gammaMinimin
    (h0 : ∀ i, 0 ≤ pLow i) (hle : ∀ i, pLow i ≤ pHigh i) (h1 : ∀ i, pHigh i ≤ 1) :
    gammaMinimax hammingLoss (brCredal pLow pHigh) =
      gammaMinimin hammingLoss (brCredal pLow pHigh) := by
  ext y; rw [mem_gammaMinimax_hammingLoss_brCredal_iff h0 hle h1,
    mem_gammaMinimin_hammingLoss_brCredal_iff h0 hle h1]

/-- Over `brCredal`, the $\Gamma$-minimax prediction set under Hamming loss belongs to
`partialVectorSets ι`. -/
theorem gammaMinimax_hammingLoss_brCredal_mem_partialVectorSets
    (h0 : ∀ i, 0 ≤ pLow i) (hle : ∀ i, pLow i ≤ pHigh i) (h1 : ∀ i, pHigh i ≤ 1) :
    gammaMinimax hammingLoss (brCredal pLow pHigh) ∈ partialVectorSets ι := by
  let y₀ : ι → Bool := fun i ↦ decide (1 ≤ pLow i + pHigh i)
  have hy₀ : y₀ ∈ gammaMinimax hammingLoss (brCredal pLow pHigh) := by
    rw [mem_gammaMinimax_hammingLoss_brCredal_iff h0 hle h1]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · exact of_decide_eq_true (by simpa [y₀] using hi)
    · exact le_of_not_ge (of_decide_eq_false (by simpa [y₀] using hi))
  refine (mem_partialVectorSets_iff_of_nonempty ⟨y₀, hy₀⟩).mpr fun y₁ hy₁ y₂ hy₂ y'' hagree ↦ ?_
  rw [mem_gammaMinimax_hammingLoss_brCredal_iff h0 hle h1] at hy₁ hy₂ ⊢
  refine ⟨fun i hyt ↦ ?_, fun i hyf ↦ ?_⟩
  · by_cases heq : y₁ i = y₂ i
    · have h2t : y₂ i = true := (hagree i (mem_eqIndices_iff.mpr heq)).symm.trans hyt
      exact hy₂.1 i h2t
    · cases h1i : y₁ i <;> cases h2i : y₂ i
      · exact absurd (h1i.trans h2i.symm) heq
      · exact hy₂.1 i h2i
      · exact hy₁.1 i h1i
      · exact absurd (h1i.trans h2i.symm) heq
  · by_cases heq : y₁ i = y₂ i
    · have h2f : y₂ i = false := (hagree i (mem_eqIndices_iff.mpr heq)).symm.trans hyf
      exact hy₂.2 i h2f
    · cases h1i : y₁ i <;> cases h2i : y₂ i
      · exact absurd (h1i.trans h2i.symm) heq
      · exact hy₁.2 i h1i
      · exact hy₂.2 i h2i
      · exact absurd (h1i.trans h2i.symm) heq

/-- Every $\Gamma$-minimax prediction under Hamming loss over `brCredal` is E-admissible. -/
theorem gammaMinimax_hammingLoss_brCredal_subset_eAdmissible
    (h0 : ∀ i, 0 ≤ pLow i) (hle : ∀ i, pLow i ≤ pHigh i) (h1 : ∀ i, pHigh i ≤ 1) :
    gammaMinimax hammingLoss (brCredal pLow pHigh) ⊆
      eAdmissible hammingLoss (brCredal pLow pHigh) := fun y hy ↦ by
  rw [mem_gammaMinimax_hammingLoss_brCredal_iff h0 hle h1] at hy
  rw [mem_eAdmissible_hammingLoss_brCredal_iff h0 hle h1]
  exact ⟨fun i hyf ↦ by linarith [hy.2 i hyf, hle i], fun i hyt ↦ by linarith [hy.1 i hyt, hle i]⟩

/-- Complete hierarchy of decision criteria under Hamming loss over `brCredal pLow pHigh`. -/
theorem brDecisionImplications
    (h0 : ∀ i, 0 ≤ pLow i) (hle : ∀ i, pLow i ≤ pHigh i) (h1 : ∀ i, pHigh i ≤ 1) :
    gammaMinimin hammingLoss (brCredal pLow pHigh) =
        gammaMinimax hammingLoss (brCredal pLow pHigh) ∧
      gammaMinimax hammingLoss (brCredal pLow pHigh) ⊆
        eAdmissible hammingLoss (brCredal pLow pHigh) ∧
      gammaMinimin hammingLoss (brCredal pLow pHigh) ⊆
        eAdmissible hammingLoss (brCredal pLow pHigh) ∧
      gammaMinimax hammingLoss (brCredal pLow pHigh) ⊆
        maximality hammingLoss (brCredal pLow pHigh) ∧
      gammaMinimin hammingLoss (brCredal pLow pHigh) ⊆
        maximality hammingLoss (brCredal pLow pHigh) ∧
      eAdmissible hammingLoss (brCredal pLow pHigh) =
        maximality hammingLoss (brCredal pLow pHigh) ∧
      eAdmissible hammingLoss (brCredal pLow pHigh) ⊆
        intervalDominance hammingLoss (brCredal pLow pHigh) ∧
      maximality hammingLoss (brCredal pLow pHigh) ⊆
        intervalDominance hammingLoss (brCredal pLow pHigh) := by
  have hgm := (gammaMinimax_hammingLoss_brCredal_eq_gammaMinimin h0 hle h1).symm
  have hsubE := gammaMinimax_hammingLoss_brCredal_subset_eAdmissible h0 hle h1
  have hEM := eAdmissible_hammingLoss_brCredal_eq_maximality h0 hle h1
  have hMID := maximality_subset_intervalDominance hammingLoss (brCredal_nonempty hle)
    (isProbDist_of_mem_brCredal h0 h1)
  exact ⟨hgm, hsubE, hgm.subset.trans hsubE, hsubE.trans hEM.subset,
    hgm.subset.trans (hsubE.trans hEM.subset), hEM, hEM.subset.trans hMID, hMID⟩

/-! ### Two-label binary relevance credal set separating maximality from interval dominance -/

/-- Two-label binary-relevance credal set with $P(Y_1 = 1) \in [3/5, 1]$ and
$P(Y_2 = 1) \in [0, 1]$. -/
noncomputable def example6Credal : Set ((Fin 2 → Bool) → ℝ) := brCredal ![3 / 5, 0] ![1, 1]

lemma example6Credal_def : example6Credal = brCredal ![3 / 5, 0] ![1, 1] := rfl

private lemma example6_bounds_valid :
    (∀ i : Fin 2, 0 ≤ (![3 / 5, 0] : Fin 2 → ℝ) i) ∧
      (∀ i : Fin 2, (![3 / 5, 0] : Fin 2 → ℝ) i ≤ (![1, 1] : Fin 2 → ℝ) i) ∧
      (∀ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i ≤ 1) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> norm_num

private lemma eq_fin2_bool_br (y : Fin 2 → Bool) :
    y = ![true, true] ∨ y = ![true, false] ∨ y = ![false, true] ∨ y = ![false, false] := by
  cases h0 : y 0 <;> cases h1 : y 1
  · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; ext i; fin_cases i <;> simp [h0, h1]
  · left; ext i; fin_cases i <;> simp [h0, h1]

private lemma sum_fin2_bool_br (f : (Fin 2 → Bool) → ℝ) :
    (∑ y : Fin 2 → Bool, f y) =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun y ↦ (y 0, y 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun y ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have heq : (∑ y : Fin 2 → Bool, f y) = ∑ p : Bool × Bool, f ![p.1, p.2] := by
    refine Fintype.sum_equiv e f (fun p ↦ f ![p.1, p.2]) fun y ↦ ?_
    congr 1; ext i; fin_cases i <;> rfl
  rw [heq, Fintype.sum_prod_type]; simp only [Fintype.sum_bool]; ring

/-- Exact lower and upper expected Hamming losses $(0, 0, 3/5, 3/5)$ and $(7/5, 7/5, 2, 2)$ across
$(1, 1), (1, 0), (0, 1), (0, 0)$ on `example6Credal`. -/
theorem example6_hammingLoss_bounds :
    lowerExp example6Credal (hammingLoss ![true, true]) = 0 ∧
      lowerExp example6Credal (hammingLoss ![true, false]) = 0 ∧
      lowerExp example6Credal (hammingLoss ![false, true]) = 3 / 5 ∧
      lowerExp example6Credal (hammingLoss ![false, false]) = 3 / 5 ∧
      upperExp example6Credal (hammingLoss ![true, true]) = 7 / 5 ∧
      upperExp example6Credal (hammingLoss ![true, false]) = 7 / 5 ∧
      upperExp example6Credal (hammingLoss ![false, true]) = 2 ∧
      upperExp example6Credal (hammingLoss ![false, false]) = 2 := by
  obtain ⟨h0, hle, h1⟩ := example6_bounds_valid
  simp only [example6Credal_def, lowerExp_hammingLoss_brCredal h0 hle h1,
    upperExp_hammingLoss_brCredal h0 hle h1, Fin.sum_univ_two]
  norm_num

/-- Under Hamming loss, maximality on `example6Credal` equals $\{(1, 1), (1, 0)\}$. -/
theorem maximality_hammingLoss_example6Credal :
    maximality hammingLoss example6Credal = {![true, true], ![true, false]} := by
  obtain ⟨h0, hle, h1⟩ := example6_bounds_valid
  rw [example6Credal_def, ← eAdmissible_hammingLoss_brCredal_eq_maximality h0 hle h1]
  ext y; rw [mem_eAdmissible_hammingLoss_brCredal_iff h0 hle h1]
  rcases eq_fin2_bool_br y with rfl | rfl | rfl | rfl
  · simp only [mem_insert_iff, mem_singleton_iff, true_or, iff_true]
    exact ⟨fun i hi ↦ by fin_cases i <;> simp at hi, fun i _ ↦ by fin_cases i <;> norm_num⟩
  · simp only [mem_insert_iff, mem_singleton_iff, or_true, iff_true]
    exact ⟨fun i hi ↦ by fin_cases i <;> [simp at hi; norm_num],
      fun i _ ↦ by fin_cases i <;> norm_num⟩
  · exact ⟨fun h ↦ by have h0f := h.1 0 rfl; norm_num at h0f,
      by rintro (h | h) <;> { have := congrFun h 0; simp at this }⟩
  · exact ⟨fun h ↦ by have h0f := h.1 0 rfl; norm_num at h0f,
      by rintro (h | h) <;> { have := congrFun h 0; simp at this }⟩

/-- Under Hamming loss, interval dominance on `example6Credal` retains all of $\{0, 1\}^2$. -/
theorem intervalDominance_hammingLoss_example6Credal :
    intervalDominance hammingLoss example6Credal = univ := by
  have hb := example6_hammingLoss_bounds
  ext y; simp only [mem_univ, iff_true, mem_intervalDominance_iff]; rintro ⟨y', hy'⟩
  have hlow : lowerExp example6Credal (hammingLoss y) ≤ 3 / 5 := by
    rcases eq_fin2_bool_br y with rfl | rfl | rfl | rfl <;> linarith
  have hupp : (7 / 5 : ℝ) ≤ upperExp example6Credal (hammingLoss y') := by
    rcases eq_fin2_bool_br y' with rfl | rfl | rfl | rfl <;> linarith
  linarith

/-- On `example6Credal`, maximality is a strict subset of interval dominance for Hamming loss. -/
theorem maximality_hammingLoss_example6Credal_ssubset_intervalDominance :
    maximality hammingLoss example6Credal ⊂ intervalDominance hammingLoss example6Credal := by
  rw [maximality_hammingLoss_example6Credal, intervalDominance_hammingLoss_example6Credal,
    ssubset_iff_subset_ne]
  refine ⟨subset_univ _, fun h ↦ ?_⟩
  have hmem : (![false, false] : Fin 2 → Bool) ∈ (univ : Set (Fin 2 → Bool)) := trivial
  rw [← h] at hmem; rcases hmem with h1 | h1 <;> { have := congrFun h1 0; simp at this }

/-- Under subset zero-one loss, E-admissibility on `example6Credal` is $\{(1, 1), (1, 0)\}$. -/
theorem eAdmissible_zeroOneLoss_example6Credal :
    eAdmissible zeroOneLoss example6Credal = {![true, true], ![true, false]} := by
  obtain ⟨h0, hle, h1⟩ := example6_bounds_valid
  rw [example6Credal_def, eAdmissible_zeroOneLoss_brCredal_eq_hammingLoss h0 h1,
    eAdmissible_hammingLoss_brCredal_eq_maximality h0 hle h1, ← example6Credal_def,
    maximality_hammingLoss_example6Credal]

/-- Under subset zero-one loss, boundary marginals $p_2 \in \{0, 1\}$ yield
`maximality zeroOneLoss example6Credal = univ`. -/
theorem maximality_zeroOneLoss_example6Credal :
    maximality zeroOneLoss example6Credal = univ := by
  obtain ⟨h0, _, h1⟩ := example6_bounds_valid
  have hprob : ∀ P ∈ example6Credal, IsProbDist P := by
    rw [example6Credal_def]; exact isProbDist_of_mem_brCredal h0 h1
  let P₀ : (Fin 2 → Bool) → ℝ := brDist ![3 / 5, 0]
  let P₁ : (Fin 2 → Bool) → ℝ := brDist ![3 / 5, 1]
  have hP₀ : P₀ ∈ example6Credal := ⟨![3 / 5, 0], fun i ↦ by fin_cases i <;> norm_num, rfl⟩
  have hP₁ : P₁ ∈ example6Credal := ⟨![3 / 5, 1], fun i ↦ by fin_cases i <;> norm_num, rfl⟩
  have hrefute : ∀ y y' : Fin 2 → Bool, y 0 = false →
      ¬ credalDominates zeroOneLoss example6Credal y' y := by
    intro y y' hy0 hdom; rw [credalDominates_iff] at hdom
    have hle₀ := lowerExp_le_of_mem hprob hP₀ (fun z ↦ zeroOneLoss y z - zeroOneLoss y' z)
    have hle₁ := lowerExp_le_of_mem hprob hP₁ (fun z ↦ zeroOneLoss y z - zeroOneLoss y' z)
    rw [expectedLoss_zeroOneLoss_sub (hprob P₀ hP₀)] at hle₀
    rw [expectedLoss_zeroOneLoss_sub (hprob P₁ hP₁)] at hle₁
    have hnonpos : P₀ y' - P₀ y ≤ 0 ∨ P₁ y' - P₁ y ≤ 0 := by
      rcases eq_fin2_bool_br y with rfl | rfl | rfl | rfl
      · simp at hy0
      · simp at hy0
      · rcases eq_fin2_bool_br y' with rfl | rfl | rfl | rfl <;>
          norm_num [P₀, P₁, brDist_apply, Fin.prod_univ_two]
      · rcases eq_fin2_bool_br y' with rfl | rfl | rfl | rfl <;>
          norm_num [P₀, P₁, brDist_apply, Fin.prod_univ_two]
    rcases hnonpos with h | h <;> linarith
  ext y; simp only [mem_univ, iff_true]
  rcases eq_fin2_bool_br y with rfl | rfl | rfl | rfl
  · exact eAdmissible_subset_maximality zeroOneLoss hprob
      (by rw [eAdmissible_zeroOneLoss_example6Credal]; simp)
  · exact eAdmissible_subset_maximality zeroOneLoss hprob
      (by rw [eAdmissible_zeroOneLoss_example6Credal]; simp)
  · exact fun ⟨y', hy'⟩ ↦ hrefute ![false, true] y' rfl hy'
  · exact fun ⟨y', hy'⟩ ↦ hrefute ![false, false] y' rfl hy'

/-- Boundary-marginal counterexample on `example6Credal`: under subset zero-one loss,
E-admissibility is a strict subset of maximality ($\{(1, 1), (1, 0)\} \subsetneq \{0, 1\}^2$). -/
theorem example6_zeroOneLoss_eAdmissible_ssubset_maximality :
    eAdmissible zeroOneLoss example6Credal ⊂ maximality zeroOneLoss example6Credal := by
  rw [eAdmissible_zeroOneLoss_example6Credal, maximality_zeroOneLoss_example6Credal,
    ssubset_iff_subset_ne]
  refine ⟨subset_univ _, fun h ↦ ?_⟩
  have hmem : (![false, false] : Fin 2 → Bool) ∈ (univ : Set (Fin 2 → Bool)) := trivial
  rw [← h] at hmem; rcases hmem with h1 | h1 <;> { have := congrFun h1 0; simp at this }

/-- Passing to `convexHull ℝ example6Credal` preserves the strict inclusion
$\hat{\mathbb{Y}}^E_{\ell_{0/1},\mathrm{conv}(\mathcal{P})} \subsetneq
\hat{\mathbb{Y}}^M_{\ell_{0/1},\mathrm{conv}(\mathcal{P})}$. -/
theorem example6_zeroOneLoss_convexHull_eAdmissible_ssubset_maximality :
    eAdmissible zeroOneLoss (convexHull ℝ example6Credal) ⊂
      maximality zeroOneLoss (convexHull ℝ example6Credal) := by
  obtain ⟨h0, hle, h1⟩ := example6_bounds_valid
  rw [example6Credal_def, eAdmissible_zeroOneLoss_convexHull_brCredal_eq h0 hle h1,
    (decisionCriteria_convexHull zeroOneLoss (brCredal_nonempty hle)
      (isProbDist_of_mem_brCredal h0 h1)).1, ← example6Credal_def]
  exact example6_zeroOneLoss_eAdmissible_ssubset_maximality

/-! ### General convex separation of minimax/minimin and interior non-vacuity witness -/

/-- For a general convex credal set outside the binary-relevance family, $\Gamma$-minimax and
$\Gamma$-minimin under Hamming loss need not coincide. -/
theorem exists_gammaMinimax_ne_gammaMinimin :
    ∃ (𝓟 : Set ((Fin 2 → Bool) → ℝ)),
      𝓟.Nonempty ∧ Convex ℝ 𝓟 ∧ (∀ P ∈ 𝓟, IsProbDist P) ∧
        gammaMinimax hammingLoss 𝓟 ≠ gammaMinimin hammingLoss 𝓟 := by
  let P₁ : (Fin 2 → Bool) → ℝ := fun y ↦ if y = ![false, false] then 1 else 0
  let P₂ : (Fin 2 → Bool) → ℝ := fun y ↦
    match y 0, y 1 with
    | true, true => 3 / 5
    | false, true => 2 / 5
    | _, _ => 0
  have hP₁ : IsProbDist P₁ :=
    ⟨fun y ↦ by dsimp only [P₁]; split_ifs <;> norm_num, by simp [P₁]⟩
  have hP₂ : IsProbDist P₂ := by
    refine ⟨fun y ↦ ?_, ?_⟩
    · rcases eq_fin2_bool_br y with rfl | rfl | rfl | rfl <;> norm_num [P₂]
    · rw [sum_fin2_bool_br]; norm_num [P₂]
  have hprob₀ : ∀ P ∈ ({P₁, P₂} : Set ((Fin 2 → Bool) → ℝ)), IsProbDist P := by
    rintro P (rfl | rfl) <;> assumption
  let 𝓟 : Set ((Fin 2 → Bool) → ℝ) := convexHull ℝ {P₁, P₂}
  have hP₁_mem : P₁ ∈ 𝓟 := subset_convexHull ℝ {P₁, P₂} (by simp)
  have hne : 𝓟.Nonempty := ⟨P₁, hP₁_mem⟩
  have hconv : Convex ℝ 𝓟 := convex_convexHull ℝ {P₁, P₂}
  have hprob : ∀ P ∈ 𝓟, IsProbDist P := by
    refine convexHull_min
      (show ({P₁, P₂} : Set ((Fin 2 → Bool) → ℝ)) ⊆ {Q | IsProbDist Q} from hprob₀)
      (fun Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab ↦ ?_)
    rw [Set.mem_ofPred_eq, isProbDist_iff] at *
    refine ⟨fun y ↦ add_nonneg (mul_nonneg ha (hQ₁.1 y)) (mul_nonneg hb (hQ₂.1 y)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hQ₁.2, hQ₂.2, mul_one, hab]
  have hexp₁ : ∀ y : Fin 2 → Bool,
      (∑ z : Fin 2 → Bool, P₁ z * hammingLoss y z) = hammingLoss y ![false, false] := fun y ↦ by
    simp [P₁]
  have hexp₂ : ∀ y : Fin 2 → Bool,
      (∑ z : Fin 2 → Bool, P₂ z * hammingLoss y z) =
        (3 / 5 : ℝ) * hammingLoss y ![true, true] +
          (2 / 5 : ℝ) * hammingLoss y ![false, true] := fun y ↦ by
    rw [sum_fin2_bool_br]; norm_num [P₂]; ring
  have hvals :
      (∑ z : Fin 2 → Bool, P₁ z * hammingLoss ![false, false] z) = 0 ∧
        (∑ z : Fin 2 → Bool, P₁ z * hammingLoss ![false, true] z) = 1 ∧
        (∑ z : Fin 2 → Bool, P₁ z * hammingLoss ![true, false] z) = 1 ∧
        (∑ z : Fin 2 → Bool, P₁ z * hammingLoss ![true, true] z) = 2 ∧
        (∑ z : Fin 2 → Bool, P₂ z * hammingLoss ![false, false] z) = 8 / 5 ∧
        (∑ z : Fin 2 → Bool, P₂ z * hammingLoss ![false, true] z) = 3 / 5 ∧
        (∑ z : Fin 2 → Bool, P₂ z * hammingLoss ![true, false] z) = 7 / 5 ∧
        (∑ z : Fin 2 → Bool, P₂ z * hammingLoss ![true, true] z) = 2 / 5 := by
    rw [hexp₁, hexp₁, hexp₁, hexp₁, hexp₂, hexp₂, hexp₂, hexp₂]
    simp only [hammingLoss_eq_sum_ite, Fin.sum_univ_two]
    norm_num
  have hnot_minimax : ![false, false] ∉ gammaMinimax hammingLoss {P₁, P₂} := by
    intro hmem
    have hle := hmem ![false, true]
    have hlow_ff : (8 / 5 : ℝ) ≤ upperExp {P₁, P₂} (hammingLoss ![false, false]) := by
      have h := le_upperExp_of_mem hprob₀ (by simp : P₂ ∈ {P₁, P₂}) (hammingLoss ![false, false])
      linarith [hvals.2.2.2.2.1]
    have hupp_ft : upperExp {P₁, P₂} (hammingLoss ![false, true]) ≤ 1 := by
      rw [upperExp_def]
      refine csSup_le (Set.Nonempty.image _ ⟨P₁, by simp⟩) ?_
      rintro _ ⟨P, rfl | rfl, rfl⟩ <;> linarith [hvals.2.1, hvals.2.2.2.2.2.1]
    linarith
  have hmem_minimin : ![false, false] ∈ gammaMinimin hammingLoss {P₁, P₂} := by
    intro y'
    have hlow_ff : lowerExp {P₁, P₂} (hammingLoss ![false, false]) ≤ 0 := by
      have h := lowerExp_le_of_mem hprob₀ (by simp : P₁ ∈ {P₁, P₂}) (hammingLoss ![false, false])
      linarith [hvals.1]
    have hlow_y' : 0 ≤ lowerExp {P₁, P₂} (hammingLoss y') := by
      rw [lowerExp_def]
      refine le_csInf (Set.Nonempty.image _ ⟨P₁, by simp⟩) ?_
      rintro _ ⟨P, rfl | rfl, rfl⟩
      · rcases eq_fin2_bool_br y' with rfl | rfl | rfl | rfl <;>
          linarith [hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1]
      · rcases eq_fin2_bool_br y' with rfl | rfl | rfl | rfl <;>
          linarith [hvals.2.2.2.2.1, hvals.2.2.2.2.2.1, hvals.2.2.2.2.2.2.1, hvals.2.2.2.2.2.2.2]
    linarith
  have hc := decisionCriteria_convexHull hammingLoss ⟨P₁, by simp⟩ hprob₀
  refine ⟨𝓟, hne, hconv, hprob, fun heq ↦ ?_⟩
  rw [hc.2.2.1, hc.2.2.2] at heq
  exact hnot_minimax (heq ▸ hmem_minimin)

/-- Unconditional non-degenerate interior witness on `Fin 2 → Bool` with strict marginals
$0 < \underline{p}_i < \overline{p}_i < 1$, where E-admissibility and maximality coincide under
subset zero-one loss and equal the nontrivial partial vector $\{(1, 1), (1, 0)\}$. -/
theorem brCredal_interior_nonVacuity :
    let pLow : Fin 2 → ℝ := ![3 / 5, 1 / 5]
    let pHigh : Fin 2 → ℝ := ![4 / 5, 4 / 5]
    (∀ i : Fin 2, 0 < pLow i) ∧ (∀ i : Fin 2, pLow i < pHigh i) ∧
      (∀ i : Fin 2, pHigh i < 1) ∧
      eAdmissible zeroOneLoss (brCredal pLow pHigh) =
        maximality zeroOneLoss (brCredal pLow pHigh) ∧
      eAdmissible hammingLoss (brCredal pLow pHigh) = {![true, true], ![true, false]} := by
  intro pLow pHigh
  have h0 : ∀ i : Fin 2, 0 < pLow i := fun i ↦ by fin_cases i <;> norm_num [pLow]
  have hlt : ∀ i : Fin 2, pLow i < pHigh i := fun i ↦ by fin_cases i <;> norm_num [pLow, pHigh]
  have h1 : ∀ i : Fin 2, pHigh i < 1 := fun i ↦ by fin_cases i <;> norm_num [pHigh]
  have hle : ∀ i : Fin 2, pLow i ≤ pHigh i := fun i ↦ (hlt i).le
  have h0' : ∀ i : Fin 2, 0 ≤ pLow i := fun i ↦ (h0 i).le
  have h1' : ∀ i : Fin 2, pHigh i ≤ 1 := fun i ↦ (h1 i).le
  refine ⟨h0, hlt, h1, eAdmissible_zeroOneLoss_brCredal_eq_maximality_of_Ioo h0 hle h1, ?_⟩
  ext y
  rw [mem_eAdmissible_hammingLoss_brCredal_iff h0' hle h1']
  rcases eq_fin2_bool_br y with rfl | rfl | rfl | rfl
  · simp only [mem_insert_iff, mem_singleton_iff, true_or, iff_true]
    exact ⟨fun i hi ↦ by fin_cases i <;> simp at hi,
      fun i _ ↦ by fin_cases i <;> norm_num [pHigh]⟩
  · simp only [mem_insert_iff, mem_singleton_iff, or_true, iff_true]
    exact ⟨fun i hi ↦ by fin_cases i <;> [simp at hi; norm_num [pLow]],
      fun i _ ↦ by fin_cases i <;> norm_num [pHigh]⟩
  · exact ⟨fun h ↦ by have h0f := h.1 0 rfl; norm_num [pLow] at h0f,
      by rintro (h | h) <;> { have := congrFun h 0; simp at this }⟩
  · exact ⟨fun h ↦ by have h0f := h.1 0 rfl; norm_num [pLow] at h0f,
      by rintro (h | h) <;> { have := congrFun h 0; simp at this }⟩

end MinimaxAndHierarchy

end Papers.arxiv_2205_00662
