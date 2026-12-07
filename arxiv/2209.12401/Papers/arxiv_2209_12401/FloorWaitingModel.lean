module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Cao, Benjamin Lu Davis, Wanchaloem
   Wunkaew, Xinyu Chang, "Elevator Optimization: Application of Spatial Process and Gibbs Random
   Field Approaches for Dumbwaiter Modeling and Multi-Dumbwaiter Systems", arXiv:2209.12401,
   https://arxiv.org/abs/2209.12401v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.CompleteLattice.Basic
public import PaperLib.Probability.MarkovChain.DirichletComparison
public import Papers.arxiv_2209_12401.GibbsBaselineChain

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Floor Waiting Time Markov Chain Model and Optimal Policy Objective

Formalizes Section 6.3 (`A Model Pertained To Floor Waiting Time`, `main.tex:331-369`) of Cao,
Davis, Wunkaew, and Chang (`arXiv:2209.12401`) on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`FloorWaitingState`, `IsValidFloorWaitingState`, `floorWaitStepProb`,
`floorWaitingTransitionMatrix`, `allClearState`, `ProbabilityTheory.IsStochasticMatrix`,
`Matrix.meanSetHittingTime`, and `TauCeti.Probability.markovChainLaw`):
- cardinality `N * 2 ^ N` of `FloorWaitingState N` and `N * 2 ^ (N - 1)` of valid states
  `IsValidFloorWaitingState` (`w_c = false`, Condition 1 of `main.tex:357`);
- nonnegativity, Condition 1 zero-entry invariance, general state transition formula, Condition 2
  marginal independent call-button product `P_{c,c'} ∏_{j ∈ I} p_j`, and row-stochasticity
  `ProbabilityTheory.IsStochasticMatrix (floorWaitingTransitionMatrix P p)`;
- canonical discrete-time trajectory law `floorWaitingMarkovLaw`, total expected first hitting
  time objective `totalAllClearHittingObjective`, and policy optimization problem
  `optimalFloorWaitingObjective` (`main.tex:365-368`);
- multi-step sweep reachability and superharmonic finiteness under sub-unit arrival rates
  `0 ≤ p_j < 1`, saturation breakdown (`meanSetHittingTime = ⊤`) when `3 ≤ N` and `p ≡ 1`, and
  concrete 1-floor and 2-floor policy evaluation witnesses.

## Source notes

In `main.tex:365`, the all-clear target states are written
`s_c = (c, 0,0,0,...,0), c ∈ {1,2,3,...,c}`, where the upper range endpoint `c` is a typographical
slip for the total number of floors `N` (`c ∈ {1, 2, …, N}`). See `README.md`
(`## Formalization Notes`).
-/

public section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2209_12401

/-! ### Joint State Space `(c, w)` and State-Count Identities (`N * 2 ^ N` and `N * 2 ^ (N - 1)`) -/

section StateSpace

/-- **State-Space Cardinality (`main.tex:353`)**: an `N`-floor building has `N * 2 ^ N` joint
elevator-and-waiting states. -/
theorem card_floorWaitingState (N : ℕ) :
    Fintype.card (FloorWaitingState N) = N * 2 ^ N := by
  simp only [floorWaitingState_def, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool]

/-- Equivalence between `{w : Fin N → Bool // w c = false}` and waiting indicators on the
remaining `N - 1` floors `{j : Fin N // j ≠ c} → Bool`. -/
def validWaitingEquiv {N : ℕ} (c : Fin N) :
    {w : Fin N → Bool // w c = false} ≃ ({j : Fin N // j ≠ c} → Bool) where
  toFun w j := w.1 j.1
  invFun f :=
    ⟨fun j ↦ if h : j = c then false else f ⟨j, h⟩, by simp⟩
  left_inv w := by
    ext j
    by_cases h : j = c
    · subst h; simp [w.2]
    · simp [h]
  right_inv f := by
    ext ⟨j, hj⟩
    simp [hj]

/-- Valid states `(c, w)` with `w c = false` have exact cardinality `N * 2 ^ (N - 1)`. -/
theorem card_validFloorWaitingState (N : ℕ) :
    Fintype.card {s : FloorWaitingState N // IsValidFloorWaitingState s} = N * 2 ^ (N - 1) := by
  have hequiv : {s : FloorWaitingState N // IsValidFloorWaitingState s} ≃
      Σ c : Fin N, {w : Fin N → Bool // w c = false} :=
    (Equiv.subtypeEquivRight fun s ↦ isValidFloorWaitingState_iff s).trans
      (Equiv.subtypeProdEquivSigmaSubtype fun c (w : Fin N → Bool) ↦ w c = false)
  rw [Fintype.card_congr hequiv, Fintype.card_sigma]
  have hfiber : ∀ c : Fin N,
      Fintype.card {w : Fin N → Bool // w c = false} = 2 ^ (N - 1) := by
    intro c
    rw [Fintype.card_congr (validWaitingEquiv c), Fintype.card_fun, Fintype.card_bool,
      Fintype.card_subtype_compl]
    simp
  simp [hfiber]

end StateSpace

/-! ### Independent Floor-Call Transition Kernel (`main.tex:357-358`) -/

section TransitionKernel

theorem floorWaitStepProb_nonneg {N : ℕ} {p : Fin N → ℝ}
    (hp : ∀ j : Fin N, 0 ≤ p j ∧ p j ≤ 1) (c' j : Fin N) (wj wj' : Bool) :
    0 ≤ floorWaitStepProb p c' j wj wj' := by
  rw [floorWaitStepProb_def]
  split_ifs
  · norm_num
  · exact le_rfl
  · norm_num
  · exact le_rfl
  · exact (hp j).1
  · linarith [(hp j).2]

theorem floorWaitStepProb_sum_bool {N : ℕ} (p : Fin N → ℝ) (c' j : Fin N) (wj : Bool) :
    floorWaitStepProb p c' j wj true + floorWaitStepProb p c' j wj false = 1 := by
  rw [floorWaitStepProb_def, floorWaitStepProb_def]
  by_cases hj : j = c'
  · simp [hj]
  · cases wj <;> simp [hj]

theorem floorWaitingTransitionMatrix_nonneg {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P)
    {p : Fin N → ℝ} (hp : ∀ j : Fin N, 0 ≤ p j ∧ p j ≤ 1)
    (s s' : FloorWaitingState N) :
    0 ≤ floorWaitingTransitionMatrix P p s s' := by
  rw [floorWaitingTransitionMatrix_apply]
  refine mul_nonneg (hP.nonneg s.1 s'.1) ?_
  exact Finset.prod_nonneg fun j _ ↦ floorWaitStepProb_nonneg hp s'.1 j (s.2 j) (s'.2 j)

/-- **Condition 1 (`main.tex:357`)**: transitions into any state `(c', w')` with `w'_{c'} = true`
(a passenger waiting on the floor where the elevator is located) have probability `0`. -/
theorem floorWaitingTransitionMatrix_eq_zero_of_invalid {N : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (p : Fin N → ℝ)
    (s s' : FloorWaitingState N) (hinv : s'.2 s'.1 = true) :
    floorWaitingTransitionMatrix P p s s' = 0 := by
  rw [floorWaitingTransitionMatrix_apply]
  have hfactor : floorWaitStepProb p s'.1 s'.1 (s.2 s'.1) (s'.2 s'.1) = 0 := by
    simp [floorWaitStepProb_def, hinv]
  have hprod : ∏ j : Fin N, floorWaitStepProb p s'.1 j (s.2 j) (s'.2 j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ s'.1) hfactor
  rw [hprod, mul_zero]

/-- General single-step transition formula from `(c, w)` to any valid state `(c', w')`
(`w' c' = false`): waiting calls on unvisited floors `j ≠ c'` must persist (`w j = true →
w' j = true`), newly pressed buttons `j ≠ c'` with `w j = false` and `w' j = true` contribute
`∏ p j`, and unpressed buttons contribute `∏ (1 - p j)`. -/
theorem floorWaitingTransitionMatrix_eq {N : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (p : Fin N → ℝ)
    (c c' : Fin N) (w w' : Fin N → Bool) (hvalid : w' c' = false) :
    let newlyPushed : Finset (Fin N) :=
      Finset.univ.filter (fun j : Fin N ↦ j ≠ c' ∧ w j = false ∧ w' j = true)
    let stillUnpushed : Finset (Fin N) :=
      Finset.univ.filter (fun j : Fin N ↦ j ≠ c' ∧ w j = false ∧ w' j = false)
    floorWaitingTransitionMatrix P p (c, w) (c', w') =
      if ∀ j : Fin N, j ≠ c' → w j = true → w' j = true then
        P c c' * ((∏ j ∈ newlyPushed, p j) * ∏ j ∈ stillUnpushed, (1 - p j))
      else 0 := by
  intro newlyPushed stillUnpushed
  rw [floorWaitingTransitionMatrix_apply]
  dsimp only
  by_cases hpersist : ∀ j : Fin N, j ≠ c' → w j = true → w' j = true
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpersist h]
    congr 1
    let S₁ : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ j ≠ c')
    have huniv_split :
        (∏ j : Fin N, floorWaitStepProb p c' j (w j) (w' j)) =
          floorWaitStepProb p c' c' (w c') (w' c') *
            ∏ j ∈ S₁, floorWaitStepProb p c' j (w j) (w' j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c')]
      congr 1
      refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext j
      simp [S₁]
    have hc' : floorWaitStepProb p c' c' (w c') (w' c') = 1 := by
      simp [floorWaitStepProb_def, hvalid]
    rw [huniv_split, hc', one_mul]
    rw [← Finset.prod_filter_mul_prod_filter_not S₁ (fun j : Fin N ↦ w j = true)]
    have hkept :
        (∏ j ∈ S₁.filter (fun j : Fin N ↦ w j = true),
          floorWaitStepProb p c' j (w j) (w' j)) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hw'j : w' j = true := hpersist j hj.1 hj.2
      simp [floorWaitStepProb_def, hj.1, hj.2, hw'j]
    rw [hkept, one_mul]
    let S₂ := S₁.filter (fun j : Fin N ↦ ¬ w j = true)
    rw [← Finset.prod_filter_mul_prod_filter_not S₂ (fun j : Fin N ↦ w' j = true)]
    congr 1
    · have hset1 : S₂.filter (fun j : Fin N ↦ w' j = true) = newlyPushed := by
        ext j
        simp [S₂, S₁, newlyPushed, Bool.not_eq_true]
        tauto
      rw [hset1]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp only [newlyPushed, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp [floorWaitStepProb_def, hj.1, hj.2.1, hj.2.2]
    · have hset2 : S₂.filter (fun j : Fin N ↦ ¬ w' j = true) = stillUnpushed := by
        ext j
        simp [S₂, S₁, stillUnpushed, Bool.not_eq_true]
        tauto
      rw [hset2]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp only [stillUnpushed, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp [floorWaitStepProb_def, hj.1, hj.2.1, hj.2.2]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpersist]
    push Not at hpersist
    obtain ⟨j₀, hj₀c, hwj₀, hw'j₀⟩ := hpersist
    have hw'false : w' j₀ = false := Bool.eq_false_iff.mpr hw'j₀
    have hzero : floorWaitStepProb p c' j₀ (w j₀) (w' j₀) = 0 := by
      simp [floorWaitStepProb_def, hj₀c, hwj₀, hw'false]
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hzero, mul_zero]

/-- **Condition 2 (`main.tex:358`)**: starting from an unpressed call configuration
`w = (false, …, false)`, the probability of transitioning to a valid configuration `(c', w')`
(`w'_{c'} = false`) equals `P_{c, c'}` times the product `∏_{j ∈ S} p_j` over floors `S` where
new buttons are pushed, times `∏_{j ∉ insert c' S} (1 - p_j)`. -/
theorem floorWaitingTransitionMatrix_empty_waiting_eq {N : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (p : Fin N → ℝ)
    (c c' : Fin N) (w' : Fin N → Bool) (hvalid : w' c' = false) :
    let pushed : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ w' j = true)
    floorWaitingTransitionMatrix P p (c, fun _ ↦ false) (c', w') =
      P c c' * ((∏ j ∈ pushed, p j) * ∏ j ∈ (Finset.univ \ insert c' pushed), (1 - p j)) := by
  intro pushed
  rw [floorWaitingTransitionMatrix_eq P p c c' (fun _ ↦ false) w' hvalid]
  have htriv : ∀ j : Fin N, j ≠ c' → (false : Bool) = true → w' j = true := by
    intro _ _ h; cases h
  rw [ite_eq_left_iff.mpr fun h ↦ absurd htriv h]
  congr 2
  · refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [pushed, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    rintro rfl
    rw [hvalid] at h
    cases h
  · refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [pushed, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, not_or, Bool.not_eq_true]

/-- **Condition 2 Marginal Product (`main.tex:358`)**: for any set `I` of unvisited floors
(`c' ∉ I`) with no active calls (`∀ j ∈ I, w j = false`), the marginal probability that call
buttons are pressed on every floor in `I` equals `P_{c, c'} * ∏_{j ∈ I} p_j`. -/
theorem floorWaitingTransitionMatrix_marginal_pushed {N : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (p : Fin N → ℝ)
    (c c' : Fin N) (w : Fin N → Bool) (I : Finset (Fin N))
    (hc' : c' ∉ I) (hw : ∀ j ∈ I, w j = false) :
    ∑ w' : Fin N → Bool,
        (if ∀ j ∈ I, w' j = true then floorWaitingTransitionMatrix P p (c, w) (c', w') else 0) =
      P c c' * ∏ j ∈ I, p j := by
  have hterm : ∀ w' : Fin N → Bool,
      (if ∀ j ∈ I, w' j = true then floorWaitingTransitionMatrix P p (c, w) (c', w') else 0) =
        P c c' * ∏ j : Fin N,
          (if j ∈ I then
            (if w' j = true then floorWaitStepProb p c' j (w j) (w' j) else 0)
          else floorWaitStepProb p c' j (w j) (w' j)) := by
    intro w'
    by_cases hI : ∀ j ∈ I, w' j = true
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hI h, floorWaitingTransitionMatrix_apply]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ I
      · simp [hj, hI j hj]
      · simp [hj]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hI]
      push Not at hI
      obtain ⟨j₀, hj₀I, hw'j₀⟩ := hI
      have hzero :
          (if j₀ ∈ I then
            (if w' j₀ = true then floorWaitStepProb p c' j₀ (w j₀) (w' j₀) else 0)
          else floorWaitStepProb p c' j₀ (w j₀) (w' j₀)) = 0 := by
        simp [hj₀I, hw'j₀]
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hzero, mul_zero]
  rw [Finset.sum_congr rfl fun w' _ ↦ hterm w', ← Finset.mul_sum]
  congr 1
  rw [← Fintype.prod_sum (fun (j : Fin N) (b : Bool) ↦
    if j ∈ I then (if b = true then floorWaitStepProb p c' j (w j) b else 0)
    else floorWaitStepProb p c' j (w j) b)]
  have hfactor : ∀ j : Fin N,
      (∑ b : Bool,
        (if j ∈ I then
          (if b = true then floorWaitStepProb p c' j (w j) b else 0)
        else floorWaitStepProb p c' j (w j) b)) =
      if j ∈ I then p j else 1 := by
    intro j
    rw [Fintype.sum_bool]
    by_cases hj : j ∈ I
    · have hjc : j ≠ c' := fun h ↦ hc' (h ▸ hj)
      simp [hj, floorWaitStepProb_def, hjc, hw j hj]
    · simp [hj, floorWaitStepProb_sum_bool]
  simp_rw [hfactor, Finset.prod_ite_mem, Finset.univ_inter]

/-- **Row-Stochasticity Theorem**: whenever `P` is a row-stochastic elevator matrix and
`0 ≤ p_i ≤ 1`, the joint transition matrix `floorWaitingTransitionMatrix P p` is
row-stochastic on `FloorWaitingState N`. -/
theorem isStochasticMatrix_floorWaitingTransitionMatrix {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P)
    {p : Fin N → ℝ} (hp : ∀ j : Fin N, 0 ≤ p j ∧ p j ≤ 1) :
    ProbabilityTheory.IsStochasticMatrix (floorWaitingTransitionMatrix P p) := by
  refine ⟨floorWaitingTransitionMatrix_nonneg hP hp, fun s ↦ ?_⟩
  simp only [floorWaitingTransitionMatrix_apply, Fintype.sum_prod_type, ← Finset.mul_sum]
  have hinner : ∀ c' : Fin N,
      (∑ w' : Fin N → Bool, ∏ j : Fin N, floorWaitStepProb p c' j (s.2 j) (w' j)) = 1 := by
    intro c'
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [Fintype.sum_bool]
    exact floorWaitStepProb_sum_bool p c' j (s.2 j)
  simp_rw [hinner, mul_one]
  exact hP.row_sum s.1

/-- Valid-state invariance: for every initial state `s`, the transition probabilities out of `s`
sum to `1` over the valid reachable states `{s' // IsValidFloorWaitingState s'}`. -/
theorem valid_row_sum_floorWaitingTransitionMatrix {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P)
    {p : Fin N → ℝ} (hp : ∀ j : Fin N, 0 ≤ p j ∧ p j ≤ 1)
    (s : FloorWaitingState N) :
    ∑ s' : {s' : FloorWaitingState N // IsValidFloorWaitingState s'},
      floorWaitingTransitionMatrix P p s s'.1 = 1 := by
  have hsplit := Fintype.sum_subtype_add_sum_subtype IsValidFloorWaitingState
    (fun s' ↦ floorWaitingTransitionMatrix P p s s')
  have hinv : (∑ s' : {s' : FloorWaitingState N // ¬ IsValidFloorWaitingState s'},
      floorWaitingTransitionMatrix P p s s'.1) = 0 := by
    refine Finset.sum_eq_zero fun s' _ ↦ ?_
    have hs' : s'.1.2 s'.1.1 = true := by
      have := s'.2
      simp only [isValidFloorWaitingState_iff, Bool.not_eq_false] at this
      exact this
    exact floorWaitingTransitionMatrix_eq_zero_of_invalid P p s s'.1 hs'
  rw [hinv, add_zero] at hsplit
  rw [hsplit]
  exact (isStochasticMatrix_floorWaitingTransitionMatrix hP hp).row_sum s

end TransitionKernel

/-! ### Path Law, All-Clear Target States, and Policy Optimization (`main.tex:365-368`) -/

section OptimizationObjective

/-- Every all-clear target state `s_i` satisfies Condition 1 (`IsValidFloorWaitingState`). -/
theorem isValidFloorWaitingState_allClearState {N : ℕ} (i : Fin N) :
    IsValidFloorWaitingState (allClearState i) := by
  simp [isValidFloorWaitingState_iff]

/-- Canonical discrete-time Markov chain trajectory law `{Y_t, t ∈ ℕ}` on
`ℕ → FloorWaitingState N` started at `s₀` with joint transition matrix
`floorWaitingTransitionMatrix P p` (`main.tex:353-358`). -/
noncomputable def floorWaitingMarkovLaw {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P)
    {p : Fin N → ℝ} (hp : ∀ j : Fin N, 0 ≤ p j ∧ p j ≤ 1)
    (s₀ : FloorWaitingState N) : Measure (ℕ → FloorWaitingState N) :=
  let _ : IsMarkovKernel
      (MarkovKernelInterop.stochasticMatrixToKernel (floorWaitingTransitionMatrix P p)) :=
    MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel
      (isStochasticMatrix_floorWaitingTransitionMatrix hP hp)
  TauCeti.Probability.markovChainLaw (Measure.dirac s₀)
    (MarkovKernelInterop.stochasticMatrixToKernel (floorWaitingTransitionMatrix P p))

theorem floorWaitingMarkovLaw_def {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P)
    {p : Fin N → ℝ} (hp : ∀ j : Fin N, 0 ≤ p j ∧ p j ≤ 1)
    (s₀ : FloorWaitingState N) :
    floorWaitingMarkovLaw hP hp s₀ =
      let _ : IsMarkovKernel
          (MarkovKernelInterop.stochasticMatrixToKernel (floorWaitingTransitionMatrix P p)) :=
        MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel
          (isStochasticMatrix_floorWaitingTransitionMatrix hP hp)
      TauCeti.Probability.markovChainLaw (Measure.dirac s₀)
        (MarkovKernelInterop.stochasticMatrixToKernel (floorWaitingTransitionMatrix P p)) := by
  unfold floorWaitingMarkovLaw; rfl

/-- The canonical joint path measure `floorWaitingMarkovLaw hP hp s₀` is a probability measure. -/
theorem isProbabilityMeasure_floorWaitingMarkovLaw {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P)
    {p : Fin N → ℝ} (hp : ∀ j : Fin N, 0 ≤ p j ∧ p j ≤ 1)
    (s₀ : FloorWaitingState N) :
    IsProbabilityMeasure (floorWaitingMarkovLaw hP hp s₀) := by
  rw [floorWaitingMarkovLaw_def]
  let _ : IsMarkovKernel
      (MarkovKernelInterop.stochasticMatrixToKernel (floorWaitingTransitionMatrix P p)) :=
    MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel
      (isStochasticMatrix_floorWaitingTransitionMatrix hP hp)
  infer_instance

/-- For any positive step `m + 1`, the canonical trajectory law assigns probability `0` to
visiting an invalid state `s'` with `s'.2 s'.1 = true`. -/
theorem floorWaitingMarkovLaw_invalid_eq_zero {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P)
    {p : Fin N → ℝ} (hp : ∀ j : Fin N, 0 ≤ p j ∧ p j ≤ 1)
    (s₀ s' : FloorWaitingState N) (hinv : s'.2 s'.1 = true) (m : ℕ) :
    floorWaitingMarkovLaw hP hp s₀ {ω | ω (m + 1) = s'} = 0 := by
  have hpre :
      ({ω : ℕ → FloorWaitingState N | ω (m + 1) = s'} : Set (ℕ → FloorWaitingState N)) =
        (fun ω : ℕ → FloorWaitingState N ↦ ω (m + 1)) ⁻¹' {s'} := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply (m + 1)) (MeasurableSet.singleton s'),
    floorWaitingMarkovLaw_def]
  let κ := MarkovKernelInterop.stochasticMatrixToKernel (floorWaitingTransitionMatrix P p)
  let _ : IsMarkovKernel κ :=
    MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel
      (isStochasticMatrix_floorWaitingTransitionMatrix hP hp)
  rw [TauCeti.Probability.markovChainLaw_map_eval_succ,
    Measure.bind_apply (MeasurableSet.singleton s') κ.aemeasurable]
  have hzero : ∀ x : FloorWaitingState N, κ x {s'} = 0 := by
    intro x
    rw [MarkovKernelInterop.stochasticMatrixToKernel_apply_singleton,
      floorWaitingTransitionMatrix_eq_zero_of_invalid P p x s' hinv, ENNReal.ofReal_zero]
  simp [hzero]

/-- Total expected first hitting time `𝔼_{s₀}[∑_{i=1}^N τ_i]` to reach every all-clear state `s_i`
under elevator transition policy `P` and arrival probabilities `p` (`main.tex:367`). -/
noncomputable def totalAllClearHittingObjective {N : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (hP : ProbabilityTheory.IsStochasticMatrix P)
    (p : Fin N → ℝ) (hp : ∀ j : Fin N, 0 ≤ p j ∧ p j ≤ 1)
    (s₀ : FloorWaitingState N) : ℝ≥0∞ :=
  ∑ i : Fin N,
    (floorWaitingTransitionMatrix P p).meanSetHittingTime
      (isStochasticMatrix_floorWaitingTransitionMatrix hP hp) {allClearState i} s₀

theorem totalAllClearHittingObjective_def {N : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (hP : ProbabilityTheory.IsStochasticMatrix P)
    (p : Fin N → ℝ) (hp : ∀ j : Fin N, 0 ≤ p j ∧ p j ≤ 1)
    (s₀ : FloorWaitingState N) :
    totalAllClearHittingObjective P hP p hp s₀ =
      ∑ i : Fin N,
        (floorWaitingTransitionMatrix P p).meanSetHittingTime
          (isStochasticMatrix_floorWaitingTransitionMatrix hP hp) {allClearState i} s₀ := by
  unfold totalAllClearHittingObjective; rfl

/-- The total all-clear hitting objective equals the path-integral expectation of the sum of
first hitting times `∑ i, hittingAfter (fun n ω ↦ ω n) {allClearState i} 0 ω` under
`floorWaitingMarkovLaw hP hp s₀`. -/
theorem totalAllClearHittingObjective_eq_lintegral_sum_hittingAfter {N : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (hP : ProbabilityTheory.IsStochasticMatrix P)
    (p : Fin N → ℝ) (hp : ∀ j : Fin N, 0 ≤ p j ∧ p j ≤ 1)
    (s₀ : FloorWaitingState N) :
    totalAllClearHittingObjective P hP p hp s₀ =
      ∫⁻ ω, ∑ i : Fin N, ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) {allClearState i} 0 ω)
        ∂floorWaitingMarkovLaw hP hp s₀ := by
  rw [totalAllClearHittingObjective_def]
  let Q := floorWaitingTransitionMatrix P p
  let hQ := isStochasticMatrix_floorWaitingTransitionMatrix hP hp
  have hterm : ∀ i : Fin N,
      Q.meanSetHittingTime hQ {allClearState i} s₀ =
        ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) {allClearState i} 0 ω)
          ∂floorWaitingMarkovLaw hP hp s₀ := by
    intro i
    rw [Matrix.meanSetHittingTime_eq_kernel]
    have hker :
        rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hQ) =
          MarkovKernelInterop.stochasticMatrixToKernel Q := by
      rw [← MarkovKernelInterop.stochasticMatrixToKernel_eq_rowStochastic_toKernel]
      congr 1
      ext x y
      exact IsStochasticMatrix.coe_toRowStochastic_apply hQ x y
    simp only [hker]
    let _ : IsMarkovKernel (MarkovKernelInterop.stochasticMatrixToKernel Q) :=
      MarkovKernelInterop.isMarkovKernel_stochasticMatrixToKernel hQ
    rw [Kernel.meanSetHittingTime_def, floorWaitingMarkovLaw_def]
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Measurable fun ω : ℕ → FloorWaitingState N ↦
        ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) {allClearState i} 0 ω) := by
    intro i _
    exact (measurable_of_countable _).comp
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
        (MeasurableSet.singleton (allClearState i))).measurable'
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← lintegral_finsetSum Finset.univ hmeas]

/-- Optimal elevator control objective `inf_P 𝔼_{s₀}[∑_{i=1}^N τ_i]` minimized over all
admissible baseline reflective elevator transition matrices `P` (`main.tex:368`). -/
noncomputable def optimalFloorWaitingObjective {N : ℕ}
    (p : Fin N → ℝ) (hp : ∀ j : Fin N, 0 ≤ p j ∧ p j ≤ 1)
    (s₀ : FloorWaitingState N) : ℝ≥0∞ :=
  ⨅ P : {P : Matrix (Fin N) (Fin N) ℝ // IsBaselineElevatorMatrix P},
    totalAllClearHittingObjective P.1 P.2.isStochasticMatrix p hp s₀

theorem optimalFloorWaitingObjective_def {N : ℕ}
    (p : Fin N → ℝ) (hp : ∀ j : Fin N, 0 ≤ p j ∧ p j ≤ 1)
    (s₀ : FloorWaitingState N) :
    optimalFloorWaitingObjective p hp s₀ =
      ⨅ P : {P : Matrix (Fin N) (Fin N) ℝ // IsBaselineElevatorMatrix P},
        totalAllClearHittingObjective P.1 P.2.isStochasticMatrix p hp s₀ := by
  unfold optimalFloorWaitingObjective; rfl

/-- Every admissible baseline elevator policy `P` provides an upper bound on
`optimalFloorWaitingObjective p hp s₀`. -/
theorem optimalFloorWaitingObjective_le_of_baseline {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsBaselineElevatorMatrix P)
    (p : Fin N → ℝ) (hp : ∀ j : Fin N, 0 ≤ p j ∧ p j ≤ 1)
    (s₀ : FloorWaitingState N) :
    optimalFloorWaitingObjective p hp s₀ ≤
      totalAllClearHittingObjective P hP.isStochasticMatrix p hp s₀ :=
  iInf_le
    (fun Q : {Q : Matrix (Fin N) (Fin N) ℝ // IsBaselineElevatorMatrix Q} ↦
      totalAllClearHittingObjective Q.1 Q.2.isStochasticMatrix p hp s₀)
    ⟨P, hP⟩

/-- Non-vacuity of the policy optimization domain: for any building with `1 ≤ N` floors, the
feasible policy set is inhabited by `uniformReflectiveTransitionMatrix N`. -/
theorem optimalFloorWaitingObjective_le_uniformReflective {N : ℕ} (hN : 1 ≤ N)
    (p : Fin N → ℝ) (hp : ∀ j : Fin N, 0 ≤ p j ∧ p j ≤ 1)
    (s₀ : FloorWaitingState N) :
    optimalFloorWaitingObjective p hp s₀ ≤
      totalAllClearHittingObjective (uniformReflectiveTransitionMatrix N)
        (isBaselineElevatorMatrix_uniformReflectiveTransitionMatrix hN).isStochasticMatrix
        p hp s₀ :=
  optimalFloorWaitingObjective_le_of_baseline
    (isBaselineElevatorMatrix_uniformReflectiveTransitionMatrix hN) p hp s₀

end OptimizationObjective

/-! ### Reachability, Superharmonic Finiteness, and Saturation Breakdown (`main.tex:365`) -/

section FinitenessAndSaturation

private def clearFloor {N : ℕ} (w : Fin N → Bool) (c' : Fin N) : Fin N → Bool :=
  fun j ↦ if j = c' then false else w j

private theorem floorWaitingTransitionMatrix_clearFloor_pos {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} {p : Fin N → ℝ}
    (hp : ∀ j : Fin N, 0 ≤ p j ∧ p j < 1)
    (c c' : Fin N) (w : Fin N → Bool) (hPcc' : 0 < P c c') :
    0 < floorWaitingTransitionMatrix P p (c, w) (c', clearFloor w c') := by
  rw [floorWaitingTransitionMatrix_apply]
  refine mul_pos hPcc' (Finset.prod_pos fun j _ ↦ ?_)
  rw [floorWaitStepProb_def]
  by_cases hj : j = c'
  · simp [clearFloor, hj]
  · simp only [hj, ↓reduceIte, clearFloor]
    cases hw : w j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      linarith [(hp j).2]
    · simp

private theorem matrix_pow_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : ∀ x y : S, 0 ≤ Q x y) :
    ∀ (k : ℕ) (x y : S), 0 ≤ (Q ^ k) x y
  | 0, x, y => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | k + 1, x, y => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (matrix_pow_nonneg hQ k x z) (hQ z y)

private theorem pos_pow_of_walk {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : ∀ x y : S, 0 ≤ Q x y) :
    ∀ (l : List S) (x y : S), List.IsChain (fun u v ↦ 0 < Q u v) (x :: l) →
      (x :: l).getLast (List.cons_ne_nil x l) = y → 0 < (Q ^ l.length) x y
  | [], x, y, _, hlast => by
    simp only [List.getLast_singleton] at hlast
    subst hlast
    simp
  | z :: rest, x, y, hchain, hlast => by
    rw [List.isChain_cons_cons] at hchain
    have hrest := pos_pow_of_walk hQ rest z y hchain.2 hlast
    rw [List.length_cons, pow_succ', Matrix.mul_apply]
    have hterm : 0 < Q x z * (Q ^ rest.length) z y := mul_pos hchain.1 hrest
    have hle : Q x z * (Q ^ rest.length) z y ≤ ∑ u : S, Q x u * (Q ^ rest.length) u y :=
      Finset.single_le_sum
        (fun u _ ↦ mul_nonneg (hQ x u) (matrix_pow_nonneg hQ rest.length u y))
        (Finset.mem_univ z)
    linarith

private def walkStates {N : ℕ} (w : Fin N → Bool) : List (Fin N) → List (FloorWaitingState N)
  | [] => []
  | c' :: cs => (c', clearFloor w c') :: walkStates (clearFloor w c') cs

private theorem walkStates_isChain {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} {p : Fin N → ℝ}
    (hp : ∀ j : Fin N, 0 ≤ p j ∧ p j < 1) :
    ∀ (cs : List (Fin N)) (c : Fin N) (w : Fin N → Bool),
      List.IsChain (fun a b : Fin N ↦ 0 < P a b) (c :: cs) →
      List.IsChain (fun u v : FloorWaitingState N ↦
          0 < floorWaitingTransitionMatrix P p u v)
        ((c, w) :: walkStates w cs)
  | [], _, _, _ => List.isChain_singleton _
  | c' :: cs, c, w, hchain => by
    rw [List.isChain_cons_cons] at hchain
    rw [walkStates, List.isChain_cons_cons]
    exact ⟨floorWaitingTransitionMatrix_clearFloor_pos hp c c' w hchain.1,
      walkStates_isChain hp cs c' (clearFloor w c') hchain.2⟩

private theorem walkStates_getLast {N : ℕ} :
    ∀ (cs : List (Fin N)) (c : Fin N) (w : Fin N → Bool),
      ((c, w) :: walkStates w cs).getLast (List.cons_ne_nil _ _) =
        ((c :: cs).getLast (List.cons_ne_nil c cs),
          fun j ↦ if j ∈ cs then false else w j)
  | [], c, w => by
    ext j <;> simp [walkStates]
  | c' :: cs, c, w => by
    simp only [walkStates, List.getLast_cons_cons]
    rw [walkStates_getLast cs c' (clearFloor w c')]
    ext j
    · rfl
    · by_cases hcs : j ∈ cs <;> by_cases hjc : j = c' <;> simp [clearFloor, hcs, hjc]

private def descendFloors {N : ℕ} : ℕ → ℕ → List (Fin N)
  | _, 0 => []
  | a, k + 1 => if h : a - 1 < N then ⟨a - 1, h⟩ :: descendFloors (a - 1) k else []

private theorem descendFloors_isChain {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsBaselineElevatorMatrix P) :
    ∀ (k a : ℕ) (ha : a < N), k ≤ a →
      List.IsChain (fun x y : Fin N ↦ 0 < P x y) (⟨a, ha⟩ :: descendFloors a k)
  | 0, a, ha, _ => by simp [descendFloors]
  | k + 1, a, ha, hk => by
    have hsub : a - 1 < N := by omega
    simp only [descendFloors, hsub, ↓reduceDIte, List.isChain_cons_cons]
    exact ⟨hP.pos_of_dist_eq_one (by dsimp; omega),
      descendFloors_isChain hP k (a - 1) hsub (by omega)⟩

private theorem descendFloors_getLast {N : ℕ} :
    ∀ (k a : ℕ) (ha : a < N), k ≤ a →
      ((⟨a, ha⟩ :: descendFloors a k).getLast (List.cons_ne_nil _ _)).1 = a - k
  | 0, a, _, _ => by simp [descendFloors]
  | k + 1, a, ha, hk => by
    have hsub : a - 1 < N := by omega
    simp only [descendFloors, hsub, ↓reduceDIte, List.getLast_cons_cons]
    rw [descendFloors_getLast k (a - 1) hsub (by omega)]
    omega

private theorem mem_descendFloors {N : ℕ} :
    ∀ (k a : ℕ) (_ha : a < N), k ≤ a → ∀ (m : ℕ) (hm : m < N),
      a - k ≤ m → m < a → (⟨m, hm⟩ : Fin N) ∈ descendFloors a k
  | 0, a, _, _, m, _, h1, h2 => by omega
  | k + 1, a, _ha, hk, m, hm, h1, h2 => by
    have hsub : a - 1 < N := by omega
    simp only [descendFloors, hsub, ↓reduceDIte, List.mem_cons]
    by_cases hma : m = a - 1
    · left; ext; exact hma
    · right; exact mem_descendFloors k (a - 1) hsub (by omega) m hm (by omega) (by omega)

private def ascendFloors {N : ℕ} : ℕ → ℕ → List (Fin N)
  | _, 0 => []
  | a, k + 1 => if h : a + 1 < N then ⟨a + 1, h⟩ :: ascendFloors (a + 1) k else []

private theorem ascendFloors_isChain {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : IsBaselineElevatorMatrix P) :
    ∀ (k a : ℕ) (ha : a < N), a + k < N →
      List.IsChain (fun x y : Fin N ↦ 0 < P x y) (⟨a, ha⟩ :: ascendFloors a k)
  | 0, a, _, _ => by simp [ascendFloors]
  | k + 1, a, ha, hak => by
    have hadd : a + 1 < N := by omega
    simp only [ascendFloors, hadd, ↓reduceDIte, List.isChain_cons_cons]
    exact ⟨hP.pos_of_dist_eq_one (by dsimp; omega),
      ascendFloors_isChain hP k (a + 1) hadd (by omega)⟩

private theorem ascendFloors_getLast {N : ℕ} :
    ∀ (k a : ℕ) (ha : a < N), a + k < N →
      ((⟨a, ha⟩ :: ascendFloors a k).getLast (List.cons_ne_nil _ _)).1 = a + k
  | 0, a, _, _ => by simp [ascendFloors]
  | k + 1, a, ha, hak => by
    have hadd : a + 1 < N := by omega
    simp only [ascendFloors, hadd, ↓reduceDIte, List.getLast_cons_cons]
    rw [ascendFloors_getLast k (a + 1) hadd (by omega)]
    omega

private theorem mem_ascendFloors {N : ℕ} :
    ∀ (k a : ℕ) (_hak : a + k < N) (m : ℕ) (hm : m < N),
      a < m → m ≤ a + k → (⟨m, hm⟩ : Fin N) ∈ ascendFloors a k
  | 0, a, _, m, _, h1, h2 => by omega
  | k + 1, a, _hak, m, hm, h1, h2 => by
    have hadd : a + 1 < N := by omega
    simp only [ascendFloors, hadd, ↓reduceDIte, List.mem_cons]
    by_cases hma : m = a + 1
    · left; ext; exact hma
    · right; exact mem_ascendFloors k (a + 1) (by omega) m hm (by omega) (by omega)

private theorem isChain_append_of_getLast_eq {α : Type*} {R : α → α → Prop} :
    ∀ (l₁ : List α) (x y : α) (l₂ : List α),
      List.IsChain R (x :: l₁) → (x :: l₁).getLast (List.cons_ne_nil x l₁) = y →
      List.IsChain R (y :: l₂) → List.IsChain R (x :: (l₁ ++ l₂))
  | [], x, y, l₂, _, hlast, hc2 => by
    simp only [List.getLast_singleton] at hlast
    rwa [hlast]
  | z :: rest, x, y, l₂, hc1, hlast, hc2 => by
    rw [List.isChain_cons_cons] at hc1
    rw [List.cons_append, List.isChain_cons_cons]
    exact ⟨hc1.1, isChain_append_of_getLast_eq rest z y l₂ hc1.2 hlast hc2⟩

private theorem getLast_cons_append_eq {α : Type*} :
    ∀ (l₁ : List α) (x : α) (l₂ : List α),
      (x :: (l₁ ++ l₂)).getLast (List.cons_ne_nil x (l₁ ++ l₂)) =
        ((x :: l₁).getLast (List.cons_ne_nil x l₁) :: l₂).getLast (List.cons_ne_nil _ l₂)
  | [], _, _ => rfl
  | _ :: rest, _, l₂ => getLast_cons_append_eq rest _ l₂

/-- **Multi-Step Sweep Reachability**: for any baseline elevator policy `P` and sub-unit arrival
rates `0 ≤ p_j < 1`, every all-clear state `allClearState i` is reachable in finitely many steps
from every initial state `s₀` (in `1` step if `N = 1`, and via an adjacent valid-state step
followed by a full down-up-down sweep `c₁ → 0 → N - 1 → i` with zero new presses if `2 ≤ N`). -/
theorem exists_pos_pow_allClearState {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsBaselineElevatorMatrix P)
    {p : Fin N → ℝ} (hp : ∀ j : Fin N, 0 ≤ p j ∧ p j < 1)
    (i : Fin N) (s₀ : FloorWaitingState N) :
    ∃ k : ℕ, 0 < ((floorWaitingTransitionMatrix P p) ^ k) s₀ (allClearState i) := by
  have hp_le : ∀ j : Fin N, 0 ≤ p j ∧ p j ≤ 1 := fun j ↦ ⟨(hp j).1, le_of_lt (hp j).2⟩
  have hQ_nonneg := floorWaitingTransitionMatrix_nonneg hP.isStochasticMatrix hp_le
  by_cases hN1 : N = 1
  · refine ⟨1, ?_⟩
    rw [pow_one]
    have hs1 : s₀.1 = i := Fin.ext (by omega)
    have hPii : P i i = 1 := by
      have hrow := hP.isStochasticMatrix.row_sum i
      have huniv : (Finset.univ : Finset (Fin N)) = {i} := by
        ext j; simp [Fin.ext_iff]; omega
      rwa [huniv, Finset.sum_singleton] at hrow
    have htarget : (i, clearFloor s₀.2 i) = allClearState i := by
      refine Prod.ext (by simp) (funext fun j ↦ ?_)
      have hji : j = i := Fin.ext (by omega)
      simp [clearFloor, hji]
    have hP_pos : 0 < P s₀.1 i := by
      rw [hs1, hPii]
      exact zero_lt_one
    have hstep := floorWaitingTransitionMatrix_clearFloor_pos hp s₀.1 i s₀.2 hP_pos
    rwa [htarget] at hstep
  · have hN2 : 2 ≤ N := by have := hP.numFloors_pos; omega
    have hs0_lt : (s₀.1 : ℕ) < N := s₀.1.2
    let c₁ : Fin N := if (s₀.1 : ℕ) = 0 then ⟨1, by omega⟩ else ⟨(s₀.1 : ℕ) - 1, by omega⟩
    let lDown1 : List (Fin N) := descendFloors (c₁ : ℕ) (c₁ : ℕ)
    let lUp : List (Fin N) := ascendFloors 0 (N - 1)
    let lDown2 : List (Fin N) := descendFloors (N - 1) ((N - 1) - (i : ℕ))
    let floors : List (Fin N) := c₁ :: (lDown1 ++ lUp ++ lDown2)
    have hc1_step : 0 < P s₀.1 c₁ := by
      refine hP.pos_of_dist_eq_one ?_
      dsimp only [c₁]
      split_ifs with hs0
      · dsimp; omega
      · dsimp; omega
    have hlast1 : (c₁ :: lDown1).getLast (List.cons_ne_nil c₁ lDown1) = ⟨0, by omega⟩ := by
      ext
      simpa [lDown1] using descendFloors_getLast (c₁ : ℕ) (c₁ : ℕ) c₁.2 le_rfl
    have hlast2 :
        (⟨0, by omega⟩ :: lUp).getLast (List.cons_ne_nil _ lUp) = ⟨N - 1, by omega⟩ := by
      ext
      simpa [lUp] using ascendFloors_getLast (N - 1) 0 (by omega) (by omega)
    have hlast3 :
        (⟨N - 1, by omega⟩ :: lDown2).getLast (List.cons_ne_nil _ lDown2) = i := by
      ext
      have hi_lt : (i : ℕ) < N := i.2
      have h := descendFloors_getLast (N := N) ((N - 1) - (i : ℕ)) (N - 1) (by omega) (by omega)
      simp only [lDown2] at *
      omega
    have hchain12 : List.IsChain (fun a b : Fin N ↦ 0 < P a b) (c₁ :: (lDown1 ++ lUp)) :=
      isChain_append_of_getLast_eq lDown1 c₁ ⟨0, by omega⟩ lUp
        (descendFloors_isChain hP (c₁ : ℕ) (c₁ : ℕ) c₁.2 le_rfl) hlast1
        (ascendFloors_isChain hP (N - 1) 0 (by omega) (by omega))
    have hlast12 :
        (c₁ :: (lDown1 ++ lUp)).getLast (List.cons_ne_nil _ _) = ⟨N - 1, by omega⟩ := by
      rw [getLast_cons_append_eq, hlast1, hlast2]
    have hchain123 :
        List.IsChain (fun a b : Fin N ↦ 0 < P a b) (c₁ :: (lDown1 ++ lUp ++ lDown2)) := by
      simpa [List.append_assoc] using
        isChain_append_of_getLast_eq (lDown1 ++ lUp) c₁ ⟨N - 1, by omega⟩ lDown2
          hchain12 hlast12 (descendFloors_isChain hP ((N - 1) - (i : ℕ)) (N -
            1) (by omega) (by omega))
    have hchain_floors : List.IsChain (fun a b : Fin N ↦ 0 < P a b) (s₀.1 :: floors) := by
      dsimp only [floors]
      rw [List.isChain_cons_cons]
      exact ⟨hc1_step, hchain123⟩
    have hmem_all : ∀ j : Fin N, j ∈ floors := by
      intro j
      dsimp only [floors, lDown1, lUp]
      simp only [List.mem_cons, List.mem_append]
      by_cases hj0 : (j : ℕ) = 0
      · by_cases hc0 : (c₁ : ℕ) = 0
        · left; ext; omega
        · right; left; left
          have h0 : (⟨0, by omega⟩ : Fin N) ∈ descendFloors (c₁ : ℕ) (c₁ : ℕ) :=
            mem_descendFloors (c₁ : ℕ) (c₁ : ℕ) c₁.2 le_rfl 0 (by omega) (by omega) (by omega)
          have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
          rwa [hj_eq]
      · right; left; right
        exact mem_ascendFloors (N - 1) 0 (by omega) (j : ℕ) j.2 (by omega) (by omega)
    have hlast_floors : (s₀.1 :: floors).getLast (List.cons_ne_nil s₀.1 floors) = i := by
      dsimp only [floors]
      rw [List.getLast_cons_cons, getLast_cons_append_eq, hlast12, hlast3]
    refine ⟨(walkStates s₀.2 floors).length, ?_⟩
    refine pos_pow_of_walk hQ_nonneg (walkStates s₀.2 floors) s₀ (allClearState i)
      (walkStates_isChain hp floors s₀.1 s₀.2 hchain_floors) ?_
    rw [walkStates_getLast floors s₀.1 s₀.2, hlast_floors]
    refine Prod.ext (by simp) (funext fun j ↦ ?_)
    simp [hmem_all j]

private theorem meanSetHittingTime_ne_top_of_exists_pos_pow {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : ProbabilityTheory.IsStochasticMatrix Q) (target : S)
    (hreach : ∀ x : S, ∃ k : ℕ, 0 < (Q ^ k) x target) (s₀ : S) :
    Q.meanSetHittingTime hQ {target} s₀ ≠ ⊤ := by
  classical
  let d : S → ℕ := fun x ↦ Nat.find (hreach x)
  have hd_spec : ∀ x : S, 0 < (Q ^ d x) x target := fun x ↦ Nat.find_spec (hreach x)
  have hd_min : ∀ (x : S) (k : ℕ), 0 < (Q ^ k) x target → d x ≤ k :=
    fun x k hk ↦ Nat.find_min' (hreach x) hk
  let K : ℕ := Finset.univ.sup d
  have hd_le_K : ∀ x : S, d x ≤ K := fun x ↦ Finset.le_sup (Finset.mem_univ x)
  have hstep_ex : ∀ x : S, x ≠ target → ∃ y : S, 0 < Q x y ∧ d y + 1 ≤ d x := by
    intro x hx
    have hpos : 0 < d x := by
      by_contra h0
      have hd0 : d x = 0 := by omega
      have h0pow := hd_spec x
      rw [hd0, pow_zero, Matrix.one_apply] at h0pow
      split_ifs at h0pow with hxt
      · exact hx hxt
      · linarith
    obtain ⟨m, hm⟩ : ∃ m, d x = m + 1 := ⟨d x - 1, by omega⟩
    have hsum : 0 < ∑ y : S, Q x y * (Q ^ m) y target := by
      have h := hd_spec x
      rwa [hm, pow_succ', Matrix.mul_apply] at h
    obtain ⟨y, _, hy_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum)
    have hy_nonneg : 0 ≤ Q x y * (Q ^ m) y target :=
      mul_nonneg (hQ.nonneg x y) (matrix_pow_nonneg hQ.nonneg m y target)
    have hy : 0 < Q x y * (Q ^ m) y target := lt_of_le_of_ne hy_nonneg (Ne.symm hy_ne)
    have hQ_pos : 0 < Q x y := by
      by_contra hle
      have h0 : Q x y = 0 := le_antisymm (not_lt.mp hle) (hQ.nonneg x y)
      simp [h0] at hy
    have hpow_pos : 0 < (Q ^ m) y target := by
      by_contra hle
      have h0 : (Q ^ m) y target = 0 :=
        le_antisymm (not_lt.mp hle) (matrix_pow_nonneg hQ.nonneg m y target)
      simp [h0] at hy
    exact ⟨y, hQ_pos, by have := hd_min y m hpow_pos; omega⟩
  let posVals : Finset ℝ :=
    (Finset.univ ×ˢ Finset.univ).image (fun p : S × S ↦ Q p.1 p.2) |>.filter (0 < ·)
  have hpos_ne : posVals.Nonempty := by
    have hrow1 : ∑ y : S, Q target y = 1 := hQ.row_sum target
    obtain ⟨y₀, _, hy₀_ne⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [hrow1]; exact one_ne_zero)
    have hy₀_pos : 0 < Q target y₀ := lt_of_le_of_ne (hQ.nonneg target y₀) (Ne.symm hy₀_ne)
    refine ⟨Q target y₀, ?_⟩
    simp only [posVals, Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨(target, y₀), Finset.mem_univ _, rfl⟩, hy₀_pos⟩
  let ε : ℝ := posVals.min' hpos_ne
  have hε_pos : 0 < ε := (Finset.mem_filter.mp (Finset.min'_mem posVals hpos_ne)).2
  have hε_le : ∀ x y : S, 0 < Q x y → ε ≤ Q x y := by
    intro x y hxy
    refine Finset.min'_le posVals (Q x y) ?_
    simp only [posVals, Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨(x, y), Finset.mem_univ _, rfl⟩, hxy⟩
  let A : ℝ := max 1 (2 / ε)
  have hA_ge_one : 1 ≤ A := le_max_left 1 (2 / ε)
  have hA_mul : 2 ≤ ε * A := by
    have h := mul_le_mul_of_nonneg_left (le_max_right 1 (2 / ε)) (le_of_lt hε_pos)
    rwa [mul_div_cancel₀ 2 (ne_of_gt hε_pos)] at h
  let g : S → ℝ := fun x ↦ A ^ K - A ^ (K - d x)
  have hg_nonneg : ∀ x : S, 0 ≤ g x := fun x ↦
    sub_nonneg.mpr (pow_le_pow_right₀ hA_ge_one (Nat.sub_le K (d x)))
  have hg_le : ∀ x : S, g x ≤ A ^ K := fun x ↦
    sub_le_self _ (pow_nonneg (by linarith) _)
  refine (Matrix.toReal_meanSetHittingTime_le_of_superharmonic hQ hg_nonneg (fun x hx ↦ ?_) s₀).1
  simp only [Set.mem_singleton_iff] at hx
  obtain ⟨y₀, hy₀_pos, hy₀_d⟩ := hstep_ex x hx
  have hQ_y₀ : ε ≤ Q x y₀ := hε_le x y₀ hy₀_pos
  have hsum_split : ∑ y : S, Q x y * g y =
      Q x y₀ * g y₀ + ∑ y ∈ Finset.univ.erase y₀, Q x y * g y :=
    (Finset.add_sum_erase Finset.univ (fun y ↦ Q x y * g y) (Finset.mem_univ y₀)).symm
  have hrest_le : ∑ y ∈ Finset.univ.erase y₀, Q x y * g y ≤ (1 - Q x y₀) * A ^ K := by
    have hrow : ∑ y ∈ Finset.univ.erase y₀, Q x y = 1 - Q x y₀ := by
      have hr := hQ.row_sum x
      rw [← Finset.add_sum_erase Finset.univ (fun y ↦ Q x y) (Finset.mem_univ y₀)] at hr
      linarith
    calc ∑ y ∈ Finset.univ.erase y₀, Q x y * g y
        ≤ ∑ y ∈ Finset.univ.erase y₀, Q x y * A ^ K :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hg_le y) (hQ.nonneg x y)
      _ = (∑ y ∈ Finset.univ.erase y₀, Q x y) * A ^ K := (Finset.sum_mul _ _ _).symm
      _ = (1 - Q x y₀) * A ^ K := by rw [hrow]
  have hpow_step : A ^ (K - d x) * A ≤ A ^ (K - d y₀) := by
    rw [← pow_succ]
    refine pow_le_pow_right₀ hA_ge_one ?_
    have := hd_le_K x
    omega
  have hy₀_bound : Q x y₀ * g y₀ ≤ Q x y₀ * (A ^ K - A ^ (K - d x) * A) := by
    refine mul_le_mul_of_nonneg_left ?_ (hQ.nonneg x y₀)
    dsimp only [g]
    linarith
  have hlower : 1 ≤ A ^ (K - d x) * (ε * A - 1) := by
    have hp1 : 1 ≤ A ^ (K - d x) := one_le_pow₀ hA_ge_one
    nlinarith
  calc 1 + ∑ y : S, Q x y * g y
      = 1 + (Q x y₀ * g y₀ + ∑ y ∈ Finset.univ.erase y₀, Q x y * g y) := by rw [hsum_split]
    _ ≤ 1 + (Q x y₀ * (A ^ K - A ^ (K - d x) * A) + (1 - Q x y₀) * A ^ K) := by linarith
    _ = 1 + A ^ K - (Q x y₀ * A) * A ^ (K - d x) := by ring
    _ ≤ 1 + A ^ K - (ε * A) * A ^ (K - d x) := by
        have h1 : (ε * A) * A ^ (K - d x) ≤ (Q x y₀ * A) * A ^ (K - d x) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hQ_y₀ (by linarith))
            (pow_nonneg (by linarith) _)
        linarith
    _ ≤ A ^ K - A ^ (K - d x) := by linarith
    _ = g x := rfl

/-- Under sub-unit arrival rates `0 ≤ p_j < 1` and any baseline elevator policy `P`, the expected
first hitting time to every all-clear state `allClearState i` from any initial state `s₀` is
strictly finite (`≠ ⊤`). -/
theorem meanSetHittingTime_allClearState_ne_top {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsBaselineElevatorMatrix P)
    {p : Fin N → ℝ} (hp : ∀ j : Fin N, 0 ≤ p j ∧ p j < 1)
    (i : Fin N) (s₀ : FloorWaitingState N) :
    (floorWaitingTransitionMatrix P p).meanSetHittingTime
        (isStochasticMatrix_floorWaitingTransitionMatrix hP.isStochasticMatrix
          (fun j ↦ ⟨(hp j).1, le_of_lt (hp j).2⟩))
        {allClearState i} s₀ ≠ ⊤ :=
  meanSetHittingTime_ne_top_of_exists_pos_pow
    (isStochasticMatrix_floorWaitingTransitionMatrix hP.isStochasticMatrix
      (fun j ↦ ⟨(hp j).1, le_of_lt (hp j).2⟩))
    (allClearState i)
    (exists_pos_pow_allClearState hP hp i)
    s₀

/-- Under sub-unit arrival rates `0 ≤ p_j < 1` and any baseline elevator policy `P`, the total
expected first hitting objective `totalAllClearHittingObjective` is finite (`≠ ⊤`). -/
theorem totalAllClearHittingObjective_ne_top {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsBaselineElevatorMatrix P)
    {p : Fin N → ℝ} (hp : ∀ j : Fin N, 0 ≤ p j ∧ p j < 1)
    (s₀ : FloorWaitingState N) :
    totalAllClearHittingObjective P hP.isStochasticMatrix p
        (fun j ↦ ⟨(hp j).1, le_of_lt (hp j).2⟩) s₀ ≠ ⊤ := by
  rw [totalAllClearHittingObjective_def, ENNReal.sum_ne_top]
  intro i _
  exact meanSetHittingTime_allClearState_ne_top hP hp i s₀

/-- Under sub-unit arrival rates `0 ≤ p_j < 1` and `1 ≤ N`, the optimal policy objective
`optimalFloorWaitingObjective` is finite (`≠ ⊤`). -/
theorem optimalFloorWaitingObjective_ne_top {N : ℕ} (hN : 1 ≤ N)
    {p : Fin N → ℝ} (hp : ∀ j : Fin N, 0 ≤ p j ∧ p j < 1)
    (s₀ : FloorWaitingState N) :
    optimalFloorWaitingObjective p (fun j ↦ ⟨(hp j).1, le_of_lt (hp j).2⟩) s₀ ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_
    (optimalFloorWaitingObjective_le_uniformReflective hN p
      (fun j ↦ ⟨(hp j).1, le_of_lt (hp j).2⟩) s₀)
  exact totalAllClearHittingObjective_ne_top
    (isBaselineElevatorMatrix_uniformReflectiveTransitionMatrix hN) hp s₀

/-- **Arrival-Rate Saturation (`main.tex:365` supposition)**: when `3 ≤ N` and `p ≡ 1`, at least
one floor `j₀ ≠ i` is unvisited and receives a call with probability `1`, so every one-step
transition into `allClearState i` has probability `0`. -/
theorem floorWaitingTransitionMatrix_allClearState_eq_zero_of_saturated {N : ℕ} (hN : 3 ≤ N)
    (P : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) (s : FloorWaitingState N) :
    floorWaitingTransitionMatrix P (fun _ ↦ (1 : ℝ)) s (allClearState i) = 0 := by
  have hex : ∃ j₀ : Fin N, j₀ ≠ i := by
    by_cases hi0 : (i : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
  obtain ⟨j₀, hj₀⟩ := hex
  rw [floorWaitingTransitionMatrix_apply]
  have hfactor :
      floorWaitStepProb (fun _ ↦ (1 : ℝ)) (allClearState i).1 j₀ (s.2 j₀)
        ((allClearState i).2 j₀) = 0 := by
    simp only [allClearState_fst, allClearState_snd, floorWaitStepProb_def, hj₀, ↓reduceIte,
      Bool.false_eq_true, sub_self]
    cases s.2 j₀ <;> rfl
  rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hfactor, mul_zero]

/-- When `3 ≤ N` and `p ≡ 1`, `allClearState i` cannot be reached in any `k ≥ 1` steps. -/
theorem pow_floorWaitingTransitionMatrix_allClearState_eq_zero_of_saturated {N : ℕ} (hN : 3 ≤ N)
    (P : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (s₀ : FloorWaitingState N),
      ((floorWaitingTransitionMatrix P (fun _ ↦ (1 : ℝ))) ^ k) s₀ (allClearState i) = 0
  | 0, hk, _ => by omega
  | 1, _, s₀ => by
    rw [pow_one]
    exact floorWaitingTransitionMatrix_allClearState_eq_zero_of_saturated hN P i s₀
  | m + 2, _, s₀ => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [floorWaitingTransitionMatrix_allClearState_eq_zero_of_saturated hN P i z, mul_zero]

/-- **Infinite Hitting Time Under Saturation (`main.tex:365`)**: when `3 ≤ N` and `p ≡ 1`, for
every initial state `s₀ ≠ allClearState i`, the expected first hitting time to `allClearState i`
is `⊤`. -/
theorem meanSetHittingTime_allClearState_eq_top_of_saturated {N : ℕ} (hN : 3 ≤ N)
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P)
    (i : Fin N) {s₀ : FloorWaitingState N} (hs₀ : s₀ ≠ allClearState i) :
    (floorWaitingTransitionMatrix P (fun _ ↦ (1 : ℝ))).meanSetHittingTime
        (isStochasticMatrix_floorWaitingTransitionMatrix hP
          (fun _ ↦ ⟨zero_le_one, le_rfl⟩))
        {allClearState i} s₀ = ⊤ := by
  let Q := floorWaitingTransitionMatrix P (fun _ ↦ (1 : ℝ))
  let hQ := isStochasticMatrix_floorWaitingTransitionMatrix hP (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
  let target := allClearState i
  let T := {x : FloorWaitingState N // x ≠ target}
  have : Nonempty T := ⟨⟨s₀, hs₀⟩⟩
  let M : ℝ≥0∞ := Finset.univ.inf fun x : T ↦ Q.meanSetHittingTime hQ {target} x.1
  have hM_le : ∀ y : FloorWaitingState N, y ≠ target → M ≤ Q.meanSetHittingTime hQ {target} y :=
    fun y hy ↦ Finset.inf_le (f := fun x : T ↦ Q.meanSetHittingTime hQ {target} x.1)
      (Finset.mem_univ ⟨y, hy⟩)
  have hM_top : M = ⊤ := by
    by_contra hne
    obtain ⟨x₀, _, hx₀⟩ :=
      Finset.exists_mem_eq_inf (Finset.univ : Finset T) Finset.univ_nonempty
        (fun x : T ↦ Q.meanSetHittingTime hQ {target} x.1)
    have heq := Matrix.meanSetHittingTime_eq_one_add_sum hQ (x := x₀.1) (A := {target}) x₀.2
    have hzero_t : Q x₀.1 target = 0 :=
      floorWaitingTransitionMatrix_allClearState_eq_zero_of_saturated hN P i x₀.1
    have hsum_ge : M ≤ ∑ y : FloorWaitingState N,
        ENNReal.ofReal (Q x₀.1 y) * Q.meanSetHittingTime hQ {target} y := by
      have hsplit := (Finset.add_sum_erase Finset.univ
        (fun y ↦ ENNReal.ofReal (Q x₀.1 y) * Q.meanSetHittingTime hQ {target} y)
        (Finset.mem_univ target)).symm
      rw [hsplit, hzero_t, ENNReal.ofReal_zero, zero_mul, zero_add]
      have hbound : ∑ y ∈ Finset.univ.erase target, ENNReal.ofReal (Q x₀.1 y) * M ≤
          ∑ y ∈ Finset.univ.erase target,
            ENNReal.ofReal (Q x₀.1 y) * Q.meanSetHittingTime hQ {target} y := by
        refine Finset.sum_le_sum fun y hy ↦ ?_
        have hyt : y ≠ target := (Finset.mem_erase.mp hy).1
        exact mul_le_mul_right (hM_le y hyt) _
      have hsum_one : ∑ y ∈ Finset.univ.erase target, ENNReal.ofReal (Q x₀.1 y) = 1 := by
        have hrow := hQ.row_sum x₀.1
        rw [← Finset.add_sum_erase Finset.univ (fun y ↦ Q x₀.1 y) (Finset.mem_univ target),
          hzero_t, zero_add] at hrow
        rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hQ.nonneg x₀.1 y), hrow, ENNReal.ofReal_one]
      calc M = 1 * M := (one_mul M).symm
        _ = (∑ y ∈ Finset.univ.erase target, ENNReal.ofReal (Q x₀.1 y)) * M := by rw [hsum_one]
        _ = ∑ y ∈ Finset.univ.erase target, ENNReal.ofReal (Q x₀.1 y) * M := Finset.sum_mul _ _ _
        _ ≤ ∑ y ∈ Finset.univ.erase target,
              ENNReal.ofReal (Q x₀.1 y) * Q.meanSetHittingTime hQ {target} y := hbound
    have hle_M : 1 + M ≤ M := by
      calc 1 + M ≤ 1 + ∑ y : FloorWaitingState N,
              ENNReal.ofReal (Q x₀.1 y) * Q.meanSetHittingTime hQ {target} y :=
            add_le_add le_rfl hsum_ge
        _ = Q.meanSetHittingTime hQ {target} x₀.1 := heq.symm
        _ = M := hx₀.symm
    have hlt_M : M < 1 + M := by
      nth_rw 1 [← zero_add M]
      exact ENNReal.add_lt_add_right hne zero_lt_one
    exact not_lt_of_ge hle_M hlt_M
  exact top_unique (hM_top ▸ hM_le s₀ hs₀)

end FinitenessAndSaturation

/-! ### Concrete 1-Floor and 2-Floor Policy Evaluation Witnesses -/

section ConcretePolicyWitnesses

/-- **1-Floor Policy Evaluation Witness**: in a 1-floor building (`N = 1`), starting from the
all-clear state `allClearState 0`, the optimal policy objective is `0`. -/
theorem oneFloor_optimalFloorWaitingObjective_eq_zero
    (p : Fin 1 → ℝ) (hp : ∀ j : Fin 1, 0 ≤ p j ∧ p j ≤ 1) :
    optimalFloorWaitingObjective p hp (allClearState 0) = 0 := by
  refine le_antisymm ?_ zero_le
  refine le_trans (optimalFloorWaitingObjective_le_uniformReflective (by decide) p hp
    (allClearState 0)) ?_
  rw [totalAllClearHittingObjective_def, Fin.sum_univ_one,
    Matrix.meanSetHittingTime_eq_zero_of_mem _ (Set.mem_singleton _)]

/-- **2-Floor Policy Evaluation Witness**: in a 2-floor building (`N = 2`) with zero call-arrival
rates (`p ≡ 0`) under the symmetric lazy reflective policy `uniformReflectiveTransitionMatrix 2`,
the total all-clear hitting objective `totalAllClearHittingObjective` is both strictly positive
and finite (`0 < ...` and `... ≠ ⊤`) from every initial state `s₀`. -/
theorem twoFloor_zeroArrival_uniformReflective_witness (s₀ : FloorWaitingState 2) :
    let P₂ := uniformReflectiveTransitionMatrix 2
    let hP₂ := isBaselineElevatorMatrix_uniformReflectiveTransitionMatrix (N := 2) (by decide)
    let p₀ : Fin 2 → ℝ := fun _ ↦ 0
    let hp₀ : ∀ j : Fin 2, 0 ≤ p₀ j ∧ p₀ j ≤ 1 := fun _ ↦ ⟨le_rfl, zero_le_one⟩
    0 < totalAllClearHittingObjective P₂ hP₂.isStochasticMatrix p₀ hp₀ s₀ ∧
      totalAllClearHittingObjective P₂ hP₂.isStochasticMatrix p₀ hp₀ s₀ ≠ ⊤ := by
  intro P₂ hP₂ p₀ hp₀
  have hp₀_lt : ∀ j : Fin 2, 0 ≤ p₀ j ∧ p₀ j < 1 := fun _ ↦ ⟨le_rfl, zero_lt_one⟩
  refine ⟨?_, totalAllClearHittingObjective_ne_top hP₂ hp₀_lt s₀⟩
  rw [totalAllClearHittingObjective_def, Fin.sum_univ_two]
  have hne : allClearState (0 : Fin 2) ≠ allClearState (1 : Fin 2) := by
    intro h
    have := congrArg (fun s : FloorWaitingState 2 ↦ (s.1 : ℕ)) h
    simp at this
  by_cases hs0 : s₀ = allClearState (0 : Fin 2)
  · have hs1 : s₀ ≠ allClearState (1 : Fin 2) := hs0 ▸ hne
    rw [Matrix.meanSetHittingTime_eq_one_add_sum _ (x := s₀) (A := {allClearState 1}) hs1]
    calc (0 : ℝ≥0∞) < 1 := zero_lt_one
      _ ≤ 1 + ∑ y, ENNReal.ofReal (floorWaitingTransitionMatrix P₂ p₀ s₀ y) *
            (floorWaitingTransitionMatrix P₂ p₀).meanSetHittingTime
              (isStochasticMatrix_floorWaitingTransitionMatrix hP₂.isStochasticMatrix hp₀)
              {allClearState 1} y := le_self_add
      _ ≤ _ := le_add_self
  · rw [Matrix.meanSetHittingTime_eq_one_add_sum _ (x := s₀) (A := {allClearState 0}) hs0]
    calc (0 : ℝ≥0∞) < 1 := zero_lt_one
      _ ≤ 1 + ∑ y, ENNReal.ofReal (floorWaitingTransitionMatrix P₂ p₀ s₀ y) *
            (floorWaitingTransitionMatrix P₂ p₀).meanSetHittingTime
              (isStochasticMatrix_floorWaitingTransitionMatrix hP₂.isStochasticMatrix hp₀)
              {allClearState 0} y := le_self_add
      _ ≤ _ := le_self_add

private theorem isBaselineElevatorMatrix_swapMatrixFinTwo :
    IsBaselineElevatorMatrix ProbabilityTheory.swapMatrixFinTwo := by
  rw [isBaselineElevatorMatrix_iff]
  refine ⟨by decide, ProbabilityTheory.isStochasticMatrix_swapMatrixFinTwo,
    fun a b hab ↦ ?_, fun a b _ ↦ ?_⟩
  · omega
  · fin_cases a <;> fin_cases b <;> simp_all [ProbabilityTheory.swapMatrixFinTwo_apply]

/-- In a 2-floor building with zero call-arrival rates (`p ≡ 0`), starting from the all-clear
state `allClearState 0`, the optimal expected total hitting objective equals `1` and is attained
by the deterministic floor-swapping policy `ProbabilityTheory.swapMatrixFinTwo`. -/
theorem twoFloor_zeroArrival_optimalFloorWaitingObjective_eq_one :
    let p₀ : Fin 2 → ℝ := fun _ ↦ 0
    let hp₀ : ∀ j : Fin 2, 0 ≤ p₀ j ∧ p₀ j ≤ 1 := fun _ ↦ ⟨le_rfl, zero_le_one⟩
    optimalFloorWaitingObjective p₀ hp₀ (allClearState 0) = 1 := by
  intro p₀ hp₀
  have hs01 : allClearState (0 : Fin 2) ≠ allClearState (1 : Fin 2) := by
    intro h
    have := congrArg (fun s : FloorWaitingState 2 ↦ (s.1 : ℕ)) h
    simp at this
  have hswap := isBaselineElevatorMatrix_swapMatrixFinTwo
  have _ : Nonempty {P : Matrix (Fin 2) (Fin 2) ℝ // IsBaselineElevatorMatrix P} :=
    ⟨⟨ProbabilityTheory.swapMatrixFinTwo, hswap⟩⟩
  refine le_antisymm ?_ ?_
  · refine le_trans (optimalFloorWaitingObjective_le_of_baseline hswap p₀ hp₀ (allClearState 0)) ?_
    let Q := floorWaitingTransitionMatrix ProbabilityTheory.swapMatrixFinTwo p₀
    let hQ := isStochasticMatrix_floorWaitingTransitionMatrix hswap.isStochasticMatrix hp₀
    have hQ01 : Q (allClearState 0) (allClearState 1) = 1 := by
      dsimp only [Q]
      rw [floorWaitingTransitionMatrix_apply]
      have hswap01 : ProbabilityTheory.swapMatrixFinTwo (allClearState (0 : Fin 2)).1
          (allClearState (1 : Fin 2)).1 = 1 := by
        simp [ProbabilityTheory.swapMatrixFinTwo_apply]
      rw [hswap01, one_mul, Fin.prod_univ_two]
      have hf0 : floorWaitStepProb p₀ (allClearState (1 : Fin 2)).1 0
          ((allClearState (0 : Fin 2)).2 0) ((allClearState (1 : Fin 2)).2 0) = 1 := by
        simp [floorWaitStepProb_def, p₀]
      have hf1 : floorWaitStepProb p₀ (allClearState (1 : Fin 2)).1 1
          ((allClearState (0 : Fin 2)).2 1) ((allClearState (1 : Fin 2)).2 1) = 1 := by
        simp [floorWaitStepProb_def]
      rw [hf0, hf1, mul_one]
    have hQ_zero : ∀ y ∈ Finset.univ.erase (allClearState (1 : Fin 2)),
        Q (allClearState 0) y = 0 := by
      have hrow := hQ.row_sum (allClearState 0)
      rw [← Finset.add_sum_erase Finset.univ (fun y ↦ Q (allClearState 0) y)
        (Finset.mem_univ (allClearState 1)), hQ01] at hrow
      have hsum0 : ∑ y ∈ Finset.univ.erase (allClearState (1 : Fin 2)),
          Q (allClearState 0) y = 0 := by linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg
        fun y _ ↦ hQ.nonneg (allClearState 0) y).mp hsum0
    rw [totalAllClearHittingObjective_def, Fin.sum_univ_two]
    change Q.meanSetHittingTime hQ {allClearState 0} (allClearState 0) +
      Q.meanSetHittingTime hQ {allClearState 1} (allClearState 0) ≤ 1
    rw [Matrix.meanSetHittingTime_eq_zero_of_mem _ (Set.mem_singleton _), zero_add,
      Matrix.meanSetHittingTime_eq_one_add_sum _ (x := allClearState 0)
        (A := {allClearState 1}) hs01]
    have hsum_zero : (∑ y : FloorWaitingState 2,
        ENNReal.ofReal (Q (allClearState 0) y) *
          Q.meanSetHittingTime hQ {allClearState 1} y) = 0 := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun y ↦ ENNReal.ofReal (Q (allClearState 0) y) *
          Q.meanSetHittingTime hQ {allClearState 1} y)
        (Finset.mem_univ (allClearState 1))]
      rw [Matrix.meanSetHittingTime_eq_zero_of_mem _ (Set.mem_singleton _), mul_zero, zero_add]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      rw [hQ_zero y hy, ENNReal.ofReal_zero, zero_mul]
    rw [hsum_zero, add_zero]
  · refine le_iInf fun ⟨P, hP⟩ ↦ ?_
    rw [totalAllClearHittingObjective_def, Fin.sum_univ_two,
      Matrix.meanSetHittingTime_eq_zero_of_mem _ (Set.mem_singleton _), zero_add,
      Matrix.meanSetHittingTime_eq_one_add_sum _ (x := allClearState 0)
        (A := {allClearState 1}) hs01]
    exact le_self_add

end ConcretePolicyWitnesses

end Papers.arxiv_2209_12401
