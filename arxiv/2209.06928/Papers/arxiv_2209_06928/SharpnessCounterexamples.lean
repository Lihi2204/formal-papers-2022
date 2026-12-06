module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor Snedeker, "Limit Cycles of AdaBoost",
   arXiv:2209.06928 (v1), https://arxiv.org/abs/2209.06928. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_06928.RudinExample

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Sharpness Counterexamples and Boundary Witnesses

Provides compiling sharpness counterexamples supporting `README.md` (`## Formalization Notes`):

- **Counterexample 1 (`counterexample_thm3wgt_zero_weight`,
  `counterexample_thm3wgt_trajectory_zero_weight`)**: failure of the converse of Theorem 13
  (`thm:3wgt`)—both stepwise and over an infinite trajectory with `0 < r t < 1`—when a
  misclassified coordinate has zero weight (`w 0 3 = 0`).
- **Counterexample 2 (`counterexample_gencyc_irrational_altWeights`)**: failure of Theorem 17
  (`thm:gencyc`) when alternative weight contributions are irrational (`β ∉ ℚ`), even with
  strictly positive weights, `HasPeriodicLearningCondition`, and constant golden-ratio edge cycle
  `r ≡ φ⁻¹`.
- **Counterexample 3 (`counterexample_gencyc_rational_edge`)**: failure of single-step uniqueness
  on a rational edge `r = 1 / 2` even with strictly positive weights, `∇`, and rational alternative
  weights for both trajectories.
- **Counterexample 4 (`counterexample_gencyc_zero_weight`)**: failure of Theorem 17 (`thm:gencyc`)
  on full trajectories when a coordinate has zero weight, even with `r ≡ φ⁻¹`, `∇`, and `β ∈ ℚ`.
- **Boundary witness (`fareyMap_half_ne_gaussMap_half_witness`)**: `F (1 / 2) ≠ G (1 / 2)`
  (`main.tex:245` vs. `main.tex:250–256`).

## Main declarations

- `counterexample_thm3wgt_zero_weight`
- `counterexample_thm3wgt_trajectory_zero_weight`
- `counterexample_gencyc_irrational_altWeights`
- `counterexample_gencyc_rational_edge`
- `counterexample_gencyc_zero_weight`
- `fareyMap_half_ne_gaussMap_half_witness`

## Source correspondence

- `main.tex` and `README.md` (`## Formalization Notes`).

## Formalization notes

- Each theorem in this file witnesses the sharpness of the corresponding hypothesis documented in
  `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2209_06928

open Finset Set

section Counterexamples

private lemma goldenRatio_inv_pos_c : 0 < Real.goldenRatio⁻¹ :=
  inv_pos.mpr Real.goldenRatio_pos

private lemma goldenRatio_inv_lt_one_c : Real.goldenRatio⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio

private lemma goldenRatio_inv_sq_eq_c :
    Real.goldenRatio⁻¹ ^ 2 = 1 - Real.goldenRatio⁻¹ := by
  have hfix : 1 / (Real.goldenRatio⁻¹ + 1) = Real.goldenRatio⁻¹ := by
    simpa [Dynamics.fareyRight_def] using Dynamics.fareyRight_goldenRatio_inv
  have hpos : Real.goldenRatio⁻¹ + 1 ≠ 0 := by positivity [goldenRatio_inv_pos_c]
  have hmul : 1 = Real.goldenRatio⁻¹ * (Real.goldenRatio⁻¹ + 1) :=
    (div_eq_iff hpos).mp hfix
  linarith

private lemma goldenRatio_inv_mul_add_one_c :
    Real.goldenRatio⁻¹ * (1 + Real.goldenRatio⁻¹) = 1 := by
  linarith [goldenRatio_inv_sq_eq_c]

/-- **Counterexample 1 (`thm:3wgt` converse requires positive weights)**:
with a zero-weight coordinate `w_prev 3 = 0`, `HasSimplifiedEdgeUpdate` can hold (with positive
edges `0 < r_prev < 1` and `0 < r_curr < 1`) while `JMinus η_prev η_curr ≠ ∅` (`3 ∈ JMinus`). -/
theorem counterexample_thm3wgt_zero_weight :
    ∃ (w_prev : Fin 4 → ℝ) (η_prev η_curr : Fin 4 → ℤ),
      w_prev ∈ ProbSimplex (Fin 4) ∧
        IsMistakeDichotomy η_prev ∧
        IsMistakeDichotomy η_curr ∧
        0 < edge w_prev η_prev ∧
        |edge w_prev η_prev| < 1 ∧
        0 < edge (weightUpdate w_prev η_prev (edge w_prev η_prev)) η_curr ∧
        edge (weightUpdate w_prev η_prev (edge w_prev η_prev)) η_curr < 1 ∧
        HasSimplifiedEdgeUpdate w_prev η_prev η_curr (edge w_prev η_prev)
          (edge (weightUpdate w_prev η_prev (edge w_prev η_prev)) η_curr) ∧
        JMinus η_prev η_curr ≠ ∅ := by
  let w_prev : Fin 4 → ℝ := fun i ↦ if i = 0 then 1 / 2 else if i = 3 then 0 else 1 / 4
  let η_prev : Fin 4 → ℤ := fun i ↦ if i.val < 2 then 1 else -1
  let η_curr : Fin 4 → ℤ := fun i ↦ if i = 0 ∨ i = 2 then 1 else -1
  have hmem : w_prev ∈ ProbSimplex (Fin 4) := by
    rw [mem_probSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [w_prev], ?_⟩
    rw [Fin.sum_univ_four]
    simp [w_prev]
    norm_num
  have hdp : IsMistakeDichotomy η_prev := isMistakeDichotomy_iff.mpr fun i ↦ by
    simp only [η_prev]; split_ifs <;> simp
  have hdc : IsMistakeDichotomy η_curr := isMistakeDichotomy_iff.mpr fun i ↦ by
    simp only [η_curr]; split_ifs <;> simp
  have hrp : edge w_prev η_prev = 1 / 2 := by
    rw [edge_eq_sum_mul _ hdp, Fin.sum_univ_four]
    simp [w_prev, η_prev]
  have hrc : edge (weightUpdate w_prev η_prev (edge w_prev η_prev)) η_curr = 2 / 3 := by
    rw [edge_eq_sum_mul _ hdc, Fin.sum_univ_four, hrp]
    simp [weightUpdate_apply, w_prev, η_prev, η_curr]
    norm_num
  have hJp : JPlus η_prev η_curr = {1} := by
    ext i; fin_cases i <;> simp [η_prev, η_curr]
  have hupd : HasSimplifiedEdgeUpdate w_prev η_prev η_curr (edge w_prev η_prev)
      (edge (weightUpdate w_prev η_prev (edge w_prev η_prev)) η_curr) := by
    rw [hasSimplifiedEdgeUpdate_iff, hrc, hJp, Finset.sum_singleton, hrp]
    simp [w_prev]
    norm_num
  have hJm : JMinus η_prev η_curr ≠ ∅ := by
    intro h0
    have h3 : (3 : Fin 4) ∈ JMinus η_prev η_curr := by simp [η_prev, η_curr]
    rw [h0] at h3
    exact Finset.notMem_empty 3 h3
  exact ⟨w_prev, η_prev, η_curr, hmem, hdp, hdc, by rw [hrp]; norm_num, by rw [hrp]; norm_num,
    by rw [hrc]; norm_num, by rw [hrc]; norm_num, hupd, hJm⟩

/-- **Trajectory counterexample for Theorem 13 (`thm:3wgt`) converse**:
when coordinate `3` has zero weight (`w t 3 = 0`), a complete `IsAdaBoostTrajectoryFrom` with
positive edges `0 < r t < 1` can satisfy `HasSimplifiedEdgeUpdate` at every iteration `t : ℕ`
while `HasPeriodicLearningCondition η` fails (`η 0 3 = -1` and `η 1 3 = -1`). -/
theorem counterexample_thm3wgt_trajectory_zero_weight :
    ∃ (w : ℕ → Fin 4 → ℝ) (η : ℕ → Fin 4 → ℤ) (r : ℕ → ℝ),
      IsAdaBoostTrajectoryFrom w η r 0 ∧
        (∀ t, 0 < r t ∧ r t < 1) ∧
        (∀ t, HasSimplifiedEdgeUpdate (w t) (η t) (η (t + 1)) (r t) (r (t + 1))) ∧
        ¬ HasPeriodicLearningCondition η := by
  let w : ℕ → Fin 4 → ℝ := fun t i ↦
    match i with
    | 0 => rudinStatW t 0
    | 1 => rudinStatW t 1
    | 2 => rudinStatW t 2
    | 3 => 0
  let η : ℕ → Fin 4 → ℤ := fun t i ↦
    match i with
    | 0 => rudinEta t 0
    | 1 => rudinEta t 1
    | 2 => rudinEta t 2
    | 3 => if t = 0 ∨ t = 1 then -1 else 1
  let r : ℕ → ℝ := fun _ ↦ Real.goldenRatio⁻¹
  have hw_mem : ∀ t, w t ∈ ProbSimplex (Fin 4) := by
    intro t
    rw [mem_probSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact (rudinStatW_pos t 0).le
      · exact (rudinStatW_pos t 1).le
      · exact (rudinStatW_pos t 2).le
      · exact le_rfl
    · rw [Fin.sum_univ_four]
      have h3 := (mem_probSimplex_iff.mp (rudinStatW_mem_probSimplex t)).2
      rw [Fin.sum_univ_three] at h3
      simpa [w] using h3
  have hd : ∀ t, IsMistakeDichotomy (η t) := fun t ↦
    isMistakeDichotomy_iff.mpr fun i ↦ by
      fin_cases i
      · exact isMistakeDichotomy_iff.mp (rudinEta_dichotomy t) 0
      · exact isMistakeDichotomy_iff.mp (rudinEta_dichotomy t) 1
      · exact isMistakeDichotomy_iff.mp (rudinEta_dichotomy t) 2
      · simp only [η]; split_ifs <;> simp
  have hedge : ∀ t, r t = edge (w t) (η t) := by
    intro t
    rw [edge_eq_sum_mul _ (hd t), Fin.sum_univ_four]
    have h3 := rudinStatW_edge t
    rw [edge_eq_sum_mul _ (rudinEta_dichotomy t), Fin.sum_univ_three] at h3
    simpa [w, η, r] using h3.symm
  have hphi_pos := goldenRatio_inv_pos_c
  have hphi_lt1 := goldenRatio_inv_lt_one_c
  have hphi_abs : ∀ t, |r t| < 1 := fun t ↦ abs_lt.mpr ⟨by linarith, hphi_lt1⟩
  have hupd : ∀ t, w (t + 1) = weightUpdate (w t) (η t) (r t) := by
    intro t
    ext i
    have hs := congrFun (rudinStatW_weightUpdate t)
    fin_cases i
    · simpa [w, η, r, weightUpdate_apply] using hs 0
    · simpa [w, η, r, weightUpdate_apply] using hs 1
    · simpa [w, η, r, weightUpdate_apply] using hs 2
    · simp [w, weightUpdate_apply]
  have htraj : IsAdaBoostTrajectoryFrom w η r 0 :=
    isAdaBoostTrajectoryFrom_iff.mpr fun t _ ↦ ⟨hw_mem t, hd t, hedge t, hphi_abs t, hupd t⟩
  have hsimp : ∀ t, HasSimplifiedEdgeUpdate (w t) (η t) (η (t + 1)) (r t) (r (t + 1)) := by
    intro t
    rcases t with _ | t
    · have hJp : ∑ j ∈ JPlus (η 0) (η 1), w 0 j =
          ∑ j ∈ JPlus (rudinEta 0) (rudinEta 1), rudinStatW 0 j := by
        symm
        refine Finset.sum_bij (fun (j : Fin 3) _ ↦ j.castSucc) ?_ ?_ ?_ ?_
        · intro j hj; fin_cases j <;> simpa [η] using hj
        · intro a₁ _ a₂ _ h; exact Fin.castSucc_inj.mp h
        · intro b hb
          fin_cases b
          · exact ⟨0, by simpa [η] using hb, rfl⟩
          · exact ⟨1, by simpa [η] using hb, rfl⟩
          · exact ⟨2, by simpa [η] using hb, rfl⟩
          · simp [η] at hb
        · intro j _; fin_cases j <;> rfl
      have hempty0 : JMinus (rudinEta 0) (rudinEta 1) = ∅ :=
        (nablaStep_iff_JMinus_eq_empty rudinEta 0 (rudinEta_dichotomy 1)).mp
          (hasPeriodicLearningCondition_iff.mp rudinEta_nabla 0)
      have hstat0 := edge_update_of_JMinus_eq_empty (rudinStatW_mem_probSimplex 0)
        (rudinEta_dichotomy 0) (rudinEta_dichotomy 1) (rudinStatW_edge 0).symm
        (hphi_abs 0) (rudinStatW_weightUpdate 0) (rudinStatW_edge 1).symm hempty0
      rw [hasSimplifiedEdgeUpdate_iff, hJp]
      exact hasSimplifiedEdgeUpdate_iff.mp hstat0
    · have hempty : JMinus (η (t + 1)) (η (t + 2)) = ∅ := by
        rw [← nablaStep_iff_JMinus_eq_empty η (t + 1) (hd (t + 2)), nablaStep_iff]
        intro i hi
        fin_cases i
        · exact nablaStep_iff.mp (hasPeriodicLearningCondition_iff.mp rudinEta_nabla (t + 1)) 0 hi
        · exact nablaStep_iff.mp (hasPeriodicLearningCondition_iff.mp rudinEta_nabla (t + 1)) 1 hi
        · exact nablaStep_iff.mp (hasPeriodicLearningCondition_iff.mp rudinEta_nabla (t + 1)) 2 hi
        · simp [η]
      exact edge_update_of_JMinus_eq_empty (hw_mem (t + 1)) (hd (t + 1)) (hd (t + 2))
        (hedge (t + 1)) (hphi_abs (t + 1)) (hupd (t + 1)) (hedge (t + 2)) hempty
  have hnot : ¬ HasPeriodicLearningCondition η := by
    intro hnabla
    have h0 : η 0 3 = -1 := by simp [η]
    have h1 : η 1 3 = 1 := nablaStep_iff.mp (hasPeriodicLearningCondition_iff.mp hnabla 0) 3 h0
    simp [η] at h1
  exact ⟨w, η, r, htraj, fun _ ↦ ⟨hphi_pos, hphi_lt1⟩, hsimp, hnot⟩

private def ce2EtaA (t : ℕ) (i : Fin 4) : ℤ :=
  match t % 3 with
  | 0 => if i.val = 3 then -1 else 1
  | 1 => if i.val = 1 ∨ i.val = 2 then -1 else 1
  | _ => if i.val = 0 then -1 else 1

private def ce2EtaB (t : ℕ) (i : Fin 4) : ℤ :=
  if t < 3 then ce2EtaA t i
  else match t % 3 with
  | 0 => if i.val = 2 then -1 else 1
  | 1 => if i.val = 1 ∨ i.val = 3 then -1 else 1
  | _ => if i.val = 0 then -1 else 1

private noncomputable def ce2WA (t : ℕ) (i : Fin 4) : ℝ :=
  match t % 3 with
  | 0 => match i.val with
    | 0 => 1 / 2
    | 1 => Real.goldenRatio⁻¹ ^ 3 / 2
    | 2 => Real.goldenRatio⁻¹ ^ 2 / 2
    | _ => Real.goldenRatio⁻¹ ^ 2 / 2
  | 1 => match i.val with
    | 0 => Real.goldenRatio⁻¹ / 2
    | 1 => Real.goldenRatio⁻¹ ^ 4 / 2
    | 2 => Real.goldenRatio⁻¹ ^ 3 / 2
    | _ => 1 / 2
  | _ => match i.val with
    | 0 => Real.goldenRatio⁻¹ ^ 2 / 2
    | 1 => Real.goldenRatio⁻¹ ^ 2 / 2
    | 2 => Real.goldenRatio⁻¹ / 2
    | _ => Real.goldenRatio⁻¹ / 2

private noncomputable def ce2WB (t : ℕ) (i : Fin 4) : ℝ :=
  if t < 3 then ce2WA t i
  else match t % 3 with
  | 0 => match i.val with
    | 0 => 1 / 2
    | 1 => Real.goldenRatio⁻¹ ^ 3 / 2
    | 2 => Real.goldenRatio⁻¹ ^ 2 / 2
    | _ => Real.goldenRatio⁻¹ ^ 2 / 2
  | 1 => match i.val with
    | 0 => Real.goldenRatio⁻¹ / 2
    | 1 => Real.goldenRatio⁻¹ ^ 4 / 2
    | 2 => 1 / 2
    | _ => Real.goldenRatio⁻¹ ^ 3 / 2
  | _ => match i.val with
    | 0 => Real.goldenRatio⁻¹ ^ 2 / 2
    | 1 => Real.goldenRatio⁻¹ ^ 2 / 2
    | 2 => Real.goldenRatio⁻¹ / 2
    | _ => Real.goldenRatio⁻¹ / 2

private lemma ce2_golden_cubes :
    Real.goldenRatio⁻¹ ^ 2 = 1 - Real.goldenRatio⁻¹ ∧
      Real.goldenRatio⁻¹ ^ 3 = 2 * Real.goldenRatio⁻¹ - 1 ∧
      Real.goldenRatio⁻¹ ^ 4 = 2 - 3 * Real.goldenRatio⁻¹ := by
  have hsq : Real.goldenRatio⁻¹ ^ 2 = 1 - Real.goldenRatio⁻¹ := goldenRatio_inv_sq_eq_c
  refine ⟨hsq, ?_, ?_⟩
  · calc Real.goldenRatio⁻¹ ^ 3 = Real.goldenRatio⁻¹ * Real.goldenRatio⁻¹ ^ 2 := by ring
      _ = Real.goldenRatio⁻¹ * (1 - Real.goldenRatio⁻¹) := by rw [hsq]
      _ = Real.goldenRatio⁻¹ - Real.goldenRatio⁻¹ ^ 2 := by ring
      _ = 2 * Real.goldenRatio⁻¹ - 1 := by rw [hsq]; ring
  · calc Real.goldenRatio⁻¹ ^ 4 = (Real.goldenRatio⁻¹ ^ 2) ^ 2 := by ring
      _ = (1 - Real.goldenRatio⁻¹) ^ 2 := by rw [hsq]
      _ = 1 - 2 * Real.goldenRatio⁻¹ + Real.goldenRatio⁻¹ ^ 2 := by ring
      _ = 2 - 3 * Real.goldenRatio⁻¹ := by rw [hsq]; ring

private lemma ce2_step_eqs :
    (1 / 2 : ℝ) / (1 + Real.goldenRatio⁻¹) = Real.goldenRatio⁻¹ / 2 ∧
    (Real.goldenRatio⁻¹ / 2) / (1 + Real.goldenRatio⁻¹) = Real.goldenRatio⁻¹ ^ 2 / 2 ∧
    (Real.goldenRatio⁻¹ ^ 2 / 2) / (1 + Real.goldenRatio⁻¹) = Real.goldenRatio⁻¹ ^ 3 / 2 ∧
    (Real.goldenRatio⁻¹ ^ 3 / 2) / (1 + Real.goldenRatio⁻¹) = Real.goldenRatio⁻¹ ^ 4 / 2 ∧
    (Real.goldenRatio⁻¹ ^ 2 / 2) / (1 - Real.goldenRatio⁻¹) = 1 / 2 ∧
    (Real.goldenRatio⁻¹ ^ 3 / 2) / (1 - Real.goldenRatio⁻¹) = Real.goldenRatio⁻¹ / 2 ∧
    (Real.goldenRatio⁻¹ ^ 4 / 2) / (1 - Real.goldenRatio⁻¹) = Real.goldenRatio⁻¹ ^ 2 / 2 := by
  have hpos := goldenRatio_inv_pos_c
  have hsq : Real.goldenRatio⁻¹ ^ 2 = 1 - Real.goldenRatio⁻¹ := goldenRatio_inv_sq_eq_c
  have hmul : Real.goldenRatio⁻¹ * (1 + Real.goldenRatio⁻¹) = 1 := goldenRatio_inv_mul_add_one_c
  have h1pr : 1 + Real.goldenRatio⁻¹ ≠ 0 := by linarith
  have h1mr : 1 - Real.goldenRatio⁻¹ ≠ 0 := by rw [← hsq]; exact pow_ne_zero 2 hpos.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_eq_iff h1pr]; linarith [hmul]
  · rw [div_eq_iff h1pr]; symm
    calc (Real.goldenRatio⁻¹ ^ 2 / 2) * (1 + Real.goldenRatio⁻¹)
        = Real.goldenRatio⁻¹ * (Real.goldenRatio⁻¹ * (1 + Real.goldenRatio⁻¹)) / 2 := by ring
      _ = Real.goldenRatio⁻¹ / 2 := by rw [hmul]; ring
  · rw [div_eq_iff h1pr]; symm
    calc (Real.goldenRatio⁻¹ ^ 3 / 2) * (1 + Real.goldenRatio⁻¹)
        = Real.goldenRatio⁻¹ ^ 2 * (Real.goldenRatio⁻¹ * (1 + Real.goldenRatio⁻¹)) / 2 := by ring
      _ = Real.goldenRatio⁻¹ ^ 2 / 2 := by rw [hmul]; ring
  · rw [div_eq_iff h1pr]; symm
    calc (Real.goldenRatio⁻¹ ^ 4 / 2) * (1 + Real.goldenRatio⁻¹)
        = Real.goldenRatio⁻¹ ^ 3 * (Real.goldenRatio⁻¹ * (1 + Real.goldenRatio⁻¹)) / 2 := by ring
      _ = Real.goldenRatio⁻¹ ^ 3 / 2 := by rw [hmul]; ring
  · rw [div_eq_iff h1mr, hsq]; ring
  · rw [div_eq_iff h1mr, ← hsq]; ring
  · rw [div_eq_iff h1mr, ← hsq]; ring

private lemma ce2EtaA_dich (t : ℕ) : IsMistakeDichotomy (ce2EtaA t) := by
  rw [isMistakeDichotomy_iff]
  intro i
  simp only [ce2EtaA]
  have hm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  fin_cases i <;> rcases hm with h | h | h <;> simp [h]

private lemma ce2EtaB_dich (t : ℕ) : IsMistakeDichotomy (ce2EtaB t) := by
  rw [isMistakeDichotomy_iff]
  intro i
  by_cases ht : t < 3
  · simp only [ce2EtaB, ht, ite_true]
    exact isMistakeDichotomy_iff.mp (ce2EtaA_dich t) i
  · simp only [ce2EtaB, ht, ite_false]
    have hm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    fin_cases i <;> rcases hm with h | h | h <;> simp [h]

/-- **Counterexample 2 (`thm:gencyc` requires `rem:rat` (`HasRationalAltWeightsFrom`))**:
on `Fin 4`, two infinite trajectories share the constant golden-ratio Farey cycle `r ≡ φ⁻¹`,
satisfy `HasPeriodicLearningCondition`, have strictly positive weights, and agree identically on
iterations `0, 1, 2`, yet diverge at iteration `3` (`ηA 3 ≠ ηB 3`) because the alternative
weight contributions are irrational (`φ⁻¹ ∉ ℚ`). -/
theorem counterexample_gencyc_irrational_altWeights :
    ∃ (wA wB : ℕ → Fin 4 → ℝ) (ηA ηB : ℕ → Fin 4 → ℤ),
      IsFareyMapCycle (fun _ ↦ Real.goldenRatio⁻¹) 0 1 ∧
        IsAdaBoostTrajectoryFrom wA ηA (fun _ ↦ Real.goldenRatio⁻¹) 0 ∧
        IsAdaBoostTrajectoryFrom wB ηB (fun _ ↦ Real.goldenRatio⁻¹) 0 ∧
        HasPeriodicLearningCondition ηA ∧
        HasPeriodicLearningCondition ηB ∧
        (∀ t i, 0 < wA t i) ∧
        (∀ t i, 0 < wB t i) ∧
        (∀ t < 3, wA t = wB t ∧ ηA t = ηB t) ∧
        ηA 3 ≠ ηB 3 := by
  have hphi_pos := goldenRatio_inv_pos_c
  have hphi_lt1 := goldenRatio_inv_lt_one_c
  have hsq : Real.goldenRatio⁻¹ ^ 2 = 1 - Real.goldenRatio⁻¹ := goldenRatio_inv_sq_eq_c
  obtain ⟨_, hcube, hquart⟩ := ce2_golden_cubes
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := ce2_step_eqs
  have hposA : ∀ t i, 0 < ce2WA t i := by
    intro t i
    have hm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hm with h | h | h <;> fin_cases i <;> simp only [ce2WA, h] <;> positivity
  have hposB : ∀ t i, 0 < ce2WB t i := by
    intro t i
    simp only [ce2WB]
    split_ifs with ht
    · exact hposA t i
    · have hm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases hm with h | h | h <;> fin_cases i <;> simp only [h] <;> positivity
  have htrajA : IsAdaBoostTrajectoryFrom ce2WA ce2EtaA (fun _ ↦ Real.goldenRatio⁻¹) 0 := by
    rw [isAdaBoostTrajectoryFrom_iff]
    intro t _
    have hm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    have hmem : ce2WA t ∈ ProbSimplex (Fin 4) := by
      rw [mem_probSimplex_iff]
      refine ⟨fun i ↦ (hposA t i).le, ?_⟩
      rw [Fin.sum_univ_four]
      rcases hm with h | h | h <;>
        simp only [ce2WA, h, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] <;>
        linarith [hsq, hcube, hquart]
    have hedge : Real.goldenRatio⁻¹ = edge (ce2WA t) (ce2EtaA t) := by
      rw [edge_eq_sum_mul _ (ce2EtaA_dich t), Fin.sum_univ_four]
      have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
      rcases hm with h | h | h <;>
        simp only [ce2WA, ce2EtaA, h, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, Fin.isValue,
          Nat.reduceEqDiff, or_true, or_false, ite_true, ite_false,
          Int.cast_one, Int.cast_neg] <;>
        linarith [hsq, hcube, hquart]
    have hupd : ce2WA (t + 1) = weightUpdate (ce2WA t) (ce2EtaA t) Real.goldenRatio⁻¹ := by
      ext i
      rw [weightUpdate_apply]
      rcases hm with h | h | h
      · have h' : (t + 1) % 3 = 1 := by omega
        fin_cases i <;>
          simp only [ce2WA, ce2EtaA, h, h'] <;>
          generalize Real.goldenRatio⁻¹ = φ' at hs1 hs2 hs3 hs4 hs5 hs6 hs7 ⊢ <;>
          norm_num <;> (try rw [← sub_eq_add_neg]) <;> symm <;> assumption
      · have h' : (t + 1) % 3 = 2 := by omega
        fin_cases i <;>
          simp only [ce2WA, ce2EtaA, h, h'] <;>
          generalize Real.goldenRatio⁻¹ = φ' at hs1 hs2 hs3 hs4 hs5 hs6 hs7 ⊢ <;>
          norm_num <;> (try rw [← sub_eq_add_neg]) <;> symm <;> assumption
      · have h' : (t + 1) % 3 = 0 := by omega
        fin_cases i <;>
          simp only [ce2WA, ce2EtaA, h, h'] <;>
          generalize Real.goldenRatio⁻¹ = φ' at hs1 hs2 hs3 hs4 hs5 hs6 hs7 ⊢ <;>
          norm_num <;> (try rw [← sub_eq_add_neg]) <;> symm <;> assumption
    exact ⟨hmem, ce2EtaA_dich t, hedge, abs_lt.mpr ⟨by linarith, hphi_lt1⟩, hupd⟩
  have htrajB : IsAdaBoostTrajectoryFrom ce2WB ce2EtaB (fun _ ↦ Real.goldenRatio⁻¹) 0 := by
    rw [isAdaBoostTrajectoryFrom_iff]
    intro t _
    have hm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    have hmem : ce2WB t ∈ ProbSimplex (Fin 4) := by
      rw [mem_probSimplex_iff]
      refine ⟨fun i ↦ (hposB t i).le, ?_⟩
      rw [Fin.sum_univ_four]
      by_cases ht : t < 3
      · rcases hm with h | h | h <;>
          simp only [ce2WB, ce2WA, ht, ite_true, h, Fin.val_zero, Fin.val_one, Fin.val_two,
            Fin.isValue] <;>
          linarith [hsq, hcube, hquart]
      · rcases hm with h | h | h <;>
          simp only [ce2WB, ht, ite_false, h, Fin.val_zero, Fin.val_one, Fin.val_two,
            Fin.isValue] <;>
          linarith [hsq, hcube, hquart]
    have hedge : Real.goldenRatio⁻¹ = edge (ce2WB t) (ce2EtaB t) := by
      rw [edge_eq_sum_mul _ (ce2EtaB_dich t), Fin.sum_univ_four]
      have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
      by_cases ht : t < 3
      · rcases hm with h | h | h <;>
          simp only [ce2WB, ce2WA, ce2EtaB, ce2EtaA, ht, ite_true, h,
            Fin.val_zero, Fin.val_one, Fin.val_two, hv3, Fin.isValue,
            Nat.reduceEqDiff, or_true, or_false, ite_true, ite_false,
            Int.cast_one, Int.cast_neg] <;>
          linarith [hsq, hcube, hquart]
      · rcases hm with h | h | h <;>
          simp only [ce2WB, ce2EtaB, ht, ite_false, h,
            Fin.val_zero, Fin.val_one, Fin.val_two, hv3, Fin.isValue,
            Nat.reduceEqDiff, or_true, or_false, ite_true, ite_false,
            Int.cast_one, Int.cast_neg] <;>
          linarith [hsq, hcube, hquart]
    have hupd : ce2WB (t + 1) = weightUpdate (ce2WB t) (ce2EtaB t) Real.goldenRatio⁻¹ := by
      ext i
      rw [weightUpdate_apply]
      rcases lt_trichotomy t 2 with ht2 | rfl | ht2
      · have ht3 : t < 3 := by omega
        have ht13 : t + 1 < 3 := by omega
        have ha := (isAdaBoostTrajectoryFrom_iff.mp htrajA t (Nat.zero_le t)).2.2.2.2
        have hstep := congrFun ha i
        rw [weightUpdate_apply] at hstep
        simp only [ce2WB, ce2EtaB, ht3, ht13, ite_true, hstep]
      · fin_cases i <;>
          simp only [ce2WB, ce2WA, ce2EtaB, ce2EtaA] <;>
          generalize Real.goldenRatio⁻¹ = φ' at hs1 hs2 hs3 hs4 hs5 hs6 hs7 ⊢ <;>
          norm_num <;> (try rw [← sub_eq_add_neg]) <;> symm <;> assumption
      · have ht3 : ¬ t < 3 := by omega
        have ht13 : ¬ t + 1 < 3 := by omega
        rcases hm with h | h | h
        · have h' : (t + 1) % 3 = 1 := by omega
          fin_cases i <;>
            simp only [ce2WB, ce2EtaB, ht3, ht13, h, h'] <;>
            generalize Real.goldenRatio⁻¹ = φ' at hs1 hs2 hs3 hs4 hs5 hs6 hs7 ⊢ <;>
            norm_num <;> (try rw [← sub_eq_add_neg]) <;> symm <;> assumption
        · have h' : (t + 1) % 3 = 2 := by omega
          fin_cases i <;>
            simp only [ce2WB, ce2EtaB, ht3, ht13, h, h'] <;>
            generalize Real.goldenRatio⁻¹ = φ' at hs1 hs2 hs3 hs4 hs5 hs6 hs7 ⊢ <;>
            norm_num <;> (try rw [← sub_eq_add_neg]) <;> symm <;> assumption
        · have h' : (t + 1) % 3 = 0 := by omega
          fin_cases i <;>
            simp only [ce2WB, ce2EtaB, ht3, ht13, h, h'] <;>
            generalize Real.goldenRatio⁻¹ = φ' at hs1 hs2 hs3 hs4 hs5 hs6 hs7 ⊢ <;>
            norm_num <;> (try rw [← sub_eq_add_neg]) <;> symm <;> assumption
    exact ⟨hmem, ce2EtaB_dich t, hedge, abs_lt.mpr ⟨by linarith, hphi_lt1⟩, hupd⟩
  have hnablaA : HasPeriodicLearningCondition ce2EtaA := by
    rw [hasPeriodicLearningCondition_iff]
    intro t
    rw [nablaStep_iff]
    intro i hi
    have hm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hm with h | h | h
    · have h' : (t + 1) % 3 = 1 := by omega
      fin_cases i <;> simp [ce2EtaA, h, h'] at hi ⊢
    · have h' : (t + 1) % 3 = 2 := by omega
      fin_cases i <;> simp [ce2EtaA, h, h'] at hi ⊢
    · have h' : (t + 1) % 3 = 0 := by omega
      fin_cases i <;> simp [ce2EtaA, h, h'] at hi ⊢
  have hnablaB : HasPeriodicLearningCondition ce2EtaB := by
    rw [hasPeriodicLearningCondition_iff]
    intro t
    rw [nablaStep_iff]
    intro i hi
    rcases lt_trichotomy t 2 with ht2 | rfl | ht2
    · have ht3 : t < 3 := by omega
      have ht13 : t + 1 < 3 := by omega
      simp only [ce2EtaB, ht3, ht13, ite_true] at hi ⊢
      exact nablaStep_iff.mp (hasPeriodicLearningCondition_iff.mp hnablaA t) i hi
    · fin_cases i <;> simp [ce2EtaB, ce2EtaA] at hi ⊢
    · have ht3 : ¬ t < 3 := by omega
      have ht13 : ¬ t + 1 < 3 := by omega
      have hm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases hm with h | h | h
      · have h' : (t + 1) % 3 = 1 := by omega
        fin_cases i <;> simp [ce2EtaB, ht3, ht13, h, h'] at hi ⊢
      · have h' : (t + 1) % 3 = 2 := by omega
        fin_cases i <;> simp [ce2EtaB, ht3, ht13, h, h'] at hi ⊢
      · have h' : (t + 1) % 3 = 0 := by omega
        fin_cases i <;> simp [ce2EtaB, ht3, ht13, h, h'] at hi ⊢
  refine ⟨ce2WA, ce2WB, ce2EtaA, ce2EtaB, rudinStat_isFareyMapCycle, htrajA, htrajB,
    hnablaA, hnablaB, hposA, hposB, ?_, ?_⟩
  · intro t ht
    refine ⟨?_, ?_⟩ <;> ext i <;> simp [ce2WB, ce2EtaB, ht]
  · intro h
    have h2 := congrFun h 2
    simp [ce2EtaA, ce2EtaB] at h2

/-- **Counterexample 3 (`thm:gencyc` requires irrational / Farey edges)**:
at a rational edge `r = 1 / 2`, two distinct next-step mistake dichotomies `ηA_curr ≠ ηB_curr`
can arise from the same `(w_prev, η_prev, w_curr)`, with strictly positive weights, `JMinus = ∅`,
and rational alternative weights `βA, βB ∈ {1, 1 / 2}` for both trajectories. -/
theorem counterexample_gencyc_rational_edge :
    ∃ (w_prev w_curr : Fin 4 → ℝ) (η_prev ηA_curr ηB_curr : Fin 4 → ℤ),
      w_prev ∈ ProbSimplex (Fin 4) ∧
        (∀ i, 0 < w_prev i) ∧
        IsMistakeDichotomy η_prev ∧
        IsMistakeDichotomy ηA_curr ∧
        IsMistakeDichotomy ηB_curr ∧
        edge w_prev η_prev = 1 / 2 ∧
        w_curr = weightUpdate w_prev η_prev (1 / 2) ∧
        edge w_curr ηA_curr = 1 / 2 ∧
        edge w_curr ηB_curr = 1 / 2 ∧
        JMinus η_prev ηA_curr = ∅ ∧
        JMinus η_prev ηB_curr = ∅ ∧
        (∃ βA, IsAltWeights w_curr η_prev ηA_curr (1 / 2) βA ∧ ∀ i, ∃ q : ℚ, (q : ℝ) = βA i) ∧
        (∃ βB, IsAltWeights w_curr η_prev ηB_curr (1 / 2) βB ∧ ∀ i, ∃ q : ℚ, (q : ℝ) = βB i) ∧
        ηA_curr ≠ ηB_curr := by
  let w_prev : Fin 4 → ℝ := fun i ↦
    match i with | 0 => 3 / 8 | 1 => 3 / 16 | 2 => 3 / 16 | 3 => 1 / 4
  let w_curr : Fin 4 → ℝ := fun i ↦
    match i with | 0 => 1 / 4 | 1 => 1 / 8 | 2 => 1 / 8 | 3 => 1 / 2
  let η_prev : Fin 4 → ℤ := fun i ↦ if i = 3 then -1 else 1
  let ηA_curr : Fin 4 → ℤ := fun i ↦ if i = 1 ∨ i = 2 then -1 else 1
  let ηB_curr : Fin 4 → ℤ := fun i ↦ if i = 0 then -1 else 1
  have hmem : w_prev ∈ ProbSimplex (Fin 4) := by
    rw [mem_probSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [w_prev] <;> norm_num, ?_⟩
    rw [Fin.sum_univ_four]
    simp [w_prev]
    norm_num
  have hpos : ∀ i, 0 < w_prev i := fun i ↦ by fin_cases i <;> simp [w_prev]
  have hdp : IsMistakeDichotomy η_prev := isMistakeDichotomy_iff.mpr fun i ↦ by
    fin_cases i <;> simp [η_prev]
  have hdA : IsMistakeDichotomy ηA_curr := isMistakeDichotomy_iff.mpr fun i ↦ by
    fin_cases i <;> simp [ηA_curr]
  have hdB : IsMistakeDichotomy ηB_curr := isMistakeDichotomy_iff.mpr fun i ↦ by
    fin_cases i <;> simp [ηB_curr]
  have hrp : edge w_prev η_prev = 1 / 2 := by
    rw [edge_eq_sum_mul _ hdp, Fin.sum_univ_four]
    simp [w_prev, η_prev]
    norm_num
  have hupd : w_curr = weightUpdate w_prev η_prev (1 / 2) := by
    ext i
    rw [weightUpdate_apply]
    fin_cases i <;> simp [w_curr, w_prev, η_prev] <;> norm_num
  have hrA : edge w_curr ηA_curr = 1 / 2 := by
    rw [edge_eq_sum_mul _ hdA, Fin.sum_univ_four]
    simp [w_curr, ηA_curr]
    norm_num
  have hrB : edge w_curr ηB_curr = 1 / 2 := by
    rw [edge_eq_sum_mul _ hdB, Fin.sum_univ_four]
    simp [w_curr, ηB_curr]
    norm_num
  have hJA : JMinus η_prev ηA_curr = ∅ := by
    ext i; fin_cases i <;> simp [η_prev, ηA_curr]
  have hJB : JMinus η_prev ηB_curr = ∅ := by
    ext i; fin_cases i <;> simp [η_prev, ηB_curr]
  have hβA : ∃ βA, IsAltWeights w_curr η_prev ηA_curr (1 / 2) βA ∧
      ∀ i, ∃ q : ℚ, (q : ℝ) = βA i := by
    refine ⟨fun i ↦ if i = 1 ∨ i = 2 then 1 / 2 else 1, ?_, fun i ↦ ?_⟩
    · have hIp : IPlus η_prev ηA_curr = {0} := by ext i; fin_cases i <;> simp [η_prev, ηA_curr]
      have hIm : IMinus η_prev ηA_curr = {3} := by ext i; fin_cases i <;> simp [η_prev, ηA_curr]
      have hJp : JPlus η_prev ηA_curr = {1, 2} := by
        ext i; fin_cases i <;> simp [η_prev, ηA_curr]
      rw [isAltWeights_iff]
      refine ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [hIp], by simp [hIm],
        by simp [hJp]; norm_num, ?_, ?_, ?_⟩
      · intro i hi
        rw [hIp, Finset.mem_singleton] at hi
        subst hi; simp [w_curr]; norm_num
      · intro i hi
        rw [hIm, Finset.mem_singleton] at hi
        subst hi; simp [w_curr]
      · intro j hj
        rw [hJp] at hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> simp [w_curr] <;> norm_num
    · fin_cases i <;> [exact ⟨1, by norm_num⟩; exact ⟨1 / 2, by norm_num⟩;
        exact ⟨1 / 2, by norm_num⟩; exact ⟨1, by norm_num⟩]
  have hβB : ∃ βB, IsAltWeights w_curr η_prev ηB_curr (1 / 2) βB ∧
      ∀ i, ∃ q : ℚ, (q : ℝ) = βB i := by
    refine ⟨fun i ↦ if i = 1 ∨ i = 2 then 1 / 2 else 1, ?_, fun i ↦ ?_⟩
    · have hIp : IPlus η_prev ηB_curr = {1, 2} := by ext i; fin_cases i <;> simp [η_prev, ηB_curr]
      have hIm : IMinus η_prev ηB_curr = {3} := by ext i; fin_cases i <;> simp [η_prev, ηB_curr]
      have hJp : JPlus η_prev ηB_curr = {0} := by ext i; fin_cases i <;> simp [η_prev, ηB_curr]
      rw [isAltWeights_iff]
      refine ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [hIp]; norm_num, by simp [hIm],
        by simp [hJp], ?_, ?_, ?_⟩
      · intro i hi
        rw [hIp] at hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [w_curr] <;> norm_num
      · intro i hi
        rw [hIm, Finset.mem_singleton] at hi
        subst hi; simp [w_curr]
      · intro j hj
        rw [hJp, Finset.mem_singleton] at hj
        subst hj; simp [w_curr]; norm_num
    · fin_cases i <;> [exact ⟨1, by norm_num⟩; exact ⟨1 / 2, by norm_num⟩;
        exact ⟨1 / 2, by norm_num⟩; exact ⟨1, by norm_num⟩]
  have hne : ηA_curr ≠ ηB_curr := by
    intro h
    have h0 := congrFun h 0
    simp [ηA_curr, ηB_curr] at h0
  exact ⟨w_prev, w_curr, η_prev, ηA_curr, ηB_curr, hmem, hpos, hdp, hdA, hdB,
    hrp, hupd, hrA, hrB, hJA, hJB, hβA, hβB, hne⟩

/-- **Counterexample 4 (`thm:gencyc` requires positive weights)**:
adding a zero-weight fourth point to the Rudin stationary cycle yields two trajectories with
identical `IsFareyMapCycle` (`r ≡ φ⁻¹`), `HasPeriodicLearningCondition`, and rational alternative
weights `β ∈ {0, 1}`, agreeing for `t < 3` yet diverging at `t = 3`. -/
theorem counterexample_gencyc_zero_weight :
    ∃ (wA wB : ℕ → Fin 4 → ℝ) (ηA ηB : ℕ → Fin 4 → ℤ),
      IsFareyMapCycle (fun _ ↦ Real.goldenRatio⁻¹) 0 1 ∧
        IsAdaBoostTrajectoryFrom wA ηA (fun _ ↦ Real.goldenRatio⁻¹) 0 ∧
        IsAdaBoostTrajectoryFrom wB ηB (fun _ ↦ Real.goldenRatio⁻¹) 0 ∧
        HasPeriodicLearningCondition ηA ∧
        HasPeriodicLearningCondition ηB ∧
        HasRationalAltWeightsFrom wA ηA (fun _ ↦ Real.goldenRatio⁻¹) 0 ∧
        (∀ t < 3, wA t = wB t ∧ ηA t = ηB t) ∧
        ηA 3 ≠ ηB 3 := by
  let w4 : ℕ → Fin 4 → ℝ := fun t i ↦
    match i with
    | 0 => rudinStatW t 0
    | 1 => rudinStatW t 1
    | 2 => rudinStatW t 2
    | 3 => 0
  let ηA : ℕ → Fin 4 → ℤ := fun t i ↦
    match i with
    | 0 => rudinEta t 0
    | 1 => rudinEta t 1
    | 2 => rudinEta t 2
    | 3 => 1
  let ηB : ℕ → Fin 4 → ℤ := fun t i ↦
    match i with
    | 0 => rudinEta t 0
    | 1 => rudinEta t 1
    | 2 => rudinEta t 2
    | 3 => if t = 3 then -1 else 1
  have hw4_mem : ∀ t, w4 t ∈ ProbSimplex (Fin 4) := by
    intro t
    rw [mem_probSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact (rudinStatW_pos t 0).le
      · exact (rudinStatW_pos t 1).le
      · exact (rudinStatW_pos t 2).le
      · exact le_rfl
    · rw [Fin.sum_univ_four]
      have h3 := (mem_probSimplex_iff.mp (rudinStatW_mem_probSimplex t)).2
      rw [Fin.sum_univ_three] at h3
      simpa [w4] using h3
  have hdA : ∀ t, IsMistakeDichotomy (ηA t) := fun t ↦
    isMistakeDichotomy_iff.mpr fun i ↦ by
      fin_cases i
      · exact isMistakeDichotomy_iff.mp (rudinEta_dichotomy t) 0
      · exact isMistakeDichotomy_iff.mp (rudinEta_dichotomy t) 1
      · exact isMistakeDichotomy_iff.mp (rudinEta_dichotomy t) 2
      · exact Or.inl rfl
  have hdB : ∀ t, IsMistakeDichotomy (ηB t) := fun t ↦
    isMistakeDichotomy_iff.mpr fun i ↦ by
      fin_cases i
      · exact isMistakeDichotomy_iff.mp (rudinEta_dichotomy t) 0
      · exact isMistakeDichotomy_iff.mp (rudinEta_dichotomy t) 1
      · exact isMistakeDichotomy_iff.mp (rudinEta_dichotomy t) 2
      · simp only [ηB]; split_ifs <;> simp
  have hphi_pos := goldenRatio_inv_pos_c
  have hphi_lt1 := goldenRatio_inv_lt_one_c
  have hupd_step : ∀ (t : ℕ) (η_t : Fin 4 → ℤ),
      (∀ i : Fin 3, η_t i.castSucc = rudinEta t i) →
      w4 (t + 1) = weightUpdate (w4 t) η_t Real.goldenRatio⁻¹ := by
    intro t η_t hη_t
    ext i
    have hs := congrFun (rudinStatW_weightUpdate t)
    have h0 : η_t 0 = rudinEta t 0 := hη_t 0
    have h1 : η_t 1 = rudinEta t 1 := hη_t 1
    have h2 : η_t 2 = rudinEta t 2 := hη_t 2
    fin_cases i
    · have hs0 := hs 0
      simp only [weightUpdate_apply] at hs0
      simpa [w4, weightUpdate_apply, h0] using hs0
    · have hs1 := hs 1
      simp only [weightUpdate_apply] at hs1
      simpa [w4, weightUpdate_apply, h1] using hs1
    · have hs2 := hs 2
      simp only [weightUpdate_apply] at hs2
      simpa [w4, weightUpdate_apply, h2] using hs2
    · simp [w4, weightUpdate_apply]
  have hedge_step : ∀ (t : ℕ) (η_t : Fin 4 → ℤ), IsMistakeDichotomy η_t →
      (∀ i : Fin 3, η_t i.castSucc = rudinEta t i) →
      Real.goldenRatio⁻¹ = edge (w4 t) η_t := by
    intro t η_t hd hη_t
    rw [edge_eq_sum_mul _ hd, Fin.sum_univ_four]
    have h3 := rudinStatW_edge t
    rw [edge_eq_sum_mul _ (rudinEta_dichotomy t), Fin.sum_univ_three] at h3
    have h0 : η_t 0 = rudinEta t 0 := hη_t 0
    have h1 : η_t 1 = rudinEta t 1 := hη_t 1
    have h2 : η_t 2 = rudinEta t 2 := hη_t 2
    simpa [w4, h0, h1, h2] using h3.symm
  have htrajA : IsAdaBoostTrajectoryFrom w4 ηA (fun _ ↦ Real.goldenRatio⁻¹) 0 := by
    rw [isAdaBoostTrajectoryFrom_iff]
    intro t _
    refine ⟨hw4_mem t, hdA t,
      hedge_step t (ηA t) (hdA t) (fun i ↦ by fin_cases i <;> rfl),
      abs_lt.mpr ⟨by linarith, hphi_lt1⟩,
      hupd_step t (ηA t) (fun i ↦ by fin_cases i <;> rfl)⟩
  have htrajB : IsAdaBoostTrajectoryFrom w4 ηB (fun _ ↦ Real.goldenRatio⁻¹) 0 := by
    rw [isAdaBoostTrajectoryFrom_iff]
    intro t _
    refine ⟨hw4_mem t, hdB t,
      hedge_step t (ηB t) (hdB t) (fun i ↦ by fin_cases i <;> rfl),
      abs_lt.mpr ⟨by linarith, hphi_lt1⟩,
      hupd_step t (ηB t) (fun i ↦ by fin_cases i <;> rfl)⟩
  have hnablaA : HasPeriodicLearningCondition ηA := by
    rw [hasPeriodicLearningCondition_iff]
    intro t
    rw [nablaStep_iff]
    intro i hi
    fin_cases i
    · exact nablaStep_iff.mp (hasPeriodicLearningCondition_iff.mp rudinEta_nabla t) 0 hi
    · exact nablaStep_iff.mp (hasPeriodicLearningCondition_iff.mp rudinEta_nabla t) 1 hi
    · exact nablaStep_iff.mp (hasPeriodicLearningCondition_iff.mp rudinEta_nabla t) 2 hi
    · rfl
  have hnablaB : HasPeriodicLearningCondition ηB := by
    rw [hasPeriodicLearningCondition_iff]
    intro t
    rw [nablaStep_iff]
    intro i hi
    fin_cases i
    · exact nablaStep_iff.mp (hasPeriodicLearningCondition_iff.mp rudinEta_nabla t) 0 hi
    · exact nablaStep_iff.mp (hasPeriodicLearningCondition_iff.mp rudinEta_nabla t) 1 hi
    · exact nablaStep_iff.mp (hasPeriodicLearningCondition_iff.mp rudinEta_nabla t) 2 hi
    · simp only [ηB] at hi ⊢
      split_ifs at hi ⊢
      · omega
      · rfl
  have hβ : HasRationalAltWeightsFrom w4 ηA (fun _ ↦ Real.goldenRatio⁻¹) 0 := by
    rw [hasRationalAltWeightsFrom_iff]
    intro t ht
    have hstat := hasRationalAltWeightsFrom_iff.mp rudinStat_hasRationalAltWeightsFrom t ht
    rw [hasRationalAltWeightsAt_iff] at hstat ⊢
    obtain ⟨β3, hβ3_alt, hβ3_rat⟩ := hstat
    let β4 : Fin 4 → ℝ := fun i ↦
      match i with | 0 => β3 0 | 1 => β3 1 | 2 => β3 2 | 3 => 0
    refine ⟨β4, ?_, fun i ↦ ?_⟩
    · rw [isAltWeights_iff]
      rw [isAltWeights_iff] at hβ3_alt
      have hIp4 : ∑ i ∈ IPlus (ηA (t - 1)) (ηA t), β4 i =
          ∑ i ∈ IPlus (rudinEta (t - 1)) (rudinEta t), β3 i := by
        have hset : IPlus (ηA (t - 1)) (ηA t) =
            insert 3 ((IPlus (rudinEta (t - 1)) (rudinEta t)).map
              ⟨Fin.castSucc, fun _ _ h ↦ Fin.castSucc_inj.mp h⟩) := by
          ext i
          fin_cases i
          · simp only [mem_IPlus, ηA, Finset.mem_insert, Finset.mem_map]
            exact ⟨fun h ↦ Or.inr ⟨0, h, rfl⟩,
              by rintro (h | ⟨a, ha, ha0⟩)
                 · exact absurd h (by decide)
                 · have : a = 0 := Fin.castSucc_inj.mp ha0; subst this; exact ha⟩
          · simp only [mem_IPlus, ηA, Finset.mem_insert, Finset.mem_map]
            exact ⟨fun h ↦ Or.inr ⟨1, h, rfl⟩,
              by rintro (h | ⟨a, ha, ha1⟩)
                 · exact absurd h (by decide)
                 · have : a = 1 := Fin.castSucc_inj.mp ha1; subst this; exact ha⟩
          · simp only [mem_IPlus, ηA, Finset.mem_insert, Finset.mem_map]
            exact ⟨fun h ↦ Or.inr ⟨2, h, rfl⟩,
              by rintro (h | ⟨a, ha, ha2⟩)
                 · exact absurd h (by decide)
                 · have : a = 2 := Fin.castSucc_inj.mp ha2; subst this; exact ha⟩
          · simp [mem_IPlus, ηA]
        have hnotmem : (3 : Fin 4) ∉ (IPlus (rudinEta (t - 1)) (rudinEta t)).map
            ⟨Fin.castSucc, fun _ _ h ↦ Fin.castSucc_inj.mp h⟩ := by
          simp only [Finset.mem_map]
          rintro ⟨a, _, ha⟩
          fin_cases a <;> cases ha
        rw [hset, Finset.sum_insert hnotmem, Finset.sum_map]
        have hβ3_zero : β4 3 = 0 := rfl
        rw [hβ3_zero, zero_add]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        fin_cases i <;> rfl
      have hIm4 : ∑ i ∈ IMinus (ηA (t - 1)) (ηA t), β4 i =
          ∑ i ∈ IMinus (rudinEta (t - 1)) (rudinEta t), β3 i := by
        symm
        refine Finset.sum_bij (fun (i : Fin 3) _ ↦ i.castSucc) ?_ ?_ ?_ ?_
        · intro i hi; fin_cases i <;> simpa [ηA] using hi
        · intro a₁ _ a₂ _ h; exact Fin.castSucc_inj.mp h
        · intro b hb
          fin_cases b
          · exact ⟨0, by simpa [ηA] using hb, rfl⟩
          · exact ⟨1, by simpa [ηA] using hb, rfl⟩
          · exact ⟨2, by simpa [ηA] using hb, rfl⟩
          · simp [ηA] at hb
        · intro i _; fin_cases i <;> rfl
      have hJp4 : ∑ j ∈ JPlus (ηA (t - 1)) (ηA t), β4 j =
          ∑ j ∈ JPlus (rudinEta (t - 1)) (rudinEta t), β3 j := by
        symm
        refine Finset.sum_bij (fun (j : Fin 3) _ ↦ j.castSucc) ?_ ?_ ?_ ?_
        · intro j hj; fin_cases j <;> simpa [ηA] using hj
        · intro a₁ _ a₂ _ h; exact Fin.castSucc_inj.mp h
        · intro b hb
          fin_cases b
          · exact ⟨0, by simpa [ηA] using hb, rfl⟩
          · exact ⟨1, by simpa [ηA] using hb, rfl⟩
          · exact ⟨2, by simpa [ηA] using hb, rfl⟩
          · simp [ηA] at hb
        · intro j _; fin_cases j <;> rfl
      refine ⟨fun i ↦ by fin_cases i <;> [exact hβ3_alt.1 0; exact hβ3_alt.1 1;
          exact hβ3_alt.1 2; exact ⟨le_rfl, zero_le_one⟩],
        by rw [hIp4]; exact hβ3_alt.2.1,
        by rw [hIm4]; exact hβ3_alt.2.2.1,
        by rw [hJp4]; exact hβ3_alt.2.2.2.1, ?_, ?_, ?_⟩
      · intro i hi
        fin_cases i
        · exact hβ3_alt.2.2.2.2.1 0 (by simpa [ηA] using hi)
        · exact hβ3_alt.2.2.2.2.1 1 (by simpa [ηA] using hi)
        · exact hβ3_alt.2.2.2.2.1 2 (by simpa [ηA] using hi)
        · simp [w4, β4]
      · intro i hi
        fin_cases i
        · exact hβ3_alt.2.2.2.2.2.1 0 (by simpa [ηA] using hi)
        · exact hβ3_alt.2.2.2.2.2.1 1 (by simpa [ηA] using hi)
        · exact hβ3_alt.2.2.2.2.2.1 2 (by simpa [ηA] using hi)
        · simp [ηA] at hi
      · intro j hj
        fin_cases j
        · exact hβ3_alt.2.2.2.2.2.2 0 (by simpa [ηA] using hj)
        · exact hβ3_alt.2.2.2.2.2.2 1 (by simpa [ηA] using hj)
        · exact hβ3_alt.2.2.2.2.2.2 2 (by simpa [ηA] using hj)
        · simp [ηA] at hj
    · fin_cases i <;> [exact hβ3_rat 0; exact hβ3_rat 1; exact hβ3_rat 2; exact ⟨0, by norm_num⟩]
  refine ⟨w4, w4, ηA, ηB, rudinStat_isFareyMapCycle, htrajA, htrajB,
    hnablaA, hnablaB, hβ, ?_, ?_⟩
  · intro t ht
    refine ⟨rfl, ?_⟩
    ext i
    fin_cases i <;> simp [ηA, ηB, Nat.ne_of_lt ht]
  · intro h
    have h3 := congrFun h 3
    simp [ηA, ηB] at h3

/-- Boundary discrepancy (`main.tex` L245 vs L250–256): at `x = 1 / 2`, the Farey map takes
the value `1` whereas the Gauss map takes the value `0`. -/
theorem fareyMap_half_ne_gaussMap_half_witness :
    Dynamics.fareyMap ((1 : ℝ) / 2) = 1 ∧
      GenContFract.gaussMap ((1 : ℝ) / 2) = 0 ∧
      Dynamics.fareyMap ((1 : ℝ) / 2) ≠ GenContFract.gaussMap ((1 : ℝ) / 2) := by
  refine ⟨Dynamics.fareyMap_half, ?_, Dynamics.fareyMap_half_ne_gaussMap_half⟩
  rw [GenContFract.gaussMap_eq_fract_inv]
  norm_num

end Counterexamples

end Papers.arxiv_2209_06928
