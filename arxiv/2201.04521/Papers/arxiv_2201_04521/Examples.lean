module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallory E. Gaspard, Alexander Vladimirsky,
   "Optimal Driving Under Traffic Signal Uncertainty", arXiv:2201.04521v1,
   https://arxiv.org/abs/2201.04521. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_04521.Uncertainty

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Optimal Driving Under Traffic Signal Uncertainty: Examples 2, 4, and 5

Formalizes the concrete analytical feasibility, crossing-separation, and conditional-probability
identities for Examples 2, 4, and 5 in Section 5 (`examples.tex:35–50`, `83–149`) of Mallory E.
Gaspard and Alexander Vladimirsky, *"Optimal Driving Under Traffic Signal Uncertainty"*
(`arXiv:2201.04521v1`, CC BY 4.0), complementing the Example 1 and Example 3 theorems in
`ParetoAndCharacteristics.lean` and `PhaseYRHJB.lean`.

## Main declarations

* `Papers.arxiv_2201_04521.example2Start`, `example2_dAlpha_lt_and_waiting_admissible`:
  Example 2 configuration `(80, 15)` outside $\mathcal{I}_R$ with feasible waiting trajectory.
* `Papers.arxiv_2201_04521.example4Start`, `example4_crossing_separation`: Example 4
  intersection-crossing feasibility split at `(94, 0.85)` (`T₁ = 2` infeasible vs. `T₂ = 6`
  feasible).
* `Papers.arxiv_2201_04521.example5Start`, `example5PMF`,
  `example5_stage3CondProb_values`, `example5_crossing_feasible_T2_T3`: Example 5 three-outcome
  conditional probabilities `(1/4, 1/3, 1)` and crossing feasibility for `T₂ = 4` and `T₃ = 6`.

## Source correspondence

* `examples.tex` lines 35–50 (Example 2), 83–132 (Example 4), and
  134–149 (Example 5).

## Formalization Notes

None in this module. All proofs use standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_04521

open Set

/-! ### Example 2: Red–Green Waiting Configuration (`examples.tex:35–50`) -/

/-- Example 2 starting state `(d, v) = (80, 15)` (`examples.tex:49`). -/
def example2Start : StateVec := stateVec 80 15

lemma example2Start_def : example2Start = stateVec 80 15 := by rw [example2Start]

/-- **Example 2 Stopping-Boundary and Waiting Feasibility (`examples.tex:38–49`)**: at `(80, 15)`
under `equalWeightSignal`, `d_α(15) = 1125 / 38 < 80`, so `(80, 15)` lies strictly outside
`disallowedR` and `brakingControl` yields an admissible Phase-$Y$–$R$ waiting trajectory starting at
$t = T_R$. -/
theorem example2_dAlpha_lt_and_waiting_admissible (tY : ℝ) :
    dAlpha equalWeightSignal 15 = 1125 / 38 ∧
      dAlpha equalWeightSignal 15 < 80 ∧
      example2Start ∉ disallowedR equalWeightSignal ∧
      IsAdmissiblePhaseYR equalWeightSignal tY (tR equalWeightSignal tY) example2Start
        (brakingControl equalWeightSignal (tR equalWeightSignal tY) 15)
        (tG equalWeightSignal tY) := by
  have hdA : dAlpha equalWeightSignal 15 = 1125 / 38 := by
    rw [dAlpha_apply]; simp; norm_num
  have hd_lt : dAlpha equalWeightSignal 15 < 80 := by rw [hdA]; norm_num
  have hnot : example2Start ∉ disallowedR equalWeightSignal := by
    rw [mem_disallowedR_iff, example2Start_def, dCoord_stateVec, vCoord_stateVec]
    rintro ⟨⟨_, hlt⟩, _⟩; linarith
  have hx_sp : example2Start ∈ spatialDomain equalWeightSignal := by
    rw [mem_spatialDomain_iff, example2Start_def, dCoord_stateVec, vCoord_stateVec]
    simp; norm_num
  have hadm := (admissiblePhaseYR_waiting_of_dAlpha_le
    ⟨(tY_lt_tR equalWeightSignal tY).le, (tR_lt_tG equalWeightSignal tY).le⟩ hx_sp
    (by simpa [example2Start_def] using hd_lt.le)).1
  simpa [example2Start_def] using And.intro hdA (And.intro hd_lt (And.intro hnot hadm))

/-! ### Example 4: Two-Outcome Crossing Separation (`examples.tex:83–132`) -/

/-- Example 4 starting state `(d, v) = (94, 0.85)` (`examples.tex:88, 109`). -/
def example4Start : StateVec := stateVec 94 (85 / 100)

lemma example4Start_def : example4Start = stateVec 94 (85 / 100) := by rw [example4Start]

/-- **Example 4 Crossing Feasibility Separation (`examples.tex:88–89`)**: starting from
`(94, 0.85)` at `t = 0` under `equalWeightSignal` (`D_Y = 3`), the vehicle cannot cross the
intersection `d_ℓ = 0` by `T_R = T₁ + 3 = 5` when `T₁ = 2` (`d_β(0.85, 0) = 207 / 4 < 94`),
whereas crossing by `T_R = T₂ + 3 = 9` is feasible when `T₂ = 6` (`94 ≤ d_β(0.85, 0)`). -/
theorem example4_crossing_separation :
    dBeta equalWeightSignal 2 (85 / 100) 0 = 207 / 4 ∧
      (¬ ∃ a : ℝ → ℝ, Measurable a ∧ (∀ s, a s ∈ controlSet equalWeightSignal) ∧
        (∀ r ∈ Set.Icc (0 : ℝ) (tR equalWeightSignal 2),
          vCoord (odeTraj 0 example4Start a r) ∈ Set.Icc 0 equalWeightSignal.vBar) ∧
        dCoord (odeTraj 0 example4Start a (tR equalWeightSignal 2)) ≤ equalWeightSignal.dEll) ∧
      (∃ a : ℝ → ℝ, Measurable a ∧ (∀ s, a s ∈ controlSet equalWeightSignal) ∧
        (∀ r ∈ Set.Icc (0 : ℝ) (tR equalWeightSignal 6),
          vCoord (odeTraj 0 example4Start a r) ∈ Set.Icc 0 equalWeightSignal.vBar) ∧
        dCoord (odeTraj 0 example4Start a (tR equalWeightSignal 6)) ≤ equalWeightSignal.dEll) := by
  have hx_sp : example4Start ∈ spatialDomain equalWeightSignal := by
    rw [mem_spatialDomain_iff, example4Start_def, dCoord_stateVec, vCoord_stateVec]
    simp; norm_num
  have hvc2 : (85 / 100 : ℝ) ≤ vCrit equalWeightSignal 2 0 := by
    simp [vCrit_apply, sR_apply, tR_apply]; norm_num
  have hdB2 : dBeta equalWeightSignal 2 (85 / 100) 0 = 207 / 4 := by
    rw [dBeta_of_le_vCrit hvc2]; simp [sR_apply, tR_apply]; norm_num
  have hno2 : ¬ (dCoord example4Start ≤ dBeta equalWeightSignal 2 (vCoord example4Start) 0) := by
    rw [example4Start_def, dCoord_stateVec, vCoord_stateVec, hdB2]; norm_num
  have hvc6 : vCrit equalWeightSignal 6 0 ≤ (85 / 100 : ℝ) := by
    simp [vCrit_apply, sR_apply, tR_apply]; norm_num
  have hdB6 : dCoord example4Start ≤ dBeta equalWeightSignal 6 (vCoord example4Start) 0 := by
    rw [example4Start_def, dCoord_stateVec, vCoord_stateVec, dBeta_eq_sub_sq_of_vCrit_le hvc6]
    simp [sR_apply, tR_apply]; norm_num
  have ht2 : (0 : ℝ) ≤ tR equalWeightSignal 2 := by simp [tR_apply]; norm_num
  have ht6 : (0 : ℝ) ≤ tR equalWeightSignal 6 := by simp [tR_apply]; norm_num
  exact ⟨hdB2,
    mt (exists_cross_by_tR_iff ht2 hx_sp).mp hno2,
    (exists_cross_by_tR_iff ht6 hx_sp).mpr hdB6⟩

/-! ### Example 5: Three-Outcome Distribution & Conditional Probabilities (`examples.tex:134–149`)
-/

/-- Example 5 starting state `(d, v) = (68, 5)` (`examples.tex:136`). -/
def example5Start : StateVec := stateVec 68 5

lemma example5Start_def : example5Start = stateVec 68 5 := by rw [example5Start]

private def example5Weights (i : Fin 3) : ℝ :=
  if i = 0 then 1 / 4 else if i = 1 then 1 / 4 else 1 / 2

private lemma isProbDist_example5Weights : ProbabilityTheory.IsProbDist example5Weights := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [example5Weights]
  · rw [Fin.sum_univ_three]; simp [example5Weights]; norm_num

/-- Three-outcome discrete probability mass function `(p₁, p₂, p₃) = (0.25, 0.25, 0.5)` for
Example 5 (`examples.tex:135`). -/
def example5PMF : PMF (Fin 3) :=
  isProbDist_example5Weights.toPMF

private lemma example5PMF_toReal (i : Fin 3) : (example5PMF i).toReal = example5Weights i :=
  isProbDist_example5Weights.toReal_toPMF_apply i

/-- **Example 5 Marginal Masses and Sequential Conditional Probabilities
(`opt_driving_under_uncert.tex:69–71`, `examples.tex:135`)**: for `(p₁, p₂, p₃) =
(1/4, 1/4, 1/2)`, the hazard weights $\hat{p}_i = p_i / \sum_{j \ge i} p_j$ equal
`(1/4, 1/3, 1)`. -/
theorem example5_stage3CondProb_values :
    (example5PMF 0).toReal = 1 / 4 ∧
      (example5PMF 1).toReal = 1 / 4 ∧
      (example5PMF 2).toReal = 1 / 2 ∧
      stage3CondProb example5PMF 0 = 1 / 4 ∧
      stage3CondProb example5PMF 1 = 1 / 3 ∧
      stage3CondProb example5PMF 2 = 1 := by
  have hp0 : (example5PMF 0).toReal = 1 / 4 := by
    rw [example5PMF_toReal]; norm_num [example5Weights]
  have hp1 : (example5PMF 1).toReal = 1 / 4 := by
    rw [example5PMF_toReal]; norm_num [example5Weights]
  have hp2 : (example5PMF 2).toReal = 1 / 2 := by
    rw [example5PMF_toReal]; norm_num [example5Weights]
  have hsum0 : (∑ l : Fin 3 with (0 : Fin 3) ≤ l, (example5PMF l).toReal) = 1 := by
    have hfilt : (Finset.univ.filter fun l : Fin 3 ↦ (0 : Fin 3) ≤ l) = Finset.univ := by
      ext l; simp
    rw [hfilt, Fin.sum_univ_three, hp0, hp1, hp2]; norm_num
  have hsum1 : (∑ l : Fin 3 with (1 : Fin 3) ≤ l, (example5PMF l).toReal) = 3 / 4 := by
    have hfilt : (Finset.univ.filter fun l : Fin 3 ↦ (1 : Fin 3) ≤ l) = {1, 2} := by
      ext l; fin_cases l <;> decide
    rw [hfilt, Finset.sum_pair (by decide), hp1, hp2]; norm_num
  have hsum2 : (∑ l : Fin 3 with (2 : Fin 3) ≤ l, (example5PMF l).toReal) = 1 / 2 := by
    have hfilt : (Finset.univ.filter fun l : Fin 3 ↦ (2 : Fin 3) ≤ l) = {2} := by
      ext l; fin_cases l <;> decide
    rw [hfilt, Finset.sum_singleton, hp2]
  refine ⟨hp0, hp1, hp2, ?_, ?_, ?_⟩
  · rw [stage3CondProb_def, hsum0, hp0, div_one]
  · rw [stage3CondProb_def, hsum1, hp1]; norm_num
  · rw [stage3CondProb_def, hsum2, hp2, div_self (by norm_num)]

/-- **Example 5 Later-Branch Crossing Feasibility (`examples.tex:136–138`)**: starting from
`(68, 5)` at `t = 0` under `equalWeightSignal`, if the light remains green at `T₁ = 2`,
crossing before the red phase is feasible under both remaining scenarios `T₂ = 4` (`t_R = 7`) and
`T₃ = 6` (`t_R = 9`). -/
theorem example5_crossing_feasible_T2_T3 :
    (∃ a : ℝ → ℝ, Measurable a ∧ (∀ s, a s ∈ controlSet equalWeightSignal) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) (tR equalWeightSignal 4),
        vCoord (odeTraj 0 example5Start a r) ∈ Set.Icc 0 equalWeightSignal.vBar) ∧
      dCoord (odeTraj 0 example5Start a (tR equalWeightSignal 4)) ≤ equalWeightSignal.dEll) ∧
    (∃ a : ℝ → ℝ, Measurable a ∧ (∀ s, a s ∈ controlSet equalWeightSignal) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) (tR equalWeightSignal 6),
        vCoord (odeTraj 0 example5Start a r) ∈ Set.Icc 0 equalWeightSignal.vBar) ∧
      dCoord (odeTraj 0 example5Start a (tR equalWeightSignal 6)) ≤ equalWeightSignal.dEll) := by
  have hx_sp : example5Start ∈ spatialDomain equalWeightSignal := by
    rw [mem_spatialDomain_iff, example5Start_def, dCoord_stateVec, vCoord_stateVec]
    simp; norm_num
  have hvc4 : vCrit equalWeightSignal 4 0 ≤ (5 : ℝ) := by
    simp [vCrit_apply, sR_apply, tR_apply]; norm_num
  have hdB4 : dCoord example5Start ≤ dBeta equalWeightSignal 4 (vCoord example5Start) 0 := by
    rw [example5Start_def, dCoord_stateVec, vCoord_stateVec, dBeta_eq_sub_sq_of_vCrit_le hvc4]
    simp [sR_apply, tR_apply]; norm_num
  have hvc6 : vCrit equalWeightSignal 6 0 ≤ (5 : ℝ) := by
    simp [vCrit_apply, sR_apply, tR_apply]; norm_num
  have hdB6 : dCoord example5Start ≤ dBeta equalWeightSignal 6 (vCoord example5Start) 0 := by
    rw [example5Start_def, dCoord_stateVec, vCoord_stateVec, dBeta_eq_sub_sq_of_vCrit_le hvc6]
    simp [sR_apply, tR_apply]; norm_num
  have ht4 : (0 : ℝ) ≤ tR equalWeightSignal 4 := by simp [tR_apply]; norm_num
  have ht6 : (0 : ℝ) ≤ tR equalWeightSignal 6 := by simp [tR_apply]; norm_num
  exact ⟨(exists_cross_by_tR_iff ht4 hx_sp).mpr hdB4,
    (exists_cross_by_tR_iff ht6 hx_sp).mpr hdB6⟩

end Papers.arxiv_2201_04521
