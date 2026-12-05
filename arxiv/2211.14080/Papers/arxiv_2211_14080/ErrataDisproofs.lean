module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrik Schönfeldt, Sunke Schlüters, and
   Keno Oltmanns, "MTRESS 3.0 -- Modell Template for Residential Energy Supply Systems",
   arXiv:2211.14080, https://arxiv.org/abs/2211.14080. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2211_14080.StorageFlows

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Errata Counterexamples for Storage Linearization (`arXiv:2211.14080`, Section 3)

Explicit counterexamples on well-formed multi-level storage grids and linear-status constraints
documenting statement discrepancies in Section 3 of Schönfeldt–Schlüters–Oltmanns
(`arXiv:2211.14080`, `osmses_2022-mtress_3.tex`, compiled
lines 317–417):

1. **Threshold non-uniqueness (`E = E_n`)**: at an exact positive level threshold `E = E_n`,
   the complementary ratio constraints (`IsLinearStatusComplementary`) permit `(0, 0, 1)` as well
   as `(1, 1, 0)`, so neither `y_n = 1` nor `yBar_n = 0` is enforced and positive charging
   `pIn > 0` remains feasible in both instantaneous and discrete-time formulations.
2. **Uncomplemented `(0, 1, 0)` ambiguity without `1 = y + yBar`**: omitting `1 = y + yBar` allows
   `(y, yHat, yBar) = (0, 1, 0)` with `y = yBar = 0` to satisfy `IsLinearStatusFull` across all
   three energy regimes (`energy < level`, `energy = level`, and `level < energy`), in addition to
   `(1, 0, 1)` with `y = yBar = 1` at `energy = level`.
3. **Highest-level status and discharge on `[0, 0.3, 0.6, 0.9, 1] * E_max`**: on the 5-level grid,
   the highest level `n = Fin.last 4` (`E_4 = E_max`) is not forced to satisfy `y_4 = 0` at
   `E = E_max` (nor in discrete time when `E_0 = E_1 = E_max`), and in the instantaneous
   formulation strictly positive discharge `0 < pOut 4` remains feasible at `E = E_max` — even
   while in the discrete-time formulation `pOut_{4,t} = 0` holds unconditionally by
   `IsDiscreteStorageFeasible.out_eq_zero_at_maxEnergy_of_lt` (provided no duplicate levels sit at
   `E_max`).

## Main declarations

- `Papers.arxiv_2211_14080.exists_at_threshold_yBar_one_instant`
- `Papers.arxiv_2211_14080.exists_at_threshold_yBar_one_discrete`
- `Papers.arxiv_2211_14080.exists_zero_zero_without_complementarity`
- `Papers.arxiv_2211_14080.exists_maxLevel_active_instant`
- `Papers.arxiv_2211_14080.exists_maxLevel_y_one_discrete`

## Source correspondence

- `osmses_2022-mtress_3.tex` (Section 3, Linearized Formulation of Energy Storage, compiled lines
  before `\end{document}`):
  - Lines 317, 338–347: `exists_at_threshold_yBar_one_instant`.
  - Lines 317, 338–347, 406–408: `exists_at_threshold_yBar_one_discrete`.
  - Lines 341–347: `exists_zero_zero_without_complementarity`.
  - Lines 351–367, 411–417: `exists_maxLevel_active_instant`, `exists_maxLevel_y_one_discrete`.
-/

@[expose] public section

namespace Papers.arxiv_2211_14080

private lemma errataGrid_isWellFormed :
    (fiveLevelGrid 1 10 5 5 1 1 10 10).IsWellFormed :=
  fiveLevelGrid_isWellFormed (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma errataGrid_levelEnergy (n : Fin 5) :
    (fiveLevelGrid 1 10 5 5 1 1 10 10).levelEnergy n = ![0, 3, 6, 9, 10] n := by
  rw [fiveLevelGrid_levelEnergy_eq _ _ _ _ _ _ _ _ (by norm_num) n]
  fin_cases n <;> norm_num

private lemma errataGrid_maxEnergy :
    (fiveLevelGrid 1 10 5 5 1 1 10 10).maxEnergy = 10 := by
  rw [fiveLevelGrid_def]

private lemma errataGrid_outPowerMax (n : Fin 5) :
    (fiveLevelGrid 1 10 5 5 1 1 10 10).outPowerMax n = 5 := by
  rw [fiveLevelGrid_def]

private lemma errataGrid_inPowerMax (n : Fin 5) :
    (fiveLevelGrid 1 10 5 5 1 1 10 10).inPowerMax n = 5 := by
  rw [fiveLevelGrid_def]

private lemma errataGrid_outWeight (n : Fin 5) :
    (fiveLevelGrid 1 10 5 5 1 1 10 10).outWeight n = 1 := by
  rw [fiveLevelGrid_def]

private lemma errataGrid_inWeight (n : Fin 5) :
    (fiveLevelGrid 1 10 5 5 1 1 10 10).inWeight n = 1 := by
  rw [fiveLevelGrid_def]

private lemma errataGrid_totalOutMax :
    (fiveLevelGrid 1 10 5 5 1 1 10 10).totalOutMax = 10 := by
  rw [fiveLevelGrid_def]

private lemma errataGrid_totalInMax :
    (fiveLevelGrid 1 10 5 5 1 1 10 10).totalInMax = 10 := by
  rw [fiveLevelGrid_def]

private lemma errataGrid_instantFeasible_of {energy : ℝ} {y yHat yBar pOut pIn : Fin 5 → ℝ}
    (he0 : 0 ≤ energy) (he10 : energy ≤ 10)
    (hstat : ∀ n : Fin 5,
      (0 < (![0, 3, 6, 9, 10] : Fin 5 → ℝ) n →
        IsLinearStatusComplementary energy ((![0, 3, 6, 9, 10] : Fin 5 → ℝ) n) 10
          (y n) (yHat n) (yBar n)) ∧
      ((![0, 3, 6, 9, 10] : Fin 5 → ℝ) n = 0 → y n = 1 ∧ yHat n = 1 ∧ yBar n = 0))
    (hpow : ∀ n : Fin 5, IsPowerFlowBounded (y n) (yBar n) (pOut n) (pIn n) 5 5)
    (houtSum : ∑ n : Fin 5, pOut n ≤ 10)
    (hinSum : ∑ n : Fin 5, pIn n ≤ 10) :
    IsStorageInstantFeasible (fiveLevelGrid 1 10 5 5 1 1 10 10) energy y yHat yBar pOut pIn := by
  rw [isStorageInstantFeasible_iff]
  refine ⟨he0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [errataGrid_maxEnergy]; exact he10
  · intro n
    rw [errataGrid_levelEnergy n, errataGrid_maxEnergy]
    exact hstat n
  · intro n
    rw [errataGrid_outPowerMax n, errataGrid_inPowerMax n]
    exact hpow n
  · rw [isWeightedFlowBounded_iff]
    simpa [errataGrid_outWeight, errataGrid_totalOutMax] using houtSum
  · rw [isWeightedFlowBounded_iff]
    simpa [errataGrid_inWeight, errataGrid_totalInMax] using hinSum

private lemma errataGrid_discreteFeasible_of (s : DiscreteStorageSchedule 5 1)
    (hdt : 0 < s.dt 0)
    (hE0 : 0 ≤ s.energy 0 ∧ s.energy 0 ≤ 10)
    (hE1 : 0 ≤ s.energy 1 ∧ s.energy 1 ≤ 10)
    (hbal : s.energy 1 = s.energy 0 + s.dt 0 * ((∑ n, s.pIn n 0) - (∑ n, s.pOut n 0)))
    (hstat : ∀ n : Fin 5,
      (0 < (![0, 3, 6, 9, 10] : Fin 5 → ℝ) n →
        IsLinearStatusComplementary (s.energy 1) ((![0, 3, 6, 9, 10] : Fin 5 → ℝ) n) 10
          (s.y n 0) (s.yHat n 0) (s.yBar n 0)) ∧
      ((![0, 3, 6, 9, 10] : Fin 5 → ℝ) n = 0 →
        s.y n 0 = 1 ∧ s.yHat n 0 = 1 ∧ s.yBar n 0 = 0) ∧
      IsPowerFlowBounded (s.y n 0) (s.yBar n 0) (s.pOut n 0) (s.pIn n 0) 5 5)
    (houtSum : ∑ n : Fin 5, s.pOut n 0 ≤ 10)
    (hinSum : ∑ n : Fin 5, s.pIn n 0 ≤ 10) :
    IsDiscreteStorageFeasible (fiveLevelGrid 1 10 5 5 1 1 10 10) s := by
  rw [isDiscreteStorageFeasible_iff]
  refine ⟨by rw [errataGrid_maxEnergy]; norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rcases Fin.eq_zero t with rfl
    exact hdt
  · intro k
    fin_cases k
    · rw [errataGrid_maxEnergy]; exact hE0
    · rw [errataGrid_maxEnergy]; exact hE1
  · intro t
    rcases Fin.eq_zero t with rfl
    exact hbal
  · intro n t
    rcases Fin.eq_zero t with rfl
    rw [errataGrid_levelEnergy n, errataGrid_maxEnergy,
      errataGrid_outPowerMax n, errataGrid_inPowerMax n]
    exact hstat n
  · intro t
    rcases Fin.eq_zero t with rfl
    constructor
    · rw [isWeightedFlowBounded_iff]
      simpa [errataGrid_outWeight, errataGrid_totalOutMax] using houtSum
    · rw [isWeightedFlowBounded_iff]
      simpa [errataGrid_inWeight, errataGrid_totalInMax] using hinSum

/-- Instantaneous threshold counterexample on `fiveLevelGrid 1 10 5 5 1 1 10 10`: at exact
threshold energy `E = g.levelEnergy 1` (`= 3`), complementary ratio linearization admits
`(y 1, yHat 1, yBar 1) = (0, 0, 1)` with strictly positive charge flow `0 < pIn 1`. -/
theorem exists_at_threshold_yBar_one_instant :
    let g := fiveLevelGrid 1 10 5 5 1 1 10 10
    g.IsWellFormed ∧
      ∃ y yHat yBar pOut pIn : Fin 5 → ℝ,
        IsStorageInstantFeasible g (g.levelEnergy 1) y yHat yBar pOut pIn ∧
          y 1 = 0 ∧ yHat 1 = 0 ∧ yBar 1 = 1 ∧ 0 < pIn 1 := by
  intro g
  refine ⟨errataGrid_isWellFormed, ![1, 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have he1 : g.levelEnergy 1 = 3 := by
    dsimp only [g]
    rw [errataGrid_levelEnergy 1]
    norm_num
  dsimp only [g]
  rw [he1]
  refine errataGrid_instantFeasible_of (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · intro n
    rw [isLinearStatusComplementary_iff, isLinearStatusRelaxed_iff, Optimization.isBinary_iff]
    fin_cases n <;> norm_num
  · intro n
    rw [isPowerFlowBounded_iff]
    fin_cases n <;> norm_num
  · simp only [Fin.sum_univ_five]
    norm_num
  · simp only [Fin.sum_univ_five]
    norm_num

/-- Discrete-time threshold counterexample on `fiveLevelGrid 1 10 5 5 1 1 10 10`: charging from
`s.energy 0 = 1` to `s.energy 1 = g.levelEnergy 1` (`= 3`) with `dt = ![1]` and `pIn 1 0 = 2` is
feasible with `(s.y 1 0, s.yHat 1 0, s.yBar 1 0) = (0, 0, 1)` and `0 < s.pIn 1 0`. -/
theorem exists_at_threshold_yBar_one_discrete :
    let g := fiveLevelGrid 1 10 5 5 1 1 10 10
    g.IsWellFormed ∧
      ∃ s : DiscreteStorageSchedule 5 1,
        IsDiscreteStorageFeasible g s ∧
          s.energy 0 = 1 ∧
          s.energy 1 = g.levelEnergy 1 ∧
          s.y 1 0 = 0 ∧
          s.yHat 1 0 = 0 ∧
          s.yBar 1 0 = 1 ∧
          0 < s.pIn 1 0 := by
  intro g
  let s : DiscreteStorageSchedule 5 1 :=
    { dt := ![1]
      energy := ![1, 3]
      y := ![ ![1], ![0], ![0], ![0], ![0] ]
      yHat := ![ ![1], ![0], ![0], ![0], ![0] ]
      yBar := ![ ![0], ![1], ![1], ![1], ![1] ]
      pOut := fun _ _ ↦ 0
      pIn := ![ ![0], ![2], ![0], ![0], ![0] ] }
  have he1 : g.levelEnergy 1 = 3 := by
    dsimp only [g]
    rw [errataGrid_levelEnergy 1]
    norm_num
  refine ⟨errataGrid_isWellFormed, s, ?_, by norm_num [s], ?_,
    by norm_num [s], by norm_num [s], by norm_num [s], by norm_num [s]⟩
  · dsimp only [g]
    refine errataGrid_discreteFeasible_of s (by norm_num [s]) (by norm_num [s]) (by norm_num [s])
      ?_ ?_ ?_ ?_
    · simp only [Fin.sum_univ_five]
      norm_num [s]
    · intro n
      rw [isLinearStatusComplementary_iff, isLinearStatusRelaxed_iff, Optimization.isBinary_iff,
        isPowerFlowBounded_iff]
      fin_cases n <;> norm_num [s]
    · simp only [Fin.sum_univ_five]
      norm_num [s]
    · simp only [Fin.sum_univ_five]
      norm_num [s]
  · rw [he1]
    norm_num [s]

/-- Without complementarity `1 = y + yBar`, `(0, 1, 0)` satisfies `IsLinearStatusFull` with
`y = yBar = 0` across every regime `0 ≤ energy ≤ maxEnergy` (covering `energy < level`,
`energy = level`, and `level < energy`) whenever `0 < level ≤ maxEnergy`, while at `energy = level`
the triple `(1, 0, 1)` also satisfies `IsLinearStatusFull` with `y = yBar = 1`. -/
theorem exists_zero_zero_without_complementarity {level maxEnergy energy : ℝ}
    (hlevel : 0 < level) (hlmax : level ≤ maxEnergy)
    (henergy : 0 ≤ energy) (hEmax : energy ≤ maxEnergy) :
    (IsLinearStatusFull energy level maxEnergy 0 1 0 ∧
      ¬ IsLinearStatusComplementary energy level maxEnergy 0 1 0) ∧
    (energy = level →
      IsLinearStatusFull energy level maxEnergy 1 0 1 ∧
        ¬ IsLinearStatusComplementary energy level maxEnergy 1 0 1) := by
  have hmax : 0 < maxEnergy := lt_of_lt_of_le hlevel hlmax
  refine ⟨⟨?_, ?_⟩, fun heq ↦ ?_⟩
  · rw [isLinearStatusFull_iff, isLinearStatusRelaxed_iff]
    refine ⟨⟨Optimization.isBinary_zero, div_nonneg henergy hlevel.le, ?_, by norm_num⟩,
      Optimization.isBinary_one⟩
    exact (div_le_one hmax).mpr (by linarith)
  · rw [isLinearStatusComplementary_iff]
    intro hcomp
    norm_num at hcomp
  · subst heq
    refine ⟨?_, ?_⟩
    · rw [isLinearStatusFull_iff, isLinearStatusRelaxed_iff]
      refine ⟨⟨Optimization.isBinary_one, (one_le_div hlevel).mpr le_rfl, ?_, by norm_num⟩,
        Optimization.isBinary_zero⟩
      simp
    · rw [isLinearStatusComplementary_iff]
      intro hcomp
      norm_num at hcomp

/-- Instantaneous maximum-level counterexample on `fiveLevelGrid 1 10 5 5 1 1 10 10`: at full
storage `energy = g.maxEnergy` (`= g.levelEnergy (Fin.last 4) = 10`), the highest level can be
active with `y (Fin.last 4) = 1`, `yBar (Fin.last 4) = 0`, and strictly positive discharge flow
`0 < pOut (Fin.last 4)` (`pOut 4 = 5`). -/
theorem exists_maxLevel_active_instant :
    let g := fiveLevelGrid 1 10 5 5 1 1 10 10
    g.IsWellFormed ∧
      ∃ y yHat yBar pOut pIn : Fin 5 → ℝ,
        IsStorageInstantFeasible g g.maxEnergy y yHat yBar pOut pIn ∧
          y (Fin.last 4) = 1 ∧ yBar (Fin.last 4) = 0 ∧ 0 < pOut (Fin.last 4) := by
  intro g
  refine ⟨errataGrid_isWellFormed, ![1, 1, 1, 1, 1], ![1, 1, 1, 1, 1], ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 5], ![0, 0, 0, 0, 0], ?_, by norm_num, by norm_num, by norm_num⟩
  dsimp only [g]
  rw [errataGrid_maxEnergy]
  refine errataGrid_instantFeasible_of (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · intro n
    rw [isLinearStatusComplementary_iff, isLinearStatusRelaxed_iff, Optimization.isBinary_iff]
    fin_cases n <;> norm_num
  · intro n
    rw [isPowerFlowBounded_iff]
    fin_cases n <;> norm_num
  · simp only [Fin.sum_univ_five]
    norm_num
  · simp only [Fin.sum_univ_five]
    norm_num

/-- Discrete-time maximum-level status counterexample on `fiveLevelGrid 1 10 5 5 1 1 10 10`: with
`s.energy 0 = g.maxEnergy` and `s.energy 1 = g.maxEnergy`, the status assignment
`(s.y (Fin.last 4) 0, s.yBar (Fin.last 4) 0) = (1, 0)` is feasible (so the highest level is not
forced to have `y = 0`), even while `pOut (Fin.last 4) t = 0` holds unconditionally for every
discrete-time feasible schedule by `IsDiscreteStorageFeasible.out_eq_zero_at_maxEnergy_of_lt`. -/
theorem exists_maxLevel_y_one_discrete :
    let g := fiveLevelGrid 1 10 5 5 1 1 10 10
    g.IsWellFormed ∧
      (∃ s : DiscreteStorageSchedule 5 1,
        IsDiscreteStorageFeasible g s ∧
          s.energy 0 = g.maxEnergy ∧
          s.energy 1 = g.maxEnergy ∧
          s.y (Fin.last 4) 0 = 1 ∧
          s.yBar (Fin.last 4) 0 = 0) ∧
      (∀ {T : ℕ} (s' : DiscreteStorageSchedule 5 T) (t : Fin T),
        IsDiscreteStorageFeasible g s' → s'.pOut (Fin.last 4) t = 0) := by
  intro g
  let s : DiscreteStorageSchedule 5 1 :=
    { dt := ![1]
      energy := ![10, 10]
      y := fun _ _ ↦ 1
      yHat := fun _ _ ↦ 1
      yBar := fun _ _ ↦ 0
      pOut := fun _ _ ↦ 0
      pIn := fun _ _ ↦ 0 }
  refine ⟨errataGrid_isWellFormed, ⟨s, ?_, ?_, ?_, by norm_num [s], by norm_num [s]⟩, ?_⟩
  · dsimp only [g]
    refine errataGrid_discreteFeasible_of s (by norm_num [s]) (by norm_num [s]) (by norm_num [s])
      ?_ ?_ ?_ ?_
    · simp only [Fin.sum_univ_five]
      norm_num [s]
    · intro n
      rw [isLinearStatusComplementary_iff, isLinearStatusRelaxed_iff, Optimization.isBinary_iff,
        isPowerFlowBounded_iff]
      fin_cases n <;> norm_num [s]
    · simp only [Fin.sum_univ_five]
      norm_num [s]
    · simp only [Fin.sum_univ_five]
      norm_num [s]
  · dsimp only [g]
    rw [errataGrid_maxEnergy]
    norm_num [s]
  · dsimp only [g]
    rw [errataGrid_maxEnergy]
    norm_num [s]
  · intro T s' t hs'
    dsimp only [g] at hs'
    have hnonneg : ∀ m : Fin 5, 0 ≤ (fiveLevelGrid 1 10 5 5 1 1 10 10).levelEnergy m :=
      errataGrid_isWellFormed.levelEnergy_nonneg
    have hmax : (fiveLevelGrid 1 10 5 5 1 1 10 10).levelEnergy (Fin.last 4) =
        (fiveLevelGrid 1 10 5 5 1 1 10 10).maxEnergy := by
      rw [errataGrid_levelEnergy (Fin.last 4), errataGrid_maxEnergy]
      norm_num
    have hlt : ∀ m : Fin 5, m ≠ Fin.last 4 →
        (fiveLevelGrid 1 10 5 5 1 1 10 10).levelEnergy m <
          (fiveLevelGrid 1 10 5 5 1 1 10 10).maxEnergy := by
      intro m hm
      rw [errataGrid_levelEnergy m, errataGrid_maxEnergy]
      fin_cases m
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact absurd rfl hm
    exact hs'.out_eq_zero_at_maxEnergy_of_lt hnonneg t hmax hlt

end Papers.arxiv_2211_14080
