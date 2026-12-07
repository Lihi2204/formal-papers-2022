module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor Snedeker, "Limit Cycles of AdaBoost",
   arXiv:2209.06928 (v2), https://arxiv.org/abs/2209.06928. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_06928.EdgeDynamics

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Weight Subsums, Alternative Weights, and Uniqueness of Limit Cycles

Formalizes Section 5 of Conor Snedeker, "Limit Cycles of AdaBoost" (`arXiv:2209.06928v2`):

1. **Three-subsum values (`prop:wvals`)**:
   under the periodic learning condition $\nabla$, the weight subsums over `IPlus`, `IMinus`, and
   `JPlus` at iteration `t` equal `r_t / 2`, `1 / 2`, and `(1 - r_t) / 2` respectively, forcing
   `0 ≤ r_t`.
2. **Alternative weights (`def:altw`) and rationality (`rem:rat`)**:
   `IsAltWeights`, the canonical normalized contribution map `canonicalAltWeights`, existence and
   uniqueness `existsUnique_isAltWeights` for `0 < r_curr < 1`, total sum
   `sum_altWeights_eq_three`, edge-sum representation, non-triviality
   `exists_ne_zero_of_isAltWeights`, and `HasRationalAltWeightsAt` / `HasRationalAltWeightsFrom`.
3. **General limit-cycle uniqueness (`thm:gencyc`)**:
   finite-interval trajectories `IsAdaBoostTrajectoryOn`, forward propagation
   (`step_succ_eq_of_eq`), backward propagation (`step_prev_eq_of_eq`), uniqueness on `[l, ∞)`
   (`eq_on_Ici_of_eq_at`) and on `[t + s * k, t + c * k]` (`eq_on_interval_of_eq_at`),
   rationality of weights and edges along `IsOptimalAdaBoostRun` (`weights_and_edge_rat` and
   `not_isFareyMapCycle`), and the Optimal AdaBoost trajectory specialization
   `IsOptimalAdaBoostTrajectoryFrom.eq_of_eq_at`.

## Main declarations

- `sum_JPlus_curr_eq`, `sum_IMinus_curr_eq`, `sum_IPlus_curr_eq`, `three_subsums_eq`,
  `three_subsums_succ_eq`, `edge_succ_nonneg_of_nablaStep`.
- `IsAltWeights`, `canonicalAltWeights`, `existsUnique_isAltWeights`, `sum_altWeights_eq_three`,
  `edge_eq_altWeights_sum`, `exists_ne_zero_of_isAltWeights`, `HasRationalAltWeightsAt`,
  `HasRationalAltWeightsFrom`.
- `IsAdaBoostTrajectoryOn`, `isAdaBoostTrajectoryOn_iff`, `IsAdaBoostTrajectoryFrom.toOn`,
  `IsAdaBoostTrajectoryOn.pos_of_pos_at`, `IsAdaBoostTrajectoryFrom.pos_of_pos_at`,
  `step_succ_eq_of_eq`, `step_prev_eq_of_eq`, `eq_on_Ici_of_eq_at`, `eq_mistakeLattice_of_eq_at`,
  `eq_on_interval_of_eq_at`, `IsOptimalAdaBoostRun.weights_and_edge_rat`,
  `IsOptimalAdaBoostRun.not_isFareyMapCycle`, `IsOptimalAdaBoostTrajectoryFrom.eq_of_eq_at`.

## Source correspondence

- `main.tex`:
  - `prop:wvals` (L398–400, proof L491–504): `sum_JPlus_curr_eq`, `sum_IMinus_curr_eq`,
    `sum_IPlus_curr_eq`, `three_subsums_eq`, `three_subsums_succ_eq`.
  - `def:altw` (L406–420): `IsAltWeights`, `canonicalAltWeights`, `existsUnique_isAltWeights`,
    `sum_altWeights_eq_three`, `edge_eq_altWeights_sum`.
  - `rem:rat` (L421–423): `exists_ne_zero_of_isAltWeights`, `HasRationalAltWeightsAt`,
    `HasRationalAltWeightsFrom`.
  - `thm:gencyc` (L428–430, proof L506–528): `IsAdaBoostTrajectoryOn`, `step_succ_eq_of_eq`,
    `step_prev_eq_of_eq`, `eq_on_Ici_of_eq_at`, `eq_mistakeLattice_of_eq_at`,
    `eq_on_interval_of_eq_at`, `IsOptimalAdaBoostTrajectoryFrom.eq_of_eq_at`.

## Formalization notes

- For Theorem 17 (`thm:gencyc`, `main.tex:428–430`), strict positivity of weights (`0 < w`),
  rationality of alternative weights (Remark 16, `rem:rat`), and the Farey-map cycle property
  (making the edges irrational) are all strictly necessary and stated explicitly (see `README.md`,
  `## Formalization Notes`). Moreover, uniform rational initialization (`w 0 i = (card ι)⁻¹`)
  in `IsOptimalAdaBoostRun` forces all finite weights and edges to be rational
  (`IsOptimalAdaBoostRun.weights_and_edge_rat`), so Farey-map cycles only arise on asymptotic /
  arbitrary-simplex trajectories (`IsOptimalAdaBoostTrajectoryFrom`, realized in
  `Papers.arxiv_2209_06928.RudinExample`).
-/

public section

namespace Papers.arxiv_2209_06928

open Finset Set

section SubsumValues

variable {ι : Type*} [Fintype ι]

/-- Under `JMinus η_prev η_curr = ∅`, the `JPlus` weight subsum at iteration `curr` equals
`(1 - r_curr) / 2` (`prop:wvals`, `main.tex` L494). -/
theorem sum_JPlus_curr_eq {w_prev w_curr : ι → ℝ} {η_prev η_curr : ι → ℤ} {r_prev r_curr : ℝ}
    (hw_mem : w_prev ∈ ProbSimplex ι) (h_prev : IsMistakeDichotomy η_prev)
    (h_curr : IsMistakeDichotomy η_curr) (hr_prev : r_prev = edge w_prev η_prev)
    (hr_abs : |r_prev| < 1) (hw_upd : w_curr = weightUpdate w_prev η_prev r_prev)
    (hr_curr : r_curr = edge w_curr η_curr) (hempty : JMinus η_prev η_curr = ∅) :
    ∑ j ∈ JPlus η_prev η_curr, w_curr j = (1 - r_curr) / 2 := by
  have hw_curr_mem : w_curr ∈ ProbSimplex ι := by
    rw [hw_upd, hr_prev]
    exact weightUpdate_mem_probSimplex hw_mem h_prev (by rwa [← hr_prev])
  rw [← Jset_eq_JPlus_of_JMinus_eq_empty h_prev hempty, hr_curr]
  exact sum_Jset_eq_of_mem_probSimplex hw_curr_mem h_curr

/-- Under `JMinus η_prev η_curr = ∅`, the `IMinus` weight subsum at iteration `curr` equals
`1 / 2` (`prop:wvals`, `main.tex` L499–502). -/
theorem sum_IMinus_curr_eq {w_prev w_curr : ι → ℝ} {η_prev η_curr : ι → ℤ} {r_prev : ℝ}
    (hw_mem : w_prev ∈ ProbSimplex ι) (h_prev : IsMistakeDichotomy η_prev)
    (h_curr : IsMistakeDichotomy η_curr) (hr_prev : r_prev = edge w_prev η_prev)
    (hr_abs : |r_prev| < 1) (hw_upd : w_curr = weightUpdate w_prev η_prev r_prev)
    (hempty : JMinus η_prev η_curr = ∅) :
    ∑ i ∈ IMinus η_prev η_curr, w_curr i = 1 / 2 := by
  have h1mr : 1 - r_prev ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hr_abs).2.ne'
  rw [IMinus_eq_Jset_of_JMinus_eq_empty h_curr hempty]
  have hcongr : ∑ i ∈ Jset η_prev, w_curr i = ∑ i ∈ Jset η_prev, w_prev i * (1 - r_prev)⁻¹ := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hw_upd, weightUpdate_apply, mem_Jset.mp hi]
    simp [div_eq_mul_inv, sub_eq_add_neg]
  rw [hcongr, ← Finset.sum_mul, sum_Jset_eq_of_mem_probSimplex hw_mem h_prev, ← hr_prev]
  field_simp [h1mr]

/-- Under `JMinus η_prev η_curr = ∅`, the `IPlus` weight subsum at iteration `curr` equals
`r_curr / 2` (`prop:wvals`, `main.tex` L502–503). -/
theorem sum_IPlus_curr_eq {w_prev w_curr : ι → ℝ} {η_prev η_curr : ι → ℤ} {r_prev r_curr : ℝ}
    (hw_mem : w_prev ∈ ProbSimplex ι) (h_prev : IsMistakeDichotomy η_prev)
    (h_curr : IsMistakeDichotomy η_curr) (hr_prev : r_prev = edge w_prev η_prev)
    (hr_abs : |r_prev| < 1) (hw_upd : w_curr = weightUpdate w_prev η_prev r_prev)
    (hr_curr : r_curr = edge w_curr η_curr) (hempty : JMinus η_prev η_curr = ∅) :
    ∑ i ∈ IPlus η_prev η_curr, w_curr i = r_curr / 2 := by
  have hw_curr_mem : w_curr ∈ ProbSimplex ι := by
    rw [hw_upd, hr_prev]
    exact weightUpdate_mem_probSimplex hw_mem h_prev (by rwa [← hr_prev])
  have hsum : ∑ i ∈ IPlus η_prev η_curr, w_curr i + ∑ i ∈ IMinus η_prev η_curr, w_curr i =
      (1 + r_curr) / 2 := by
    rw [sum_IPlus_add_sum_IMinus h_prev, hr_curr]
    exact sum_Iset_eq_of_mem_probSimplex hw_curr_mem h_curr
  have hIMinus := sum_IMinus_curr_eq hw_mem h_prev h_curr hr_prev hr_abs hw_upd hempty
  linarith

/-- **Proposition `prop:wvals` (`main.tex` L398–400)**: under `JMinus η_prev η_curr = ∅`, the
three subsums over `IPlus`, `IMinus`, and `JPlus` equal `r_curr / 2`, `1 / 2`, and
`(1 - r_curr) / 2` respectively. -/
theorem three_subsums_eq {w_prev w_curr : ι → ℝ} {η_prev η_curr : ι → ℤ} {r_prev r_curr : ℝ}
    (hw_mem : w_prev ∈ ProbSimplex ι) (h_prev : IsMistakeDichotomy η_prev)
    (h_curr : IsMistakeDichotomy η_curr) (hr_prev : r_prev = edge w_prev η_prev)
    (hr_abs : |r_prev| < 1) (hw_upd : w_curr = weightUpdate w_prev η_prev r_prev)
    (hr_curr : r_curr = edge w_curr η_curr) (hempty : JMinus η_prev η_curr = ∅) :
    ∑ i ∈ IPlus η_prev η_curr, w_curr i = r_curr / 2 ∧
      ∑ i ∈ IMinus η_prev η_curr, w_curr i = 1 / 2 ∧
        ∑ j ∈ JPlus η_prev η_curr, w_curr j = (1 - r_curr) / 2 :=
  ⟨sum_IPlus_curr_eq hw_mem h_prev h_curr hr_prev hr_abs hw_upd hr_curr hempty,
    sum_IMinus_curr_eq hw_mem h_prev h_curr hr_prev hr_abs hw_upd hempty,
    sum_JPlus_curr_eq hw_mem h_prev h_curr hr_prev hr_abs hw_upd hr_curr hempty⟩

/-- Trajectory-indexed version of Proposition `prop:wvals`. -/
theorem three_subsums_succ_eq {w : ℕ → ι → ℝ} {η : ℕ → ι → ℤ} {r : ℕ → ℝ} {l t : ℕ}
    (htraj : IsAdaBoostTrajectoryFrom w η r l) (hlt : l ≤ t) (hnabla : NablaStep η t) :
    ∑ i ∈ IPlus (η t) (η (t + 1)), w (t + 1) i = r (t + 1) / 2 ∧
      ∑ i ∈ IMinus (η t) (η (t + 1)), w (t + 1) i = 1 / 2 ∧
        ∑ j ∈ JPlus (η t) (η (t + 1)), w (t + 1) j = (1 - r (t + 1)) / 2 := by
  have ht := isAdaBoostTrajectoryFrom_iff.mp htraj t hlt
  have ht1 := isAdaBoostTrajectoryFrom_iff.mp htraj (t + 1) (by omega)
  have hempty : JMinus (η t) (η (t + 1)) = ∅ :=
    (nablaStep_iff_JMinus_eq_empty η t ht1.2.1).mp hnabla
  exact three_subsums_eq ht.1 ht.2.1 ht1.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2 ht1.2.2.1 hempty

/-- A `NablaStep` guarantees `0 ≤ r (t + 1)` along an AdaBoost trajectory. -/
theorem edge_succ_nonneg_of_nablaStep {w : ℕ → ι → ℝ} {η : ℕ → ι → ℤ} {r : ℕ → ℝ} {l t : ℕ}
    (htraj : IsAdaBoostTrajectoryFrom w η r l) (hlt : l ≤ t) (hnabla : NablaStep η t) :
    0 ≤ r (t + 1) := by
  have ht1 := isAdaBoostTrajectoryFrom_iff.mp htraj (t + 1) (by omega)
  have hnn := (mem_probSimplex_iff.mp ht1.1).1
  have hI : ∑ i ∈ IPlus (η t) (η (t + 1)), w (t + 1) i = r (t + 1) / 2 :=
    (three_subsums_succ_eq htraj hlt hnabla).1
  have hsum_nn : 0 ≤ ∑ i ∈ IPlus (η t) (η (t + 1)), w (t + 1) i :=
    Finset.sum_nonneg fun i _hi ↦ hnn i
  linarith

end SubsumValues

/-! ### Alternative Weights and Rationality (`def:altw`, `rem:rat`) -/

section CanonicalAltWeights

/-- Canonical normalized alternative weight contribution function (`def:altw`). -/
noncomputable def canonicalAltWeights {ι : Type*} (w_curr : ι → ℝ) (η_prev η_curr : ι → ℤ)
    (r_curr : ℝ) (i : ι) : ℝ :=
  if η_curr i = 1 ∧ η_prev i = 1 then w_curr i / (r_curr / 2)
  else if η_curr i = 1 ∧ η_prev i = -1 then w_curr i / (1 / 2)
  else if η_curr i = -1 ∧ η_prev i = 1 then w_curr i / ((1 - r_curr) / 2)
  else 0

end CanonicalAltWeights

section AltWeights

variable {ι : Type*} [Fintype ι]

/-- **Alternative weight contributions** (`def:altw`, `main.tex` L408–420):
`β : ι → ℝ` represents `w_curr` across `IPlus`, `IMinus`, `JPlus` with `β i ∈ [0, 1]`,
subindex sums equal to `1`, and `w_curr i` proportional to `r_curr / 2`, `1 / 2`, or
`(1 - r_curr) / 2` according to membership in `IPlus`, `IMinus`, or `JPlus`. -/
def IsAltWeights (w_curr : ι → ℝ) (η_prev η_curr : ι → ℤ) (r_curr : ℝ) (β : ι → ℝ) : Prop :=
  (∀ i, β i ∈ Icc (0 : ℝ) 1) ∧
    ∑ i ∈ IPlus η_prev η_curr, β i = 1 ∧
      ∑ i ∈ IMinus η_prev η_curr, β i = 1 ∧
        ∑ j ∈ JPlus η_prev η_curr, β j = 1 ∧
          (∀ i ∈ IPlus η_prev η_curr, w_curr i = β i * (r_curr / 2)) ∧
            (∀ i ∈ IMinus η_prev η_curr, w_curr i = β i * (1 / 2)) ∧
              ∀ j ∈ JPlus η_prev η_curr, w_curr j = β j * ((1 - r_curr) / 2)

/-- Definitional characterization of `IsAltWeights`. -/
theorem isAltWeights_iff {w_curr : ι → ℝ} {η_prev η_curr : ι → ℤ} {r_curr : ℝ} {β : ι → ℝ} :
    IsAltWeights w_curr η_prev η_curr r_curr β ↔
      (∀ i, β i ∈ Icc (0 : ℝ) 1) ∧
        ∑ i ∈ IPlus η_prev η_curr, β i = 1 ∧
          ∑ i ∈ IMinus η_prev η_curr, β i = 1 ∧
            ∑ j ∈ JPlus η_prev η_curr, β j = 1 ∧
              (∀ i ∈ IPlus η_prev η_curr, w_curr i = β i * (r_curr / 2)) ∧
                (∀ i ∈ IMinus η_prev η_curr, w_curr i = β i * (1 / 2)) ∧
                  ∀ j ∈ JPlus η_prev η_curr, w_curr j = β j * ((1 - r_curr) / 2) := by
  rfl

private lemma canonicalAltWeights_eq_IPlus {w_curr : ι → ℝ} {η_prev η_curr : ι → ℤ}
    {r_curr : ℝ} {i : ι} (hi : i ∈ IPlus η_prev η_curr) :
    canonicalAltWeights w_curr η_prev η_curr r_curr i = w_curr i / (r_curr / 2) := by
  rw [mem_IPlus] at hi
  rw [canonicalAltWeights]
  split_ifs
  rfl

private lemma canonicalAltWeights_eq_IMinus {w_curr : ι → ℝ} {η_prev η_curr : ι → ℤ}
    {r_curr : ℝ} {i : ι} (hi : i ∈ IMinus η_prev η_curr) :
    canonicalAltWeights w_curr η_prev η_curr r_curr i = w_curr i / (1 / 2) := by
  rw [mem_IMinus] at hi
  rw [canonicalAltWeights]
  split_ifs with h
  · exfalso; omega
  · rfl

private lemma canonicalAltWeights_eq_JPlus {w_curr : ι → ℝ} {η_prev η_curr : ι → ℤ}
    {r_curr : ℝ} {j : ι} (hj : j ∈ JPlus η_prev η_curr) :
    canonicalAltWeights w_curr η_prev η_curr r_curr j = w_curr j / ((1 - r_curr) / 2) := by
  rw [mem_JPlus] at hj
  rw [canonicalAltWeights]
  split_ifs with h1 h2
  · exfalso; omega
  · exfalso; omega
  · rfl

private lemma canonicalAltWeights_eq_zero_of_notMem {w_curr : ι → ℝ} {η_prev η_curr : ι → ℤ}
    {r_curr : ℝ} {i : ι} (h1 : i ∉ IPlus η_prev η_curr) (h2 : i ∉ IMinus η_prev η_curr)
    (h3 : i ∉ JPlus η_prev η_curr) :
    canonicalAltWeights w_curr η_prev η_curr r_curr i = 0 := by
  rw [mem_IPlus] at h1
  rw [mem_IMinus] at h2
  rw [mem_JPlus] at h3
  rw [canonicalAltWeights]
  split_ifs
  rfl

/-- Existence and uniqueness of alternative weights `IsAltWeights` (`def:altw`) whenever
`JMinus η_prev η_curr = ∅` and `0 < r_curr < 1`. -/
theorem existsUnique_isAltWeights {w_prev w_curr : ι → ℝ} {η_prev η_curr : ι → ℤ}
    {r_prev r_curr : ℝ} (hw_mem : w_prev ∈ ProbSimplex ι)
    (h_prev : IsMistakeDichotomy η_prev) (h_curr : IsMistakeDichotomy η_curr)
    (hr_prev : r_prev = edge w_prev η_prev) (hr_abs : |r_prev| < 1)
    (hw_upd : w_curr = weightUpdate w_prev η_prev r_prev) (hr_curr : r_curr = edge w_curr η_curr)
    (hempty : JMinus η_prev η_curr = ∅) (hr_pos : 0 < r_curr) (hr_lt1 : r_curr < 1) :
    ∃! β : ι → ℝ, IsAltWeights w_curr η_prev η_curr r_curr β := by
  have hw_curr_mem : w_curr ∈ ProbSimplex ι := by
    rw [hw_upd, hr_prev]
    exact weightUpdate_mem_probSimplex hw_mem h_prev (by rwa [← hr_prev])
  have hnn := (mem_probSimplex_iff.mp hw_curr_mem).1
  obtain ⟨hIPlus, hIMinus, hJPlus⟩ :=
    three_subsums_eq hw_mem h_prev h_curr hr_prev hr_abs hw_upd hr_curr hempty
  have hr2_pos : 0 < r_curr / 2 := by positivity
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by positivity
  have h1mr2_pos : 0 < (1 - r_curr) / 2 := by linarith
  let β := canonicalAltWeights w_curr η_prev η_curr r_curr
  refine ⟨β, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases h1 : i ∈ IPlus η_prev η_curr
      · rw [show β i = w_curr i / (r_curr / 2) from canonicalAltWeights_eq_IPlus h1]
        refine ⟨div_nonneg (hnn i) hr2_pos.le, (div_le_one hr2_pos).mpr ?_⟩
        rw [← hIPlus]
        exact Finset.single_le_sum (fun x _hx ↦ hnn x) h1
      · by_cases h2 : i ∈ IMinus η_prev η_curr
        · rw [show β i = w_curr i / (1 / 2) from canonicalAltWeights_eq_IMinus h2]
          refine ⟨div_nonneg (hnn i) hhalf_pos.le, (div_le_one hhalf_pos).mpr ?_⟩
          rw [← hIMinus]
          exact Finset.single_le_sum (fun x _hx ↦ hnn x) h2
        · by_cases h3 : i ∈ JPlus η_prev η_curr
          · rw [show β i = w_curr i / ((1 - r_curr) / 2) from canonicalAltWeights_eq_JPlus h3]
            refine ⟨div_nonneg (hnn i) h1mr2_pos.le, (div_le_one h1mr2_pos).mpr ?_⟩
            rw [← hJPlus]
            exact Finset.single_le_sum (fun x _hx ↦ hnn x) h3
          · rw [show β i = 0 from canonicalAltWeights_eq_zero_of_notMem h1 h2 h3]
            exact ⟨le_rfl, zero_le_one⟩
    · have hcongr : ∑ i ∈ IPlus η_prev η_curr, β i =
          ∑ i ∈ IPlus η_prev η_curr, w_curr i * (r_curr / 2)⁻¹ := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [show β i = w_curr i / (r_curr / 2) from canonicalAltWeights_eq_IPlus hi, div_eq_mul_inv]
      rw [hcongr, ← Finset.sum_mul, hIPlus, mul_inv_cancel₀ hr2_pos.ne']
    · have hcongr : ∑ i ∈ IMinus η_prev η_curr, β i =
          ∑ i ∈ IMinus η_prev η_curr, w_curr i * (1 / 2 : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [show β i = w_curr i / (1 / 2) from canonicalAltWeights_eq_IMinus hi, div_eq_mul_inv]
      rw [hcongr, ← Finset.sum_mul, hIMinus, mul_inv_cancel₀ hhalf_pos.ne']
    · have hcongr : ∑ j ∈ JPlus η_prev η_curr, β j =
          ∑ j ∈ JPlus η_prev η_curr, w_curr j * ((1 - r_curr) / 2)⁻¹ := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [show β j = w_curr j / ((1 - r_curr) / 2) from canonicalAltWeights_eq_JPlus hj,
          div_eq_mul_inv]
      rw [hcongr, ← Finset.sum_mul, hJPlus, mul_inv_cancel₀ h1mr2_pos.ne']
    · intro i hi
      rw [show β i = w_curr i / (r_curr / 2) from canonicalAltWeights_eq_IPlus hi,
        div_mul_cancel₀ _ hr2_pos.ne']
    · intro i hi
      rw [show β i = w_curr i / (1 / 2) from canonicalAltWeights_eq_IMinus hi,
        div_mul_cancel₀ _ hhalf_pos.ne']
    · intro j hj
      rw [show β j = w_curr j / ((1 - r_curr) / 2) from canonicalAltWeights_eq_JPlus hj,
        div_mul_cancel₀ _ h1mr2_pos.ne']
  · intro β' hβ'
    ext i
    rcases isMistakeDichotomy_iff.mp h_prev i with hp | hp <;>
      rcases isMistakeDichotomy_iff.mp h_curr i with hc | hc
    · have hi : i ∈ IPlus η_prev η_curr := mem_IPlus.mpr ⟨hc, hp⟩
      rw [show β i = w_curr i / (r_curr / 2) from canonicalAltWeights_eq_IPlus hi,
        hβ'.2.2.2.2.1 i hi, mul_div_cancel_right₀ _ hr2_pos.ne']
    · have hi : i ∈ JPlus η_prev η_curr := mem_JPlus.mpr ⟨hc, hp⟩
      rw [show β i = w_curr i / ((1 - r_curr) / 2) from canonicalAltWeights_eq_JPlus hi,
        hβ'.2.2.2.2.2.2 i hi, mul_div_cancel_right₀ _ h1mr2_pos.ne']
    · have hi : i ∈ IMinus η_prev η_curr := mem_IMinus.mpr ⟨hc, hp⟩
      rw [show β i = w_curr i / (1 / 2) from canonicalAltWeights_eq_IMinus hi,
        hβ'.2.2.2.2.2.1 i hi, mul_div_cancel_right₀ _ hhalf_pos.ne']
    · have hj : i ∈ JMinus η_prev η_curr := mem_JMinus.mpr ⟨hc, hp⟩
      rw [hempty] at hj
      exact absurd hj (Finset.notMem_empty i)

/-- Under `JMinus η_prev η_curr = ∅`, the total sum of alternative weight contributions equals `3`
(`main.tex` L406). -/
theorem sum_altWeights_eq_three {w_curr : ι → ℝ} {η_prev η_curr : ι → ℤ} {r_curr : ℝ}
    {β : ι → ℝ} (h_prev : IsMistakeDichotomy η_prev) (h_curr : IsMistakeDichotomy η_curr)
    (hempty : JMinus η_prev η_curr = ∅) (hβ : IsAltWeights w_curr η_prev η_curr r_curr β) :
    ∑ i, β i = 3 := by
  rw [← IPlus_IMinus_JPlus_partition h_prev h_curr hempty β,
    hβ.2.1, hβ.2.2.1, hβ.2.2.2.1]
  norm_num

/-- Alternative-weight expansion of the edge (`def:altw`, `main.tex` L418):
`r_curr = ∑_{IPlus} β i * (r_curr / 2) + ∑_{IMinus} β i * (1 / 2) -
∑_{JPlus} β j * ((1 - r_curr) / 2)`. -/
theorem edge_eq_altWeights_sum {w_curr : ι → ℝ} {η_prev η_curr : ι → ℤ} {r_curr : ℝ}
    {β : ι → ℝ} (h_prev : IsMistakeDichotomy η_prev)
    (hr_curr : r_curr = edge w_curr η_curr) (hempty : JMinus η_prev η_curr = ∅)
    (hβ : IsAltWeights w_curr η_prev η_curr r_curr β) :
    r_curr =
      ∑ i ∈ IPlus η_prev η_curr, β i * (r_curr / 2) +
        ∑ i ∈ IMinus η_prev η_curr, β i * (1 / 2) -
          ∑ j ∈ JPlus η_prev η_curr, β j * ((1 - r_curr) / 2) := by
  have h1 : ∑ i ∈ IPlus η_prev η_curr, β i * (r_curr / 2) =
      ∑ i ∈ IPlus η_prev η_curr, w_curr i :=
    Finset.sum_congr rfl fun i hi ↦ (hβ.2.2.2.2.1 i hi).symm
  have h2 : ∑ i ∈ IMinus η_prev η_curr, β i * (1 / 2) =
      ∑ i ∈ IMinus η_prev η_curr, w_curr i :=
    Finset.sum_congr rfl fun i hi ↦ (hβ.2.2.2.2.2.1 i hi).symm
  have h3 : ∑ j ∈ JPlus η_prev η_curr, β j * ((1 - r_curr) / 2) =
      ∑ j ∈ JPlus η_prev η_curr, w_curr j :=
    Finset.sum_congr rfl fun j hj ↦ (hβ.2.2.2.2.2.2 j hj).symm
  rw [h1, h2, h3, sum_IPlus_add_sum_IMinus h_prev,
    ← Jset_eq_JPlus_of_JMinus_eq_empty h_prev hempty, hr_curr, edge_def]

/-- Not all alternative weight contributions `β i` can vanish (`rem:rat`, `main.tex` L422). -/
theorem exists_ne_zero_of_isAltWeights {w_curr : ι → ℝ} {η_prev η_curr : ι → ℤ} {r_curr : ℝ}
    {β : ι → ℝ} (hβ : IsAltWeights w_curr η_prev η_curr r_curr β) : ∃ i : ι, β i ≠ 0 := by
  by_contra hall
  push Not at hall
  have hsum0 : ∑ i ∈ IMinus η_prev η_curr, β i = 0 :=
    Finset.sum_eq_zero fun i _hi ↦ hall i
  have hsum1 := hβ.2.2.1
  linarith

/-- **Rationality of alternative weights** (`rem:rat`, `main.tex` L421–423) at iteration `t ≥ 1`:
there exist alternative weight contributions `β` for `w t` relative to `η (t - 1)` and `η t`
taking values in `ℚ ∩ [0, 1]`. -/
def HasRationalAltWeightsAt (w : ℕ → ι → ℝ) (η : ℕ → ι → ℤ) (r : ℕ → ℝ) (t : ℕ) : Prop :=
  ∃ β : ι → ℝ, IsAltWeights (w t) (η (t - 1)) (η t) (r t) β ∧ ∀ i, ∃ q : ℚ, (q : ℝ) = β i

/-- Definitional characterization of `HasRationalAltWeightsAt`. -/
theorem hasRationalAltWeightsAt_iff {w : ℕ → ι → ℝ} {η : ℕ → ι → ℤ} {r : ℕ → ℝ} {t : ℕ} :
    HasRationalAltWeightsAt w η r t ↔
      ∃ β : ι → ℝ, IsAltWeights (w t) (η (t - 1)) (η t) (r t) β ∧
        ∀ i, ∃ q : ℚ, (q : ℝ) = β i := by
  rfl

/-- Rationality of alternative weights from iteration `l + 1` onward (`rem:rat`). -/
def HasRationalAltWeightsFrom (w : ℕ → ι → ℝ) (η : ℕ → ι → ℤ) (r : ℕ → ℝ) (l : ℕ) : Prop :=
  ∀ t, l < t → HasRationalAltWeightsAt w η r t

/-- Definitional characterization of `HasRationalAltWeightsFrom`. -/
theorem hasRationalAltWeightsFrom_iff {w : ℕ → ι → ℝ} {η : ℕ → ι → ℤ} {r : ℕ → ℝ} {l : ℕ} :
    HasRationalAltWeightsFrom w η r l ↔ ∀ t, l < t → HasRationalAltWeightsAt w η r t := by
  rfl

end AltWeights

/-! ### Uniqueness of Limit Cycles (`thm:gencyc`) -/

section GeneralCycleUniqueness

variable {ι : Type*} [Fintype ι]

/-- An **AdaBoost trajectory** `(w, η, r)` over index type `ι` on the discrete interval `[a, b]`:
for all `t` with `a ≤ t ≤ b`, `w t ∈ ProbSimplex ι`, `η t` is a mistake dichotomy,
`r t = edge (w t) (η t)` satisfies `|r t| < 1`, and for `a ≤ t < b`,
`w (t + 1) = weightUpdate (w t) (η t) (r t)`. -/
def IsAdaBoostTrajectoryOn (w : ℕ → ι → ℝ) (η : ℕ → ι → ℤ) (r : ℕ → ℝ) (a b : ℕ) : Prop :=
  (∀ t, a ≤ t → t ≤ b →
    w t ∈ ProbSimplex ι ∧ IsMistakeDichotomy (η t) ∧ r t = edge (w t) (η t) ∧ |r t| < 1) ∧
    ∀ t, a ≤ t → t < b → w (t + 1) = weightUpdate (w t) (η t) (r t)

/-- Definitional characterization of `IsAdaBoostTrajectoryOn`. -/
theorem isAdaBoostTrajectoryOn_iff {w : ℕ → ι → ℝ} {η : ℕ → ι → ℤ} {r : ℕ → ℝ} {a b : ℕ} :
    IsAdaBoostTrajectoryOn w η r a b ↔
      (∀ t, a ≤ t → t ≤ b →
        w t ∈ ProbSimplex ι ∧ IsMistakeDichotomy (η t) ∧ r t = edge (w t) (η t) ∧ |r t| < 1) ∧
        ∀ t, a ≤ t → t < b → w (t + 1) = weightUpdate (w t) (η t) (r t) := by
  rfl

/-- Restricting an `IsAdaBoostTrajectoryFrom w η r l` to any finite interval `[a, b]` with
`l ≤ a`. -/
theorem IsAdaBoostTrajectoryFrom.toOn {w : ℕ → ι → ℝ} {η : ℕ → ι → ℤ} {r : ℕ → ℝ} {l : ℕ}
    (htraj : IsAdaBoostTrajectoryFrom w η r l) {a b : ℕ} (hla : l ≤ a) :
    IsAdaBoostTrajectoryOn w η r a b := by
  refine ⟨fun t hat _htb ↦ ?_, fun t hat _htb ↦ ?_⟩
  · have ht := isAdaBoostTrajectoryFrom_iff.mp htraj t (le_trans hla hat)
    exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1⟩
  · exact (isAdaBoostTrajectoryFrom_iff.mp htraj t (le_trans hla hat)).2.2.2.2

/-- Along an `IsAdaBoostTrajectoryOn w η r a b`, strict positivity of all weights at any single
iteration `m₀ ∈ [a, b]` implies strict positivity of all weights at every iteration `m ∈ [a, b]`. -/
theorem IsAdaBoostTrajectoryOn.pos_of_pos_at {w : ℕ → ι → ℝ} {η : ℕ → ι → ℤ} {r : ℕ → ℝ}
    {a b m₀ : ℕ} (htraj : IsAdaBoostTrajectoryOn w η r a b) (ham₀ : a ≤ m₀) (hm₀b : m₀ ≤ b)
    (hpos : ∀ i, 0 < w m₀ i) {m : ℕ} (ham : a ≤ m) (hmb : m ≤ b) (i : ι) : 0 < w m i := by
  rcases le_or_gt m₀ m with hle | hlt
  · have hfwd : ∀ d : ℕ, d + m₀ ≤ b → ∀ j : ι, 0 < w (d + m₀) j := by
      intro d
      induction d with
      | zero =>
        intro _hdb
        simpa using hpos
      | succ d ih =>
        intro hdb j
        have hd1 := htraj.1 (d + m₀) (by omega) (by omega)
        have hd2 := htraj.2 (d + m₀) (by omega) (by omega)
        rw [show d + 1 + m₀ = (d + m₀) + 1 by omega, hd2]
        exact weightUpdate_pos (ih (by omega)) hd1.2.1 hd1.2.2.2 j
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hle
    exact hfwd d hmb i
  · have hbwd : ∀ d : ℕ, d ≤ m₀ - a → ∀ j : ι, 0 < w (m₀ - d) j := by
      intro d hd
      induction d with
      | zero => simpa using hpos
      | succ d ih =>
        intro j
        have hstep_eq : m₀ - d = (m₀ - (d + 1)) + 1 := by omega
        have hsucc : 0 < w (m₀ - (d + 1) + 1) j := by
          rw [← hstep_eq]
          exact ih (by omega) j
        have hm1 := htraj.1 (m₀ - (d + 1)) (by omega) (by omega)
        have hm2 := htraj.2 (m₀ - (d + 1)) (by omega) (by omega)
        have hmul : w (m₀ - (d + 1)) j =
            (1 + (η (m₀ - (d + 1)) j : ℝ) * r (m₀ - (d + 1))) *
              w (m₀ - (d + 1) + 1) j := by
          have hupd := eq_mul_weightUpdate (w := w (m₀ - (d + 1))) hm1.2.1 hm1.2.2.2 j
          rwa [← hm2] at hupd
        have hfac_pos : 0 < 1 + (η (m₀ - (d + 1)) j : ℝ) * r (m₀ - (d + 1)) := by
          have h1mr : 0 < 1 - r (m₀ - (d + 1)) := sub_pos.mpr (abs_lt.mp hm1.2.2.2).2
          have h1pr : 0 < 1 + r (m₀ - (d + 1)) := by linarith [(abs_lt.mp hm1.2.2.2).1]
          rcases isMistakeDichotomy_iff.mp hm1.2.1 j with h1 | h1 <;> simp [h1] <;> linarith
        rw [hmul]
        exact mul_pos hfac_pos hsucc
    have hmeq : m₀ - (m₀ - m) = m := by omega
    simpa [hmeq] using hbwd (m₀ - m) (by omega) i

/-- Along an `IsAdaBoostTrajectoryFrom w η r l`, strict positivity of all weights at any single
iteration `m₀ ≥ l` implies strict positivity of all weights at every iteration `m ≥ l`. -/
theorem IsAdaBoostTrajectoryFrom.pos_of_pos_at {w : ℕ → ι → ℝ} {η : ℕ → ι → ℤ} {r : ℕ → ℝ}
    {l m₀ : ℕ} (htraj : IsAdaBoostTrajectoryFrom w η r l) (hm₀ : l ≤ m₀)
    (hpos : ∀ i, 0 < w m₀ i) {m : ℕ} (hm : l ≤ m) (i : ι) : 0 < w m i :=
  (htraj.toOn (le_min hm₀ hm)).pos_of_pos_at (min_le_left m₀ m) (le_max_left m₀ m) hpos
    (min_le_right m₀ m) (le_max_right m₀ m) i

omit [Fintype ι] in
private lemma sum_rat_cast_pos {s : Finset ι} {β : ι → ℝ} (hs : s.Nonempty)
    (hpos : ∀ i ∈ s, 0 < β i) (hrat : ∀ i, ∃ q : ℚ, (q : ℝ) = β i) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) = ∑ i ∈ s, β i := by
  classical
  choose qf hqf using hrat
  refine ⟨∑ i ∈ s, qf i, ?_, ?_⟩
  · have hq_pos : (0 : ℝ) < (∑ i ∈ s, qf i : ℚ) := by
      push_cast
      have hsum_pos : 0 < ∑ i ∈ s, β i := Finset.sum_pos hpos hs
      simpa [hqf] using hsum_pos
    exact_mod_cast hq_pos
  · push_cast
    exact Finset.sum_congr rfl fun i _hi ↦ hqf i

private lemma step_succ_eq_of_eq_step {wA wB : ℕ → ι → ℝ} {ηA ηB : ℕ → ι → ℤ} {r : ℕ → ℝ} {m : ℕ}
    (hηA_m : IsMistakeDichotomy (ηA m)) (hrA_m : |r m| < 1)
    (hwA_upd : wA (m + 1) = weightUpdate (wA m) (ηA m) (r m))
    (hwB_upd : wB (m + 1) = weightUpdate (wB m) (ηB m) (r m))
    (hηA_m1 : IsMistakeDichotomy (ηA (m + 1))) (hrA_m1 : r (m + 1) = edge (wA (m + 1)) (ηA (m + 1)))
    (hrA_m1_abs : |r (m + 1)| < 1)
    (hηB_m1 : IsMistakeDichotomy (ηB (m + 1))) (hrB_m1 : r (m + 1) = edge (wB (m + 1)) (ηB (m + 1)))
    (hnablaA : NablaStep ηA m) (hnablaB : NablaStep ηB m) (hw_pos : ∀ i, 0 < wA m i)
    (hr_irr : Irrational (r (m + 1) / (1 - r (m + 1))))
    (hβ : HasRationalAltWeightsAt wA ηA r (m + 1))
    (hw_eq : wA m = wB m) (hη_eq : ηA m = ηB m) :
    wA (m + 1) = wB (m + 1) ∧ ηA (m + 1) = ηB (m + 1) := by
  have hw_succ : wA (m + 1) = wB (m + 1) := by
    rw [hwA_upd, hwB_upd, hw_eq, hη_eq]
  refine ⟨hw_succ, ?_⟩
  by_contra hne
  have hw'_pos : ∀ i, 0 < wA (m + 1) i := by
    intro i
    rw [hwA_upd]
    exact weightUpdate_pos hw_pos hηA_m hrA_m i
  classical
  let D₁ : Finset ι := IPlus (ηA m) (ηA (m + 1)) ∩ JPlus (ηB m) (ηB (m + 1))
  let D₂ : Finset ι := JPlus (ηA m) (ηA (m + 1)) ∩ IPlus (ηB m) (ηB (m + 1))
  have hdiff_pt : ∀ i : ι,
      wA (m + 1) i * ((ηA (m + 1) i : ℝ) - (ηB (m + 1) i : ℝ)) =
        (if i ∈ D₁ then 2 * wA (m + 1) i else 0) -
          (if i ∈ D₂ then 2 * wA (m + 1) i else 0) := by
    intro i
    rcases isMistakeDichotomy_iff.mp hηA_m i with hp | hp
    · have hpB : ηB m i = 1 := hη_eq ▸ hp
      rcases isMistakeDichotomy_iff.mp hηA_m1 i with ha | ha <;>
        rcases isMistakeDichotomy_iff.mp hηB_m1 i with hb | hb
      · have h1 : i ∉ D₁ := by simp [D₁, hb]
        have h2 : i ∉ D₂ := by simp [D₂, ha]
        simp [ha, hb, h1, h2]
      · have h1 : i ∈ D₁ := by simp [D₁, ha, hb, hp, hpB]
        have h2 : i ∉ D₂ := by simp [D₂, ha]
        simp [ha, hb, h1, h2]
        ring
      · have h1 : i ∉ D₁ := by simp [D₁, ha]
        have h2 : i ∈ D₂ := by simp [D₂, ha, hb, hp, hpB]
        simp [ha, hb, h1, h2]
        ring
      · have h1 : i ∉ D₁ := by simp [D₁, ha]
        have h2 : i ∉ D₂ := by simp [D₂, hb]
        simp [ha, hb, h1, h2]
    · have hpB : ηB m i = -1 := hη_eq ▸ hp
      have ha : ηA (m + 1) i = 1 := nablaStep_iff.mp hnablaA i hp
      have hb : ηB (m + 1) i = 1 := nablaStep_iff.mp hnablaB i hpB
      have h1 : i ∉ D₁ := by simp [D₁, hp]
      have h2 : i ∉ D₂ := by simp [D₂, hp]
      simp [ha, hb, h1, h2]
  have hedge_diff : edge (wA (m + 1)) (ηA (m + 1)) - edge (wA (m + 1)) (ηB (m + 1)) = 0 := by
    rw [← hrA_m1, hw_succ, ← hrB_m1, sub_self]
  rw [edge_eq_sum_mul _ hηA_m1, edge_eq_sum_mul _ hηB_m1, ← Finset.sum_sub_distrib]
    at hedge_diff
  have hsum_eq : ∑ i ∈ D₁, wA (m + 1) i = ∑ j ∈ D₂, wA (m + 1) j := by
    have hcongr : ∑ i : ι, (wA (m + 1) i * (ηA (m + 1) i : ℝ) -
        wA (m + 1) i * (ηB (m + 1) i : ℝ)) =
        2 * ∑ i ∈ D₁, wA (m + 1) i - 2 * ∑ j ∈ D₂, wA (m + 1) j := by
      calc
        ∑ i : ι, (wA (m + 1) i * (ηA (m + 1) i : ℝ) -
            wA (m + 1) i * (ηB (m + 1) i : ℝ))
            = ∑ i : ι, wA (m + 1) i * ((ηA (m + 1) i : ℝ) - (ηB (m + 1) i : ℝ)) := by
              refine Finset.sum_congr rfl fun i _hi ↦ by ring
        _ = ∑ i : ι, ((if i ∈ D₁ then 2 * wA (m + 1) i else 0) -
              (if i ∈ D₂ then 2 * wA (m + 1) i else 0)) := by
              refine Finset.sum_congr rfl fun i _hi ↦ hdiff_pt i
        _ = ∑ i ∈ D₁, 2 * wA (m + 1) i - ∑ j ∈ D₂, 2 * wA (m + 1) j := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
              simp
        _ = 2 * ∑ i ∈ D₁, wA (m + 1) i - 2 * ∑ j ∈ D₂, wA (m + 1) j := by
              rw [Finset.mul_sum, Finset.mul_sum]
    linarith [hedge_diff, hcongr]
  have hk_mem : ∃ k : ι, k ∈ D₁ ∨ k ∈ D₂ := by
    have hex : ∃ k : ι, ηA (m + 1) k ≠ ηB (m + 1) k := by
      by_contra hall
      apply hne
      ext k
      by_contra hkt
      exact hall ⟨k, hkt⟩
    obtain ⟨k, hk⟩ := hex
    rcases isMistakeDichotomy_iff.mp hηA_m k with hp | hp
    · have hpB : ηB m k = 1 := hη_eq ▸ hp
      rcases isMistakeDichotomy_iff.mp hηA_m1 k with ha | ha <;>
        rcases isMistakeDichotomy_iff.mp hηB_m1 k with hb | hb
      · exact absurd (ha.trans hb.symm) hk
      · exact ⟨k, Or.inl (Finset.mem_inter.mpr
          ⟨mem_IPlus.mpr ⟨ha, hp⟩, mem_JPlus.mpr ⟨hb, hpB⟩⟩)⟩
      · exact ⟨k, Or.inr (Finset.mem_inter.mpr
          ⟨mem_JPlus.mpr ⟨ha, hp⟩, mem_IPlus.mpr ⟨hb, hpB⟩⟩)⟩
      · exact absurd (ha.trans hb.symm) hk
    · have ha := nablaStep_iff.mp hnablaA k hp
      have hb := nablaStep_iff.mp hnablaB k (hη_eq ▸ hp)
      exact absurd (ha.trans hb.symm) hk
  have hD_ne : D₁.Nonempty ∧ D₂.Nonempty := by
    rcases hk_mem with ⟨k, hk1 | hk2⟩
    · have hpos1 : 0 < ∑ i ∈ D₁, wA (m + 1) i :=
        Finset.sum_pos (fun i _hi ↦ hw'_pos i) ⟨k, hk1⟩
      have hpos2 : 0 < ∑ j ∈ D₂, wA (m + 1) j := hsum_eq ▸ hpos1
      refine ⟨⟨k, hk1⟩, ?_⟩
      by_contra hD2_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hD2_empty
      rw [hD2_empty, Finset.sum_empty] at hpos2
      exact lt_irrefl 0 hpos2
    · have hpos2 : 0 < ∑ j ∈ D₂, wA (m + 1) j :=
        Finset.sum_pos (fun j _hj ↦ hw'_pos j) ⟨k, hk2⟩
      have hpos1 : 0 < ∑ i ∈ D₁, wA (m + 1) i := hsum_eq.symm ▸ hpos2
      refine ⟨?_, ⟨k, hk2⟩⟩
      by_contra hD1_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hD1_empty
      rw [hD1_empty, Finset.sum_empty] at hpos1
      exact lt_irrefl 0 hpos1
  obtain ⟨β, hβ_alt, hβ_rat⟩ := hβ
  rw [show m + 1 - 1 = m by omega] at hβ_alt
  have h1mr_pos : 0 < 1 - r (m + 1) := sub_pos.mpr (abs_lt.mp hrA_m1_abs).2
  have hr_pos : 0 < r (m + 1) := by
    obtain ⟨k₁, hk₁⟩ := hD_ne.1
    have hmem : k₁ ∈ IPlus (ηA m) (ηA (m + 1)) := (Finset.mem_inter.mp hk₁).1
    have hw_eq_k : wA (m + 1) k₁ = β k₁ * (r (m + 1) / 2) := hβ_alt.2.2.2.2.1 k₁ hmem
    have hwk_pos : 0 < β k₁ * (r (m + 1) / 2) := hw_eq_k ▸ hw'_pos k₁
    have hβ_nn : 0 ≤ β k₁ := (hβ_alt.1 k₁).1
    have hdiv_pos : 0 < r (m + 1) / 2 := pos_of_mul_pos_right hwk_pos hβ_nn
    linarith
  have hβ1_pos : ∀ i ∈ D₁, 0 < β i := by
    intro i hi
    have hmem : i ∈ IPlus (ηA m) (ηA (m + 1)) := (Finset.mem_inter.mp hi).1
    have hw_eq_i : wA (m + 1) i = β i * (r (m + 1) / 2) := hβ_alt.2.2.2.2.1 i hmem
    exact pos_of_mul_pos_left (hw_eq_i ▸ hw'_pos i) (by positivity)
  have hβ2_pos : ∀ j ∈ D₂, 0 < β j := by
    intro j hj
    have hmem : j ∈ JPlus (ηA m) (ηA (m + 1)) := (Finset.mem_inter.mp hj).1
    have hw_eq_j : wA (m + 1) j = β j * ((1 - r (m + 1)) / 2) := hβ_alt.2.2.2.2.2.2 j hmem
    exact pos_of_mul_pos_left (hw_eq_j ▸ hw'_pos j) (by positivity)
  have hsum_alt : (∑ i ∈ D₁, β i) * (r (m + 1) / 2) =
      (∑ j ∈ D₂, β j) * ((1 - r (m + 1)) / 2) := by
    have hL : ∑ i ∈ D₁, wA (m + 1) i = (∑ i ∈ D₁, β i) * (r (m + 1) / 2) := by
      calc
        ∑ i ∈ D₁, wA (m + 1) i = ∑ i ∈ D₁, β i * (r (m + 1) / 2) :=
          Finset.sum_congr rfl fun i hi ↦ hβ_alt.2.2.2.2.1 i (Finset.mem_inter.mp hi).1
        _ = (∑ i ∈ D₁, β i) * (r (m + 1) / 2) := (Finset.sum_mul _ _ _).symm
    have hR : ∑ j ∈ D₂, wA (m + 1) j = (∑ j ∈ D₂, β j) * ((1 - r (m + 1)) / 2) := by
      calc
        ∑ j ∈ D₂, wA (m + 1) j = ∑ j ∈ D₂, β j * ((1 - r (m + 1)) / 2) :=
          Finset.sum_congr rfl fun j hj ↦ hβ_alt.2.2.2.2.2.2 j (Finset.mem_inter.mp hj).1
        _ = (∑ j ∈ D₂, β j) * ((1 - r (m + 1)) / 2) := (Finset.sum_mul _ _ _).symm
    rw [← hL, ← hR, hsum_eq]
  obtain ⟨q₁, hq₁_pos, hq₁_eq⟩ := sum_rat_cast_pos hD_ne.1 hβ1_pos hβ_rat
  obtain ⟨q₂, hq₂_pos, hq₂_eq⟩ := sum_rat_cast_pos hD_ne.2 hβ2_pos hβ_rat
  have hrat_eq : r (m + 1) / (1 - r (m + 1)) = ((q₂ / q₁ : ℚ) : ℝ) := by
    push_cast
    rw [hq₁_eq, hq₂_eq]
    have hsum_pos : 0 < ∑ i ∈ D₁, β i := Finset.sum_pos hβ1_pos hD_ne.1
    field_simp [h1mr_pos.ne', hsum_pos.ne']
    linarith
  exact hr_irr ⟨q₂ / q₁, hrat_eq.symm⟩

/-- **Forward uniqueness step** (`thm:gencyc`, `main.tex` L510–526):
if two AdaBoost trajectories `A` and `B` satisfy `∇` at `m`, agree on `(w, η)` at iteration
`m ≥ l`, share `r (m + 1)` with `Irrational (r (m + 1) / (1 - r (m + 1)))`, and `A` has
positive weights and rational alternative weights at `m + 1`, then `A` and `B` agree on
`(w, η)` at iteration `m + 1`. -/
theorem step_succ_eq_of_eq {wA wB : ℕ → ι → ℝ} {ηA ηB : ℕ → ι → ℤ} {r : ℕ → ℝ} {l m : ℕ}
    (htrajA : IsAdaBoostTrajectoryFrom wA ηA r l)
    (htrajB : IsAdaBoostTrajectoryFrom wB ηB r l) (hlm : l ≤ m)
    (hnablaA : NablaStep ηA m) (hnablaB : NablaStep ηB m) (hw_pos : ∀ i, 0 < wA m i)
    (hr_irr : Irrational (r (m + 1) / (1 - r (m + 1))))
    (hβ : HasRationalAltWeightsAt wA ηA r (m + 1))
    (hw_eq : wA m = wB m) (hη_eq : ηA m = ηB m) :
    wA (m + 1) = wB (m + 1) ∧ ηA (m + 1) = ηB (m + 1) := by
  have hmA := isAdaBoostTrajectoryFrom_iff.mp htrajA m hlm
  have hmB := isAdaBoostTrajectoryFrom_iff.mp htrajB m hlm
  have hm1A := isAdaBoostTrajectoryFrom_iff.mp htrajA (m + 1) (by omega)
  have hm1B := isAdaBoostTrajectoryFrom_iff.mp htrajB (m + 1) (by omega)
  exact step_succ_eq_of_eq_step hmA.2.1 hmA.2.2.2.1 hmA.2.2.2.2 hmB.2.2.2.2
    hm1A.2.1 hm1A.2.2.1 hm1A.2.2.2.1 hm1B.2.1 hm1B.2.2.1
    hnablaA hnablaB hw_pos hr_irr hβ hw_eq hη_eq

private lemma step_prev_eq_of_eq_step {wA wB : ℕ → ι → ℝ} {ηA ηB : ℕ → ι → ℤ} {r : ℕ → ℝ} {m : ℕ}
    (hwA_mem : wA m ∈ ProbSimplex ι) (hηA_m : IsMistakeDichotomy (ηA m))
    (hrA_m : r m = edge (wA m) (ηA m)) (hrA_m_abs : |r m| < 1)
    (hwA_upd : wA (m + 1) = weightUpdate (wA m) (ηA m) (r m))
    (hwB_mem : wB m ∈ ProbSimplex ι) (hηB_m : IsMistakeDichotomy (ηB m))
    (hrB_m : r m = edge (wB m) (ηB m)) (hrB_m_abs : |r m| < 1)
    (hwB_upd : wB (m + 1) = weightUpdate (wB m) (ηB m) (r m))
    (hηA_m1 : IsMistakeDichotomy (ηA (m + 1))) (hrA_m1 : r (m + 1) = edge (wA (m + 1)) (ηA (m + 1)))
    (hηB_m1 : IsMistakeDichotomy (ηB (m + 1))) (hrB_m1 : r (m + 1) = edge (wB (m + 1)) (ηB (m + 1)))
    (hnablaA : NablaStep ηA m) (hnablaB : NablaStep ηB m) (hw_pos : ∀ i, 0 < wA (m + 1) i)
    (hr_irr : Irrational (r (m + 1)))
    (hβ : HasRationalAltWeightsAt wA ηA r (m + 1))
    (hw_eq : wA (m + 1) = wB (m + 1)) (hη_eq : ηA (m + 1) = ηB (m + 1)) :
    wA m = wB m ∧ ηA m = ηB m := by
  have hη_prev : ηA m = ηB m := by
    by_contra hne
    classical
    let S₁ : Finset ι := IPlus (ηA m) (ηA (m + 1)) ∩ IMinus (ηB m) (ηB (m + 1))
    let S₂ : Finset ι := IMinus (ηA m) (ηA (m + 1)) ∩ IPlus (ηB m) (ηB (m + 1))
    have hdiff_pt : ∀ i : ι,
        (if i ∈ IPlus (ηA m) (ηA (m + 1)) then wA (m + 1) i else 0) -
          (if i ∈ IPlus (ηB m) (ηB (m + 1)) then wA (m + 1) i else 0) =
            (if i ∈ S₁ then wA (m + 1) i else 0) -
              (if i ∈ S₂ then wA (m + 1) i else 0) := by
      intro i
      rcases isMistakeDichotomy_iff.mp hηA_m1 i with hc | hc
      · have hcB : ηB (m + 1) i = 1 := hη_eq ▸ hc
        rcases isMistakeDichotomy_iff.mp hηA_m i with ha | ha <;>
          rcases isMistakeDichotomy_iff.mp hηB_m i with hb | hb
        · have hA : i ∈ IPlus (ηA m) (ηA (m + 1)) := mem_IPlus.mpr ⟨hc, ha⟩
          have hB : i ∈ IPlus (ηB m) (ηB (m + 1)) := mem_IPlus.mpr ⟨hcB, hb⟩
          have h1 : i ∉ S₁ := by simp [S₁, hb]
          have h2 : i ∉ S₂ := by simp [S₂, ha]
          simp [hA, hB, h1, h2]
        · have hA : i ∈ IPlus (ηA m) (ηA (m + 1)) := mem_IPlus.mpr ⟨hc, ha⟩
          have hB : i ∉ IPlus (ηB m) (ηB (m + 1)) := by simp [hb]
          have h1 : i ∈ S₁ := by simp [S₁, hc, ha, hcB, hb]
          have h2 : i ∉ S₂ := by simp [S₂, ha]
          simp [hA, hB, h1, h2]
        · have hA : i ∉ IPlus (ηA m) (ηA (m + 1)) := by simp [ha]
          have hB : i ∈ IPlus (ηB m) (ηB (m + 1)) := mem_IPlus.mpr ⟨hcB, hb⟩
          have h1 : i ∉ S₁ := by simp [S₁, ha]
          have h2 : i ∈ S₂ := by simp [S₂, hc, ha, hcB, hb]
          simp [hA, hB, h1, h2]
        · have hA : i ∉ IPlus (ηA m) (ηA (m + 1)) := by simp [ha]
          have hB : i ∉ IPlus (ηB m) (ηB (m + 1)) := by simp [hb]
          have h1 : i ∉ S₁ := by simp [S₁, ha]
          have h2 : i ∉ S₂ := by simp [S₂, hb]
          simp [hA, hB, h1, h2]
      · have hcB : ηB (m + 1) i = -1 := hη_eq ▸ hc
        have hA : i ∉ IPlus (ηA m) (ηA (m + 1)) := by simp [hc]
        have hB : i ∉ IPlus (ηB m) (ηB (m + 1)) := by simp [hcB]
        have h1 : i ∉ S₁ := by simp [S₁, hc]
        have h2 : i ∉ S₂ := by simp [S₂, hc]
        simp [hA, hB, h1, h2]
    have hsumA := sum_IPlus_curr_eq hwA_mem hηA_m hηA_m1 hrA_m hrA_m_abs hwA_upd hrA_m1
      ((nablaStep_iff_JMinus_eq_empty ηA m hηA_m1).mp hnablaA)
    have hsumB := sum_IPlus_curr_eq hwB_mem hηB_m hηB_m1 hrB_m hrB_m_abs hwB_upd hrB_m1
      ((nablaStep_iff_JMinus_eq_empty ηB m hηB_m1).mp hnablaB)
    rw [← hw_eq] at hsumB
    have hsum_eq : ∑ i ∈ S₁, wA (m + 1) i = ∑ j ∈ S₂, wA (m + 1) j := by
      have hdiff0 : ∑ i : ι, ((if i ∈ IPlus (ηA m) (ηA (m + 1)) then wA (m + 1) i else 0) -
          (if i ∈ IPlus (ηB m) (ηB (m + 1)) then wA (m + 1) i else 0)) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Finset.univ_inter, hsumA, hsumB, sub_self]
      have hcongr : ∑ i : ι, ((if i ∈ S₁ then wA (m + 1) i else 0) -
          (if i ∈ S₂ then wA (m + 1) i else 0)) =
          ∑ i ∈ S₁, wA (m + 1) i - ∑ j ∈ S₂, wA (m + 1) j := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
        simp
      have heq_sums : ∑ i : ι,
          ((if i ∈ IPlus (ηA m) (ηA (m + 1)) then wA (m + 1) i else 0) -
            (if i ∈ IPlus (ηB m) (ηB (m + 1)) then wA (m + 1) i else 0)) =
          ∑ i : ι, ((if i ∈ S₁ then wA (m + 1) i else 0) -
            (if i ∈ S₂ then wA (m + 1) i else 0)) :=
        Finset.sum_congr rfl fun i _hi ↦ hdiff_pt i
      linarith
    have hk_mem : ∃ k : ι, k ∈ S₁ ∨ k ∈ S₂ := by
      have hex : ∃ k : ι, ηA m k ≠ ηB m k := by
        by_contra hall
        apply hne
        ext k
        by_contra hkt
        exact hall ⟨k, hkt⟩
      obtain ⟨k, hk⟩ := hex
      rcases isMistakeDichotomy_iff.mp hηA_m1 k with hc | hc
      · have hcB : ηB (m + 1) k = 1 := hη_eq ▸ hc
        rcases isMistakeDichotomy_iff.mp hηA_m k with ha | ha <;>
          rcases isMistakeDichotomy_iff.mp hηB_m k with hb | hb
        · exact absurd (ha.trans hb.symm) hk
        · exact ⟨k, Or.inl (Finset.mem_inter.mpr
            ⟨mem_IPlus.mpr ⟨hc, ha⟩, mem_IMinus.mpr ⟨hcB, hb⟩⟩)⟩
        · exact ⟨k, Or.inr (Finset.mem_inter.mpr
            ⟨mem_IMinus.mpr ⟨hc, ha⟩, mem_IPlus.mpr ⟨hcB, hb⟩⟩)⟩
        · exact absurd (ha.trans hb.symm) hk
      · have hna : ηA m k ≠ -1 := fun h1 ↦ by
          have := nablaStep_iff.mp hnablaA k h1
          omega
        have hnb : ηB m k ≠ -1 := fun h1 ↦ by
          have := hη_eq ▸ nablaStep_iff.mp hnablaB k h1
          omega
        have ha : ηA m k = 1 := (ne_neg_one_iff_eq_one hηA_m k).mp hna
        have hb : ηB m k = 1 := (ne_neg_one_iff_eq_one hηB_m k).mp hnb
        exact absurd (ha.trans hb.symm) hk
    have hS_ne : S₁.Nonempty ∧ S₂.Nonempty := by
      rcases hk_mem with ⟨k, hk1 | hk2⟩
      · have hpos1 : 0 < ∑ i ∈ S₁, wA (m + 1) i :=
          Finset.sum_pos (fun i _hi ↦ hw_pos i) ⟨k, hk1⟩
        have hpos2 : 0 < ∑ j ∈ S₂, wA (m + 1) j := hsum_eq ▸ hpos1
        refine ⟨⟨k, hk1⟩, ?_⟩
        by_contra hS2_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hS2_empty
        rw [hS2_empty, Finset.sum_empty] at hpos2
        exact lt_irrefl 0 hpos2
      · have hpos2 : 0 < ∑ j ∈ S₂, wA (m + 1) j :=
          Finset.sum_pos (fun j _hj ↦ hw_pos j) ⟨k, hk2⟩
        have hpos1 : 0 < ∑ i ∈ S₁, wA (m + 1) i := hsum_eq.symm ▸ hpos2
        refine ⟨?_, ⟨k, hk2⟩⟩
        by_contra hS1_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hS1_empty
        rw [hS1_empty, Finset.sum_empty] at hpos1
        exact lt_irrefl 0 hpos1
    obtain ⟨β, hβ_alt, hβ_rat⟩ := hβ
    rw [show m + 1 - 1 = m by omega] at hβ_alt
    have hr_pos : 0 < r (m + 1) := by
      obtain ⟨k₁, hk₁⟩ := hS_ne.1
      have hmem : k₁ ∈ IPlus (ηA m) (ηA (m + 1)) := (Finset.mem_inter.mp hk₁).1
      have hw_eq_k : wA (m + 1) k₁ = β k₁ * (r (m + 1) / 2) := hβ_alt.2.2.2.2.1 k₁ hmem
      have hwk_pos : 0 < β k₁ * (r (m + 1) / 2) := hw_eq_k ▸ hw_pos k₁
      have hdiv_pos : 0 < r (m + 1) / 2 := pos_of_mul_pos_right hwk_pos (hβ_alt.1 k₁).1
      linarith
    have hβ1_pos : ∀ i ∈ S₁, 0 < β i := by
      intro i hi
      have hmem : i ∈ IPlus (ηA m) (ηA (m + 1)) := (Finset.mem_inter.mp hi).1
      have hw_eq_i : wA (m + 1) i = β i * (r (m + 1) / 2) := hβ_alt.2.2.2.2.1 i hmem
      exact pos_of_mul_pos_left (hw_eq_i ▸ hw_pos i) (by positivity)
    have hβ2_pos : ∀ j ∈ S₂, 0 < β j := by
      intro j hj
      have hmem : j ∈ IMinus (ηA m) (ηA (m + 1)) := (Finset.mem_inter.mp hj).1
      have hw_eq_j : wA (m + 1) j = β j * (1 / 2) := hβ_alt.2.2.2.2.2.1 j hmem
      exact pos_of_mul_pos_left (hw_eq_j ▸ hw_pos j) (by positivity)
    have hsum_alt : (∑ i ∈ S₁, β i) * (r (m + 1) / 2) = (∑ j ∈ S₂, β j) * (1 / 2) := by
      have hL : ∑ i ∈ S₁, wA (m + 1) i = (∑ i ∈ S₁, β i) * (r (m + 1) / 2) := by
        calc
          ∑ i ∈ S₁, wA (m + 1) i = ∑ i ∈ S₁, β i * (r (m + 1) / 2) :=
            Finset.sum_congr rfl fun i hi ↦ hβ_alt.2.2.2.2.1 i (Finset.mem_inter.mp hi).1
          _ = (∑ i ∈ S₁, β i) * (r (m + 1) / 2) := (Finset.sum_mul _ _ _).symm
      have hR : ∑ j ∈ S₂, wA (m + 1) j = (∑ j ∈ S₂, β j) * (1 / 2) := by
        calc
          ∑ j ∈ S₂, wA (m + 1) j = ∑ j ∈ S₂, β j * (1 / 2) :=
            Finset.sum_congr rfl fun j hj ↦ hβ_alt.2.2.2.2.2.1 j (Finset.mem_inter.mp hj).1
          _ = (∑ j ∈ S₂, β j) * (1 / 2) := (Finset.sum_mul _ _ _).symm
      rw [← hL, ← hR, hsum_eq]
    obtain ⟨q₁, hq₁_pos, hq₁_eq⟩ := sum_rat_cast_pos hS_ne.1 hβ1_pos hβ_rat
    obtain ⟨q₂, hq₂_pos, hq₂_eq⟩ := sum_rat_cast_pos hS_ne.2 hβ2_pos hβ_rat
    have hrat_eq : r (m + 1) = ((q₂ / q₁ : ℚ) : ℝ) := by
      push_cast
      rw [hq₁_eq, hq₂_eq]
      have hsum_pos : 0 < ∑ i ∈ S₁, β i := Finset.sum_pos hβ1_pos hS_ne.1
      field_simp [hsum_pos.ne']
      linarith
    exact hr_irr ⟨q₂ / q₁, hrat_eq.symm⟩
  refine ⟨?_, hη_prev⟩
  ext i
  have hwA_prev := eq_mul_weightUpdate (w := wA m) hηA_m hrA_m_abs i
  have hwB_prev := eq_mul_weightUpdate (w := wB m) hηB_m hrB_m_abs i
  rw [← hwA_upd] at hwA_prev
  rw [← hwB_upd] at hwB_prev
  rw [hwA_prev, hwB_prev, hη_prev, hw_eq]

/-- **Backward uniqueness step** (`thm:gencyc`, `main.tex` L527):
if two AdaBoost trajectories `A` and `B` satisfy `∇` at `m ≥ l`, agree on `(w, η)` at
iteration `m + 1`, share `r (m + 1)` with `Irrational (r (m + 1))`, and `A` has positive weights
and rational alternative weights at `m + 1`, then `A` and `B` agree on `(w, η)` at iteration `m`. -/
theorem step_prev_eq_of_eq {wA wB : ℕ → ι → ℝ} {ηA ηB : ℕ → ι → ℤ} {r : ℕ → ℝ} {l m : ℕ}
    (htrajA : IsAdaBoostTrajectoryFrom wA ηA r l)
    (htrajB : IsAdaBoostTrajectoryFrom wB ηB r l) (hlm : l ≤ m)
    (hnablaA : NablaStep ηA m) (hnablaB : NablaStep ηB m) (hw_pos : ∀ i, 0 < wA (m + 1) i)
    (hr_irr : Irrational (r (m + 1)))
    (hβ : HasRationalAltWeightsAt wA ηA r (m + 1))
    (hw_eq : wA (m + 1) = wB (m + 1)) (hη_eq : ηA (m + 1) = ηB (m + 1)) :
    wA m = wB m ∧ ηA m = ηB m := by
  have hmA := isAdaBoostTrajectoryFrom_iff.mp htrajA m hlm
  have hmB := isAdaBoostTrajectoryFrom_iff.mp htrajB m hlm
  have hm1A := isAdaBoostTrajectoryFrom_iff.mp htrajA (m + 1) (by omega)
  have hm1B := isAdaBoostTrajectoryFrom_iff.mp htrajB (m + 1) (by omega)
  exact step_prev_eq_of_eq_step hmA.1 hmA.2.1 hmA.2.2.1 hmA.2.2.2.1 hmA.2.2.2.2
    hmB.1 hmB.2.1 hmB.2.2.1 hmB.2.2.2.1 hmB.2.2.2.2
    hm1A.2.1 hm1A.2.2.1 hm1B.2.1 hm1B.2.2.1
    hnablaA hnablaB hw_pos hr_irr hβ hw_eq hη_eq

/-- **General Limit-Cycle Uniqueness Theorem** (`thm:gencyc`, `[l, ∞)` form):
suppose `r` forms a Farey-map cycle from iteration `l` of period `k`, two AdaBoost trajectories
`A` and `B` sharing `r` satisfy `∇` from `l`, `A` has strictly positive weights at some
iteration `m₀ ≥ l` and rational alternative weights from `l + 1` onward (`rem:rat`), and `A, B`
agree on `(w, η)` at `m₀`. Then `wA m = wB m` and `ηA m = ηB m` for all iterations `m ≥ l`. -/
theorem eq_on_Ici_of_eq_at {wA wB : ℕ → ι → ℝ} {ηA ηB : ℕ → ι → ℤ} {r : ℕ → ℝ} {l k m₀ : ℕ}
    (hcyc : IsFareyMapCycle r l k)
    (htrajA : IsAdaBoostTrajectoryFrom wA ηA r l)
    (htrajB : IsAdaBoostTrajectoryFrom wB ηB r l)
    (hnablaA : HasPeriodicLearningConditionFrom ηA l)
    (hnablaB : HasPeriodicLearningConditionFrom ηB l)
    (hm₀ : l ≤ m₀) (hw_pos : ∀ i, 0 < wA m₀ i)
    (hβ : HasRationalAltWeightsFrom wA ηA r l)
    (hw_eq : wA m₀ = wB m₀) (hη_eq : ηA m₀ = ηB m₀) :
    ∀ m, l ≤ m → wA m = wB m ∧ ηA m = ηB m := by
  have hall_pos : ∀ m, l ≤ m → ∀ i, 0 < wA m i :=
    fun m hm i ↦ htrajA.pos_of_pos_at hm₀ hw_pos hm i
  have hfwd : ∀ d : ℕ, wA (m₀ + d) = wB (m₀ + d) ∧ ηA (m₀ + d) = ηB (m₀ + d) := by
    intro d
    induction d with
    | zero => exact ⟨hw_eq, hη_eq⟩
    | succ d ih =>
      have hm := Nat.le_add_right m₀ d
      have hlm : l ≤ m₀ + d := le_trans hm₀ hm
      rw [← add_assoc]
      exact step_succ_eq_of_eq htrajA htrajB hlm
        (hasPeriodicLearningConditionFrom_iff.mp hnablaA (m₀ + d) hlm)
        (hasPeriodicLearningConditionFrom_iff.mp hnablaB (m₀ + d) hlm)
        (hall_pos (m₀ + d) hlm) (hcyc.irrational_div_one_sub (by omega))
        (hβ (m₀ + d + 1) (by omega)) ih.1 ih.2
  have hbwd : ∀ d : ℕ, d ≤ m₀ - l →
      wA (m₀ - d) = wB (m₀ - d) ∧ ηA (m₀ - d) = ηB (m₀ - d) := by
    intro d hd
    induction d with
    | zero => simpa using ⟨hw_eq, hη_eq⟩
    | succ d ih =>
      have hstep_eq : m₀ - d = (m₀ - (d + 1)) + 1 := by omega
      have hlm : l ≤ m₀ - (d + 1) := by omega
      have ih' := ih (by omega)
      rw [hstep_eq] at ih'
      exact step_prev_eq_of_eq htrajA htrajB hlm
        (hasPeriodicLearningConditionFrom_iff.mp hnablaA _ hlm)
        (hasPeriodicLearningConditionFrom_iff.mp hnablaB _ hlm)
        (hall_pos _ (by omega)) (hcyc.irrational (by omega))
        (hβ _ (by omega)) ih'.1 ih'.2
  intro m hm
  rcases le_or_gt m₀ m with hle | hlt
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hle
    simpa [add_comm] using hfwd d
  · have hd : m₀ - m ≤ m₀ - l := by omega
    have hmeq : m₀ - (m₀ - m) = m := by omega
    simpa [hmeq] using hbwd (m₀ - m) hd

/-- **Mistake-lattice equality form of `thm:gencyc`** (`main.tex` L428–430, `def:mistake lattice`):
under the hypotheses of `eq_on_Ici_of_eq_at`, the entire mistake lattices from iteration `l`
onward agree identically (`mistakeLattice ηA l = mistakeLattice ηB l`). -/
theorem eq_mistakeLattice_of_eq_at {wA wB : ℕ → ι → ℝ} {ηA ηB : ℕ → ι → ℤ} {r : ℕ → ℝ}
    {l k m₀ : ℕ} (hcyc : IsFareyMapCycle r l k)
    (htrajA : IsAdaBoostTrajectoryFrom wA ηA r l)
    (htrajB : IsAdaBoostTrajectoryFrom wB ηB r l)
    (hnablaA : HasPeriodicLearningConditionFrom ηA l)
    (hnablaB : HasPeriodicLearningConditionFrom ηB l)
    (hm₀ : l ≤ m₀) (hw_pos : ∀ i, 0 < wA m₀ i)
    (hβ : HasRationalAltWeightsFrom wA ηA r l)
    (hw_eq : wA m₀ = wB m₀) (hη_eq : ηA m₀ = ηB m₀) :
    mistakeLattice ηA l = mistakeLattice ηB l := by
  funext i s
  simp only [mistakeLattice_apply]
  have h := (eq_on_Ici_of_eq_at hcyc htrajA htrajB hnablaA hnablaB hm₀ hw_pos hβ hw_eq hη_eq
    (l + s) (Nat.le_add_right l s)).2
  exact congrFun h i

/-- **Theorem `thm:gencyc` (`main.tex` L428–430)**:
interval form over `[t + s * k, t + c * k]` (`l ≤ t`, `s * k ≤ j ≤ c * k`), concluding
equality of weights and mistake dichotomies across the entire range `[t + s * k, t + c * k]`. -/
theorem eq_on_interval_of_eq_at {wA wB : ℕ → ι → ℝ} {ηA ηB : ℕ → ι → ℤ} {r : ℕ → ℝ}
    {l k t s c j : ℕ} (hcyc : IsFareyMapCycle r l k)
    (htrajA : IsAdaBoostTrajectoryOn wA ηA r (t + s * k) (t + c * k))
    (htrajB : IsAdaBoostTrajectoryOn wB ηB r (t + s * k) (t + c * k))
    (hnablaA : ∀ m, t + s * k ≤ m → m < t + c * k → NablaStep ηA m)
    (hnablaB : ∀ m, t + s * k ≤ m → m < t + c * k → NablaStep ηB m)
    (hlt : l ≤ t) (hjs : s * k ≤ j) (hjc : j ≤ c * k) (hw_pos : ∀ i, 0 < wA (t + j) i)
    (hβ : ∀ m, t + s * k < m → m ≤ t + c * k → HasRationalAltWeightsAt wA ηA r m)
    (hw_eq : wA (t + j) = wB (t + j)) (hη_eq : ηA (t + j) = ηB (t + j)) :
    ∀ m, t + s * k ≤ m → m ≤ t + c * k → wA m = wB m ∧ ηA m = ηB m := by
  have hall_pos : ∀ m, t + s * k ≤ m → m ≤ t + c * k → ∀ i, 0 < wA m i :=
    fun m hms hmc i ↦ htrajA.pos_of_pos_at (by omega) (by omega) hw_pos hms hmc i
  have hfwd : ∀ d : ℕ, (t + j) + d ≤ t + c * k →
      wA ((t + j) + d) = wB ((t + j) + d) ∧ ηA ((t + j) + d) = ηB ((t + j) + d) := by
    intro d
    induction d with
    | zero =>
      intro _hdc
      exact ⟨hw_eq, hη_eq⟩
    | succ d ih =>
      intro hdc
      have ih' := ih (by omega)
      have hmA1 := htrajA.1 ((t + j) + d) (by omega) (by omega)
      have hmA2 := htrajA.2 ((t + j) + d) (by omega) (by omega)
      have hmB2 := htrajB.2 ((t + j) + d) (by omega) (by omega)
      have hm1A1 := htrajA.1 ((t + j) + d + 1) (by omega) (by omega)
      have hm1B1 := htrajB.1 ((t + j) + d + 1) (by omega) (by omega)
      rw [← add_assoc]
      exact step_succ_eq_of_eq_step hmA1.2.1 hmA1.2.2.2 hmA2 hmB2
        hm1A1.2.1 hm1A1.2.2.1 hm1A1.2.2.2 hm1B1.2.1 hm1B1.2.2.1
        (hnablaA ((t + j) + d) (by omega) (by omega))
        (hnablaB ((t + j) + d) (by omega) (by omega))
        (hall_pos ((t + j) + d) (by omega) (by omega))
        (hcyc.irrational_div_one_sub (by omega))
        (hβ ((t + j) + d + 1) (by omega) (by omega)) ih'.1 ih'.2
  have hbwd : ∀ d : ℕ, d ≤ j - s * k →
      wA ((t + j) - d) = wB ((t + j) - d) ∧ ηA ((t + j) - d) = ηB ((t + j) - d) := by
    intro d
    induction d with
    | zero =>
      intro _hds
      simpa using ⟨hw_eq, hη_eq⟩
    | succ d ih =>
      intro hds
      have hstep_eq : (t + j) - d = ((t + j) - (d + 1)) + 1 := by omega
      have ih' := ih (by omega)
      rw [hstep_eq] at ih'
      have hmA1 := htrajA.1 ((t + j) - (d + 1)) (by omega) (by omega)
      have hmA2 := htrajA.2 ((t + j) - (d + 1)) (by omega) (by omega)
      have hmB1 := htrajB.1 ((t + j) - (d + 1)) (by omega) (by omega)
      have hmB2 := htrajB.2 ((t + j) - (d + 1)) (by omega) (by omega)
      have hm1A1 := htrajA.1 (((t + j) - (d + 1)) + 1) (by omega) (by omega)
      have hm1B1 := htrajB.1 (((t + j) - (d + 1)) + 1) (by omega) (by omega)
      exact step_prev_eq_of_eq_step hmA1.1 hmA1.2.1 hmA1.2.2.1 hmA1.2.2.2 hmA2
        hmB1.1 hmB1.2.1 hmB1.2.2.1 hmB1.2.2.2 hmB2
        hm1A1.2.1 hm1A1.2.2.1 hm1B1.2.1 hm1B1.2.2.1
        (hnablaA ((t + j) - (d + 1)) (by omega) (by omega))
        (hnablaB ((t + j) - (d + 1)) (by omega) (by omega))
        (hall_pos (((t + j) - (d + 1)) + 1) (by omega) (by omega))
        (hcyc.irrational (by omega))
        (hβ (((t + j) - (d + 1)) + 1) (by omega) (by omega)) ih'.1 ih'.2
  intro m hms hmc
  rcases le_or_gt (t + j) m with hle | hgt
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hle
    have hcomm : d + (t + j) = (t + j) + d := Nat.add_comm d (t + j)
    rw [hcomm]
    exact hfwd d (by omega)
  · have hd : (t + j) - m ≤ j - s * k := by omega
    have hmeq : (t + j) - ((t + j) - m) = m := by omega
    simpa [hmeq] using hbwd ((t + j) - m) hd

private lemma edge_rat_of_weights_rat {w : ι → ℝ} {η : ι → ℤ}
    (hw_rat : ∀ i, ∃ q : ℚ, (q : ℝ) = w i) : ∃ q : ℚ, (q : ℝ) = edge w η := by
  classical
  choose qw hqw using hw_rat
  refine ⟨∑ i ∈ Iset η, qw i - ∑ j ∈ Jset η, qw j, ?_⟩
  rw [edge_def]
  push_cast
  simp [hqw]

omit [Fintype ι] in
private lemma weightUpdate_rat_of_rat {w : ι → ℝ} {η : ι → ℤ} {r : ℝ}
    (hw_rat : ∀ i, ∃ q : ℚ, (q : ℝ) = w i) (hr_rat : ∃ q : ℚ, (q : ℝ) = r) (i : ι) :
    ∃ q : ℚ, (q : ℝ) = weightUpdate w η r i := by
  obtain ⟨qw, hqw⟩ := hw_rat i
  obtain ⟨qr, hqr⟩ := hr_rat
  refine ⟨qw / (1 + (η i : ℚ) * qr), ?_⟩
  rw [weightUpdate_apply, ← hqw, ← hqr]
  push_cast
  rfl

/-- Along any `IsOptimalAdaBoostRun` (which starts from uniform rational weights
`w 0 i = (card ι)⁻¹`), every weight `w t i` and every edge `r t` at every finite iteration `t`
is rational. -/
theorem IsOptimalAdaBoostRun.weights_and_edge_rat {X : Type*} {x : ι → X} {y : ι → ℤ}
    {H : Set (X → ℤ)} {hseq : ℕ → X → ℤ} {w : ℕ → ι → ℝ} {η : ℕ → ι → ℤ} {r : ℕ → ℝ}
    (hrun : IsOptimalAdaBoostRun x y H hseq w η r) (t : ℕ) :
    (∀ i, ∃ q : ℚ, (q : ℝ) = w t i) ∧ ∃ q : ℚ, (q : ℝ) = r t := by
  have hrun' := isOptimalAdaBoostRun_iff.mp hrun
  induction t with
  | zero =>
    have hw0_rat : ∀ i, ∃ q : ℚ, (q : ℝ) = w 0 i := by
      intro i
      refine ⟨(Fintype.card ι : ℚ)⁻¹, ?_⟩
      rw [hrun'.2.2.1 i]
      push_cast
      rfl
    refine ⟨hw0_rat, ?_⟩
    rw [(hrun'.2.2.2.2 0).2.2.1]
    exact edge_rat_of_weights_rat hw0_rat
  | succ t ih =>
    have hupd : w (t + 1) = weightUpdate (w t) (η t) (r t) :=
      (isAdaBoostTrajectoryFrom_iff.mp hrun.toTrajectory.1 t (Nat.zero_le t)).2.2.2.2
    have hwt1_rat : ∀ i, ∃ q : ℚ, (q : ℝ) = w (t + 1) i := by
      intro i
      rw [hupd]
      exact weightUpdate_rat_of_rat ih.1 ih.2 i
    refine ⟨hwt1_rat, ?_⟩
    rw [(hrun'.2.2.2.2 (t + 1)).2.2.1]
    exact edge_rat_of_weights_rat hwt1_rat

/-- No `IsOptimalAdaBoostRun` starting from uniform rational weights can ever enter a Farey-map
cycle `IsFareyMapCycle r l k` (`main.tex` Section 3 / Section 5; every edge in a Farey-map cycle
is quadratic irrational, whereas every edge of an Optimal AdaBoost run from uniform weights is
rational). -/
theorem IsOptimalAdaBoostRun.not_isFareyMapCycle {X : Type*} {x : ι → X} {y : ι → ℤ}
    {H : Set (X → ℤ)} {hseq : ℕ → X → ℤ} {w : ℕ → ι → ℝ} {η : ℕ → ι → ℤ} {r : ℕ → ℝ}
    (hrun : IsOptimalAdaBoostRun x y H hseq w η r) (l k : ℕ) :
    ¬ IsFareyMapCycle r l k := by
  intro hcyc
  obtain ⟨q, hq⟩ := (hrun.weights_and_edge_rat l).2
  exact hcyc.irrational le_rfl ⟨q, hq⟩

/-- **Theorem `thm:gencyc` for Optimal AdaBoost trajectories**:
since `IsOptimalAdaBoostTrajectoryFrom` strictly preserves positive weights from iteration `l`
onward, two Optimal AdaBoost trajectories from `l` sharing a Farey-map cycle `r` from `l` under
`∇` and rational alternative weights (`rem:rat`) that agree at any `m₀ ≥ l` must agree
identically at all iterations `m ≥ l`. -/
theorem IsOptimalAdaBoostTrajectoryFrom.eq_of_eq_at {X : Type*} {x : ι → X} {y : ι → ℤ}
    {H : Set (X → ℤ)} {hseqA hseqB : ℕ → X → ℤ} {wA wB : ℕ → ι → ℝ}
    {ηA ηB : ℕ → ι → ℤ} {r : ℕ → ℝ} {l k m₀ : ℕ}
    (hrunA : IsOptimalAdaBoostTrajectoryFrom x y H hseqA wA ηA r l)
    (hrunB : IsOptimalAdaBoostTrajectoryFrom x y H hseqB wB ηB r l)
    (hcyc : IsFareyMapCycle r l k)
    (hnablaA : HasPeriodicLearningConditionFrom ηA l)
    (hnablaB : HasPeriodicLearningConditionFrom ηB l)
    (hm₀ : l ≤ m₀) (hβ : HasRationalAltWeightsFrom wA ηA r l)
    (hw_eq : wA m₀ = wB m₀) (hη_eq : ηA m₀ = ηB m₀) :
    ∀ m, l ≤ m → wA m = wB m ∧ ηA m = ηB m :=
  eq_on_Ici_of_eq_at hcyc hrunA.toTrajectory.1 hrunB.toTrajectory.1 hnablaA hnablaB hm₀
    (hrunA.toTrajectory.2 m₀ hm₀) hβ hw_eq hη_eq

end GeneralCycleUniqueness

end Papers.arxiv_2209_06928
