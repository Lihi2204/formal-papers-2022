module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Andrew Lanham, "Quantum-Inspired
   Approximations to Constraint Satisfaction Problems", arXiv:2212.04016,
   https://arxiv.org/abs/2212.04016. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2212_04016.Defs
public import Papers.arxiv_2212_04016.ProjectionApprox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2212_04016.FourierIndicators

/-!
# MeasureBias, ClauseNeighbors, and AmplificationSAT (`arXiv:2212.04016`, Section 4)

This module formalizes Algorithms 1, 2, and 3 of S. Andrew Lanham, *Quantum-Inspired
Approximations to Constraint Satisfaction Problems* (`arXiv:2212.04016`):

- **Algorithm 2 (`MeasureBias`, `main.tex:210-235`)**: sequential bit-decimation procedure
  selecting `i_* = argmax_{i ∈ V} |B_i(f)|`, assigning `s_{i_*} = +1` if `B_{i_*}(f) > 0`
  and `-1` otherwise, and conditioning `f ← f(· | s_{i_*} = b_*)`.
- **Algorithm 3 (`ClauseNeighbors`, `main.tex:237-257`)**: collects all clauses falsified by
  a candidate `s_*` together with all clauses falsified by single-variable flips of variables
  appearing in those falsified clauses.
- **Algorithm 1 (`AmplificationSAT`, `main.tex:166-195, 200, 267-282`)**: iterative solver
  alternating orthogonal-projection approximation, `MeasureBias`, `ClauseNeighbors` (or
  fallback clause) second-order pair refinement, and local search up to a round budget.

## Main definitions

- `pickBestAux`, `argmaxScore`, `argmaxAbs`: deterministic tie-breaking `argmax` on nonempty
  finite sets, invariant under strictly order-preserving rescalings.
- `measureBiasAux`, `measureBias`: sequential decimation algorithm (`main.tex:210-235`).
- `unsatClauses`, `clauseNeighbors`: falsified clauses and 1-flip clause neighborhood
  (`main.tex:239-257`).
- `SolverResult`, `refinePairs`, `amplificationSATApprox`, `amplificationSATLoop`,
  `amplificationSAT`: iterative AmplificationSAT solver (`main.tex:166-195`).

## Main results

- `measureBias_scale_invariant`, `measureBias_bias1_scale_invariant`,
  `measureBias_bias2Norm_scale_invariant`, `measureBias_bias2Eucl_scale_invariant`,
  `measureBias_bias2Eucl_eq_bias2Norm`: exact invariance of `MeasureBias` under positive
  rescaling (`main.tex:141`) and equivalence of normalized vs Euclidean `L²` bias.
- `measureBias_mem_support_of_nonneg`, `measureBias_oracle_satisfies`: on the exact oracle `ω`
  of any satisfiable proper `k`-CNF formula, `MeasureBias` (with `bias1`, `bias2Norm`, or
  `bias2Eucl`) always returns an exact satisfying assignment.
- `measureBias_pseudocode_max_without_abs_discrepancy`: witness documenting the discrepancy
  between Algorithm 2 line 219 (`max f̂(s_i)`) and the prose specification at line 234
  (`argmax |B_i(f̃)|`).
- `unsatClauses_subset_clauseNeighbors`, `mem_clauseNeighbors_iff`,
  `clauseNeighbors_eq_empty_iff`: structural characterization of `ClauseNeighbors`.
- `subset_refinePairs`, `amplificationSAT_step_error_antitone`, `amplificationSAT_sound`,
  `amplificationSAT_unsat_timeout`, `amplificationSAT_timeout_one_round_eq_localSearch`,
  `amplificationSAT_oraclePMF_eq_oracleFn`: monotone error reduction across refinement steps,
  soundness of SAT return values, guaranteed timeout on unsatisfiable formulas, `s_final`
  timeout return matching `main.tex:191-193`, and exact trajectory invariance between the
  oracle `ω` and the precomputed unit-RHS distribution `oraclePMF`.
- `nonvacuity_amplificationSAT_threeSAT`: end-to-end 3-SAT execution witness.
-/

public section

namespace Papers.arxiv_2212_04016

open Cslib.BitString Cslib.Logic.PL Finset
open scoped BigOperators RealInnerProductSpace

/-! ### Deterministic `argmax` for `MeasureBias` -/

section Argmax

variable {ι : Type*}

/-- Scans a list keeping the first element maximizing `score` under strict `<`. -/
@[nolint defsWithUnderscore]
noncomputable def pickBestAux (score : ι → ℝ) (best : ι) : List ι → ι
  | [] => best
  | x :: xs =>
    if score best < score x then pickBestAux score x xs else pickBestAux score best xs

/-- `pickBestAux` always returns an element of `best :: xs`. -/
theorem pickBestAux_mem (score : ι → ℝ) (best : ι) (xs : List ι) :
    pickBestAux score best xs ∈ best :: xs := by
  induction xs generalizing best with
  | nil =>
    simp [pickBestAux]
  | cons x xs ih =>
    unfold pickBestAux
    split_ifs
    · have hm := ih x
      exact List.mem_cons_of_mem best hm
    · have hm := ih best
      rcases List.mem_cons.mp hm with heq | htail
      · rw [heq]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem best (List.mem_cons_of_mem x htail)

/-- Every element in `best :: xs` has score at most that of `pickBestAux score best xs`. -/
theorem le_score_pickBestAux (score : ι → ℝ) (best : ι) (xs : List ι) :
    ∀ y ∈ best :: xs, score y ≤ score (pickBestAux score best xs) := by
  induction xs generalizing best with
  | nil =>
    intro y hy
    have hy' : y = best := by simpa using hy
    subst hy'
    simp [pickBestAux]
  | cons x xs ih =>
    intro y hy
    unfold pickBestAux
    split_ifs with hlt
    · have hbest : score best ≤ score (pickBestAux score x xs) :=
        le_trans hlt.le (ih x x List.mem_cons_self)
      rcases List.mem_cons.mp hy with hyb | htail
      · rw [hyb]
        exact hbest
      · exact ih x y htail
    · push Not at hlt
      rcases List.mem_cons.mp hy with hyb | htail
      · rw [hyb]
        exact ih best best List.mem_cons_self
      · rcases List.mem_cons.mp htail with hyx | htail2
        · rw [hyx]
          exact le_trans hlt (ih best best List.mem_cons_self)
        · exact ih best y (List.mem_cons_of_mem best htail2)

/-- `pickBestAux` is invariant under replacing `score₁` with any strictly order-equivalent
`score₂`. -/
theorem pickBestAux_congr_lt {score₁ score₂ : ι → ℝ}
    (hcongr : ∀ a b, score₁ a < score₁ b ↔ score₂ a < score₂ b) (best : ι) (xs : List ι) :
    pickBestAux score₁ best xs = pickBestAux score₂ best xs := by
  induction xs generalizing best with
  | nil =>
    simp [pickBestAux]
  | cons x xs ih =>
    unfold pickBestAux
    by_cases h1 : score₁ best < score₁ x
    · have h2 : score₂ best < score₂ x := (hcongr best x).mp h1
      simp only [h1, h2, ite_true]
      exact ih x
    · have h2 : ¬ score₂ best < score₂ x := fun h ↦ h1 ((hcongr best x).mpr h)
      simp only [h1, h2, ite_false]
      exact ih best

/-- Deterministic `argmax` of `score` over a nonempty finite set `V`, breaking ties by the
linear order on `ι`. -/
@[nolint defsWithUnderscore]
noncomputable def argmaxScore [LinearOrder ι]
    (score : ι → ℝ) (V : Finset ι) (hV : V.Nonempty) : ι :=
  match h : V.sort (· ≤ ·) with
  | [] =>
    False.elim (by
      obtain ⟨a, ha⟩ := hV
      have hmem : a ∈ V.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr ha
      simp [h] at hmem)
  | x :: xs => pickBestAux score x xs

/-- `argmaxScore` always selects an element of `V`. -/
theorem argmaxScore_mem [LinearOrder ι] (score : ι → ℝ) (V : Finset ι) (hV : V.Nonempty) :
    argmaxScore score V hV ∈ V := by
  unfold argmaxScore
  split
  · rename_i h
    obtain ⟨a, ha⟩ := hV
    have hmem : a ∈ V.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr ha
    simp [h] at hmem
  · rename_i x xs h
    have hmem : pickBestAux score x xs ∈ x :: xs := pickBestAux_mem score x xs
    rw [← h] at hmem
    exact (Finset.mem_sort (· ≤ ·)).mp hmem

/-- `argmaxScore` achieves the maximum of `score` on `V`. -/
theorem le_argmaxScore [LinearOrder ι] (score : ι → ℝ) (V : Finset ι) (hV : V.Nonempty)
    {i : ι} (hi : i ∈ V) :
    score i ≤ score (argmaxScore score V hV) := by
  unfold argmaxScore
  split
  · rename_i h
    have hmem : i ∈ V.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hi
    simp [h] at hmem
  · rename_i x xs h
    have hmem : i ∈ x :: xs := by
      rw [← h]
      exact (Finset.mem_sort (· ≤ ·)).mpr hi
    exact le_score_pickBestAux score x xs i hmem

/-- `argmaxScore` is invariant under strictly order-equivalent score transformations. -/
theorem argmaxScore_congr_lt [LinearOrder ι] {score₁ score₂ : ι → ℝ}
    (hcongr : ∀ a b, score₁ a < score₁ b ↔ score₂ a < score₂ b)
    (V : Finset ι) (hV : V.Nonempty) :
    argmaxScore score₁ V hV = argmaxScore score₂ V hV := by
  unfold argmaxScore
  split
  · rename_i h
    obtain ⟨a, ha⟩ := hV
    have hmem : a ∈ V.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr ha
    simp [h] at hmem
  · rename_i x xs _
    exact pickBestAux_congr_lt hcongr x xs

/-- Deterministic `argmax_{i ∈ V} |g i|` (`main.tex:234`). -/
@[nolint defsWithUnderscore]
noncomputable def argmaxAbs [LinearOrder ι] (g : ι → ℝ) (V : Finset ι) (hV : V.Nonempty) : ι :=
  argmaxScore (fun i ↦ |g i|) V hV

/-- `argmaxAbs` returns an element of `V`. -/
theorem argmaxAbs_mem [LinearOrder ι] (g : ι → ℝ) (V : Finset ι) (hV : V.Nonempty) :
    argmaxAbs g V hV ∈ V :=
  argmaxScore_mem (fun i ↦ |g i|) V hV

/-- `argmaxAbs` maximizes `|g i|` over `i ∈ V`. -/
theorem abs_le_argmaxAbs [LinearOrder ι] (g : ι → ℝ) (V : Finset ι) (hV : V.Nonempty)
    {i : ι} (hi : i ∈ V) :
    |g i| ≤ |g (argmaxAbs g V hV)| :=
  le_argmaxScore (fun j ↦ |g j|) V hV hi

/-- Scaling `g` by a positive constant `α > 0` leaves `argmaxAbs` unchanged. -/
theorem argmaxAbs_const_mul [LinearOrder ι] {α : ℝ} (hα : 0 < α) (g : ι → ℝ)
    (V : Finset ι) (hV : V.Nonempty) :
    argmaxAbs (fun i ↦ α * g i) V hV = argmaxAbs g V hV := by
  unfold argmaxAbs
  refine argmaxScore_congr_lt (fun a b ↦ ?_) V hV
  rw [abs_mul, abs_mul, abs_of_pos hα, mul_lt_mul_iff_right₀ hα]

end Argmax

/-! ### Algorithm 2: `MeasureBias` -/

section MeasureBias

variable {ι : Type*} [DecidableEq ι] [LinearOrder ι]

/-- Recursive loop for **Algorithm 2 (`MeasureBias`, `main.tex:210-235`)**:
given remaining unassigned coordinates `V`, conditioned function `f`, and partial assignment
`acc`, repeatedly picks `i_* = argmax_{i ∈ V} |B f i|`, sets `s_{i_*} = +1` (`false`) if
`B f i_* > 0` else `-1` (`true`), and conditions `f` on `s_{i_*}`. -/
@[nolint defsWithUnderscore]
noncomputable def measureBiasAux
    (B : ((ι → Bool) → ℝ) → ι → ℝ) (V : Finset ι) (f : (ι → Bool) → ℝ)
    (acc : ι → Bool) : ι → Bool :=
  if hV : V.Nonempty then
    let iStar := argmaxAbs (B f) V hV
    let bStar : Bool := if 0 < B f iStar then false else true
    measureBiasAux B (V.erase iStar) (condBit f iStar bStar) (Function.update acc iStar bStar)
  else
    acc
termination_by V.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (argmaxAbs_mem (B f) V hV)

/-- Base case of `measureBiasAux` when no unassigned coordinates remain. -/
@[simp] theorem measureBiasAux_empty (B : ((ι → Bool) → ℝ) → ι → ℝ)
    (f : (ι → Bool) → ℝ) (acc : ι → Bool) :
    measureBiasAux B ∅ f acc = acc := by
  rw [measureBiasAux]
  simp

/-- One decimation step of `measureBiasAux` on a nonempty remaining coordinate set `V`. -/
theorem measureBiasAux_nonempty (B : ((ι → Bool) → ℝ) → ι → ℝ) {V : Finset ι}
    (hV : V.Nonempty) (f : (ι → Bool) → ℝ) (acc : ι → Bool) :
    let iStar := argmaxAbs (B f) V hV
    let bStar : Bool := if 0 < B f iStar then false else true
    measureBiasAux B V f acc =
      measureBiasAux B (V.erase iStar) (condBit f iStar bStar)
        (Function.update acc iStar bStar) := by
  rw [measureBiasAux]
  simp only [hV, dite_true]

private theorem measureBiasAux_scale_invariant {d : ℕ} {B : ((ι → Bool) → ℝ) → ι → ℝ}
    (hB : IsPosHomogeneousBias d B) {c : ℝ} (hc : 0 < c) :
    ∀ (n : ℕ) (V : Finset ι), V.card = n → ∀ (f : (ι → Bool) → ℝ) (acc : ι → Bool),
      measureBiasAux B V (fun s ↦ c * f s) acc = measureBiasAux B V f acc := by
  intro n
  induction n with
  | zero =>
    intro V hcard f acc
    have hV : ¬ V.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, not_not]
      exact Finset.card_eq_zero.mp hcard
    rw [measureBiasAux, measureBiasAux]
    simp [hV]
  | succ m ih =>
    intro V hcard f acc
    have hV : V.Nonempty := Finset.card_pos.mp (by omega)
    rw [measureBiasAux, measureBiasAux]
    simp only [hV, dite_true]
    have hcd : 0 < c ^ d := pow_pos hc d
    have hhom : B (fun s ↦ c * f s) = fun i ↦ c ^ d * B f i :=
      funext fun i ↦ (isPosHomogeneousBias_iff.mp hB) c hc f i
    have hiStar : argmaxAbs (B (fun s ↦ c * f s)) V hV = argmaxAbs (B f) V hV := by
      rw [hhom]
      exact argmaxAbs_const_mul hcd (B f) V hV
    rw [hiStar]
    have hpos_iff : 0 < B (fun s ↦ c * f s) (argmaxAbs (B f) V hV) ↔
        0 < B f (argmaxAbs (B f) V hV) := by
      rw [hhom]
      exact mul_pos_iff_of_pos_left hcd
    have hbStar :
        (if 0 < B (fun s ↦ c * f s) (argmaxAbs (B f) V hV) then false else true) =
          if 0 < B f (argmaxAbs (B f) V hV) then false else true := by
      by_cases h : 0 < B f (argmaxAbs (B f) V hV)
      · simp [h, hpos_iff.mpr h]
      · simp [h, mt hpos_iff.mp h]
    rw [hbStar, condBit_const_mul]
    have hcard' : (V.erase (argmaxAbs (B f) V hV)).card = m := by
      have hm := argmaxAbs_mem (B f) V hV
      have := Finset.card_erase_of_mem hm
      omega
    exact ih (V.erase (argmaxAbs (B f) V hV)) hcard' _ _

private theorem measureBiasAux_congr_scale {B₁ B₂ : ((ι → Bool) → ℝ) → ι → ℝ} {α : ℝ}
    (hα : 0 < α) (hrel : ∀ f i, B₁ f i = α * B₂ f i) :
    ∀ (n : ℕ) (V : Finset ι), V.card = n → ∀ (f : (ι → Bool) → ℝ) (acc : ι → Bool),
      measureBiasAux B₁ V f acc = measureBiasAux B₂ V f acc := by
  intro n
  induction n with
  | zero =>
    intro V hcard f acc
    have hV : ¬ V.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, not_not]
      exact Finset.card_eq_zero.mp hcard
    rw [measureBiasAux, measureBiasAux]
    simp [hV]
  | succ m ih =>
    intro V hcard f acc
    have hV : V.Nonempty := Finset.card_pos.mp (by omega)
    rw [measureBiasAux, measureBiasAux]
    simp only [hV, dite_true]
    have hB : B₁ f = fun i ↦ α * B₂ f i := funext (hrel f)
    have hiStar : argmaxAbs (B₁ f) V hV = argmaxAbs (B₂ f) V hV := by
      rw [hB]
      exact argmaxAbs_const_mul hα (B₂ f) V hV
    rw [hiStar]
    have hpos_iff : 0 < B₁ f (argmaxAbs (B₂ f) V hV) ↔ 0 < B₂ f (argmaxAbs (B₂ f) V hV) := by
      rw [hB]
      exact mul_pos_iff_of_pos_left hα
    have hbStar :
        (if 0 < B₁ f (argmaxAbs (B₂ f) V hV) then false else true) =
          if 0 < B₂ f (argmaxAbs (B₂ f) V hV) then false else true := by
      by_cases h : 0 < B₂ f (argmaxAbs (B₂ f) V hV)
      · simp [h, hpos_iff.mpr h]
      · simp [h, mt hpos_iff.mp h]
    rw [hbStar]
    have hcard' : (V.erase (argmaxAbs (B₂ f) V hV)).card = m := by
      have hm := argmaxAbs_mem (B₂ f) V hV
      have := Finset.card_erase_of_mem hm
      omega
    exact ih (V.erase (argmaxAbs (B₂ f) V hV)) hcard' _ _

variable [Fintype ι]

/-- **Algorithm 2 (`MeasureBias`, `main.tex:210-235`)**: extracts a candidate spin configuration
from a pseudo-Boolean approximation `f` using bias functional `B`. -/
@[nolint defsWithUnderscore]
noncomputable def measureBias
    (B : ((ι → Bool) → ℝ) → ι → ℝ) (f : (ι → Bool) → ℝ) : ι → Bool :=
  measureBiasAux B Finset.univ f (fun _ ↦ false)

/-- Unfolding `measureBias` into `measureBiasAux` on all coordinates `Finset.univ`. -/
theorem measureBias_eq_aux (B : ((ι → Bool) → ℝ) → ι → ℝ) (f : (ι → Bool) → ℝ) :
    measureBias B f = measureBiasAux B Finset.univ f (fun _ ↦ false) := by
  rfl

/-- **Positive-scale invariance of `MeasureBias`** (`main.tex:141`): for any positively
homogeneous bias functional `B` and any `c > 0`, `measureBias B (c • f) = measureBias B f`. -/
theorem measureBias_scale_invariant {d : ℕ} {B : ((ι → Bool) → ℝ) → ι → ℝ}
    (hB : IsPosHomogeneousBias d B) {c : ℝ} (hc : 0 < c) (f : (ι → Bool) → ℝ) :
    measureBias B (fun s ↦ c * f s) = measureBias B f :=
  measureBiasAux_scale_invariant hB hc Finset.univ.card Finset.univ rfl f (fun _ ↦ false)

/-- `MeasureBias` with `bias1` is invariant under positive rescaling (`main.tex:141`). -/
theorem measureBias_bias1_scale_invariant {c : ℝ} (hc : 0 < c) (f : (ι → Bool) → ℝ) :
    measureBias bias1 (fun s ↦ c * f s) = measureBias bias1 f :=
  measureBias_scale_invariant isPosHomogeneousBias_bias1 hc f

/-- `MeasureBias` with `bias2Norm` is invariant under positive rescaling (`main.tex:141`). -/
theorem measureBias_bias2Norm_scale_invariant {c : ℝ} (hc : 0 < c) (f : (ι → Bool) → ℝ) :
    measureBias bias2Norm (fun s ↦ c * f s) = measureBias bias2Norm f :=
  measureBias_scale_invariant isPosHomogeneousBias_bias2Norm hc f

/-- `MeasureBias` with `bias2Eucl` is invariant under positive rescaling (`main.tex:141`). -/
theorem measureBias_bias2Eucl_scale_invariant {c : ℝ} (hc : 0 < c) (f : (ι → Bool) → ℝ) :
    measureBias bias2Eucl (fun s ↦ c * f s) = measureBias bias2Eucl f :=
  measureBias_scale_invariant isPosHomogeneousBias_bias2Eucl hc f

/-- Euclidean and `L²`-normalized quadratic biases yield identical `MeasureBias` outputs. -/
theorem measureBias_bias2Eucl_eq_bias2Norm (f : (ι → Bool) → ℝ) :
    measureBias bias2Eucl f = measureBias bias2Norm f :=
  measureBiasAux_congr_scale (α := (2 : ℝ) ^ (Fintype.card ι - 1)) (by positivity)
    (fun g i ↦ bias2Eucl_eq_pow_mul_bias2Norm g i) Finset.univ.card Finset.univ rfl f
    (fun _ ↦ false)

private theorem measureBiasAux_mem_support {B : ((ι → Bool) → ℝ) → ι → ℝ}
    (hB : IsMassConsistentBias B) (f₀ : (ι → Bool) → ℝ) :
    ∀ (n : ℕ) (V : Finset ι), V.card = n → ∀ (f : (ι → Bool) → ℝ) (acc : ι → Bool),
      (∀ s, 0 ≤ f s) →
      0 < ∑ s : ι → Bool, f s →
      (∀ s, f s = f₀ (V.piecewise s acc)) →
      0 < f₀ (measureBiasAux B V f acc) := by
  intro n
  induction n with
  | zero =>
    intro V hcard f acc _ hpos hpw
    have hVempty : V = ∅ := Finset.card_eq_zero.mp hcard
    have hV : ¬ V.Nonempty := by simp [hVempty]
    rw [measureBiasAux]
    simp only [hV, dite_false]
    have hconst : ∀ s : ι → Bool, f s = f₀ acc := by
      intro s
      rw [hpw s, hVempty]
      simp
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hpos
    have hcard_pos : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_bool]
      positivity
    exact (mul_pos_iff_of_pos_left hcard_pos).mp hpos
  | succ m ih =>
    intro V hcard f acc hnn hpos hpw
    have hV : V.Nonempty := Finset.card_pos.mp (by omega)
    rw [measureBiasAux]
    simp only [hV, dite_true]
    let iStar := argmaxAbs (B f) V hV
    let bStar : Bool := if 0 < B f iStar then false else true
    have hi_mem : iStar ∈ V := argmaxAbs_mem (B f) V hV
    have hnn' : ∀ s, 0 ≤ condBit f iStar bStar s := condBit_nonneg hnn iStar bStar
    have hpos' : 0 < ∑ s : ι → Bool, condBit f iStar bStar s := by
      rw [sum_condBit_eq_two_mul_sum_filter]
      have hmc := (isMassConsistentBias_iff.mp hB) f hnn hpos iStar
      have hslice_pos :
          0 < ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s iStar = bStar), f s := by
        dsimp only [bStar]
        by_cases hgt : 0 < B f iStar
        · simp only [hgt, ite_true]
          exact hmc.1 hgt
        · simp only [hgt, ite_false]
          exact hmc.2 (not_lt.mp hgt)
      linarith
    have hpw' : ∀ s, condBit f iStar bStar s =
        f₀ ((V.erase iStar).piecewise s (Function.update acc iStar bStar)) := by
      intro s
      rw [condBit_apply, hpw (Function.update s iStar bStar)]
      congr 1
      funext j
      by_cases hji : j = iStar
      · subst hji
        simp [Finset.piecewise, hi_mem]
      · simp [Finset.piecewise, hji]
    have hcard' : (V.erase iStar).card = m := by
      have := Finset.card_erase_of_mem hi_mem
      omega
    exact ih (V.erase iStar) hcard' (condBit f iStar bStar)
      (Function.update acc iStar bStar) hnn' hpos' hpw'

/-- **Support recovery of `MeasureBias`**: for any mass-consistent bias functional `B` and any
nonnegative function `f₀` with positive total mass, `measureBias B f₀` lies in the positive
support of `f₀`. -/
theorem measureBias_mem_support_of_nonneg {B : ((ι → Bool) → ℝ) → ι → ℝ}
    (hB : IsMassConsistentBias B) {f₀ : (ι → Bool) → ℝ}
    (hnn : ∀ s, 0 ≤ f₀ s) (hpos : 0 < ∑ s : ι → Bool, f₀ s) :
    0 < f₀ (measureBias B f₀) := by
  refine measureBiasAux_mem_support hB f₀ Finset.univ.card Finset.univ rfl f₀ (fun _ ↦ false)
    hnn hpos fun s ↦ ?_
  congr 1
  funext j
  simp [Finset.piecewise]

/-- **Exact oracle recovery by `MeasureBias`** (`main.tex:129, 234`): on the exact oracle `ω`
of any satisfiable proper `k`-CNF formula `φ`, `MeasureBias` with any mass-consistent bias `B`
(in particular `bias1`, `bias2Norm`, or `bias2Eucl`) returns an exact satisfying assignment. -/
theorem measureBias_oracle_satisfies {k : ℕ} {φ : CNF ι} (hφ : IsProperKCNF k φ)
    (hsat : φ.Satisfiable) {B : ((ι → Bool) → ℝ) → ι → ℝ} (hB : IsMassConsistentBias B) :
    oracleFn k φ (measureBias B (oracleFn k φ)) = 1 ∧
      φ.eval (truthOfSpin (measureBias B (oracleFn k φ))) = true := by
  have hpos : 0 < ∑ s : ι → Bool, oracleFn k φ s :=
    (sum_oracleFn_pos_iff_satisfiable hφ).mpr hsat
  have hgt : 0 < oracleFn k φ (measureBias B (oracleFn k φ)) :=
    measureBias_mem_support_of_nonneg hB (oracleFn_nonneg hφ) hpos
  have heval : φ.eval (truthOfSpin (measureBias B (oracleFn k φ))) = true := by
    by_contra hne
    have h0 : oracleFn k φ (measureBias B (oracleFn k φ)) = 0 :=
      (oracleFn_eq_zero_iff hφ _).mpr (Bool.eq_false_iff.mpr hne)
    linarith
  exact ⟨(oracleFn_eq_one_iff hφ _).mpr heval, heval⟩

/-- **Discrepancy witness for Algorithm 2 (`main.tex:219` vs `main.tex:234`)**:
for `f(s) = -χ_{0}(s) - (1/4) χ_{1}(s)` on `Fin 2`, we have `f̂({0}) = -1` and `f̂({1}) = -1/4`.
Maximizing `|f̂({i})|` (as specified in the prose at `main.tex:234`) selects the stronger bias
coordinate `0`, whereas maximizing raw `f̂({i})` without absolute value (as printed in Algorithm 2
at `main.tex:219`) selects the weaker coordinate `1`. -/
theorem measureBias_pseudocode_max_without_abs_discrepancy :
    let f : (Fin 2 → Bool) → ℝ := fun s ↦ -chi ℝ ({0} : Finset (Fin 2)) s -
      (1 / 4 : ℝ) * chi ℝ ({1} : Finset (Fin 2)) s
    fourierCoeff f {0} = -1 ∧
      fourierCoeff f {1} = -1 / 4 ∧
      argmaxAbs (fun i : Fin 2 ↦ fourierCoeff f {i}) Finset.univ Finset.univ_nonempty = 0 ∧
      argmaxScore (fun i : Fin 2 ↦ fourierCoeff f {i}) Finset.univ Finset.univ_nonempty = 1 := by
  intro f
  have hf_rew : f = fun s ↦ ((-1 : ℝ) * chi ℝ ({0} : Finset (Fin 2)) s) -
      ((1 / 4 : ℝ) * chi ℝ ({1} : Finset (Fin 2)) s) := by
    funext s
    dsimp only [f]
    ring
  have hc0 : fourierCoeff f {0} = -1 := by
    rw [hf_rew, fourierCoeff_sub, fourierCoeff_const_mul, fourierCoeff_const_mul,
      fourierCoeff_chi, fourierCoeff_chi]
    have hne : ({1} : Finset (Fin 2)) ≠ {0} := by decide
    simp [hne]
  have hc1 : fourierCoeff f {1} = -1 / 4 := by
    rw [hf_rew, fourierCoeff_sub, fourierCoeff_const_mul, fourierCoeff_const_mul,
      fourierCoeff_chi, fourierCoeff_chi]
    have hne : ({0} : Finset (Fin 2)) ≠ {1} := by decide
    simp [hne]
    norm_num
  have habs :
      argmaxAbs (fun i : Fin 2 ↦ fourierCoeff f {i}) Finset.univ Finset.univ_nonempty = 0 := by
    have hle := abs_le_argmaxAbs (fun i : Fin 2 ↦ fourierCoeff f {i}) Finset.univ
      Finset.univ_nonempty (Finset.mem_univ 0)
    generalize hj : argmaxAbs (fun i : Fin 2 ↦ fourierCoeff f {i}) Finset.univ
      Finset.univ_nonempty = j at hle ⊢
    fin_cases j
    · rfl
    · change |fourierCoeff f {0}| ≤ |fourierCoeff f {1}| at hle
      rw [hc0, hc1] at hle
      norm_num at hle
  have hraw :
      argmaxScore (fun i : Fin 2 ↦ fourierCoeff f {i}) Finset.univ Finset.univ_nonempty = 1 := by
    have hle := le_argmaxScore (fun i : Fin 2 ↦ fourierCoeff f {i}) Finset.univ
      Finset.univ_nonempty (Finset.mem_univ 1)
    generalize hj : argmaxScore (fun i : Fin 2 ↦ fourierCoeff f {i}) Finset.univ
      Finset.univ_nonempty = j at hle ⊢
    fin_cases j
    · change fourierCoeff f {1} ≤ fourierCoeff f {0} at hle
      rw [hc0, hc1] at hle
      norm_num at hle
    · rfl
  exact ⟨hc0, hc1, habs, hraw⟩

end MeasureBias

/-! ### Algorithm 3: `ClauseNeighbors` -/

section ClauseNeighbors

variable {ι : Type*}

/-- Set `S = {m ∈ [M] | k_m(s) = 1}` of clause indices falsified by `truthOfSpin s`
(`main.tex:237, 246`). -/
@[nolint defsWithUnderscore]
def unsatClauses (φ : CNF ι) (s : ι → Bool) : Finset (Fin φ.length) :=
  Finset.univ.filter fun m ↦ (φ.get m).eval (truthOfSpin s) = false

/-- Membership in `unsatClauses φ s`. -/
@[simp] theorem mem_unsatClauses_iff {φ : CNF ι} {s : ι → Bool} {m : Fin φ.length} :
    m ∈ unsatClauses φ s ↔ (φ.get m).eval (truthOfSpin s) = false := by
  simp [unsatClauses]

/-- `unsatClauses φ s` is empty if and only if `truthOfSpin s` satisfies `φ`. -/
theorem unsatClauses_eq_empty_iff {φ : CNF ι} {s : ι → Bool} :
    unsatClauses φ s = ∅ ↔ φ.eval (truthOfSpin s) = true := by
  rw [Finset.eq_empty_iff_forall_notMem, CNF.eval_eq_true_iff]
  constructor
  · intro h c hc
    obtain ⟨m, rfl⟩ := List.mem_iff_get.mp hc
    have hnm := h m
    rw [mem_unsatClauses_iff] at hnm
    cases hb : (φ.get m).eval (truthOfSpin s)
    · exact absurd hb hnm
    · rfl
  · intro h m hm
    rw [mem_unsatClauses_iff] at hm
    have hsat := h (φ.get m) (List.get_mem φ m)
    rw [hsat] at hm
    cases hm

/-- For a proper `k`-CNF formula, `m ∈ unsatClauses φ s ↔ k_m(s) = 1` (`main.tex:246`). -/
theorem mem_unsatClauses_iff_clauseIndicator_eq_one [Fintype ι] [DecidableEq ι]
    {k : ℕ} {φ : CNF ι} (hφ : IsProperKCNF k φ) (s : ι → Bool) (m : Fin φ.length) :
    m ∈ unsatClauses φ s ↔ clauseIndicator k (φ.get m) s = 1 := by
  rw [mem_unsatClauses_iff, clauseIndicator_eq_one_iff (hφ.get m) s]

/-- **Algorithm 3 (`ClauseNeighbors`, `main.tex:239-257`)**:
collects the falsified clauses `S = unsatClauses φ s` together with all clauses falsified after
individually flipping each variable appearing in any clause of `S`. -/
@[nolint defsWithUnderscore]
def clauseNeighbors [DecidableEq ι] (φ : CNF ι) (s : ι → Bool) : Finset (Fin φ.length) :=
  unsatClauses φ s ∪
    (unsatClauses φ s).biUnion fun m ↦
      (clauseVars (φ.get m)).biUnion fun v ↦ unsatClauses φ (flipOn {v} s)

/-- `unsatClauses φ s` is always contained in `clauseNeighbors φ s`. -/
theorem unsatClauses_subset_clauseNeighbors [DecidableEq ι] (φ : CNF ι) (s : ι → Bool) :
    unsatClauses φ s ⊆ clauseNeighbors φ s :=
  Finset.subset_union_left

/-- Membership characterization of `clauseNeighbors φ s` (`main.tex:246-255`). -/
theorem mem_clauseNeighbors_iff [DecidableEq ι] {φ : CNF ι} {s : ι → Bool} {m : Fin φ.length} :
    m ∈ clauseNeighbors φ s ↔
      m ∈ unsatClauses φ s ∨
        ∃ m' ∈ unsatClauses φ s, ∃ v ∈ clauseVars (φ.get m'),
          m ∈ unsatClauses φ (flipOn {v} s) := by
  simp [clauseNeighbors]

/-- `clauseNeighbors φ s` is empty if and only if `truthOfSpin s` satisfies `φ`. -/
theorem clauseNeighbors_eq_empty_iff [DecidableEq ι] {φ : CNF ι} {s : ι → Bool} :
    clauseNeighbors φ s = ∅ ↔ φ.eval (truthOfSpin s) = true := by
  constructor
  · intro h
    have hsub := unsatClauses_subset_clauseNeighbors φ s
    rw [h, Finset.subset_empty] at hsub
    exact unsatClauses_eq_empty_iff.mp hsub
  · intro hsat
    have hempty : unsatClauses φ s = ∅ := unsatClauses_eq_empty_iff.mpr hsat
    simp [clauseNeighbors, hempty]

end ClauseNeighbors

/-! ### Algorithm 1: `AmplificationSAT` -/

section AmplificationSAT

variable {ι : Type*} [DecidableEq ι]

/-- Pair-refinement rule of Algorithm 1 (`main.tex:179-186`): adds all pairs `U × U` from
`U = clauseNeighbors φ s`; if all such pairs are already present, adds all pairs `(p, j)` for
the fallback clause index `p` (modeling random clause selection `main.tex:181-182`). -/
@[nolint defsWithUnderscore]
def refinePairs (φ : CNF ι) (pairs : Finset (Fin φ.length × Fin φ.length))
    (s : ι → Bool) (fallbackClause : Option (Fin φ.length)) :
    Finset (Fin φ.length × Fin φ.length) :=
  let U := clauseNeighbors φ s
  let newFromU := U ×ˢ U
  if newFromU ⊆ pairs then
    match fallbackClause with
    | some p => pairs ∪ Finset.univ.image fun j : Fin φ.length ↦ (p, j)
    | none => pairs
  else
    pairs ∪ newFromU

/-- Pair refinement is monotone: `pairs ⊆ refinePairs φ pairs s fallbackClause`. -/
theorem subset_refinePairs (φ : CNF ι) (pairs : Finset (Fin φ.length × Fin φ.length))
    (s : ι → Bool) (fallbackClause : Option (Fin φ.length)) :
    pairs ⊆ refinePairs φ pairs s fallbackClause := by
  unfold refinePairs
  dsimp only
  split_ifs
  · cases fallbackClause with
    | none => exact Finset.Subset.rfl
    | some p => exact Finset.subset_union_left
  · exact Finset.subset_union_left

variable [Fintype ι]

/-- Orthogonal-projection approximation at a given pair set `pairs` (`main.tex:175, 187`). -/
@[nolint defsWithUnderscore]
noncomputable def amplificationSATApprox (k : ℕ) (φ : CNF ι)
    (pairs : Finset (Fin φ.length × Fin φ.length)) (target : (ι → Bool) → ℝ) :
    (ι → Bool) → ℝ :=
  colProj (pairOrderCols k φ pairs) target

/-- **Monotone error reduction and overlap growth across AmplificationSAT refinements**
(`main.tex:162, 186-188`). -/
theorem amplificationSAT_step_error_antitone (k : ℕ) (φ : CNF ι)
    (pairs : Finset (Fin φ.length × Fin φ.length)) (s : ι → Bool)
    (fallbackClause : Option (Fin φ.length)) (target : (ι → Bool) → ℝ) :
    let pairs' := refinePairs φ pairs s fallbackClause
    ‖WithLp.toLp 2 target - WithLp.toLp 2 (amplificationSATApprox k φ pairs' target)‖ ≤
        ‖WithLp.toLp 2 target - WithLp.toLp 2 (amplificationSATApprox k φ pairs target)‖ ∧
      ⟪WithLp.toLp 2 (amplificationSATApprox k φ pairs target), WithLp.toLp 2 target⟫ ≤
        ⟪WithLp.toLp 2 (amplificationSATApprox k φ pairs' target), WithLp.toLp 2 target⟫ := by
  intro pairs'
  exact colProj_error_antitone
    (colSubspace_pairOrderCols_mono k φ (subset_refinePairs φ pairs s fallbackClause)) target

variable [LinearOrder ι]

/-- Main refinement loop of **Algorithm 1 (`AmplificationSAT`, `main.tex:178-193`)** bounded by
`remRounds` refinement steps, tracking both `candStar` (`s_*`, governing loop termination and
`ClauseNeighbors`) and `candFinal` (`s_final = LocalSearch(s_*)`, returned on timeout). -/
@[nolint defsWithUnderscore]
noncomputable def amplificationSATLoop (k : ℕ) (φ : CNF ι)
    (B : ((ι → Bool) → ℝ) → ι → ℝ) (target : (ι → Bool) → ℝ)
    (fallback : ℕ → Option (Fin φ.length)) (localSearch : (ι → Bool) → (ι → Bool)) :
    ℕ → ℕ → Finset (Fin φ.length × Fin φ.length) → (ι → Bool) → (ι → Bool) →
      SolverResult ι
  | 0, _, _, candStar, candFinal =>
    if φ.eval (truthOfSpin candStar) then SolverResult.sat candStar
    else if φ.eval (truthOfSpin candFinal) then SolverResult.sat candFinal
    else SolverResult.timeout candFinal
  | rem + 1, round, pairs, candStar, candFinal =>
    if φ.eval (truthOfSpin candStar) then
      SolverResult.sat candStar
    else if φ.eval (truthOfSpin candFinal) then
      SolverResult.sat candFinal
    else
      let pairs' := refinePairs φ pairs candStar (fallback round)
      let approx' := amplificationSATApprox k φ pairs' target
      let candStar' := measureBias B approx'
      let candFinal' := localSearch candStar'
      if φ.eval (truthOfSpin candFinal') then
        SolverResult.sat candFinal'
      else
        amplificationSATLoop k φ B target fallback localSearch rem (round + 1)
          pairs' candStar' candFinal'

/-- **Algorithm 1 (`AmplificationSAT Solver`, `main.tex:166-195`)**: computes the initial
first-order approximation, calls `MeasureBias`, and iteratively refines with second-order
clause indicator pairs and local search up to `maxRounds`. -/
@[nolint defsWithUnderscore]
noncomputable def amplificationSAT (k : ℕ) (φ : CNF ι)
    (B : ((ι → Bool) → ℝ) → ι → ℝ) (target : (ι → Bool) → ℝ)
    (fallback : ℕ → Option (Fin φ.length)) (localSearch : (ι → Bool) → (ι → Bool))
    (maxRounds : ℕ) : SolverResult ι :=
  let initApprox := amplificationSATApprox k φ ∅ target
  let initCand := measureBias B initApprox
  amplificationSATLoop k φ B target fallback localSearch maxRounds 1 ∅ initCand initCand

private theorem amplificationSATLoop_sound (k : ℕ) (φ : CNF ι)
    (B : ((ι → Bool) → ℝ) → ι → ℝ) (target : (ι → Bool) → ℝ)
    (fallback : ℕ → Option (Fin φ.length)) (localSearch : (ι → Bool) → (ι → Bool)) :
    ∀ (rem round : ℕ) (pairs : Finset (Fin φ.length × Fin φ.length))
      (candStar candFinal s : ι → Bool),
      amplificationSATLoop k φ B target fallback localSearch rem round pairs candStar
          candFinal = SolverResult.sat s →
        φ.eval (truthOfSpin s) = true := by
  intro rem
  induction rem with
  | zero =>
    intro round pairs candStar candFinal s hres
    unfold amplificationSATLoop at hres
    by_cases hsat : φ.eval (truthOfSpin candStar) = true
    · simp only [hsat, ite_true] at hres
      cases hres
      exact hsat
    · simp only [hsat, Bool.false_eq_true, ite_false] at hres
      by_cases hfin : φ.eval (truthOfSpin candFinal) = true
      · simp only [hfin, ite_true] at hres
        cases hres
        exact hfin
      · simp only [hfin, Bool.false_eq_true, ite_false] at hres
        cases hres
  | succ rem ih =>
    intro round pairs candStar candFinal s hres
    unfold amplificationSATLoop at hres
    dsimp only at hres
    by_cases hsat : φ.eval (truthOfSpin candStar) = true
    · simp only [hsat, ite_true] at hres
      cases hres
      exact hsat
    · simp only [hsat, Bool.false_eq_true, ite_false] at hres
      by_cases hfin : φ.eval (truthOfSpin candFinal) = true
      · simp only [hfin, ite_true] at hres
        cases hres
        exact hfin
      · simp only [hfin, Bool.false_eq_true, ite_false] at hres
        by_cases hfinal' :
            φ.eval (truthOfSpin (localSearch (measureBias B
              (amplificationSATApprox k φ (refinePairs φ pairs candStar (fallback round))
                target)))) = true
        · simp only [hfinal', ite_true] at hres
          cases hres
          exact hfinal'
        · simp only [hfinal', Bool.false_eq_true, ite_false] at hres
          exact ih (round + 1) _ _ _ s hres

/-- **Soundness of `AmplificationSAT`** (`main.tex:141, 282`): whenever `amplificationSAT`
returns `SolverResult.sat s`, `truthOfSpin s` genuinely satisfies `φ` (and hence `φ` is
satisfiable). -/
theorem amplificationSAT_sound (k : ℕ) (φ : CNF ι)
    (B : ((ι → Bool) → ℝ) → ι → ℝ) (target : (ι → Bool) → ℝ)
    (fallback : ℕ → Option (Fin φ.length)) (localSearch : (ι → Bool) → (ι → Bool))
    (maxRounds : ℕ) {s : ι → Bool}
    (hres : amplificationSAT k φ B target fallback localSearch maxRounds = SolverResult.sat s) :
    φ.eval (truthOfSpin s) = true ∧ φ.Satisfiable := by
  have heval := amplificationSATLoop_sound k φ B target fallback localSearch
    maxRounds 1 ∅ _ _ s hres
  exact ⟨heval, ⟨truthOfSpin s, heval⟩⟩

/-- **Timeout termination on unsatisfiable formulas** (`main.tex:141, 282`): for any
unsatisfiable formula `φ`, `amplificationSAT` never returns `sat` and terminates with
`SolverResult.timeout`. -/
theorem amplificationSAT_unsat_timeout (k : ℕ) (φ : CNF ι)
    (B : ((ι → Bool) → ℝ) → ι → ℝ) (target : (ι → Bool) → ℝ)
    (fallback : ℕ → Option (Fin φ.length)) (localSearch : (ι → Bool) → (ι → Bool))
    (maxRounds : ℕ) (hunsat : ¬ φ.Satisfiable) :
    ∃ s : ι → Bool,
      amplificationSAT k φ B target fallback localSearch maxRounds = SolverResult.timeout s := by
  cases hres : amplificationSAT k φ B target fallback localSearch maxRounds with
  | sat s =>
    exfalso
    exact hunsat (amplificationSAT_sound k φ B target fallback localSearch maxRounds hres).2
  | timeout s =>
    exact ⟨s, rfl⟩

/-- **Timeout return candidate matches `s_final`** (`main.tex:191-193`): when the 1-round
refinement budget expires without finding a satisfying assignment, `amplificationSAT` returns
`SolverResult.timeout (localSearch candStar')` (the local-search candidate `s_final`). -/
theorem amplificationSAT_timeout_one_round_eq_localSearch (k : ℕ) (φ : CNF ι)
    (B : ((ι → Bool) → ℝ) → ι → ℝ) (target : (ι → Bool) → ℝ)
    (fallback : ℕ → Option (Fin φ.length)) (localSearch : (ι → Bool) → (ι → Bool))
    (hinit : φ.eval (truthOfSpin (measureBias B (amplificationSATApprox k φ ∅ target))) = false)
    (hstar : φ.eval (truthOfSpin (measureBias B (amplificationSATApprox k φ
      (refinePairs φ ∅ (measureBias B (amplificationSATApprox k φ ∅ target)) (fallback 1))
      target))) = false)
    (hfinal : φ.eval (truthOfSpin (localSearch (measureBias B (amplificationSATApprox k φ
      (refinePairs φ ∅ (measureBias B (amplificationSATApprox k φ ∅ target)) (fallback 1))
      target)))) = false) :
    amplificationSAT k φ B target fallback localSearch 1 =
      SolverResult.timeout (localSearch (measureBias B (amplificationSATApprox k φ
        (refinePairs φ ∅ (measureBias B (amplificationSATApprox k φ ∅ target)) (fallback 1))
        target))) := by
  unfold amplificationSAT
  dsimp only
  rw [amplificationSATLoop]
  simp only [hinit, Bool.false_eq_true, ite_false]
  rw [amplificationSATLoop]
  simp [hstar, hfinal]

private theorem amplificationSATLoop_smul (k : ℕ) (φ : CNF ι)
    {d : ℕ} {B : ((ι → Bool) → ℝ) → ι → ℝ} (hB : IsPosHomogeneousBias d B)
    {c : ℝ} (hc : 0 < c) (target : (ι → Bool) → ℝ)
    (fallback : ℕ → Option (Fin φ.length)) (localSearch : (ι → Bool) → (ι → Bool)) :
    ∀ (rem round : ℕ) (pairs : Finset (Fin φ.length × Fin φ.length))
      (candStar candFinal : ι → Bool),
      amplificationSATLoop k φ B (c • target) fallback localSearch rem round pairs candStar
          candFinal =
        amplificationSATLoop k φ B target fallback localSearch rem round pairs candStar
          candFinal := by
  intro rem
  induction rem with
  | zero =>
    intro round pairs candStar candFinal
    rfl
  | succ rem ih =>
    intro round pairs candStar candFinal
    unfold amplificationSATLoop
    dsimp only
    by_cases hsat : φ.eval (truthOfSpin candStar) = true
    · simp only [hsat, ite_true]
    · simp only [hsat, Bool.false_eq_true, ite_false]
      by_cases hfin : φ.eval (truthOfSpin candFinal) = true
      · simp only [hfin, ite_true]
      · simp only [hfin, Bool.false_eq_true, ite_false]
        have happrox :
            amplificationSATApprox k φ (refinePairs φ pairs candStar (fallback round))
                (c • target) =
              fun s ↦ c * amplificationSATApprox k φ
                (refinePairs φ pairs candStar (fallback round)) target s := by
          unfold amplificationSATApprox
          rw [colProj_smul]
          rfl
        have hcand :
            measureBias B (amplificationSATApprox k φ
              (refinePairs φ pairs candStar (fallback round)) (c • target)) =
            measureBias B (amplificationSATApprox k φ
              (refinePairs φ pairs candStar (fallback round)) target) := by
          rw [happrox]
          exact measureBias_scale_invariant hB hc _
        rw [hcand]
        by_cases hfinal' :
            φ.eval (truthOfSpin (localSearch (measureBias B
              (amplificationSATApprox k φ (refinePairs φ pairs candStar (fallback round))
                target)))) = true
        · simp only [hfinal', ite_true]
        · simp only [hfinal', Bool.false_eq_true, ite_false]
          exact ih (round + 1) _ _ _

/-- **Exact solver-trajectory invariance between `oraclePMF` and `oracleFn`**
(`main.tex:141, 150-152`): for any satisfiable proper `k`-CNF formula `φ` and positively
homogeneous bias `B` (such as `bias1`, `bias2Norm`, or `bias2Eucl`), running `AmplificationSAT`
with the normalized distribution `oraclePMF k φ` (whose inner products `Aᵀ ω_pmf = e₀` are
precomputed without knowing `ω`) yields the exact same result as running with `oracleFn k φ`. -/
theorem amplificationSAT_oraclePMF_eq_oracleFn {k : ℕ} {φ : CNF ι}
    (hφ : IsProperKCNF k φ) (hsat : φ.Satisfiable)
    {d : ℕ} {B : ((ι → Bool) → ℝ) → ι → ℝ} (hB : IsPosHomogeneousBias d B)
    (fallback : ℕ → Option (Fin φ.length)) (localSearch : (ι → Bool) → (ι → Bool))
    (maxRounds : ℕ) :
    amplificationSAT k φ B (oraclePMF k φ) fallback localSearch maxRounds =
      amplificationSAT k φ B (oracleFn k φ) fallback localSearch maxRounds := by
  have hpos : (0 : ℝ) < ((solutionSet φ).card : ℝ) := by
    rw [← sum_oracleFn_eq_card_solutionSet hφ]
    exact (sum_oracleFn_pos_iff_satisfiable hφ).mpr hsat
  have hinv_pos : (0 : ℝ) < ((solutionSet φ).card : ℝ)⁻¹ := inv_pos.mpr hpos
  have hpmf : oraclePMF k φ = (((solutionSet φ).card : ℝ)⁻¹) • oracleFn k φ := by
    funext s
    rw [oraclePMF_apply, sum_oracleFn_eq_card_solutionSet hφ, Pi.smul_apply, smul_eq_mul,
      div_eq_inv_mul]
  unfold amplificationSAT
  dsimp only
  rw [hpmf]
  have hinit :
      measureBias B (amplificationSATApprox k φ ∅
          ((((solutionSet φ).card : ℝ)⁻¹) • oracleFn k φ)) =
        measureBias B (amplificationSATApprox k φ ∅ (oracleFn k φ)) := by
    have hsm : amplificationSATApprox k φ ∅ ((((solutionSet φ).card : ℝ)⁻¹) • oracleFn k φ) =
        fun s ↦ ((solutionSet φ).card : ℝ)⁻¹ * amplificationSATApprox k φ ∅ (oracleFn k φ) s := by
      unfold amplificationSATApprox
      rw [colProj_smul]
      rfl
    rw [hsm]
    exact measureBias_scale_invariant hB hinv_pos _
  rw [hinit]
  exact amplificationSATLoop_smul k φ hB hinv_pos (oracleFn k φ) fallback localSearch
    maxRounds 1 ∅ _ _

/-- **Unconditional non-degenerate 3-SAT end-to-end witness**:
for the 4-variable, 2-clause proper 3-CNF formula `(x₀ ∨ x₁ ∨ x₂) ∧ (¬x₀ ∨ x₁ ∨ x₃)`,
`MeasureBias` with both `bias1` and `bias2Norm` recovers an exact satisfying assignment from
`oracleFn`, `ClauseNeighbors` is nonempty on a falsifying assignment and empty on a satisfying
assignment, and `AmplificationSAT` with `oraclePMF` matches `oracleFn`. -/
theorem nonvacuity_amplificationSAT_threeSAT :
    let φ : CNF (Fin 4) :=
      [[(0, true), (1, true), (2, true)], [(0, false), (1, true), (3, true)]]
    IsProperKCNF 3 φ ∧ φ.Satisfiable ∧
      φ.eval (truthOfSpin (measureBias bias1 (oracleFn 3 φ))) = true ∧
      φ.eval (truthOfSpin (measureBias bias2Norm (oracleFn 3 φ))) = true ∧
      (clauseNeighbors φ ![true, true, true, false]).Nonempty ∧
      clauseNeighbors φ (fun _ ↦ false) = ∅ ∧
      amplificationSAT 3 φ bias1 (oraclePMF 3 φ) (fun _ ↦ none) id 2 =
        amplificationSAT 3 φ bias1 (oracleFn 3 φ) (fun _ ↦ none) id 2 := by
  intro φ
  obtain ⟨hφ, hsat, _, _, _⟩ := nonvacuity_threeSAT_firstOrder
  have h1 := (measureBias_oracle_satisfies hφ hsat isMassConsistentBias_bias1).2
  have h2 := (measureBias_oracle_satisfies hφ hsat isMassConsistentBias_bias2Norm).2
  have hcn_ne : (clauseNeighbors φ ![true, true, true, false]).Nonempty := by
    refine ⟨⟨0, by decide⟩, unsatClauses_subset_clauseNeighbors φ _ ?_⟩
    rw [mem_unsatClauses_iff]
    simp [φ, Clause.eval, Literal.eval, truthOfSpin_apply]
  have hcn_empty : clauseNeighbors φ (fun _ ↦ false) = ∅ :=
    clauseNeighbors_eq_empty_iff.mpr
      (by simp [φ, CNF.eval, Clause.eval, Literal.eval, truthOfSpin_apply])
  have htraj := amplificationSAT_oraclePMF_eq_oracleFn hφ hsat isPosHomogeneousBias_bias1
    (fun _ ↦ none) id 2
  exact ⟨hφ, hsat, h1, h2, hcn_ne, hcn_empty, htraj⟩

end AmplificationSAT

end Papers.arxiv_2212_04016
