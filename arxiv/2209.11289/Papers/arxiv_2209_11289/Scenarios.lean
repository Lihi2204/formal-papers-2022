module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac E. Weintraub, Alexander Von Moll,
   Eloy Garcia, David W. Casbeer, Meir Pachter, "Surveillance of a Faster Fixed-Course Target",
   arXiv:2209.11289, https://arxiv.org/abs/2209.11289. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_11289.CompleteSolution

/-!
# Benchmark Scenarios A, B, and C and Statement Discrepancy Witnesses

This module formalizes Section VI (`Scenarios`) of `arXiv:2209.11289v1`, verifying all three
concrete benchmark initial conditions from Table I and providing compiling counterexamples for the
three statement discrepancies in Sections IV-B.3 and V:

- **Scenario A (No Observation, `ℬ₁`)**: `scenarioA_no_observation` establishes for
  `x₀ = (8, 4, 0)`, `α = 3 / 5`, `R = 2` that the decision line `y = (4 / 3) x` does not intersect
  the observation circle, `scenarioAState ∈ regionB1`, `optimalObservationTime = 0`, and every
  admissible trajectory remains strictly inside `surveillanceEscapeSet` for all `t ∈ [0, t_f]`.
- **Scenario B (Limited Observation, `ℬ₂`) and statement discrepancy witnesses**:
  `scenarioB_limited_observation` establishes for `x₀ = (5, 2, 0)`, `α = 4 / 5`, `R = 2` that
  `decisionLineSlope = 3 / 4`, `scenarioBState ∈ regionB2`, the leftmost chord intersection is
  `I = ((4 / 25)(26 - √51), (3 / 25)(26 - √51))`, and `0 < t_obs < t̄_obs`. Together with
  `scenarioB_thm1_denominator_discrepancy` and `scenarioB_thm2_arctan_discrepancy`, Scenario B
  concretely witnesses both the `1 - α²` denominator factor in `t_obs` and the
  quadrant-preserving two-argument bearing in `λ_{TO,2}`.
- **Scenario C (Maximum Observation, `ℬ₃`) and constant-heading discrepancy witness**:
  `scenarioC_constant_heading_counterexample` and `scenarioC_maximum_observation` verify empty
  decision-line/circle intersection, `scenarioCState ∈ regionB3`, exact maximum observation
  duration `t̄_obs = 40 / 3`, boundary constant-heading attainment at
  `{case3HeadingLo, case3HeadingHi}`, and all-time escape of the unswitched midpoint heading
  `scenarioCMidHeading`.

## Main declarations

- `Papers.arxiv_2209_11289.scenarioAState`, `Papers.arxiv_2209_11289.scenarioAAlpha`,
  `Papers.arxiv_2209_11289.scenarioARadius`,
  `Papers.arxiv_2209_11289.scenarioA_no_observation`: Scenario A (`ℬ₁`) parameters and formal
  verification.
- `Papers.arxiv_2209_11289.scenarioBState`, `Papers.arxiv_2209_11289.scenarioBAlpha`,
  `Papers.arxiv_2209_11289.scenarioBRadius`,
  `Papers.arxiv_2209_11289.scenarioB_limited_observation`,
  `Papers.arxiv_2209_11289.scenarioB_thm1_denominator_discrepancy`,
  `Papers.arxiv_2209_11289.scenarioB_thm2_arctan_discrepancy`: Scenario B (`ℬ₂`) parameters,
  closed-form verification, and statement discrepancy witnesses.
- `Papers.arxiv_2209_11289.scenarioCState`, `Papers.arxiv_2209_11289.scenarioCAlpha`,
  `Papers.arxiv_2209_11289.scenarioCRadius`, `Papers.arxiv_2209_11289.scenarioCMidHeading`,
  `Papers.arxiv_2209_11289.scenarioC_constant_heading_counterexample`,
  `Papers.arxiv_2209_11289.scenarioC_maximum_observation`: Scenario C (`ℬ₃`) parameters,
  unswitched interior-heading counterexample, and complete verification theorem.

## Source correspondence

Compiled TeX in `main.tex` (`arXiv:2209.11289v1`):
- `\label{sec:Examples}`, `\label{fig:exampleA}`:
  `scenarioAState`, `scenarioAAlpha`, `scenarioARadius`, `scenarioA_no_observation`.
- `\label{ex:B}`, `\label{tab:exampleB}`:
  `scenarioBState`, `scenarioBAlpha`, `scenarioBRadius`, `scenarioB_limited_observation`,
  `scenarioB_thm1_denominator_discrepancy`, `scenarioB_thm2_arctan_discrepancy`.
- `\label{ex:C}`, `\label{tab:exampleC}`:
  `scenarioCState`, `scenarioCAlpha`, `scenarioCRadius`, `scenarioCMidHeading`,
  `scenarioC_constant_heading_counterexample`, `scenarioC_maximum_observation`.

## Formalization Notes

All three statement discrepancies in `arXiv:2209.11289v1` are witnessed on Scenarios B and C here
and documented in `README.md#formalization-notes`:
1. **Case 2 observation-time denominator in `\label{eq:solution_phase1}`**: Theorem 1 writes
   `(2R / (1 - α))(α + (y_O - y_I) / R)`, whereas Lemma 11 and
   Scenario B in Table II (`t_obs = 7.4276`) use `2R / (1 - α²)`.
   `scenarioB_thm1_denominator_discrepancy` proves the `1 - α` expression strictly exceeds
   `optimalObservationTime` (and is unachievable) in Scenario B.
2. **Two-argument quadrant bearing in `\label{thm:solution_phase2}`**: Theorem 2 writes
   `λ_{TO,2} = tan⁻¹((x_O - x_I) / (y_O - y_I))`. In Scenario B (`y_O = 2 < 2.26303 = y_I`),
   single-argument `Real.arctan` returns a negative angle in `(-π / 2, 0)` corresponding to the
   opposite point on the circle (`ψ_{O,2} ≈ 78.88°` instead of Table II's `104.4560°`).
   `scenarioB_thm2_arctan_discrepancy` proves that substituting single-argument `Real.arctan`
   produces a distinct heading that exits the observation disk before `t_f`.
3. **Case 3 interior headings in `\label{lma:heading_phase1_case3}` and
   `\label{lma:approachTime3}`**: single unswitched constant-heading Phase-I motion is optimal
   only at the two endpoints `{case3HeadingLo, case3HeadingHi}`.
   `scenarioC_constant_heading_counterexample` proves that in Scenario C (`x₀ = (3, 6, 0)`,
   `α = 7 / 10`, `R = 2`), the unswitched midpoint heading `scenarioCMidHeading` misses the
   observation disk at every time `t : ℝ`.
-/

public section

namespace Papers.arxiv_2209_11289

open EuclideanGeometry MeasureTheory Set
open scoped Real EuclideanSpace

/-! ### Section VI-A: Scenario A — No Observation (`ℬ₁`) -/

/-- Scenario A initial state `x₀ = [8, 4, 0]ᵀ` from Table I of `arXiv:2209.11289v1`. -/
noncomputable def scenarioAState : EuclideanSpace ℝ (Fin 3) := spaceState 8 4 0

/-- Definitional formula for `scenarioAState`. -/
lemma scenarioAState_def : scenarioAState = spaceState 8 4 0 := by rfl

@[simp, grind =] lemma scenarioAState_apply_zero : scenarioAState 0 = 8 := by
  rw [scenarioAState_def, spaceState_apply_zero]

@[simp, grind =] lemma scenarioAState_apply_one : scenarioAState 1 = 4 := by
  rw [scenarioAState_def, spaceState_apply_one]

@[simp, grind =] lemma scenarioAState_apply_two : scenarioAState 2 = 0 := by
  rw [scenarioAState_def, spaceState_apply_two]

/-- Scenario A speed ratio `α = 0.6 = 3 / 5` from Table I of `arXiv:2209.11289v1`. -/
noncomputable def scenarioAAlpha : ℝ := 3 / 5

/-- Definitional formula for `scenarioAAlpha`. -/
lemma scenarioAAlpha_def : scenarioAAlpha = 3 / 5 := by rfl

/-- Scenario A observation range `R = 2` from Table I of `arXiv:2209.11289v1`. -/
def scenarioARadius : ℝ := 2

/-- Definitional formula for `scenarioARadius`. -/
lemma scenarioARadius_def : scenarioARadius = 2 := by rfl

private lemma sphere_mem_sq_iff {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 ≤ R)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ (Sphere.mk c R : Set (EuclideanSpace ℝ (Fin 2))) ↔
      (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 = R ^ 2 := by
  rw [Sphere.mem_coe, mem_sphere, Sphere.mk_center, Sphere.mk_radius,
    ← sq_eq_sq₀ dist_nonneg hR, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
    Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- **Scenario A Verification**: for `x₀ = (8, 4, 0)`, `α = 3 / 5`, and `R = 2`:
1. All standing domain assumptions hold (`0 < α < 1`, `0 < R`, `0 ≤ x_O`, and
   `R < dist(O(0), T(0))`), with decision-line slope `m_DL = 4 / 3`;
2. `decisionLine scenarioAAlpha 0` has empty intersection with the observation circle
   `Sphere.mk (observerPos scenarioAState) scenarioARadius`;
3. `scenarioAState ∈ regionB1 scenarioAAlpha scenarioARadius` and
   `optimalObservationTime scenarioAAlpha scenarioARadius scenarioAState = 0`;
4. Every admissible trajectory from `scenarioAState` on `[0, t_f]` stays strictly inside
   `surveillanceEscapeSet scenarioARadius` at all times `t ∈ [0, t_f]`. -/
theorem scenarioA_no_observation :
    0 < scenarioAAlpha ∧
      scenarioAAlpha < 1 ∧
      0 < scenarioARadius ∧
      0 ≤ scenarioAState 0 ∧
      scenarioARadius < dist (observerPos scenarioAState) (targetPos scenarioAState) ∧
      decisionLineSlope scenarioAAlpha = 4 / 3 ∧
      decisionLine scenarioAAlpha 0 ∩
        (Sphere.mk (observerPos scenarioAState) scenarioARadius :
          Set (EuclideanSpace ℝ (Fin 2))) = ∅ ∧
      scenarioAState ∈ regionB1 scenarioAAlpha scenarioARadius ∧
      optimalObservationTime scenarioAAlpha scenarioARadius scenarioAState = 0 ∧
      ∀ (t_f : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)) (ψ : ℝ → ℝ),
        IsSurveillanceTrajectoryOn scenarioAAlpha x ψ 0 t_f →
        x 0 = scenarioAState →
        ∀ t ∈ Icc 0 t_f, x t ∈ surveillanceEscapeSet scenarioARadius := by
  have hα₀ : 0 < scenarioAAlpha := by norm_num [scenarioAAlpha_def]
  have hα₁ : scenarioAAlpha < 1 := by norm_num [scenarioAAlpha_def]
  have hR : 0 < scenarioARadius := by norm_num [scenarioARadius_def]
  have hx0 : 0 ≤ scenarioAState 0 := by norm_num [scenarioAState_apply_zero]
  have hesc : scenarioARadius < dist (observerPos scenarioAState) (targetPos scenarioAState) := by
    rw [← sq_lt_sq₀ hR.le dist_nonneg, dist_observerPos_targetPos_sq]
    norm_num [scenarioARadius_def]
  have hsqrtA : Real.sqrt (1 - scenarioAAlpha ^ 2) = 4 / 5 := by
    rw [show 1 - scenarioAAlpha ^ 2 = (4 / 5 : ℝ) ^ 2 by norm_num [scenarioAAlpha_def],
      Real.sqrt_sq (by norm_num)]
  have hslope : decisionLineSlope scenarioAAlpha = 4 / 3 := by
    rw [decisionLineSlope_def, hsqrtA, scenarioAAlpha_def]; norm_num
  have hempty : decisionLine scenarioAAlpha 0 ∩
      (Sphere.mk (observerPos scenarioAState) scenarioARadius :
        Set (EuclideanSpace ℝ (Fin 2))) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro p ⟨hp_dl, hp_sph⟩
    obtain ⟨_, hp_y⟩ := (mem_decisionLine_zero_iff hα₀ hα₁).mp hp_dl
    have hsq := (sphere_mem_sq_iff hR.le).mp hp_sph
    simp only [observerPos_apply_zero, observerPos_apply_one, scenarioAState_apply_zero,
      scenarioAState_apply_one, scenarioARadius_def, hp_y, hslope] at hsq
    have hpos : (p 0 - 8) ^ 2 + (4 / 3 * p 0 - 4) ^ 2 - 2 ^ 2 =
        (25 / 9) * (p 0 - 24 / 5) ^ 2 + 12 := by ring
    nlinarith [sq_nonneg (p 0 - 24 / 5)]
  have hu_gt : scenarioARadius < decisionLineSignedDist scenarioAAlpha scenarioAState := by
    rw [decisionLineSignedDist_apply, hsqrtA]
    norm_num [scenarioAAlpha_def, scenarioARadius_def]
  have hB1 : scenarioAState ∈ regionB1 scenarioAAlpha scenarioARadius :=
    (mem_regionB1_iff_geom hα₀ hα₁ hR hx0 hesc).mpr (Or.inl hu_gt.le)
  exact ⟨hα₀, hα₁, hR, hx0, hesc, hslope, hempty, hB1, mem_regionB1_iff.mp hB1,
    fun t_f x ψ htraj hx_init ↦
      forall_mem_escapeSet_of_strictly_below_decisionLine hα₀ hα₁ hR hx0 hesc
        (Or.inl hu_gt) htraj hx_init⟩

/-! ### Section VI-B: Scenario B — Limited Observation (`ℬ₂`) and Discrepancy Witnesses -/

/-- Scenario B initial state `x₀ = [5, 2, 0]ᵀ` from Table I of `arXiv:2209.11289v1`. -/
noncomputable def scenarioBState : EuclideanSpace ℝ (Fin 3) := spaceState 5 2 0

/-- Definitional formula for `scenarioBState`. -/
lemma scenarioBState_def : scenarioBState = spaceState 5 2 0 := by rfl

@[simp, grind =] lemma scenarioBState_apply_zero : scenarioBState 0 = 5 := by
  rw [scenarioBState_def, spaceState_apply_zero]

@[simp, grind =] lemma scenarioBState_apply_one : scenarioBState 1 = 2 := by
  rw [scenarioBState_def, spaceState_apply_one]

@[simp, grind =] lemma scenarioBState_apply_two : scenarioBState 2 = 0 := by
  rw [scenarioBState_def, spaceState_apply_two]

/-- Scenario B speed ratio `α = 0.8 = 4 / 5` from Table I of `arXiv:2209.11289v1`. -/
noncomputable def scenarioBAlpha : ℝ := 4 / 5

/-- Definitional formula for `scenarioBAlpha`. -/
lemma scenarioBAlpha_def : scenarioBAlpha = 4 / 5 := by rfl

/-- Scenario B observation range `R = 2` from Table I of `arXiv:2209.11289v1`. -/
def scenarioBRadius : ℝ := 2

/-- Definitional formula for `scenarioBRadius`. -/
lemma scenarioBRadius_def : scenarioBRadius = 2 := by rfl

private lemma scenarioB_core_facts :
    0 < scenarioBAlpha ∧
      scenarioBAlpha < 1 ∧
      0 < scenarioBRadius ∧
      0 < scenarioBState 0 ∧
      scenarioBState 2 = 0 ∧
      scenarioBRadius < dist (observerPos scenarioBState) (targetPos scenarioBState) ∧
      Real.sqrt (1 - scenarioBAlpha ^ 2) = 3 / 5 ∧
      decisionLineSlope scenarioBAlpha = 3 / 4 ∧
      scenarioBState ∈ regionB2 scenarioBAlpha scenarioBRadius ∧
      case2ContactX scenarioBAlpha scenarioBRadius scenarioBState =
        (4 / 25) * (26 - Real.sqrt 51) ∧
      case2ContactY scenarioBAlpha scenarioBRadius scenarioBState =
        (3 / 25) * (26 - Real.sqrt 51) := by
  have hα₀ : 0 < scenarioBAlpha := by norm_num [scenarioBAlpha_def]
  have hα₁ : scenarioBAlpha < 1 := by norm_num [scenarioBAlpha_def]
  have hR : 0 < scenarioBRadius := by norm_num [scenarioBRadius_def]
  have hx0 : 0 < scenarioBState 0 := by norm_num [scenarioBState_apply_zero]
  have hesc : scenarioBRadius < dist (observerPos scenarioBState) (targetPos scenarioBState) := by
    rw [← sq_lt_sq₀ hR.le dist_nonneg, dist_observerPos_targetPos_sq]
    norm_num [scenarioBRadius_def]
  have hsqrtB : Real.sqrt (1 - scenarioBAlpha ^ 2) = 3 / 5 := by
    rw [show 1 - scenarioBAlpha ^ 2 = (3 / 5 : ℝ) ^ 2 by norm_num [scenarioBAlpha_def],
      Real.sqrt_sq (by norm_num)]
  have hslope : decisionLineSlope scenarioBAlpha = 3 / 4 := by
    rw [decisionLineSlope_def, hsqrtB, scenarioBAlpha_def]; norm_num
  have hB2 : scenarioBState ∈ regionB2 scenarioBAlpha scenarioBRadius := by
    rw [mem_regionB2_iff_geom hα₀ hα₁ hR hx0.le hesc, decisionLineSignedDist_apply, hsqrtB, hslope]
    norm_num [scenarioBAlpha_def, scenarioBRadius_def]
  have hxI : case2ContactX scenarioBAlpha scenarioBRadius scenarioBState =
      (4 / 25) * (26 - Real.sqrt 51) := by
    rw [case2ContactX_target_zero scenarioBAlpha scenarioBRadius scenarioBState_apply_two, hslope]
    simp only [scenarioBState_apply_zero, scenarioBState_apply_one, scenarioBAlpha_def,
      scenarioBRadius_def]
    have hrad : ((5 : ℝ) + 2 * (3 / 4)) ^ 2 - (5 ^ 2 + 2 ^ 2 - 2 ^ 2) / (4 / 5) ^ 2 =
        51 / 4 ^ 2 := by norm_num
    rw [hrad, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hyI : case2ContactY scenarioBAlpha scenarioBRadius scenarioBState =
      (3 / 25) * (26 - Real.sqrt 51) := by
    rw [case2ContactY_target_zero scenarioBAlpha scenarioBRadius scenarioBState_apply_two, hslope,
      hxI]
    ring
  exact ⟨hα₀, hα₁, hR, hx0, scenarioBState_apply_two, hesc, hsqrtB, hslope, hB2, hxI, hyI⟩

/-- **Scenario B Verification**: for `x₀ = (5, 2, 0)`, `α = 4 / 5`, and `R = 2`:
1. All standing domain assumptions hold (`0 < α < 1`, `0 < R`, `0 < x_O`, `y_T = 0`, and
   `R < dist(O(0), T(0))`);
2. The decision line has slope `3 / 4`, and `scenarioBState ∈ regionB2`;
3. The leftmost intersection point `I = (x_I, y_I)` is
   `((4 / 25)(26 - √51), (3 / 25)(26 - √51))`;
4. `optimalObservationTime` is given by `(2R / (1 - α²))(α + (y_O - y_I) / R)` and satisfies
   `0 < optimalObservationTime < maxObservationTime`. -/
theorem scenarioB_limited_observation :
    0 < scenarioBAlpha ∧
      scenarioBAlpha < 1 ∧
      0 < scenarioBRadius ∧
      0 < scenarioBState 0 ∧
      scenarioBState 2 = 0 ∧
      scenarioBRadius < dist (observerPos scenarioBState) (targetPos scenarioBState) ∧
      decisionLineSlope scenarioBAlpha = 3 / 4 ∧
      scenarioBState ∈ regionB2 scenarioBAlpha scenarioBRadius ∧
      case2ContactX scenarioBAlpha scenarioBRadius scenarioBState =
        (4 / 25) * (26 - Real.sqrt 51) ∧
      case2ContactY scenarioBAlpha scenarioBRadius scenarioBState =
        (3 / 25) * (26 - Real.sqrt 51) ∧
      optimalObservationTime scenarioBAlpha scenarioBRadius scenarioBState =
        (2 * scenarioBRadius / (1 - scenarioBAlpha ^ 2)) *
          (scenarioBAlpha +
            (scenarioBState 1 -
              case2ContactY scenarioBAlpha scenarioBRadius scenarioBState) / scenarioBRadius) ∧
      0 < optimalObservationTime scenarioBAlpha scenarioBRadius scenarioBState ∧
      optimalObservationTime scenarioBAlpha scenarioBRadius scenarioBState <
        maxObservationTime scenarioBAlpha scenarioBRadius := by
  obtain ⟨hα₀, hα₁, hR, hx0, hx2, hesc, -, hslope, hB2, hxI, hyI⟩ := scenarioB_core_facts
  obtain ⟨hpos, hlt⟩ := mem_regionB2_iff.mp hB2
  exact ⟨hα₀, hα₁, hR, hx0, hx2, hesc, hslope, hB2, hxI, hyI,
    optimalObservationTime_eq_of_mem_regionB2 hα₀ hα₁ hR hx0.le hesc hB2, hpos, hlt⟩

/-- **Scenario B Theorem 1 Denominator Discrepancy Witness**: in Scenario B (`x₀ ∈ regionB2`), the
typeset expression `(2R / (1 - α))(α + (y_O - y_I) / R)` in `\label{eq:solution_phase1}` strictly
exceeds `optimalObservationTime scenarioBAlpha scenarioBRadius scenarioBState` and hence does not
belong to `achievableObservationDurations scenarioBAlpha scenarioBRadius scenarioBState`. -/
theorem scenarioB_thm1_denominator_discrepancy :
    let t_obs := optimalObservationTime scenarioBAlpha scenarioBRadius scenarioBState
    let t_unsq :=
      (2 * scenarioBRadius / (1 - scenarioBAlpha)) *
        (scenarioBAlpha +
          (scenarioBState 1 -
            case2ContactY scenarioBAlpha scenarioBRadius scenarioBState) / scenarioBRadius)
    scenarioBState ∈ regionB2 scenarioBAlpha scenarioBRadius ∧
      t_obs < t_unsq ∧
      t_unsq ≠ t_obs ∧
      t_unsq ∉ achievableObservationDurations scenarioBAlpha scenarioBRadius scenarioBState := by
  dsimp only
  obtain ⟨hα₀, hα₁, hR, hx0, -, hesc, -, -, hB2, -, -⟩ := scenarioB_core_facts
  set t_obs := optimalObservationTime scenarioBAlpha scenarioBRadius scenarioBState
  set factor := scenarioBAlpha +
    (scenarioBState 1 - case2ContactY scenarioBAlpha scenarioBRadius scenarioBState) /
      scenarioBRadius
  set t_unsq := (2 * scenarioBRadius / (1 - scenarioBAlpha)) * factor
  have ht_obs_eq : t_obs = (2 * scenarioBRadius / (1 - scenarioBAlpha ^ 2)) * factor :=
    optimalObservationTime_eq_of_mem_regionB2 hα₀ hα₁ hR hx0.le hesc hB2
  have ht_obs_pos : 0 < t_obs := (mem_regionB2_iff.mp hB2).1
  have hratio : t_unsq = (1 + scenarioBAlpha) * t_obs := by
    dsimp [t_unsq]
    rw [ht_obs_eq, scenarioBAlpha_def, scenarioBRadius_def]
    ring
  have hlt : t_obs < t_unsq := by
    rw [hratio, scenarioBAlpha_def]
    linarith
  refine ⟨hB2, hlt, hlt.ne', fun hmem ↦ ?_⟩
  have hle := le_optimalObservationTime_of_mem hα₀.le hα₁ hR.le hmem
  linarith

/-- **Scenario B Theorem 2 Single-Argument Arctan Discrepancy Witness**: in Scenario B
(`x₀ ∈ regionB2`), `y_O - y_I < 0 < x_O - x_I`, so:
1. Single-argument `lam_arctan = arctan((x_O - x_I) / (y_O - y_I))` is strictly negative whereas
   the true contact bearing `case2Bearing` exceeds `π / 2`;
2. `optimalHeadingPhase2 scenarioBAlpha lam_arctan < π / 2 < case2OptimalHeadingPhase2`;
3. Applying `optimalHeadingPhase2 scenarioBAlpha lam_arctan` from the Phase-I contact state `x₂`
   causes the state at `t₂ + optimalObservationTime` to lie in `surveillanceEscapeSet` rather than
   remaining in `surveillanceObservationSet`. -/
theorem scenarioB_thm2_arctan_discrepancy :
    let dx := scenarioBState 0 - case2ContactX scenarioBAlpha scenarioBRadius scenarioBState
    let dy := scenarioBState 1 - case2ContactY scenarioBAlpha scenarioBRadius scenarioBState
    let lam_arctan := Real.arctan (dx / dy)
    let ψ_arctan := optimalHeadingPhase2 scenarioBAlpha lam_arctan
    let ψ_true := case2OptimalHeadingPhase2 scenarioBAlpha scenarioBRadius scenarioBState
    let t₂ := case2ApproachTime scenarioBAlpha scenarioBRadius scenarioBState
    let t_obs := optimalObservationTime scenarioBAlpha scenarioBRadius scenarioBState
    let x₂ := surveillanceRollout scenarioBAlpha scenarioBState 0
      (case2Heading scenarioBAlpha) t₂
    scenarioBState ∈ regionB2 scenarioBAlpha scenarioBRadius ∧
      0 < dx ∧
      dy < 0 ∧
      lam_arctan < 0 ∧
      Real.pi / 2 < case2Bearing scenarioBAlpha scenarioBRadius scenarioBState ∧
      ψ_arctan < Real.pi / 2 ∧
      Real.pi / 2 < ψ_true ∧
      ψ_arctan ≠ ψ_true ∧
      surveillanceRollout scenarioBAlpha x₂ t₂ ψ_arctan (t₂ + t_obs) ∈
        surveillanceEscapeSet scenarioBRadius := by
  dsimp only
  obtain ⟨hα₀, hα₁, hR, hx0, -, hesc, -, -, hB2, hxI, hyI⟩ := scenarioB_core_facts
  set dx := scenarioBState 0 - case2ContactX scenarioBAlpha scenarioBRadius scenarioBState
  set dy := scenarioBState 1 - case2ContactY scenarioBAlpha scenarioBRadius scenarioBState
  set lam_arctan := Real.arctan (dx / dy)
  set lam_true := case2Bearing scenarioBAlpha scenarioBRadius scenarioBState
  set ψ_arctan := optimalHeadingPhase2 scenarioBAlpha lam_arctan
  set ψ_true := case2OptimalHeadingPhase2 scenarioBAlpha scenarioBRadius scenarioBState
  set t₂ := case2ApproachTime scenarioBAlpha scenarioBRadius scenarioBState
  set t_obs := optimalObservationTime scenarioBAlpha scenarioBRadius scenarioBState
  set x₂ := surveillanceRollout scenarioBAlpha scenarioBState 0
    (case2Heading scenarioBAlpha) t₂
  have hsqrt51_lt : Real.sqrt 51 < 22 / 3 := by
    rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hsqrt51_gt : 7 < Real.sqrt 51 := by
    rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
    norm_num
  have hdx_pos : 0 < dx := by
    change 0 < scenarioBState 0 - case2ContactX scenarioBAlpha scenarioBRadius scenarioBState
    rw [scenarioBState_apply_zero, hxI]
    linarith
  have hdy_neg : dy < 0 := by
    change scenarioBState 1 - case2ContactY scenarioBAlpha scenarioBRadius scenarioBState < 0
    rw [scenarioBState_apply_one, hyI]
    linarith
  have hlam_arc_neg : lam_arctan < 0 :=
    Real.arctan_lt_zero.mpr (div_neg_of_pos_of_neg hdx_pos hdy_neg)
  have hlam_true_gt : Real.pi / 2 < lam_true := by
    dsimp [lam_true]
    rw [case2Bearing_def, planarBearing_def, Complex.arg_of_re_neg_of_im_nonneg hdy_neg hdx_pos.le]
    have hnorm_pos : 0 < ‖(⟨dy, dx⟩ : ℂ)‖ :=
      norm_pos_iff.mpr fun hz ↦ hdx_pos.ne' (congr_arg Complex.im hz)
    have him_neg : -1 < (-(⟨dy, dx⟩ : ℂ)).im / ‖(⟨dy, dx⟩ : ℂ)‖ := by
      rw [Complex.neg_im, neg_div, neg_lt_neg_iff, div_lt_one hnorm_pos]
      have hsq : dx ^ 2 < ‖(⟨dy, dx⟩ : ℂ)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_mk]
        nlinarith [sq_pos_of_neg hdy_neg]
      exact (sq_lt_sq₀ hdx_pos.le (norm_nonneg _)).mp hsq
    have harcsin_gt : -(Real.pi / 2) < Real.arcsin ((-(⟨dy, dx⟩ : ℂ)).im / ‖(⟨dy, dx⟩ : ℂ)‖) :=
      Real.neg_pi_div_two_lt_arcsin.mpr him_neg
    linarith
  have hψ_arc_lt : ψ_arctan < Real.pi / 2 := by
    dsimp [ψ_arctan]
    rw [optimalHeadingPhase2_def, Real.arccos_lt_pi_div_two]
    have hsin_neg : Real.sin lam_arctan < 0 :=
      Real.sin_arctan_lt_zero.mpr (div_neg_of_pos_of_neg hdx_pos hdy_neg)
    have h1α2_neg : scenarioBAlpha ^ 2 - 1 < 0 := by norm_num [scenarioBAlpha_def]
    exact div_pos (mul_pos_of_neg_of_neg h1α2_neg hsin_neg)
      (phase2Denom_pos hα₀.le hα₁ lam_arctan)
  have hψ_true_gt : Real.pi / 2 < ψ_true := by
    dsimp [ψ_true]
    rw [case2OptimalHeadingPhase2_def, optimalHeadingPhase2_def, Real.pi_div_two_lt_arccos]
    have hlam_le_pi : lam_true ≤ Real.pi := by
      dsimp [lam_true]
      rw [case2Bearing_def]
      exact (planarBearing_mem_Icc dx dy).2
    have hlam_lt_pi : lam_true < Real.pi := by
      refine hlam_le_pi.lt_of_ne fun heq ↦ ?_
      dsimp [lam_true] at heq
      rw [case2Bearing_def, planarBearing_def, Complex.arg_eq_pi_iff] at heq
      exact hdx_pos.ne' heq.2
    have hsin_pos : 0 < Real.sin lam_true :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hlam_lt_pi
    have h1α2_neg : scenarioBAlpha ^ 2 - 1 < 0 := by norm_num [scenarioBAlpha_def]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1α2_neg hsin_pos)
      (phase2Denom_pos hα₀.le hα₁ lam_true)
  have hesc_end : surveillanceRollout scenarioBAlpha x₂ t₂ ψ_arctan (t₂ + t_obs) ∈
      surveillanceEscapeSet scenarioBRadius := by
    have hc2 := constant_heading_optimal_of_mem_regionB2 hα₀ hα₁ hR hx0.le hesc hB2
    dsimp only at hc2
    rcases hc2 with ⟨-, -, hxt₂_0, hxt₂_12, hbdy_2stage, -⟩
    have hx₂_eq : surveillanceTwoStageRollout scenarioBAlpha scenarioBState 0 t₂
        (case2Heading scenarioBAlpha)
        (optimalHeadingPhase2 scenarioBAlpha (planarBearing dx dy)) t₂ = x₂ :=
      surveillanceTwoStageRollout_of_le _ _ _ _ _ _ le_rfl
    change surveillanceTwoStageRollout scenarioBAlpha scenarioBState 0 t₂
        (case2Heading scenarioBAlpha)
        (optimalHeadingPhase2 scenarioBAlpha (planarBearing dx dy)) t₂ 0 = dx at hxt₂_0
    change surveillanceTwoStageRollout scenarioBAlpha scenarioBState 0 t₂
        (case2Heading scenarioBAlpha)
        (optimalHeadingPhase2 scenarioBAlpha (planarBearing dx dy)) t₂ 1 -
      surveillanceTwoStageRollout scenarioBAlpha scenarioBState 0 t₂
        (case2Heading scenarioBAlpha)
        (optimalHeadingPhase2 scenarioBAlpha (planarBearing dx dy)) t₂ 2 = dy at hxt₂_12
    change dist (observerPos (surveillanceTwoStageRollout scenarioBAlpha scenarioBState 0 t₂
        (case2Heading scenarioBAlpha)
        (optimalHeadingPhase2 scenarioBAlpha (planarBearing dx dy)) t₂))
      (targetPos (surveillanceTwoStageRollout scenarioBAlpha scenarioBState 0 t₂
        (case2Heading scenarioBAlpha)
        (optimalHeadingPhase2 scenarioBAlpha (planarBearing dx dy)) t₂)) =
      scenarioBRadius at hbdy_2stage
    rw [hx₂_eq] at hxt₂_0 hxt₂_12 hbdy_2stage
    have hsq_R : dx ^ 2 + dy ^ 2 = scenarioBRadius ^ 2 := by
      have h := (sq_eq_sq₀ dist_nonneg hR.le).mpr hbdy_2stage
      rwa [dist_observerPos_targetPos_sq, hxt₂_0, hxt₂_12] at h
    have ht_obs_pos : 0 < t_obs := (mem_regionB2_iff.mp hB2).1
    have hcos_arc : Real.cos ψ_arctan =
        ((scenarioBAlpha ^ 2 - 1) * Real.sin lam_arctan) /
          (scenarioBAlpha ^ 2 + 2 * scenarioBAlpha * Real.cos lam_arctan + 1) :=
      cos_optimalHeadingPhase2 hα₀.le hα₁ lam_arctan
    have h0_le_arc : 0 ≤ ψ_arctan := by
      dsimp [ψ_arctan]
      rw [optimalHeadingPhase2_def]
      exact Real.arccos_nonneg _
    have hcos_arc_pos : 0 < Real.cos ψ_arctan :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hψ_arc_lt⟩
    have h1_tan : Real.sqrt (1 + (dx / dy) ^ 2) = scenarioBRadius / (-dy) := by
      have hrad : 1 + (dx / dy) ^ 2 = (scenarioBRadius / (-dy)) ^ 2 := by
        field_simp [hdy_neg.ne]
        linarith [hsq_R]
      rw [hrad, Real.sqrt_sq (div_pos hR (neg_pos.mpr hdy_neg)).le]
    have hcos_la : Real.cos lam_arctan = -dy / scenarioBRadius := by
      dsimp [lam_arctan]
      rw [Real.cos_arctan, h1_tan, one_div_div]
    have hsin_la : Real.sin lam_arctan = -dx / scenarioBRadius := by
      dsimp [lam_arctan]
      rw [Real.sin_arctan, h1_tan]
      field_simp [hdy_neg.ne, hR.ne']
    have hdx_gt : 49 / 25 < dx := by
      change 49 / 25 <
        scenarioBState 0 - case2ContactX scenarioBAlpha scenarioBRadius scenarioBState
      rw [scenarioBState_apply_zero, hxI]; linarith
    have hdy_gt : -(2 / 5) < dy := by
      change -(2 / 5) <
        scenarioBState 1 - case2ContactY scenarioBAlpha scenarioBRadius scenarioBState
      rw [scenarioBState_apply_one, hyI]; linarith
    have ht_obs_gt : 6 < t_obs := by
      have hopt_eq := optimalObservationTime_eq_of_mem_regionB2 hα₀ hα₁ hR hx0.le hesc hB2
      change 6 < optimalObservationTime scenarioBAlpha scenarioBRadius scenarioBState
      rw [hopt_eq, scenarioBAlpha_def, scenarioBRadius_def]
      change 6 < 2 * 2 / (1 - (4 / 5) ^ 2) * (4 / 5 + dy / 2)
      linarith
    have hcos_arc_gt : 1 / 10 < Real.cos ψ_arctan := by
      rw [hcos_arc, hsin_la, hcos_la, scenarioBAlpha_def, scenarioBRadius_def]
      have hden_pos : 0 < (4 / 5 : ℝ) ^ 2 + 2 * (4 / 5) * (-dy / 2) + 1 := by linarith
      have hden_lt : (4 / 5 : ℝ) ^ 2 + 2 * (4 / 5) * (-dy / 2) + 1 < 3 := by linarith
      have hnum_gt : 3 / 10 < ((4 / 5 : ℝ) ^ 2 - 1) * (-dx / 2) := by linarith
      rw [div_lt_div_iff₀ (by norm_num) hden_pos]
      linarith
    have hx_end_gt_R : scenarioBRadius <
        surveillanceRollout scenarioBAlpha x₂ t₂ ψ_arctan (t₂ + t_obs) 0 := by
      rw [surveillanceRollout_apply_zero, add_sub_cancel_left, hxt₂_0, scenarioBAlpha_def,
        scenarioBRadius_def]
      have hprod : 12 / 25 < t_obs * (4 / 5 * Real.cos ψ_arctan) := by nlinarith
      linarith
    rw [mem_surveillanceEscapeSet_iff, ← sq_lt_sq₀ hR.le dist_nonneg, dist_observerPos_targetPos_sq]
    have hsq_gt : scenarioBRadius ^ 2 <
        surveillanceRollout scenarioBAlpha x₂ t₂ ψ_arctan (t₂ + t_obs) 0 ^ 2 :=
      (sq_lt_sq₀ hR.le (hR.trans hx_end_gt_R).le).mpr hx_end_gt_R
    nlinarith [sq_nonneg (surveillanceRollout scenarioBAlpha x₂ t₂ ψ_arctan (t₂ + t_obs) 1 -
      surveillanceRollout scenarioBAlpha x₂ t₂ ψ_arctan (t₂ + t_obs) 2)]
  exact ⟨hB2, hdx_pos, hdy_neg, hlam_arc_neg, hlam_true_gt, hψ_arc_lt, hψ_true_gt,
    (hψ_arc_lt.trans hψ_true_gt).ne, hesc_end⟩

/-! ### Section VI-C: Scenario C — Maximum Observation (`ℬ₃`) and Discrepancy Witness -/

/-- Scenario C initial state `x₀ = [3, 6, 0]ᵀ` from Table I of `arXiv:2209.11289v1`. -/
noncomputable def scenarioCState : EuclideanSpace ℝ (Fin 3) := spaceState 3 6 0

/-- Definitional formula for `scenarioCState`. -/
lemma scenarioCState_def : scenarioCState = spaceState 3 6 0 := by rfl

@[simp, grind =] lemma scenarioCState_apply_zero : scenarioCState 0 = 3 := by
  rw [scenarioCState_def, spaceState_apply_zero]

@[simp, grind =] lemma scenarioCState_apply_one : scenarioCState 1 = 6 := by
  rw [scenarioCState_def, spaceState_apply_one]

@[simp, grind =] lemma scenarioCState_apply_two : scenarioCState 2 = 0 := by
  rw [scenarioCState_def, spaceState_apply_two]

/-- Scenario C speed ratio `α = 0.7 = 7 / 10` from Table I of `arXiv:2209.11289v1`. -/
noncomputable def scenarioCAlpha : ℝ := 7 / 10

/-- Definitional formula for `scenarioCAlpha`. -/
lemma scenarioCAlpha_def : scenarioCAlpha = 7 / 10 := by rfl

/-- Scenario C observation range `R = 2` from Table I of `arXiv:2209.11289v1`. -/
def scenarioCRadius : ℝ := 2

/-- Definitional formula for `scenarioCRadius`. -/
lemma scenarioCRadius_def : scenarioCRadius = 2 := by rfl

/-- Midpoint heading `(case3HeadingLo + case3HeadingHi) / 2 = π - case3AngleXi` strictly in the
interior of the Case 3 interval for Scenario C. -/
noncomputable def scenarioCMidHeading : ℝ :=
  (case3HeadingLo scenarioCAlpha scenarioCRadius scenarioCState +
    case3HeadingHi scenarioCAlpha scenarioCRadius scenarioCState) / 2

/-- Definitional formula for `scenarioCMidHeading`. -/
lemma scenarioCMidHeading_def :
    scenarioCMidHeading =
      (case3HeadingLo scenarioCAlpha scenarioCRadius scenarioCState +
        case3HeadingHi scenarioCAlpha scenarioCRadius scenarioCState) / 2 := by
  rfl

/-- **Scenario C Benchmark and Constant-Heading Statement Discrepancy**: on the concrete Scenario C
configuration (`x₀ = (3, 6, 0)`, `α = 7 / 10`, `R = 2`):
1. All standing domain assumptions (`0 < α < 1`, `0 < R`, `0 < x_O`, `y_T = 0`, and initial escape
   separation `R < dist(O(0), T(0))`) are satisfied;
2. `scenarioCState ∈ regionB3 scenarioCAlpha scenarioCRadius`;
3. `scenarioCMidHeading` lies strictly inside `(case3HeadingLo, case3HeadingHi)`;
4. At the putative single-heading approach time `t_apr = case3ApproachTime`, the unswitched rollout
   under `scenarioCMidHeading` lies strictly outside `surveillanceObservationSet`; and
5. The unswitched constant-heading rollout under `scenarioCMidHeading` misses
   `surveillanceObservationSet` at **every** real time `t : ℝ`. -/
theorem scenarioC_constant_heading_counterexample :
    0 < scenarioCAlpha ∧
      scenarioCAlpha < 1 ∧
      0 < scenarioCRadius ∧
      0 < scenarioCState 0 ∧
      scenarioCState 2 = 0 ∧
      scenarioCRadius < dist (observerPos scenarioCState) (targetPos scenarioCState) ∧
      scenarioCState ∈ regionB3 scenarioCAlpha scenarioCRadius ∧
      scenarioCMidHeading ∈
        Ioo (case3HeadingLo scenarioCAlpha scenarioCRadius scenarioCState)
          (case3HeadingHi scenarioCAlpha scenarioCRadius scenarioCState) ∧
      surveillanceRollout scenarioCAlpha scenarioCState 0 scenarioCMidHeading
        (case3ApproachTime scenarioCAlpha scenarioCRadius scenarioCState scenarioCMidHeading) ∉
          surveillanceObservationSet scenarioCRadius ∧
      ∀ t : ℝ,
        surveillanceRollout scenarioCAlpha scenarioCState 0 scenarioCMidHeading t ∉
          surveillanceObservationSet scenarioCRadius := by
  have hα₀ : 0 < scenarioCAlpha := by norm_num [scenarioCAlpha_def]
  have hα₁ : scenarioCAlpha < 1 := by norm_num [scenarioCAlpha_def]
  have hR : 0 < scenarioCRadius := by norm_num [scenarioCRadius_def]
  have hx0 : 0 < scenarioCState 0 := by norm_num [scenarioCState_apply_zero]
  have hesc : scenarioCRadius < dist (observerPos scenarioCState) (targetPos scenarioCState) := by
    rw [← sq_lt_sq₀ hR.le dist_nonneg, dist_observerPos_targetPos_sq]
    norm_num [scenarioCRadius_def]
  have hcone_sl : decisionLineSlope scenarioCAlpha * scenarioCState 0 ≤
      (scenarioCState 1 - scenarioCState 2) - scenarioCRadius := by
    rw [decisionLineSlope_def, div_mul_eq_mul_div, div_le_iff₀ hα₀,
      ← sq_le_sq₀ (by positivity) (by norm_num [scenarioCAlpha_def, scenarioCRadius_def]),
      mul_pow, Real.sq_sqrt (by norm_num [scenarioCAlpha_def])]
    norm_num [scenarioCAlpha_def, scenarioCRadius_def]
  have hB3 : scenarioCState ∈ regionB3 scenarioCAlpha scenarioCRadius :=
    (mem_regionB3_iff_geom hα₀ hα₁ hR hx0.le hesc).mpr hcone_sl
  have hxi_eq : case3AngleXi scenarioCRadius scenarioCState = Real.arcsin (3 / 5) := by
    rw [case3AngleXi_def, show scenarioCState 0 ^ 2 +
        (scenarioCState 1 - scenarioCState 2 - scenarioCRadius) ^ 2 = (5 : ℝ) ^ 2 by
      norm_num [scenarioCRadius_def], Real.sqrt_sq (by norm_num), scenarioCState_apply_zero]
  have hsin_35 : Real.sin (Real.arcsin (3 / 5)) = 3 / 5 :=
    Real.sin_arcsin (by norm_num) (by norm_num)
  have hlo_lt_hi : case3HeadingLo scenarioCAlpha scenarioCRadius scenarioCState <
      case3HeadingHi scenarioCAlpha scenarioCRadius scenarioCState := by
    rw [case3HeadingLo_def, case3HeadingHi_def, hxi_eq]
    have hγ_lt : Real.arcsin (Real.sin (Real.arcsin (3 / 5)) / scenarioCAlpha) < Real.pi / 2 := by
      rw [Real.arcsin_lt_pi_div_two, hsin_35, scenarioCAlpha_def]; norm_num
    linarith
  have hmid_eq : scenarioCMidHeading = Real.pi - Real.arcsin (3 / 5) := by
    rw [scenarioCMidHeading_def, case3HeadingLo_def, case3HeadingHi_def, hxi_eq]; ring
  have hsin_mid : Real.sin scenarioCMidHeading = 3 / 5 := by
    rw [hmid_eq, Real.sin_pi_sub, hsin_35]
  have hcos_mid : Real.cos scenarioCMidHeading = -(4 / 5) := by
    rw [hmid_eq, Real.cos_pi_sub, Real.cos_arcsin,
      show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmiss_all : ∀ t : ℝ,
      surveillanceRollout scenarioCAlpha scenarioCState 0 scenarioCMidHeading t ∉
        surveillanceObservationSet scenarioCRadius := fun t ↦ by
    rw [mem_surveillanceObservationSet_iff_sq hR.le, not_le]
    simp only [surveillanceRollout_apply_zero, surveillanceRollout_apply_one,
      surveillanceRollout_apply_two, sub_zero, scenarioCState_apply_zero, scenarioCState_apply_one,
      scenarioCState_apply_two, scenarioCAlpha_def, scenarioCRadius_def, hsin_mid, hcos_mid]
    have hquad : (3 + t * (7 / 10 * -(4 / 5))) ^ 2 +
        (6 + t * (7 / 10 * (3 / 5)) - (0 + t)) ^ 2 - 2 ^ 2 =
        (13 / 20) * (t - 516 / 65) ^ 2 + 305 / 8125 := by ring
    linarith [mul_nonneg (show (0 : ℝ) ≤ 13 / 20 by norm_num) (sq_nonneg (t - 516 / 65))]
  exact ⟨hα₀, hα₁, hR, hx0, scenarioCState_apply_two, hesc, hB3,
    by rw [scenarioCMidHeading_def]; exact ⟨by linarith, by linarith⟩, hmiss_all _, hmiss_all⟩

/-- **Scenario C Complete Verification**: for `x₀ = (3, 6, 0)`, `α = 7 / 10`, and
`R = 2`:
1. `decisionLine scenarioCAlpha 0` does not intersect the observation circle
   `Sphere.mk (observerPos scenarioCState) scenarioCRadius`;
2. `scenarioCState ∈ regionB3 scenarioCAlpha scenarioCRadius` with exact maximum observation
   duration `optimalObservationTime = maxObservationTime = 40 / 3`;
3. Both limiting constant Phase-I headings `ψ₁ = case3HeadingLo` and `ψ₁ = case3HeadingHi` achieve
   first contact at `t₂ = case3ApproachTime` with zero bearing and Phase-II heading `π / 2`,
   maintaining observation over `[t₂, t₂ + 40 / 3]`. -/
theorem scenarioC_maximum_observation :
    decisionLine scenarioCAlpha 0 ∩
      (Sphere.mk (observerPos scenarioCState) scenarioCRadius :
        Set (EuclideanSpace ℝ (Fin 2))) = ∅ ∧
    scenarioCState ∈ regionB3 scenarioCAlpha scenarioCRadius ∧
    maxObservationTime scenarioCAlpha scenarioCRadius = 40 / 3 ∧
    optimalObservationTime scenarioCAlpha scenarioCRadius scenarioCState = 40 / 3 ∧
    ∀ ψ₁ ∈ ({case3HeadingLo scenarioCAlpha scenarioCRadius scenarioCState,
        case3HeadingHi scenarioCAlpha scenarioCRadius scenarioCState} : Set ℝ),
      let t₂ := case3ApproachTime scenarioCAlpha scenarioCRadius scenarioCState ψ₁
      let t_f := t₂ + 40 / 3
      let x := surveillanceTwoStageRollout scenarioCAlpha scenarioCState 0 t₂ ψ₁ (Real.pi / 2)
      0 < t₂ ∧
        targetObserverBearing (x t₂) = 0 ∧
        IsSurveillanceTrajectoryOn scenarioCAlpha x
          (fun t ↦ if t ≤ t₂ then ψ₁ else Real.pi / 2) 0 t_f ∧
        (∀ t ∈ Icc t₂ t_f, x t ∈ surveillanceObservationSet scenarioCRadius) ∧
        t_f - t₂ = optimalObservationTime scenarioCAlpha scenarioCRadius scenarioCState := by
  obtain ⟨hα₀, hα₁, hR, hx0, -, hesc, hB3, -, -, -⟩ := scenarioC_constant_heading_counterexample
  have hempty : decisionLine scenarioCAlpha 0 ∩
      (Sphere.mk (observerPos scenarioCState) scenarioCRadius :
        Set (EuclideanSpace ℝ (Fin 2))) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro p ⟨hp_dl, hp_sph⟩
    obtain ⟨_, hp_y⟩ := (mem_decisionLine_zero_iff hα₀ hα₁).mp hp_dl
    have hsq := (sphere_mem_sq_iff hR.le).mp hp_sph
    simp only [observerPos_apply_zero, observerPos_apply_one, scenarioCState_apply_zero,
      scenarioCState_apply_one, scenarioCRadius_def, hp_y, decisionLineSlope_def,
      scenarioCAlpha_def] at hsq
    have hrad : (1 : ℝ) - (7 / 10) ^ 2 = 51 / 10 ^ 2 := by norm_num
    rw [hrad, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)] at hsq
    have h51_sq : Real.sqrt 51 ^ 2 = 51 := Real.sq_sqrt (by norm_num)
    have hexp : 49 * ((p 0 - 3) ^ 2 + (Real.sqrt 51 / 10 / (7 / 10) * p 0 - 6) ^ 2) =
        100 * p 0 ^ 2 - (294 + 84 * Real.sqrt 51) * p 0 + 2205 := by
      calc
        49 * ((p 0 - 3) ^ 2 + (Real.sqrt 51 / 10 / (7 / 10) * p 0 - 6) ^ 2)
          = (49 + Real.sqrt 51 ^ 2) * p 0 ^ 2 - (294 + 84 * Real.sqrt 51) * p 0 + 2205 := by ring
        _ = 100 * p 0 ^ 2 - (294 + 84 * Real.sqrt 51) * p 0 + 2205 := by rw [h51_sq]; ring
    have hcomp : 100 * p 0 ^ 2 - (294 + 84 * Real.sqrt 51) * p 0 + 2205 =
        (10 * p 0 - (147 + 42 * Real.sqrt 51) / 10) ^ 2 +
          49 * (42 - 3 * Real.sqrt 51) ^ 2 / 100 := by
      calc
        100 * p 0 ^ 2 - (294 + 84 * Real.sqrt 51) * p 0 + 2205
          = (10 * p 0 - (147 + 42 * Real.sqrt 51) / 10) ^ 2 +
              (220500 - 21609 - 1764 * Real.sqrt 51 ^ 2 - 12348 * Real.sqrt 51) / 100 := by ring
        _ = (10 * p 0 - (147 + 42 * Real.sqrt 51) / 10) ^ 2 +
              (220500 - 21609 - 1764 * 51 - 12348 * Real.sqrt 51) / 100 := by rw [h51_sq]
        _ = (10 * p 0 - (147 + 42 * Real.sqrt 51) / 10) ^ 2 +
              49 * (1764 - 252 * Real.sqrt 51 + 9 * 51) / 100 := by ring
        _ = (10 * p 0 - (147 + 42 * Real.sqrt 51) / 10) ^ 2 +
              49 * (1764 - 252 * Real.sqrt 51 + 9 * Real.sqrt 51 ^ 2) / 100 := by rw [h51_sq]
        _ = (10 * p 0 - (147 + 42 * Real.sqrt 51) / 10) ^ 2 +
              49 * (42 - 3 * Real.sqrt 51) ^ 2 / 100 := by ring
    have h51_lt : 3 * Real.sqrt 51 < 22 := by
      rw [← sq_lt_sq₀ (by positivity) (by norm_num), mul_pow, h51_sq]; norm_num
    have hgt : 20 < 42 - 3 * Real.sqrt 51 := by linarith
    have hsq_gt : 400 < (42 - 3 * Real.sqrt 51) ^ 2 := by nlinarith
    have hlhs_eq : 49 * ((p 0 - 3) ^ 2 + (Real.sqrt 51 / 10 / (7 / 10) * p 0 - 6) ^ 2) = 196 := by
      rw [hsq]; norm_num
    rw [hexp, hcomp] at hlhs_eq
    nlinarith [sq_nonneg (10 * p 0 - (147 + 42 * Real.sqrt 51) / 10)]
  have hmax : maxObservationTime scenarioCAlpha scenarioCRadius = 40 / 3 := by
    rw [maxObservationTime_def, scenarioCAlpha_def, scenarioCRadius_def]; norm_num
  have hopt : optimalObservationTime scenarioCAlpha scenarioCRadius scenarioCState = 40 / 3 := by
    rw [mem_regionB3_iff.mp hB3, hmax]
  refine ⟨hempty, hB3, hmax, hopt, fun ψ₁ hψ₁ ↦ ?_⟩
  have hc3 := constant_heading_optimal_of_mem_regionB3_endpoints hα₀ hα₁ hR hx0.le hesc hB3 hψ₁
  dsimp only at hc3 ⊢
  rw [hmax] at hc3
  rcases hc3 with ⟨ht₂_pos, -, -, -, hbear0, htraj, hobs, -, hdur⟩
  exact ⟨ht₂_pos, hbear0, htraj, hobs, hdur⟩

end Papers.arxiv_2209_11289
end
