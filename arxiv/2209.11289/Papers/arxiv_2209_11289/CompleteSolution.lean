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

public import Papers.arxiv_2209_11289.LimitedApproach
public import Papers.arxiv_2209_11289.MaximumApproachOptimality

/-!
# Complete Two-Phase Optimal Control Solution

This module formalizes Section V (`Complete Solution`) of `arXiv:2209.11289v1`,
synthesizing the complete two-phase optimal control solution across the exhaustive partition
`ℬ₁ ⊔ ℬ₂ ⊔ ℬ₃` of the pre-contact right-half-plane state space.

## Main declarations

- `Papers.arxiv_2209_11289.case2Bearing`,
  `Papers.arxiv_2209_11289.case2OptimalHeadingPhase2`: quadrant-preserving Phase-II contact
  bearing `atan2(x_O - x_I, y_O - y_I)` and optimal Phase-II heading
  `optimalHeadingPhase2 α (case2Bearing α R x₀)` for region `ℬ₂`.
- `Papers.arxiv_2209_11289.complete_solution_phase1`,
  `Papers.arxiv_2209_11289.complete_solution_phase2`: complete two-phase optimal control
  synthesis theorems across `regionB1`, `regionB2`, and `regionB3`.

## Source correspondence

Compiled TeX in `main.tex` (`arXiv:2209.11289v1`):
- `\label{sec:CompleteSolution}`, `\label{eq:solution_phase1}`:
  `complete_solution_phase1`.
- `\label{thm:solution_phase2}`, `\label{eq:solution_phase2b}`: `case2Bearing`,
  `case2OptimalHeadingPhase2`, `complete_solution_phase2`.

## Formalization Notes

Section V (`\label{thm:solution_phase1}` and `\label{thm:solution_phase2}`) contains three
statement discrepancies relative to the paper's derivations in Sections III–IV and numerical tables
in Section VI (witnessed on Scenarios B and C in `Papers/arxiv_2209_11289/Scenarios.lean` and
documented in `README.md#formalization-notes`):
1. **Case 2 observation-time denominator in `\label{eq:solution_phase1}`**: the typeset formula in
   Theorem 1 writes `(2R / (1 - α))(α + (y_O - y_I) / R)`, whereas Lemma 11 and the Scenario B
   numerical value `t_obs = 7.4276` in Table II
   use `2R / (1 - α²)`. `complete_solution_phase1` proves the `1 - α²` formula.
2. **Two-argument quadrant bearing in `\label{thm:solution_phase2}`**: Theorem 2 writes
   `λ_{TO,2} = tan⁻¹((x_O - x_I) / (y_O - y_I))`. Whenever `y_O < y_I`—which occurs in Scenario B
   where `y_O = 2 < 2.26303 = y_I`—the observer is south-east of the target at contact
   (`λ_{TO,2} ∈ (π / 2, π)`), whereas single-argument `Real.arctan` returns a negative angle in
   `(-π / 2, 0)` corresponding to the opposite point on the circle (`ψ_{O,2} ≈ 78.88°` instead of
   Table II's `104.4560°`). `case2Bearing` uses two-argument `planarBearing`.
3. **Case 3 interior headings in `\label{eq:solution_phase1}` and `\label{eq:solution_phase2b}`**:
   single unswitched constant-heading Phase-I motion is optimal at the two endpoints
   `{case3HeadingLo, case3HeadingHi}`, while interior headings in
   `[case3HeadingLo, case3HeadingHi]` achieve `maxObservationTime` under the two-stage
   intercept-then-align maneuver switching to `ψ = π / 2` upon reaching `x_O = 0`. Both regimes
   are included in `complete_solution_phase1` and `complete_solution_phase2`.
-/

public section

namespace Papers.arxiv_2209_11289

open EuclideanGeometry MeasureTheory Set
open scoped Real EuclideanSpace

/-! ### Case 2 contact bearing and Phase-II optimal heading definitions -/

/-- Quadrant-preserving relative contact bearing `λ_{TO,2} = atan2(x_O - x_I, y_O - y_I)` at the
initiation of Phase II when `x₀ ∈ regionB2 α R`. -/
noncomputable def case2Bearing (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  planarBearing (x₀ 0 - case2ContactX α R x₀) (x₀ 1 - case2ContactY α R x₀)

/-- Definitional formula for `case2Bearing`. -/
lemma case2Bearing_def (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    case2Bearing α R x₀ =
      planarBearing (x₀ 0 - case2ContactX α R x₀) (x₀ 1 - case2ContactY α R x₀) := by
  rfl

/-- Optimal Phase-II observer heading `ψ*_{O,2} = optimalHeadingPhase2 α (case2Bearing α R x₀)` for
an initial state `x₀ ∈ regionB2 α R`. -/
noncomputable def case2OptimalHeadingPhase2 (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  optimalHeadingPhase2 α (case2Bearing α R x₀)

/-- Definitional formula for `case2OptimalHeadingPhase2`. -/
lemma case2OptimalHeadingPhase2_def (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    case2OptimalHeadingPhase2 α R x₀ = optimalHeadingPhase2 α (case2Bearing α R x₀) := by
  rfl

/-! ### Section V: Complete Two-Phase Optimal Control Solution -/

/-- **Complete Phase-I Optimal Control Solution**: for any
pre-contact right-half-plane initial state `x₀` (`0 < α < 1`, `0 < R`, `0 ≤ x₀ 0`,
`R < dist (observerPos x₀) (targetPos x₀)`):
1. `x₀` belongs to `regionB1 α R`, `regionB2 α R`, or `regionB3 α R`, and these three regions are
   pairwise disjoint;
2. If `x₀ ∈ regionB1 α R`, `optimalObservationTime α R x₀ = 0` and every achievable observation
   duration from `x₀` vanishes;
3. If `x₀ ∈ regionB2 α R`, `optimalObservationTime α R x₀` equals
   `(2R / (1 - α²))(α + (y_O - y_I) / R)`, and the two-stage constant-heading rollout with Phase-I
   heading `case2Heading α = arccos α + π / 2` over `[0, case2ApproachTime α R x₀]` and Phase-II
   heading `case2OptimalHeadingPhase2 α R x₀` attains `optimalObservationTime α R x₀`;
4. If `x₀ ∈ regionB3 α R`, `optimalObservationTime α R x₀ = maxObservationTime α R = 2R / (1 - α)`,
   attained both by single constant-heading Phase-I motion at either boundary heading in
   `{case3HeadingLo α R x₀, case3HeadingHi α R x₀}` and (when `0 < x₀ 0`) by two-stage
   intercept-then-align motion for every heading in
   `[case3HeadingLo α R x₀, case3HeadingHi α R x₀]`. -/
theorem complete_solution_phase1 {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hx₀ : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀)) :
    ((x₀ ∈ regionB1 α R ∨ x₀ ∈ regionB2 α R ∨ x₀ ∈ regionB3 α R) ∧
      Disjoint (regionB1 α R) (regionB2 α R) ∧
      Disjoint (regionB2 α R) (regionB3 α R) ∧
      Disjoint (regionB1 α R) (regionB3 α R)) ∧
    (x₀ ∈ regionB1 α R →
      optimalObservationTime α R x₀ = 0 ∧
        ∀ d ∈ achievableObservationDurations α R x₀, d = 0) ∧
    (x₀ ∈ regionB2 α R →
      optimalObservationTime α R x₀ =
        (2 * R / (1 - α ^ 2)) * (α + (x₀ 1 - case2ContactY α R x₀) / R) ∧
      let t₂ := case2ApproachTime α R x₀
      let t_f := t₂ + optimalObservationTime α R x₀
      let ψ₁ := case2Heading α
      let ψ₂ := case2OptimalHeadingPhase2 α R x₀
      let x := surveillanceTwoStageRollout α x₀ 0 t₂ ψ₁ ψ₂
      IsSurveillanceTrajectoryOn α x (fun t ↦ if t ≤ t₂ then ψ₁ else ψ₂) 0 t_f ∧
        (∀ t ∈ Icc t₂ t_f, x t ∈ surveillanceObservationSet R) ∧
        t_f - t₂ = optimalObservationTime α R x₀) ∧
    (x₀ ∈ regionB3 α R →
      optimalObservationTime α R x₀ = maxObservationTime α R ∧
      (∀ ψ₁ ∈ ({case3HeadingLo α R x₀, case3HeadingHi α R x₀} : Set ℝ),
        let t₂ := case3ApproachTime α R x₀ ψ₁
        let t_f := t₂ + maxObservationTime α R
        let x := surveillanceTwoStageRollout α x₀ 0 t₂ ψ₁ (Real.pi / 2)
        IsSurveillanceTrajectoryOn α x (fun t ↦ if t ≤ t₂ then ψ₁ else Real.pi / 2) 0 t_f ∧
          (∀ t ∈ Icc t₂ t_f, x t ∈ surveillanceObservationSet R) ∧
          t_f - t₂ = optimalObservationTime α R x₀) ∧
      (0 < x₀ 0 → ∀ ψ₁ ∈ Icc (case3HeadingLo α R x₀) (case3HeadingHi α R x₀),
        let t_axis := case3AxisTime α x₀ ψ₁
        let t₂ := case3AlignContactTime α R x₀ ψ₁
        let t_f := t₂ + maxObservationTime α R
        let x := surveillanceTwoStageRollout α x₀ 0 t_axis ψ₁ (Real.pi / 2)
        IsSurveillanceTrajectoryOn α x (fun t ↦ if t ≤ t_axis then ψ₁ else Real.pi / 2) 0 t_f ∧
          (∀ t ∈ Icc t₂ t_f, x t ∈ surveillanceObservationSet R) ∧
          t_f - t₂ = optimalObservationTime α R x₀)) := by
  have huniv : x₀ ∈ regionB1 α R ∪ regionB2 α R ∪ regionB3 α R := by
    rw [regionB1_union_regionB2_union_regionB3_eq_univ hα₀.le hα₁ hR]
    exact mem_univ x₀
  have hpart : x₀ ∈ regionB1 α R ∨ x₀ ∈ regionB2 α R ∨ x₀ ∈ regionB3 α R := by
    rcases huniv with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  refine ⟨⟨hpart, disjoint_regionB1_regionB2 α R, disjoint_regionB2_regionB3 α R,
    disjoint_regionB1_regionB3 hα₁ hR⟩, ?_, ?_, ?_⟩
  · intro hB1
    exact ⟨mem_regionB1_iff.mp hB1, fun d hd ↦
      observationDuration_eq_zero_of_mem_regionB1 hα₀.le hα₁ hR.le hB1 hd⟩
  · intro hB2
    have hopt := optimalObservationTime_eq_of_mem_regionB2 hα₀ hα₁ hR hx₀ hesc hB2
    have hc2 := constant_heading_optimal_of_mem_regionB2 hα₀ hα₁ hR hx₀ hesc hB2
    dsimp only at hc2 ⊢
    rcases hc2 with ⟨-, -, -, -, -, -, -, -, htraj, hobs, hdur⟩
    exact ⟨hopt, htraj, hobs, hdur⟩
  · intro hB3
    refine ⟨mem_regionB3_iff.mp hB3, ?_, ?_⟩
    · intro ψ₁ hψ₁
      have hc3 := constant_heading_optimal_of_mem_regionB3_endpoints hα₀ hα₁ hR hx₀ hesc hB3 hψ₁
      dsimp only at hc3 ⊢
      rcases hc3 with ⟨-, -, -, -, -, htraj, hobs, -, hdur⟩
      exact ⟨htraj, hobs, hdur⟩
    · intro hx_pos ψ₁ hψ₁
      have hc3 := twoStage_heading_optimal_of_mem_regionB3_Icc hα₀ hα₁ hR hx_pos hesc hB3 hψ₁
      dsimp only at hc3 ⊢
      rcases hc3 with ⟨-, -, -, -, -, -, htraj, hobs, -, hdur⟩
      exact ⟨htraj, hobs, hdur⟩

/-- **Complete Phase-II Heading and Approach-Time Solution**: for
any pre-contact right-half-plane initial state `x₀` (`0 < α < 1`, `0 < R`, `0 ≤ x₀ 0`,
`R < dist (observerPos x₀) (targetPos x₀)`):
1. In `regionB1 α R`, `optimalObservationTime α R x₀ = 0`, and in the strict exterior of the
   decision line (`R < decisionLineSignedDist α x₀` or `α x_O + √(1 - α²)(y_O - y_T) ≤ 0`), no
   admissible trajectory ever contacts `surveillanceObservationSet R` (`t_apr = ∞`);
2. In `regionB2 α R`, first contact occurs at `t₂ = case2ApproachTime α R x₀ > 0` with contact
   bearing `targetObserverBearing (x t₂) = case2Bearing α R x₀`, and Phase-II constant heading
   `case2OptimalHeadingPhase2 α R x₀` maintains strict interior disk invariance on
   `(t₂, t₂ + optimalObservationTime α R x₀)` and attains `optimalObservationTime α R x₀`;
3. In `regionB3 α R`, each boundary heading `ψ₁ ∈ {case3HeadingLo α R x₀, case3HeadingHi α R x₀}`
   achieves first contact at `t₂ = case3ApproachTime α R x₀ ψ₁ > 0` with zero bearing and Phase-II
   heading `optimalHeadingPhase2 α 0 = π / 2`, while for `0 < x₀ 0` any heading in
   `[case3HeadingLo α R x₀, case3HeadingHi α R x₀]` under two-stage alignment contacts at
   `t₂ = case3AlignContactTime α R x₀ ψ₁` with zero bearing and Phase-II heading `π / 2`. -/
theorem complete_solution_phase2 {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hx₀ : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀)) :
    (x₀ ∈ regionB1 α R →
      optimalObservationTime α R x₀ = 0 ∧
      ((R < decisionLineSignedDist α x₀ ∨
          α * x₀ 0 + Real.sqrt (1 - α ^ 2) * (x₀ 1 - x₀ 2) ≤ 0) →
        ∀ (t_f : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)) (ψ : ℝ → ℝ),
          IsSurveillanceTrajectoryOn α x ψ 0 t_f → x 0 = x₀ →
          ∀ t ∈ Icc 0 t_f, x t ∈ surveillanceEscapeSet R)) ∧
    (x₀ ∈ regionB2 α R →
      let t₂ := case2ApproachTime α R x₀
      let t_f := t₂ + optimalObservationTime α R x₀
      let ψ₁ := case2Heading α
      let ψ₂ := case2OptimalHeadingPhase2 α R x₀
      let x := surveillanceTwoStageRollout α x₀ 0 t₂ ψ₁ ψ₂
      0 < t₂ ∧
        (x₀ 2 = 0 →
          t₂ = Real.sqrt (case2ContactX α R x₀ ^ 2 + case2ContactY α R x₀ ^ 2) /
            Real.sqrt (1 - α ^ 2)) ∧
        (∀ t ∈ Ico 0 t₂, x t ∈ surveillanceEscapeSet R) ∧
        dist (observerPos (x t₂)) (targetPos (x t₂)) = R ∧
        targetObserverBearing (x t₂) = case2Bearing α R x₀ ∧
        optimalHeadingPhase2 α (targetObserverBearing (x t₂)) = ψ₂ ∧
        (∀ t ∈ Ioo t₂ t_f, dist (observerPos (x t)) (targetPos (x t)) < R) ∧
        dist (observerPos (x t_f)) (targetPos (x t_f)) = R) ∧
    (x₀ ∈ regionB3 α R →
      optimalHeadingPhase2 α 0 = Real.pi / 2 ∧
      (∀ ψ₁ ∈ ({case3HeadingLo α R x₀, case3HeadingHi α R x₀} : Set ℝ),
        let t₂ := case3ApproachTime α R x₀ ψ₁
        let x := surveillanceTwoStageRollout α x₀ 0 t₂ ψ₁ (Real.pi / 2)
        0 < t₂ ∧
          (∀ t ∈ Ico 0 t₂, x t ∈ surveillanceEscapeSet R) ∧
          targetObserverBearing (x t₂) = 0 ∧
          optimalHeadingPhase2 α (targetObserverBearing (x t₂)) = Real.pi / 2) ∧
      (0 < x₀ 0 → ∀ ψ₁ ∈ Icc (case3HeadingLo α R x₀) (case3HeadingHi α R x₀),
        let t_axis := case3AxisTime α x₀ ψ₁
        let t₂ := case3AlignContactTime α R x₀ ψ₁
        let x := surveillanceTwoStageRollout α x₀ 0 t_axis ψ₁ (Real.pi / 2)
        0 < t_axis ∧ t_axis ≤ t₂ ∧
          targetObserverBearing (x t₂) = 0 ∧
          optimalHeadingPhase2 α (targetObserverBearing (x t₂)) = Real.pi / 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hB1
    refine ⟨mem_regionB1_iff.mp hB1, fun hstrict t_f x ψ htraj hx_init ↦
      forall_mem_escapeSet_of_strictly_below_decisionLine hα₀ hα₁ hR hx₀ hesc hstrict htraj hx_init⟩
  · intro hB2
    dsimp only
    set t₂ := case2ApproachTime α R x₀
    set ψ₁ := case2Heading α
    set ψ₂ := case2OptimalHeadingPhase2 α R x₀
    set x := surveillanceTwoStageRollout α x₀ 0 t₂ ψ₁ ψ₂
    have hc2 := constant_heading_optimal_of_mem_regionB2 hα₀ hα₁ hR hx₀ hesc hB2
    dsimp only at hc2
    change 0 < t₂ ∧ (∀ t ∈ Ico 0 t₂, x t ∈ surveillanceEscapeSet R) ∧
      x t₂ 0 = x₀ 0 - case2ContactX α R x₀ ∧
      x t₂ 1 - x t₂ 2 = x₀ 1 - case2ContactY α R x₀ ∧
      dist (observerPos (x t₂)) (targetPos (x t₂)) = R ∧
      targetObserverBearing (x t₂) = case2Bearing α R x₀ ∧ _ at hc2
    rcases hc2 with ⟨ht₂_pos, hesc_pre, hxt₂_0, hxt₂_12, hbdy_t₂, hbear_t₂, -⟩
    have hψ₂_eq : optimalHeadingPhase2 α (targetObserverBearing (x t₂)) = ψ₂ := by
      rw [hbear_t₂]
      rfl
    have hopt_pos : 0 < optimalObservationTime α R x₀ := (mem_regionB2_iff.mp hB2).1
    have hopt_formula := optimalObservationTime_eq_of_mem_regionB2 hα₀ hα₁ hR hx₀ hesc hB2
    have hcos_bear : Real.cos (targetObserverBearing (x t₂)) =
        (x₀ 1 - case2ContactY α R x₀) / R := by
      rw [cos_targetObserverBearing hbdy_t₂ hR, hxt₂_12]
    have hα_add_cos_pos : 0 < α + Real.cos (targetObserverBearing (x t₂)) := by
      have h1α2 : 0 < 1 - α ^ 2 := by nlinarith
      have h2R : 0 < 2 * R / (1 - α ^ 2) := div_pos (by linarith) h1α2
      rw [hcos_bear]
      rw [hopt_formula] at hopt_pos
      exact pos_of_mul_pos_right hopt_pos h2R.le
    have hopt_eq_p2 : optimalObservationTime α R x₀ =
        phase2ObservationTime α R (targetObserverBearing (x t₂)) := by
      rw [phase2ObservationTime_of_nonneg hα₀.le hα₁ hR.le hα_add_cos_pos.le,
        phase2ObservationFormula_def, hcos_bear, hopt_formula]
      ring
    have hx_t₂_roll : x t₂ = surveillanceRollout α x₀ 0 ψ₁ t₂ :=
      surveillanceTwoStageRollout_of_le α x₀ 0 t₂ ψ₁ ψ₂ le_rfl
    have hinvar : ∀ t ∈ Ioo t₂ (t₂ + optimalObservationTime α R x₀),
        dist (observerPos (x t)) (targetPos (x t)) < R := by
      intro t ht
      have hx_ge : x t = surveillanceRollout α (x t₂) t₂
          (optimalHeadingPhase2 α (targetObserverBearing (x t₂))) t := by
        rw [hψ₂_eq, hx_t₂_roll]
        exact surveillanceTwoStageRollout_of_ge α x₀ 0 t₂ ψ₁ ψ₂ ht.1.le
      rw [hx_ge]
      refine surveillanceRollout_optimalHeadingPhase2_strict_invariance hα₀ hα₁ hR hbdy_t₂
        hα_add_cos_pos t₂ t ?_
      rwa [← hopt_eq_p2]
    have hterm : dist (observerPos (x (t₂ + optimalObservationTime α R x₀)))
        (targetPos (x (t₂ + optimalObservationTime α R x₀))) = R := by
      have hge : t₂ ≤ t₂ + optimalObservationTime α R x₀ := le_add_of_nonneg_right hopt_pos.le
      have hx_tf : x (t₂ + optimalObservationTime α R x₀) =
          surveillanceRollout α (x t₂) t₂
            (optimalHeadingPhase2 α (targetObserverBearing (x t₂)))
            (t₂ + phase2ObservationTime α R (targetObserverBearing (x t₂))) := by
        conv_lhs => rw [show x (t₂ + optimalObservationTime α R x₀) =
          surveillanceTwoStageRollout α x₀ 0 t₂ ψ₁ ψ₂
            (t₂ + optimalObservationTime α R x₀) from rfl]
        rw [surveillanceTwoStageRollout_of_ge α x₀ 0 t₂ ψ₁ ψ₂ hge, ← hx_t₂_roll, hψ₂_eq,
          hopt_eq_p2]
      rw [hx_tf]
      exact surveillanceRollout_optimalHeadingPhase2_terminal_boundary hα₀ hα₁ hR hbdy_t₂
        hα_add_cos_pos.le t₂
    exact ⟨ht₂_pos, fun hx₂0 ↦ case2ApproachTime_target_zero α R hx₂0, hesc_pre, hbdy_t₂,
      hbear_t₂, hψ₂_eq, hinvar, hterm⟩
  · intro hB3
    refine ⟨optimalHeadingPhase2_zero α, ?_, ?_⟩
    · intro ψ₁ hψ₁
      have hc3 := constant_heading_optimal_of_mem_regionB3_endpoints hα₀ hα₁ hR hx₀ hesc hB3 hψ₁
      dsimp only at hc3 ⊢
      rcases hc3 with ⟨ht₂_pos, hesc_pre, -, -, hbear0, -, -, -, -⟩
      refine ⟨ht₂_pos, hesc_pre, hbear0, ?_⟩
      rw [hbear0, optimalHeadingPhase2_zero]
    · intro hx_pos ψ₁ hψ₁
      have hc3 := twoStage_heading_optimal_of_mem_regionB3_Icc hα₀ hα₁ hR hx_pos hesc hB3 hψ₁
      dsimp only at hc3 ⊢
      rcases hc3 with ⟨ht_axis, hle, -, -, -, hbear0, -, -, -, -⟩
      refine ⟨ht_axis, hle, hbear0, ?_⟩
      rw [hbear0, optimalHeadingPhase2_zero]

end Papers.arxiv_2209_11289
end
