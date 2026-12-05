module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Misha Bialy, "Effective rigidity away from the boundary for centrally-symmetric billiards",
arXiv:2209.12743, https://arxiv.org/abs/2209.12743 (published in Ergodic Theory and Dynamical
Systems, https://doi.org/10.1017/etds.2023.70). Original paper copyright (c) 2022 Misha Bialy,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Dynamics.Billiard.JacobiHopf
public import Papers.arxiv_2209_12743.BetweenRegion
public import Papers.arxiv_2209_12743.IntegralInequality

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Effective Rigidity Away from the Boundary for Centrally-Symmetric Billiards

This module formalizes Section 1 (Theorem `\label{main1}`, Corollary `\label{circle}`,
Corollary `\label{main2}`, and Corollary `\label{cor:vertical}`) and Section 3 (Equations
`\label{eq:I-negative}`, and `\label{eq:RHSEffectiveBound}`) of Misha Bialy's
paper *Effective rigidity away from the boundary for centrally-symmetric billiards*
(`arXiv:2209.12743`).

## Main declarations

- `Papers.arxiv_2209_12743.phaseStrip`,
  `Papers.arxiv_2209_12743.locallyMaxBetweenRegion`,
  `Papers.arxiv_2209_12743.nonMaximizingBetweenRegion`,
  `Papers.arxiv_2209_12743.hopfIntegrand`: the fundamental period strip
  $\mathbb{R} \times [0, 2\pi)$, the locally maximizing subset
  $\mathcal{M}_{\mathcal{B}} = \mathcal{M} \cap \mathcal{B}$, its complement
  $\Delta_{\mathcal{B}} = \mathcal{B} \setminus \mathcal{M}_{\mathcal{B}}$, and the E. Hopf
  integrand $h''(\psi)\sin\delta$ in $(p, \varphi)$ coordinates.
- `Papers.arxiv_2209_12743.integral_strip_locallyMaxBetweenRegion_hopfIntegrand_nonpos`,
  `Papers.arxiv_2209_12743.integral_strip_betweenRegion_le_nonMaximizing`,
  `Papers.arxiv_2209_12743.integral_strip_betweenRegion_hopfIntegrand_eq_I`,
  `Papers.arxiv_2209_12743.integral_strip_nonMaximizing_le_two_div_minCurvature`: Section 3
  Hopf integral bounds.
- `Papers.arxiv_2209_12743.effective_rigidity_isoperimetric_defect`: **Theorem `\label{main1}`**,
  establishing $\frac{3\beta}{16}(P^2 - 4\pi A) \le \mu(\Delta_{\mathcal{B}})$.
- `Papers.arxiv_2209_12743.nonMaximizingBetweenRegion_eq_empty_iff_isCircle`,
  `Papers.arxiv_2209_12743.locallyMaxBetweenRegion_eq_betweenRegion_iff_isCircle`:
  **Corollary `\label{circle}`** characterizing circular billiard tables by full local maximality
  on $\mathcal{B}$.
- `Papers.arxiv_2209_12743.isCircle_of_invariant_nonvertical_lineField`:
  **Corollary `\label{main2}`** (dynamical line-field rigidity on $\mathcal{B}$).
- `Papers.arxiv_2209_12743.exists_conjugate_point_in_betweenRegion_of_not_isCircle`:
  **Corollary `\label{cor:vertical}`** (existence of conjugate points inside $\mathcal{B}$ for
  any non-circular centrally-symmetric billiard table).
- `Papers.arxiv_2209_12743.circle_nonMaximizingBetweenRegion_eq_empty`,
  `Papers.arxiv_2209_12743.ellipse_nonMaximizingBetweenRegion_nonempty_of_ne`: concrete circle
  equality and non-circular ellipse non-vacuity witnesses.

## Source correspondence

- Section 1: `effective_rigidity_isoperimetric_defect`.
- Section 1: `nonMaximizingBetweenRegion_eq_empty_iff_isCircle`,
  `locallyMaxBetweenRegion_eq_betweenRegion_iff_isCircle`.
- Section 1: `isCircle_of_invariant_nonvertical_lineField`.
- Section 1: `exists_conjugate_point_in_betweenRegion_of_not_isCircle`.
- Section 3:
  `integral_strip_locallyMaxBetweenRegion_hopfIntegrand_nonpos`,
  `integral_strip_betweenRegion_le_nonMaximizing`,
  `integral_strip_nonMaximizing_le_two_div_minCurvature`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_12743

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Real RealInnerProductSpace

/-! ### Part 1: Period Strip, `M_B`, `Δ_B`, and Finiteness of Measure -/

/-- Fundamental period strip `{z ∈ S | z.2 ∈ [0, 2π)}` representing a `2π`-periodic subset
`S ⊆ ℝ × ℝ` on the phase cylinder. -/
def phaseStrip (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {z ∈ S | z.2 ∈ Ico 0 (2 * Real.pi)}

theorem phaseStrip_def (S : Set (ℝ × ℝ)) :
    phaseStrip S = {z ∈ S | z.2 ∈ Ico 0 (2 * Real.pi)} := rfl

@[simp, grind =]
theorem mem_phaseStrip_iff {S : Set (ℝ × ℝ)} {z : ℝ × ℝ} :
    z ∈ phaseStrip S ↔ z ∈ S ∧ z.2 ∈ Ico 0 (2 * Real.pi) := Iff.rfl

/-- The locally maximizing subset `M_B := M ∩ B` of `betweenRegion γ α`. -/
noncomputable def locallyMaxBetweenRegion (γ : Geometry.SupportConvexCurve)
    (α : FourPeriodicInvariantCurve γ) : Set (ℝ × ℝ) :=
  Dynamics.locallyMaxSet γ.h ∩ betweenRegion γ α

theorem locallyMaxBetweenRegion_def (γ : Geometry.SupportConvexCurve)
    (α : FourPeriodicInvariantCurve γ) :
    locallyMaxBetweenRegion γ α = Dynamics.locallyMaxSet γ.h ∩ betweenRegion γ α := rfl

@[simp, grind =]
theorem mem_locallyMaxBetweenRegion_iff {γ : Geometry.SupportConvexCurve}
    {α : FourPeriodicInvariantCurve γ} {z : ℝ × ℝ} :
    z ∈ locallyMaxBetweenRegion γ α ↔ z ∈ Dynamics.locallyMaxSet γ.h ∧ z ∈ betweenRegion γ α :=
  Iff.rfl

/-- The non-maximizing complement `Δ_B := B \ M_B` inside `betweenRegion γ α`. -/
noncomputable def nonMaximizingBetweenRegion (γ : Geometry.SupportConvexCurve)
    (α : FourPeriodicInvariantCurve γ) : Set (ℝ × ℝ) :=
  betweenRegion γ α \ locallyMaxBetweenRegion γ α

theorem nonMaximizingBetweenRegion_def (γ : Geometry.SupportConvexCurve)
    (α : FourPeriodicInvariantCurve γ) :
    nonMaximizingBetweenRegion γ α = betweenRegion γ α \ locallyMaxBetweenRegion γ α := rfl

@[simp, grind =]
theorem mem_nonMaximizingBetweenRegion_iff {γ : Geometry.SupportConvexCurve}
    {α : FourPeriodicInvariantCurve γ} {z : ℝ × ℝ} :
    z ∈ nonMaximizingBetweenRegion γ α ↔
      z ∈ betweenRegion γ α ∧ z ∉ Dynamics.locallyMaxSet γ.h := by
  simp [nonMaximizingBetweenRegion_def, locallyMaxBetweenRegion_def]

/-- `locallyMaxBetweenRegion γ α` is Borel measurable. -/
theorem measurableSet_locallyMaxBetweenRegion {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) : MeasurableSet (locallyMaxBetweenRegion γ α) :=
  (Dynamics.measurableSet_locallyMaxSet γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos).inter
    (measurableSet_betweenRegion α)

/-- `nonMaximizingBetweenRegion γ α` is Borel measurable. -/
theorem measurableSet_nonMaximizingBetweenRegion {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) : MeasurableSet (nonMaximizingBetweenRegion γ α) :=
  (measurableSet_betweenRegion α).diff (measurableSet_locallyMaxBetweenRegion α)

/-- `locallyMaxBetweenRegion γ α` is contained in `Dynamics.billiardPhaseSpace γ.h`. -/
theorem locallyMaxBetweenRegion_subset_phaseSpace {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) :
    locallyMaxBetweenRegion γ α ⊆ Dynamics.billiardPhaseSpace γ.h :=
  fun _ hz ↦ hz.1.1

/-- `nonMaximizingBetweenRegion γ α` is contained in `Dynamics.billiardPhaseSpace γ.h`. -/
theorem nonMaximizingBetweenRegion_subset_phaseSpace {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) :
    nonMaximizingBetweenRegion γ α ⊆ Dynamics.billiardPhaseSpace γ.h :=
  fun _ hz ↦ hz.1.1

/-- `locallyMaxBetweenRegion γ α` is invariant under `Dynamics.billiardMap γ.h`. -/
theorem locallyMaxBetweenRegion_invariant {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (z : ℝ × ℝ) :
    z ∈ locallyMaxBetweenRegion γ α ↔
      Dynamics.billiardMap γ.h z ∈ locallyMaxBetweenRegion γ α := by
  rw [mem_locallyMaxBetweenRegion_iff, mem_locallyMaxBetweenRegion_iff,
    Dynamics.mem_locallyMaxSet_iff, Dynamics.mem_locallyMaxSet_iff,
    Dynamics.isLocallyMaxOrbit_billiardMap_iff γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos,
    betweenRegion_invariant α]

/-- `nonMaximizingBetweenRegion γ α` is invariant under `Dynamics.billiardMap γ.h`. -/
theorem nonMaximizingBetweenRegion_invariant {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (z : ℝ × ℝ) :
    z ∈ nonMaximizingBetweenRegion γ α ↔
      Dynamics.billiardMap γ.h z ∈ nonMaximizingBetweenRegion γ α := by
  rw [mem_nonMaximizingBetweenRegion_iff, mem_nonMaximizingBetweenRegion_iff,
    Dynamics.mem_locallyMaxSet_iff, Dynamics.mem_locallyMaxSet_iff,
    Dynamics.isLocallyMaxOrbit_billiardMap_iff γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos,
    betweenRegion_invariant α]

/-- `2π`-periodicity of `locallyMaxBetweenRegion γ α`. -/
theorem locallyMaxBetweenRegion_periodic {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (p φ : ℝ) :
    (p, φ + 2 * Real.pi) ∈ locallyMaxBetweenRegion γ α ↔ (p, φ) ∈ locallyMaxBetweenRegion γ α := by
  rw [mem_locallyMaxBetweenRegion_iff, mem_locallyMaxBetweenRegion_iff,
    Dynamics.mem_locallyMaxSet_iff, Dynamics.mem_locallyMaxSet_iff,
    Dynamics.isLocallyMaxOrbit_add_two_pi_iff
      γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos,
    betweenRegion_periodic α]

/-- `2π`-periodicity of `nonMaximizingBetweenRegion γ α`. -/
theorem nonMaximizingBetweenRegion_periodic {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (p φ : ℝ) :
    (p, φ + 2 * Real.pi) ∈ nonMaximizingBetweenRegion γ α ↔
      (p, φ) ∈ nonMaximizingBetweenRegion γ α := by
  rw [mem_nonMaximizingBetweenRegion_iff, mem_nonMaximizingBetweenRegion_iff,
    Dynamics.mem_locallyMaxSet_iff, Dynamics.mem_locallyMaxSet_iff,
    Dynamics.isLocallyMaxOrbit_add_two_pi_iff
      γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos,
    betweenRegion_periodic α]

/-- Disjoint decomposition `phaseStrip B = phaseStrip M_B ∪ phaseStrip Δ_B`. -/
theorem phaseStrip_betweenRegion_eq_union {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) :
    phaseStrip (betweenRegion γ α) =
      phaseStrip (locallyMaxBetweenRegion γ α) ∪ phaseStrip (nonMaximizingBetweenRegion γ α) := by
  ext z; simp only [mem_phaseStrip_iff, mem_union, mem_locallyMaxBetweenRegion_iff,
    mem_nonMaximizingBetweenRegion_iff]
  tauto

/-- Disjointness of `phaseStrip M_B` and `phaseStrip Δ_B`. -/
theorem disjoint_phaseStrip_locallyMax_nonMaximizing {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) :
    Disjoint (phaseStrip (locallyMaxBetweenRegion γ α))
      (phaseStrip (nonMaximizingBetweenRegion γ α)) := by
  refine disjoint_left.mpr fun z h1 h2 ↦ ?_
  rw [mem_phaseStrip_iff, mem_nonMaximizingBetweenRegion_iff] at h2
  exact h2.1.2 (mem_phaseStrip_iff.mp h1).1.1

private lemma shift_to_Ico_zero_two_pi (ψ : ℝ) :
    ∃ k : ℤ, ψ - (k : ℝ) * (2 * Real.pi) ∈ Ico 0 (2 * Real.pi) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := ⌊ψ / (2 * Real.pi)⌋
  refine ⟨k, ?_, ?_⟩
  · have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (ψ / (2 * Real.pi)))
    linarith
  · have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (ψ / (2 * Real.pi)))
    linarith

/-- `phaseStrip (betweenRegion γ α)` has finite Lebesgue measure. -/
theorem volume_phaseStrip_betweenRegion_lt_top {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) :
    volume (phaseStrip (betweenRegion γ α)) < ⊤ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).bddAbove_image
    γ.continuous_h.norm.continuousOn
  have hbound : ∀ φ : ℝ, |γ.h φ| ≤ max M 0 := fun φ ↦ by
    obtain ⟨k, hk⟩ := shift_to_Ico_zero_two_pi φ
    set ψ := φ - (k : ℝ) * (2 * Real.pi)
    have hper : γ.h φ = γ.h ψ := by
      conv_lhs => rw [show φ = ψ + (k : ℝ) * (2 * Real.pi) by dsimp [ψ]; ring]
      exact γ.periodic_h.int_mul k ψ
    rw [hper]
    exact (hM ⟨ψ, Ico_subset_Icc_self hk, rfl⟩).trans (le_max_left M 0)
  set R : ℝ := max M 0
  have hsub : phaseStrip (betweenRegion γ α) ⊆ Icc (-R) R ×ˢ Icc 0 (2 * Real.pi) := by
    rintro ⟨p, φ⟩ ⟨⟨hzU, _, _⟩, hφ⟩
    rw [Dynamics.mem_billiardPhaseSpace_iff] at hzU
    have h1 := (abs_le.mp (hbound φ)).2
    have h2 := (abs_le.mp (hbound (φ + Real.pi))).2
    exact ⟨⟨by linarith [hzU.1], by linarith [hzU.2]⟩, Ico_subset_Icc_self hφ⟩
  calc volume (phaseStrip (betweenRegion γ α))
      ≤ volume (Icc (-R) R ×ˢ Icc 0 (2 * Real.pi)) := measure_mono hsub
    _ = volume (Icc (-R) R) * volume (Icc (0 : ℝ) (2 * Real.pi)) :=
        Measure.prod_prod (Icc (-R) R) (Icc 0 (2 * Real.pi))
    _ < ⊤ := ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top

/-- `phaseStrip (locallyMaxBetweenRegion γ α)` has finite Lebesgue measure. -/
theorem volume_phaseStrip_locallyMaxBetweenRegion_lt_top {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) :
    volume (phaseStrip (locallyMaxBetweenRegion γ α)) < ⊤ :=
  (measure_mono fun (z : ℝ × ℝ) (hz : z ∈ phaseStrip (locallyMaxBetweenRegion γ α)) ↦
    And.intro hz.1.2 hz.2).trans_lt (volume_phaseStrip_betweenRegion_lt_top α)

/-- `phaseStrip (nonMaximizingBetweenRegion γ α)` has finite Lebesgue measure. -/
theorem volume_phaseStrip_nonMaximizingBetweenRegion_lt_top {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) :
    volume (phaseStrip (nonMaximizingBetweenRegion γ α)) < ⊤ :=
  (measure_mono fun (z : ℝ × ℝ) (hz : z ∈ phaseStrip (nonMaximizingBetweenRegion γ α)) ↦
    And.intro hz.1.1 hz.2).trans_lt (volume_phaseStrip_betweenRegion_lt_top α)

/-! ### Part 2: E. Hopf Integrand and Section 3 Bounds -/

/-- The integrand $h''(\psi)\sin\delta$ expressed in symplectic $(p, \varphi)$ coordinates via
$(\psi, \delta) = \Phi_h^{-1}(p, \varphi)$. -/
noncomputable def hopfIntegrand (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) : ℝ :=
  deriv (deriv γ.h) (Dynamics.angularOfSymplectic γ.h z).1 *
    Real.sin (Dynamics.angularOfSymplectic γ.h z).2

theorem hopfIntegrand_def (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) :
    hopfIntegrand γ z =
      deriv (deriv γ.h) (Dynamics.angularOfSymplectic γ.h z).1 *
        Real.sin (Dynamics.angularOfSymplectic γ.h z).2 := rfl

@[simp, grind =]
theorem hopfIntegrand_apply (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) :
    hopfIntegrand γ z =
      deriv (deriv γ.h) (Dynamics.angularOfSymplectic γ.h z).1 *
        Real.sin (Dynamics.angularOfSymplectic γ.h z).2 := rfl

private lemma exists_uniform_bounds_h (γ : Geometry.SupportConvexCurve) :
    ∃ (C0 C1 C2 : ℝ), 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧
      (∀ ψ : ℝ, |γ.h ψ| ≤ C0) ∧
      (∀ ψ : ℝ, |deriv γ.h ψ| ≤ C1) ∧
      (∀ ψ : ℝ, |deriv (deriv γ.h) ψ| ≤ C2) := by
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).bddAbove_image
    γ.continuous_h.norm.continuousOn
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).bddAbove_image
    γ.continuous_deriv_h.norm.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).bddAbove_image
    γ.continuous_deriv_deriv_h.norm.continuousOn
  refine ⟨max M0 0, max M1 0, max M2 0, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    fun ψ ↦ ?_, fun ψ ↦ ?_, fun ψ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := shift_to_Ico_zero_two_pi ψ
    have hp : γ.h ψ = γ.h (ψ - (k : ℝ) * (2 * Real.pi)) := by
      conv_lhs => rw [show ψ = (ψ - (k : ℝ) * (2 * Real.pi)) + (k : ℝ) * (2 * Real.pi) by ring]
      exact γ.periodic_h.int_mul k _
    rw [hp]; exact (hM0 ⟨_, Ico_subset_Icc_self hk, rfl⟩).trans (le_max_left _ _)
  · obtain ⟨k, hk⟩ := shift_to_Ico_zero_two_pi ψ
    have hp : deriv γ.h ψ = deriv γ.h (ψ - (k : ℝ) * (2 * Real.pi)) := by
      conv_lhs => rw [show ψ = (ψ - (k : ℝ) * (2 * Real.pi)) + (k : ℝ) * (2 * Real.pi) by ring]
      exact γ.periodic_deriv_h.int_mul k _
    rw [hp]; exact (hM1 ⟨_, Ico_subset_Icc_self hk, rfl⟩).trans (le_max_left _ _)
  · obtain ⟨k, hk⟩ := shift_to_Ico_zero_two_pi ψ
    have hp : deriv (deriv γ.h) ψ = deriv (deriv γ.h) (ψ - (k : ℝ) * (2 * Real.pi)) := by
      conv_lhs => rw [show ψ = (ψ - (k : ℝ) * (2 * Real.pi)) + (k : ℝ) * (2 * Real.pi) by ring]
      exact γ.periodic_deriv_deriv_h.int_mul k _
    rw [hp]; exact (hM2 ⟨_, Ico_subset_Icc_self hk, rfl⟩).trans (le_max_left _ _)

private lemma angularOfSymplectic_add_two_pi (γ : Geometry.SupportConvexCurve) (p φ : ℝ) :
    Dynamics.angularOfSymplectic γ.h (p, φ + 2 * Real.pi) =
      ((Dynamics.angularOfSymplectic γ.h (p, φ)).1 + 2 * Real.pi,
        (Dynamics.angularOfSymplectic γ.h (p, φ)).2) := by
  by_cases hz : (p, φ) ∈ Dynamics.billiardPhaseSpace γ.h
  · have hz' : (p, φ + 2 * Real.pi) ∈ Dynamics.billiardPhaseSpace γ.h :=
      (Dynamics.mem_billiardPhaseSpace_add_two_pi γ.periodic_h p φ).mpr hz
    obtain ⟨hq, hqz⟩ := Dynamics.angularToSymplectic_angularOfSymplectic
      γ.contDiff_h γ.radiusOfCurvature_pos hz
    obtain ⟨hq', hqz'⟩ := Dynamics.angularToSymplectic_angularOfSymplectic
      γ.contDiff_h γ.radiusOfCurvature_pos hz'
    set q := Dynamics.angularOfSymplectic γ.h (p, φ)
    have hq_shift : (q.1 + 2 * Real.pi, q.2) ∈ Dynamics.angularStrip := hq
    have hΦ_shift : Dynamics.angularToSymplectic γ.h (q.1 + 2 * Real.pi, q.2) =
        (p, φ + 2 * Real.pi) := by
      have h1 : Dynamics.angularToSymplectic γ.h (q.1 + 2 * Real.pi, q.2) =
          ((Dynamics.angularToSymplectic γ.h q).1, (Dynamics.angularToSymplectic γ.h q).2 +
            2 * Real.pi) := by
        simp only [Dynamics.angularToSymplectic_apply, Dynamics.bmMomentumP_apply,
          γ.periodic_h q.1, γ.periodic_deriv_h q.1]
        ext <;> [rfl; ring]
      rw [h1, hqz]
    exact (Dynamics.bijOn_angularToSymplectic γ.contDiff_h γ.radiusOfCurvature_pos).injOn
      hq' hq_shift (hqz'.trans hΦ_shift.symm)
  · have hz' : (p, φ + 2 * Real.pi) ∉ Dynamics.billiardPhaseSpace γ.h :=
      fun h ↦ hz ((Dynamics.mem_billiardPhaseSpace_add_two_pi γ.periodic_h p φ).mp h)
    have hno : ¬ ∃ δ ∈ Ioo 0 Real.pi,
        Dynamics.bmMomentumP (γ.h (φ + δ)) (deriv γ.h (φ + δ)) δ = p := by
      rintro ⟨δ, hδ, hp⟩
      have himg : Dynamics.angularToSymplectic γ.h (φ + δ, δ) = (p, φ) := by
        ext <;> [exact hp; simp [Dynamics.angularToSymplectic_apply]]
      exact hz (himg ▸ Dynamics.mapsTo_angularToSymplectic γ.contDiff_h
        γ.radiusOfCurvature_pos hδ)
    have hno' : ¬ ∃ δ ∈ Ioo 0 Real.pi,
        Dynamics.bmMomentumP (γ.h (φ + 2 * Real.pi + δ))
          (deriv γ.h (φ + 2 * Real.pi + δ)) δ = p := by
      rintro ⟨δ, hδ, hp⟩
      have himg : Dynamics.angularToSymplectic γ.h (φ + 2 * Real.pi + δ, δ) =
          (p, φ + 2 * Real.pi) := by
        ext <;> [exact hp; simp [Dynamics.angularToSymplectic_apply]]
      exact hz' (himg ▸ Dynamics.mapsTo_angularToSymplectic γ.contDiff_h
        γ.radiusOfCurvature_pos hδ)
    rw [Dynamics.angularOfSymplectic_def, Dynamics.angularOfSymplectic_def,
      dite_eq_right_of_eq_false (eq_false hno'), dite_eq_right_of_eq_false (eq_false hno)]

/-- `hopfIntegrand γ` is `2π`-periodic in the angle coordinate `φ`. -/
theorem hopfIntegrand_add_two_pi (γ : Geometry.SupportConvexCurve) (p φ : ℝ) :
    hopfIntegrand γ (p, φ + 2 * Real.pi) = hopfIntegrand γ (p, φ) := by
  simp only [hopfIntegrand_apply, angularOfSymplectic_add_two_pi γ p φ]
  rw [γ.periodic_deriv_deriv_h]

/-- Pointwise bound on `hopfIntegrand γ` in terms of diameter and minimal curvature
(Equation `\label{eq:RHSEffectiveBound}`). -/
theorem abs_hopfIntegrand_le_half_diameter_add_inv_minCurvature
    {γ : Geometry.SupportConvexCurve} (hcs : γ.IsCentrallySymmetric)
    {z : ℝ × ℝ} (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) :
    |hopfIntegrand γ z| ≤ γ.diameter / 2 + γ.minCurvature⁻¹ := by
  obtain ⟨hq, _⟩ := Dynamics.angularToSymplectic_angularOfSymplectic
    γ.contDiff_h γ.radiusOfCurvature_pos hz
  rw [hopfIntegrand_apply, abs_mul]
  have hsin_nonneg : 0 ≤ Real.sin (Dynamics.angularOfSymplectic γ.h z).2 :=
    (Real.sin_pos_of_pos_of_lt_pi hq.1 hq.2).le
  have hsin_le : |Real.sin (Dynamics.angularOfSymplectic γ.h z).2| ≤ 1 := by
    rw [abs_of_nonneg hsin_nonneg]; exact Real.sin_le_one _
  calc |deriv (deriv γ.h) (Dynamics.angularOfSymplectic γ.h z).1| *
        |Real.sin (Dynamics.angularOfSymplectic γ.h z).2|
      ≤ |deriv (deriv γ.h) (Dynamics.angularOfSymplectic γ.h z).1| * 1 :=
        mul_le_mul_of_nonneg_left hsin_le (abs_nonneg _)
    _ = |deriv (deriv γ.h) (Dynamics.angularOfSymplectic γ.h z).1| := mul_one _
    _ ≤ γ.diameter / 2 + γ.minCurvature⁻¹ :=
        hcs.abs_deriv_deriv_h_le_half_diameter_add_inv_minCurvature _

/-- Uniform bound `|hopfIntegrand γ z| ≤ 2 / γ.minCurvature` on
`Dynamics.billiardPhaseSpace γ.h`. -/
theorem abs_hopfIntegrand_le_two_div_minCurvature
    {γ : Geometry.SupportConvexCurve} (hcs : γ.IsCentrallySymmetric)
    {z : ℝ × ℝ} (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) :
    |hopfIntegrand γ z| ≤ 2 / γ.minCurvature :=
  (abs_hopfIntegrand_le_half_diameter_add_inv_minCurvature hcs hz).trans
    (by have h := γ.diameter_le_two_div_minCurvature; ring_nf at h ⊢; linarith)

private lemma measurable_angularOfSymplectic (γ : Geometry.SupportConvexCurve) :
    Measurable (Dynamics.angularOfSymplectic γ.h) := by
  classical
  have hU := Dynamics.measurableSet_billiardPhaseSpace γ.continuous_h
  have heq : Dynamics.angularOfSymplectic γ.h = fun z : ℝ × ℝ ↦
      if hz : z ∈ Dynamics.billiardPhaseSpace γ.h then
        Dynamics.angularOfSymplectic γ.h z
      else (z.2, 0) := by
    ext z
    · by_cases hz : z ∈ Dynamics.billiardPhaseSpace γ.h
      · simp [hz]
      · simp only [hz, ↓reduceDIte]
        have hno : ¬ ∃ δ ∈ Ioo 0 Real.pi,
            Dynamics.bmMomentumP (γ.h (z.2 + δ)) (deriv γ.h (z.2 + δ)) δ = z.1 := by
          rintro ⟨δ, hδ, hp⟩
          have himg : Dynamics.angularToSymplectic γ.h (z.2 + δ, δ) = z := by
            ext <;> [exact hp; simp [Dynamics.angularToSymplectic_apply]]
          exact hz (himg ▸ Dynamics.mapsTo_angularToSymplectic γ.contDiff_h
            γ.radiusOfCurvature_pos hδ)
        rw [Dynamics.angularOfSymplectic_def, dite_eq_right_of_eq_false (eq_false hno)]
    · by_cases hz : z ∈ Dynamics.billiardPhaseSpace γ.h
      · simp [hz]
      · simp only [hz, ↓reduceDIte]
        have hno : ¬ ∃ δ ∈ Ioo 0 Real.pi,
            Dynamics.bmMomentumP (γ.h (z.2 + δ)) (deriv γ.h (z.2 + δ)) δ = z.1 := by
          rintro ⟨δ, hδ, hp⟩
          have himg : Dynamics.angularToSymplectic γ.h (z.2 + δ, δ) = z := by
            ext <;> [exact hp; simp [Dynamics.angularToSymplectic_apply]]
          exact hz (himg ▸ Dynamics.mapsTo_angularToSymplectic γ.contDiff_h
            γ.radiusOfCurvature_pos hδ)
        rw [Dynamics.angularOfSymplectic_def, dite_eq_right_of_eq_false (eq_false hno)]
  rw [heq]
  refine Measurable.dite (s := Dynamics.billiardPhaseSpace γ.h)
    (f := (Dynamics.billiardPhaseSpace γ.h).domRestrict (Dynamics.angularOfSymplectic γ.h))
    (g := fun z : ↑(Dynamics.billiardPhaseSpace γ.h)ᶜ ↦ (z.1.2, (0 : ℝ))) ?_
    ((continuous_snd.comp continuous_subtype_val).prodMk continuous_const).measurable hU
  exact (continuousOn_iff_continuous_domRestrict.mp
    (Dynamics.contDiffOn_angularOfSymplectic γ.contDiff_h γ.radiusOfCurvature_pos).continuousOn
    ).measurable

private lemma measurable_billiardMap (γ : Geometry.SupportConvexCurve) :
    Measurable (Dynamics.billiardMap γ.h) :=
  (Dynamics.contDiff_angularToNextSymplectic γ.contDiff_h).continuous.measurable.comp
    (measurable_angularOfSymplectic γ)

/-- `hopfIntegrand γ` is Borel measurable. -/
theorem measurable_hopfIntegrand (γ : Geometry.SupportConvexCurve) :
    Measurable (hopfIntegrand γ) := by
  have hang : Measurable (Dynamics.angularOfSymplectic γ.h) := measurable_angularOfSymplectic γ
  exact (γ.continuous_deriv_deriv_h.measurable.comp (continuous_fst.measurable.comp hang)).mul
    (Real.continuous_sin.measurable.comp (continuous_snd.measurable.comp hang))

/-- `hopfIntegrand γ` is integrable on `phaseStrip (betweenRegion γ α)`. -/
theorem integrableOn_hopfIntegrand_phaseStrip_betweenRegion
    {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ) :
    IntegrableOn (hopfIntegrand γ) (phaseStrip (betweenRegion γ α)) volume := by
  obtain ⟨_, _, C2, _, _, _, _, _, bddh⟩ := exists_uniform_bounds_h γ
  refine IntegrableOn.of_bound (volume_phaseStrip_betweenRegion_lt_top α)
    (measurable_hopfIntegrand γ).aestronglyMeasurable C2 ?_
  filter_upwards [ae_restrict_mem
    ((measurableSet_betweenRegion α).inter (measurableSet_Ico.preimage continuous_snd.measurable))]
    with z _
  rw [Real.norm_eq_abs, hopfIntegrand_apply, abs_mul]
  calc |deriv (deriv γ.h) (Dynamics.angularOfSymplectic γ.h z).1| *
        |Real.sin (Dynamics.angularOfSymplectic γ.h z).2|
      ≤ C2 * 1 := mul_le_mul (bddh _) (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
    _ = C2 := mul_one _

private lemma abs_hopfOmega_le_uniform (γ : Geometry.SupportConvexCurve) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Dynamics.locallyMaxSet γ.h, |Dynamics.hopfOmega γ.h z| ≤ C := by
  obtain ⟨C0, C1, C2, hC0, hC1, hC2, bh, bdh, bddh⟩ := exists_uniform_bounds_h γ
  refine ⟨(1 / 2 : ℝ) * (C2 + C0) + C1, by positivity, fun z hz ↦ ?_⟩
  have h1 := Dynamics.abs_hopfOmega_le_max γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz
  have hS11 : |Dynamics.billiardS11 γ.h z| ≤ (1 / 2 : ℝ) * (C2 + C0) + C1 := by
    rw [Dynamics.billiardS11_apply, Dynamics.bmS11_apply]
    set ψ := (Dynamics.angularOfSymplectic γ.h z).1
    set δ := (Dynamics.angularOfSymplectic γ.h z).2
    calc |(1 / 2 : ℝ) * (deriv (deriv γ.h) ψ - γ.h ψ) * Real.sin δ - deriv γ.h ψ * Real.cos δ|
        ≤ |(1 / 2 : ℝ) * (deriv (deriv γ.h) ψ - γ.h ψ) * Real.sin δ| +
            |deriv γ.h ψ * Real.cos δ| := abs_sub _ _
      _ = (1 / 2 : ℝ) * |deriv (deriv γ.h) ψ - γ.h ψ| * |Real.sin δ| +
            |deriv γ.h ψ| * |Real.cos δ| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul]
      _ ≤ (1 / 2 : ℝ) * (C2 + C0) * 1 + C1 * 1 := by
          gcongr
          · exact (abs_sub _ _).trans (add_le_add (bddh ψ) (bh ψ))
          · exact Real.abs_sin_le_one δ
          · exact bdh ψ
          · exact Real.abs_cos_le_one δ
      _ = (1 / 2 : ℝ) * (C2 + C0) + C1 := by ring
  have hS22 : |Dynamics.billiardS22 γ.h (Dynamics.billiardMapInv γ.h z)| ≤
      (1 / 2 : ℝ) * (C2 + C0) + C1 := by
    rw [Dynamics.billiardS22_apply, Dynamics.bmS22_apply]
    set ψ := (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMapInv γ.h z)).1
    set δ := (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMapInv γ.h z)).2
    calc |(1 / 2 : ℝ) * (deriv (deriv γ.h) ψ - γ.h ψ) * Real.sin δ + deriv γ.h ψ * Real.cos δ|
        ≤ |(1 / 2 : ℝ) * (deriv (deriv γ.h) ψ - γ.h ψ) * Real.sin δ| +
            |deriv γ.h ψ * Real.cos δ| := abs_add_le _ _
      _ = (1 / 2 : ℝ) * |deriv (deriv γ.h) ψ - γ.h ψ| * |Real.sin δ| +
            |deriv γ.h ψ| * |Real.cos δ| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul]
      _ ≤ (1 / 2 : ℝ) * (C2 + C0) * 1 + C1 * 1 := by
          gcongr
          · exact (abs_sub _ _).trans (add_le_add (bddh ψ) (bh ψ))
          · exact Real.abs_sin_le_one δ
          · exact bdh ψ
          · exact Real.abs_cos_le_one δ
      _ = (1 / 2 : ℝ) * (C2 + C0) + C1 := by ring
  exact h1.trans (max_le hS11 hS22)

/-- Equation `\label{eq:I-negative}`: the integral of $h''(\psi)\sin\delta$ over the locally
maximizing subset $\mathcal{M}_{\mathcal{B}}$ on the period strip is nonpositive. -/
theorem integral_strip_locallyMaxBetweenRegion_hopfIntegrand_nonpos
    {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ) :
    ∫ z in phaseStrip (locallyMaxBetweenRegion γ α), hopfIntegrand γ z ≤ 0 := by
  obtain ⟨C, hC_nonneg, hC⟩ := abs_hopfOmega_le_uniform γ
  have hmeas_M : MeasurableSet (phaseStrip (locallyMaxBetweenRegion γ α)) :=
    (measurableSet_locallyMaxBetweenRegion α).inter
      (measurableSet_Ico.preimage continuous_snd.measurable)
  have hint_ω : IntegrableOn (Dynamics.hopfOmega γ.h)
      (phaseStrip (locallyMaxBetweenRegion γ α)) volume := by
    refine IntegrableOn.of_bound (volume_phaseStrip_locallyMaxBetweenRegion_lt_top α)
      (Dynamics.measurable_hopfOmega γ.contDiff_h γ.periodic_h
        γ.radiusOfCurvature_pos).aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem hmeas_M] with z hz
    rw [Real.norm_eq_abs]; exact hC z hz.1.1
  have hshift := Dynamics.integral_strip_billiardMap_eq γ.contDiff_h γ.periodic_h
    γ.radiusOfCurvature_pos (measurableSet_locallyMaxBetweenRegion α)
    (locallyMaxBetweenRegion_subset_phaseSpace α) (locallyMaxBetweenRegion_invariant α)
    (locallyMaxBetweenRegion_periodic α)
    (Dynamics.hopfOmega_add_two_pi γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos) hint_ω
  change ∫ z in phaseStrip (locallyMaxBetweenRegion γ α),
      Dynamics.hopfOmega γ.h (Dynamics.billiardMap γ.h z) =
    ∫ z in phaseStrip (locallyMaxBetweenRegion γ α), Dynamics.hopfOmega γ.h z at hshift
  have hint_ωT : IntegrableOn (fun z ↦ Dynamics.hopfOmega γ.h (Dynamics.billiardMap γ.h z))
      (phaseStrip (locallyMaxBetweenRegion γ α)) volume := by
    refine IntegrableOn.of_bound (volume_phaseStrip_locallyMaxBetweenRegion_lt_top α)
      ((Dynamics.measurable_hopfOmega γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos).comp
        (measurable_billiardMap γ)).aestronglyMeasurable
      C ?_
    filter_upwards [ae_restrict_mem hmeas_M] with z hz
    rw [Real.norm_eq_abs]
    exact hC _ ((locallyMaxBetweenRegion_invariant α z).mp hz.1).1
  have hint_2h : IntegrableOn (fun z ↦ 2 * hopfIntegrand γ z)
      (phaseStrip (locallyMaxBetweenRegion γ α)) volume :=
    ((integrableOn_hopfIntegrand_phaseStrip_betweenRegion α).mono_set
      fun (z : ℝ × ℝ) (hz : z ∈ phaseStrip (locallyMaxBetweenRegion γ α)) ↦
        ⟨hz.1.2, hz.2⟩).const_mul 2
  have hpt : ∀ z ∈ phaseStrip (locallyMaxBetweenRegion γ α),
      2 * hopfIntegrand γ z ≤
        Dynamics.hopfOmega γ.h (Dynamics.billiardMap γ.h z) - Dynamics.hopfOmega γ.h z := by
    intro z hz
    have hhopf := Dynamics.hopfOmega_sub_ge γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz.1.1
    have hsum : Dynamics.billiardS11 γ.h z + Dynamics.billiardS22 γ.h z +
        2 * Dynamics.billiardS12 γ.h z = 2 * hopfIntegrand γ z := by
      rw [Dynamics.billiardS11_apply, Dynamics.billiardS22_apply, Dynamics.billiardS12_apply,
        hopfIntegrand_apply]
      have hbm := Dynamics.bmS11_add_two_mul_bmS12_add_bmS22
        (γ.h (Dynamics.angularOfSymplectic γ.h z).1)
        (deriv γ.h (Dynamics.angularOfSymplectic γ.h z).1)
        (deriv (deriv γ.h) (Dynamics.angularOfSymplectic γ.h z).1)
        (Dynamics.angularOfSymplectic γ.h z).2
      linarith
    linarith
  have hmono := setIntegral_mono_on hint_2h (hint_ωT.sub hint_ω) hmeas_M hpt
  change ∫ z in phaseStrip (locallyMaxBetweenRegion γ α), 2 * hopfIntegrand γ z ≤
      ∫ z in phaseStrip (locallyMaxBetweenRegion γ α),
        (Dynamics.hopfOmega γ.h (Dynamics.billiardMap γ.h z) - Dynamics.hopfOmega γ.h z) at hmono
  rw [integral_sub hint_ωT hint_ω, hshift, sub_self, integral_const_mul] at hmono
  linarith

/-- Equation `\label{eq:Bdelta}`: the integral $I$ over $\mathcal{B}$ is bounded above by the
integral over $\Delta_{\mathcal{B}} = \mathcal{B} \setminus \mathcal{M}_{\mathcal{B}}$. -/
theorem integral_strip_betweenRegion_le_nonMaximizing
    {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ) :
    ∫ z in phaseStrip (betweenRegion γ α), hopfIntegrand γ z ≤
      ∫ z in phaseStrip (nonMaximizingBetweenRegion γ α), hopfIntegrand γ z := by
  have hmeas_M : MeasurableSet (phaseStrip (locallyMaxBetweenRegion γ α)) :=
    (measurableSet_locallyMaxBetweenRegion α).inter
      (measurableSet_Ico.preimage continuous_snd.measurable)
  have hmeas_D : MeasurableSet (phaseStrip (nonMaximizingBetweenRegion γ α)) :=
    (measurableSet_nonMaximizingBetweenRegion α).inter
      (measurableSet_Ico.preimage continuous_snd.measurable)
  have hint_B := integrableOn_hopfIntegrand_phaseStrip_betweenRegion α
  have hint_M : IntegrableOn (hopfIntegrand γ) (phaseStrip (locallyMaxBetweenRegion γ α)) volume :=
    hint_B.mono_set fun (z : ℝ × ℝ) (hz : z ∈ phaseStrip (locallyMaxBetweenRegion γ α)) ↦
      ⟨hz.1.2, hz.2⟩
  have hint_D : IntegrableOn (hopfIntegrand γ)
      (phaseStrip (nonMaximizingBetweenRegion γ α)) volume :=
    hint_B.mono_set fun (z : ℝ × ℝ) (hz : z ∈ phaseStrip (nonMaximizingBetweenRegion γ α)) ↦
      ⟨hz.1.1, hz.2⟩
  rw [phaseStrip_betweenRegion_eq_union α,
    setIntegral_union (disjoint_phaseStrip_locallyMax_nonMaximizing α) hmeas_D hint_M hint_D]
  linarith [integral_strip_locallyMaxBetweenRegion_hopfIntegrand_nonpos α]

/-- Reduction of the phase-space integral $I$ to the iterated $(\psi, \delta)$ integral
(Equations `\label{eq-integral-delta}` and `\label{krok}`). -/
theorem integral_strip_betweenRegion_hopfIntegrand_eq_I
    {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ)
    (hcs : γ.IsCentrallySymmetric) :
    ∫ z in phaseStrip (betweenRegion γ α), hopfIntegrand γ z =
      ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (deriv (deriv γ.h) ψ * γ.radiusOfCurvature ψ *
          ∫ δ in (α.angleProfile ψ)..(Real.pi - α.angleProfile ψ), Real.sin δ ^ 2) := by
  have hint_ang : IntegrableOn (hopfIntegrand γ)
      (Dynamics.angularToSymplectic γ.h ''
        {q ∈ betweenRegionAngular α.angleProfile | q.1 ∈ Ico 0 (2 * Real.pi)}) volume := by
    obtain ⟨_, _, C2, _, _, _, _, _, bddh⟩ := exists_uniform_bounds_h γ
    have hmeas_Q : MeasurableSet
        {q ∈ betweenRegionAngular α.angleProfile | q.1 ∈ Ico 0 (2 * Real.pi)} :=
      (measurableSet_betweenRegionAngular α hcs).inter
        (measurableSet_Ico.preimage continuous_fst.measurable)
    have hmeas_img : MeasurableSet (Dynamics.angularToSymplectic γ.h ''
        {q ∈ betweenRegionAngular α.angleProfile | q.1 ∈ Ico 0 (2 * Real.pi)}) :=
      measurable_image_of_fderivWithin hmeas_Q
        (fun q _ ↦ (Dynamics.hasFDerivAt_angularToSymplectic γ.contDiff_h q).hasFDerivWithinAt)
        ((Dynamics.bijOn_angularToSymplectic γ.contDiff_h γ.radiusOfCurvature_pos).injOn.mono
          fun q hq ↦ betweenRegionAngular_subset_angularStrip α hcs hq.1)
    have hvol_lt : volume (Dynamics.angularToSymplectic γ.h ''
        {q ∈ betweenRegionAngular α.angleProfile | q.1 ∈ Ico 0 (2 * Real.pi)}) < ⊤ := by
      let σ : ℝ × ℝ → ℝ × ℝ := fun w ↦ (w.1, w.2 - 2 * Real.pi)
      have hsub_union : Dynamics.angularToSymplectic γ.h ''
          {q ∈ betweenRegionAngular α.angleProfile | q.1 ∈ Ico 0 (2 * Real.pi)} ⊆
          phaseStrip (betweenRegion γ α) ∪ (σ '' phaseStrip (betweenRegion γ α)) := by
        rintro _ ⟨⟨ψ, δ⟩, ⟨hqB, hψ⟩, rfl⟩
        have hq := betweenRegionAngular_subset_angularStrip α hcs hqB
        have hmem_B : Dynamics.angularToSymplectic γ.h (ψ, δ) ∈ betweenRegion γ α := by
          rw [betweenRegion_eq_image_angular α hcs]; exact ⟨(ψ, δ), hqB, rfl⟩
        rcases lt_or_ge (ψ - δ) 0 with hlt | hge
        · right
          refine ⟨((Dynamics.angularToSymplectic γ.h (ψ, δ)).1,
            (Dynamics.angularToSymplectic γ.h (ψ, δ)).2 + 2 * Real.pi),
            ⟨(betweenRegion_periodic α _ _).mpr hmem_B, ?_⟩, ?_⟩
          · simp only [Dynamics.angularToSymplectic_apply]
            exact ⟨by linarith [hψ.1, hq.2, Real.pi_pos], by linarith [hlt]⟩
          · ext <;> [rfl; (simp only [σ, Dynamics.angularToSymplectic_apply]; ring)]
        · left
          refine ⟨hmem_B, ?_⟩
          simp only [Dynamics.angularToSymplectic_apply]
          exact ⟨hge, by linarith [hψ.2, hq.1]⟩
      have hmp : MeasurePreserving σ volume volume :=
        (MeasurePreserving.id volume).prod (measurePreserving_sub_right volume (2 * Real.pi))
      have hσ_emb : MeasurableEmbedding σ :=
        ((MeasurableEquiv.refl ℝ).prodCongr
          (MeasurableEquiv.subRight (2 * Real.pi))).measurableEmbedding
      calc volume (Dynamics.angularToSymplectic γ.h ''
            {q ∈ betweenRegionAngular α.angleProfile | q.1 ∈ Ico 0 (2 * Real.pi)})
          ≤ volume (phaseStrip (betweenRegion γ α)) +
              volume (σ '' phaseStrip (betweenRegion γ α)) :=
            (measure_mono hsub_union).trans (measure_union_le _ _)
        _ < ⊤ := by
            have himg_vol : volume (σ '' phaseStrip (betweenRegion γ α)) =
                volume (phaseStrip (betweenRegion γ α)) := by
              conv_lhs => rw [← hmp.map_eq]
              rw [hσ_emb.map_apply, hσ_emb.injective.preimage_image]
            rw [himg_vol]
            exact ENNReal.add_lt_top.mpr
              ⟨volume_phaseStrip_betweenRegion_lt_top α, volume_phaseStrip_betweenRegion_lt_top α⟩
    refine IntegrableOn.of_bound hvol_lt (measurable_hopfIntegrand γ).aestronglyMeasurable C2 ?_
    filter_upwards [ae_restrict_mem hmeas_img] with z _
    rw [Real.norm_eq_abs, hopfIntegrand_apply, abs_mul]
    calc |deriv (deriv γ.h) (Dynamics.angularOfSymplectic γ.h z).1| *
          |Real.sin (Dynamics.angularOfSymplectic γ.h z).2|
        ≤ C2 * 1 := mul_le_mul (bddh _) (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = C2 := mul_one _
  have hbridge :=
    integral_strip_betweenRegion_eq_angular α hcs (hopfIntegrand_add_two_pi γ) hint_ang
  change ∫ z in phaseStrip (betweenRegion γ α), hopfIntegrand γ z = _ at hbridge
  rw [hbridge]
  let Q₀ : Set (ℝ × ℝ) := {q ∈ betweenRegionAngular α.angleProfile | q.1 ∈ Ico 0 (2 * Real.pi)}
  have hQ₀_meas : MeasurableSet Q₀ :=
    (measurableSet_betweenRegionAngular α hcs).inter
      (measurableSet_Ico.preimage continuous_fst.measurable)
  let F : ℝ × ℝ → ℝ := fun q ↦
    deriv (deriv γ.h) q.1 * γ.radiusOfCurvature q.1 * Real.sin q.2 ^ 2
  have hcongr : ∫ q in Q₀,
      (γ.radiusOfCurvature q.1 * Real.sin q.2) *
        hopfIntegrand γ (Dynamics.angularToSymplectic γ.h q) =
      ∫ q in Q₀, F q := by
    refine setIntegral_congr_fun hQ₀_meas fun q hq ↦ ?_
    have hq_strip := betweenRegionAngular_subset_angularStrip α hcs hq.1
    rw [hopfIntegrand_apply, Dynamics.angularOfSymplectic_angularToSymplectic
      γ.contDiff_h γ.radiusOfCurvature_pos hq_strip]
    dsimp only [F]; ring
  rw [hcongr, ← integral_indicator hQ₀_meas]
  let μ₀ : Measure ℝ := volume.restrict (Ico (0 : ℝ) (2 * Real.pi))
  have : IsFiniteMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have hrest_prod : (volume : Measure (ℝ × ℝ)).restrict (Ico (0 : ℝ) (2 * Real.pi) ×ˢ univ) =
      μ₀.prod volume := by
    calc (volume : Measure (ℝ × ℝ)).restrict (Ico (0 : ℝ) (2 * Real.pi) ×ˢ univ)
        = (volume.restrict (Ico (0 : ℝ) (2 * Real.pi))).prod (volume.restrict univ) :=
          (Measure.prod_restrict (Ico (0 : ℝ) (2 * Real.pi)) (univ : Set ℝ)).symm
      _ = μ₀.prod volume := by rw [Measure.restrict_univ]
  have hsupp : Q₀ ⊆ Ico (0 : ℝ) (2 * Real.pi) ×ˢ univ := fun q hq ↦ ⟨hq.2, mem_univ _⟩
  have hind_eq : ∫ q : ℝ × ℝ, Q₀.indicator F q =
      ∫ q : ℝ × ℝ, Q₀.indicator F q ∂(μ₀.prod volume) := by
    rw [← hrest_prod, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro q hq; exact indicator_of_notMem (mt (@hsupp q) hq) _
  have hint_prod : Integrable (Q₀.indicator F) (μ₀.prod volume) := by
    rw [← hrest_prod]
    obtain ⟨C0, _, C2, _, _, _, bh, _, bddh⟩ := exists_uniform_bounds_h γ
    have hQ₀_box : Q₀ ⊆ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) Real.pi := by
      rintro ⟨ψ, δ⟩ ⟨hqB, hψ⟩
      have hq := betweenRegionAngular_subset_angularStrip α hcs hqB
      exact ⟨Ico_subset_Icc_self hψ, Ioo_subset_Icc_self hq⟩
    have hvol_box :
        (volume : Measure (ℝ × ℝ)) (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) Real.pi) < ⊤ := by
      change (volume.prod volume) (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) Real.pi) < ⊤
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
    have hF_cont : Continuous F := by
      dsimp only [F]
      exact ((γ.continuous_deriv_deriv_h.comp continuous_fst).mul
        ((γ.continuous_h.add γ.continuous_deriv_deriv_h).comp continuous_fst)).mul
        ((Real.continuous_sin.comp continuous_snd).pow 2)
    have hint_box : IntegrableOn F (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) Real.pi) volume := by
      refine IntegrableOn.of_bound hvol_box hF_cont.aestronglyMeasurable
        (C2 * (C0 + C2) * 1) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q _
      rw [Real.norm_eq_abs]
      dsimp only [F]
      rw [abs_mul, abs_mul, Geometry.SupportConvexCurve.radiusOfCurvature_apply, abs_pow]
      have hρ_bdd : |γ.h q.1 + deriv (deriv γ.h) q.1| ≤ C0 + C2 :=
        (abs_add_le _ _).trans (add_le_add (bh q.1) (bddh q.1))
      have hsin_bdd : |Real.sin q.2| ^ 2 ≤ 1 := by
        have h1 := Real.abs_sin_le_one q.2
        nlinarith [abs_nonneg (Real.sin q.2)]
      gcongr
      · exact bddh q.1
    have hint_vol : Integrable (Q₀.indicator F) volume :=
      (integrable_indicator_iff hQ₀_meas).mpr (hint_box.mono_set hQ₀_box)
    exact hint_vol.integrableOn
  rw [hind_eq, MeasureTheory.integral_prod (Q₀.indicator F) hint_prod]
  have hinner : ∀ ψ ∈ Ico (0 : ℝ) (2 * Real.pi),
      (∫ δ : ℝ, Q₀.indicator F (ψ, δ)) =
        deriv (deriv γ.h) ψ * γ.radiusOfCurvature ψ *
          ∫ δ in (α.angleProfile ψ)..(Real.pi - α.angleProfile ψ), Real.sin δ ^ 2 := by
    intro ψ hψ_ico
    let J : Set ℝ := Icc (α.angleProfile ψ) (Real.pi - α.angleProfile ψ)
    have hind_slice : (fun δ : ℝ ↦ Q₀.indicator F (ψ, δ)) = J.indicator (fun δ ↦ F (ψ, δ)) := by
      ext δ
      by_cases hδ : δ ∈ J
      · have hq : (ψ, δ) ∈ Q₀ := ⟨hδ, hψ_ico⟩
        simp [hq, hδ]
      · have hq : (ψ, δ) ∉ Q₀ := fun h ↦ hδ h.1
        simp [hq, hδ]
    have hle : α.angleProfile ψ ≤ Real.pi - α.angleProfile ψ := by
      linarith [(α.angleProfile_mem_Ioo_pi_div_two hcs ψ).2]
    rw [hind_slice, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hle]
    dsimp only [F]
    exact intervalIntegral.integral_const_mul _ _
  have houter_ico : (∫ ψ : ℝ, (∫ δ : ℝ, Q₀.indicator F (ψ, δ)) ∂μ₀) =
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), (∫ δ : ℝ, Q₀.indicator F (ψ, δ)) := by
    change (∫ ψ in Ico (0 : ℝ) (2 * Real.pi), (∫ δ : ℝ, Q₀.indicator F (ψ, δ))) = _
    rw [integral_Ico_eq_integral_Ioo,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      integral_Ioc_eq_integral_Ioo]
  rw [houter_ico]
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun ψ hψ ↦ hinner ψ ⟨hψ.1.le, hψ.2⟩

/-- Equation `\label{eq:RHSEffectiveBound}`: the integral of $h''(\psi)\sin\delta$ over
$\Delta_{\mathcal{B}}$ on the period strip is bounded above by
$(2 / \beta)\,\mu(\Delta_{\mathcal{B}})$. -/
theorem integral_strip_nonMaximizing_le_two_div_minCurvature
    {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ)
    (hcs : γ.IsCentrallySymmetric) :
    ∫ z in phaseStrip (nonMaximizingBetweenRegion γ α), hopfIntegrand γ z ≤
      (2 / γ.minCurvature) *
        (volume (phaseStrip (nonMaximizingBetweenRegion γ α))).toReal := by
  have hnorm_le : ‖∫ z in phaseStrip (nonMaximizingBetweenRegion γ α), hopfIntegrand γ z‖ ≤
      (2 / γ.minCurvature) *
        (volume (phaseStrip (nonMaximizingBetweenRegion γ α))).toReal := by
    refine norm_setIntegral_le_of_norm_le_const_ae
      (volume_phaseStrip_nonMaximizingBetweenRegion_lt_top α) ?_
    filter_upwards [ae_restrict_mem
      ((measurableSet_nonMaximizingBetweenRegion α).inter
        (measurableSet_Ico.preimage continuous_snd.measurable))] with z hz
    rw [Real.norm_eq_abs]
    exact abs_hopfIntegrand_le_two_div_minCurvature hcs hz.1.1.1
  exact (Real.le_norm_self _).trans hnorm_le

/-! ### Part 3: Main Rigidity Theorems (Section 1) -/

/-- **Theorem `\label{main1}`**: for any centrally symmetric $C^2$ strictly convex planar curve
$\gamma$ admitting a continuous rotational invariant curve $\alpha$ of $4$-periodic billiard orbits
of rotation number $1/4$, the invariant measure of the non-maximizing set
$\Delta_{\mathcal{B}} = \mathcal{B} \setminus \mathcal{M}_{\mathcal{B}}$ satisfies
$$\frac{3\beta}{16}(P^2 - 4\pi A) \le \mu(\Delta_{\mathcal{B}}).$$ -/
theorem effective_rigidity_isoperimetric_defect
    {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ)
    (hcs : γ.IsCentrallySymmetric) :
    (3 * γ.minCurvature / 16) * (γ.perimeter ^ 2 - 4 * Real.pi * γ.area) ≤
      (volume (phaseStrip (nonMaximizingBetweenRegion γ α))).toReal := by
  have hlow := integral_I_ge_three_eighths_isoperimetric_defect γ
    (FourPeriodicInvariantCurve.orthopticRadius_pos hcs) (α.contDiff_angleProfile hcs)
    (α.angleProfile_mem_Ioo_pi_div_two hcs) (α.angleProfile_quarter_turn hcs)
    (α.h_eq_orthopticRadius_mul_sin hcs)
  have heq := integral_strip_betweenRegion_hopfIntegrand_eq_I α hcs
  have hstep1 := integral_strip_betweenRegion_le_nonMaximizing α
  have hstep2 := integral_strip_nonMaximizing_le_two_div_minCurvature α hcs
  have hchain : (3 / 8 : ℝ) * (γ.perimeter ^ 2 - 4 * Real.pi * γ.area) ≤
      (2 / γ.minCurvature) *
        (volume (phaseStrip (nonMaximizingBetweenRegion γ α))).toReal := by
    linarith
  have hβ_pos : 0 < γ.minCurvature := γ.minCurvature_pos
  have hmul := mul_le_mul_of_nonneg_left hchain hβ_pos.le
  have hlhs_eq : γ.minCurvature * ((3 / 8 : ℝ) * (γ.perimeter ^ 2 - 4 * Real.pi * γ.area)) =
      2 * ((3 * γ.minCurvature / 16) * (γ.perimeter ^ 2 - 4 * Real.pi * γ.area)) := by ring
  have hrhs_eq : γ.minCurvature *
      ((2 / γ.minCurvature) *
        (volume (phaseStrip (nonMaximizingBetweenRegion γ α))).toReal) =
      2 * (volume (phaseStrip (nonMaximizingBetweenRegion γ α))).toReal := by
    field_simp [hβ_pos.ne']
  linarith

private lemma isLocallyMaxOrbit_all_of_const_h {γ : Geometry.SupportConvexCurve}
    {r : ℝ} (_hr : 0 < r) (hr_eq : ∀ ψ : ℝ, γ.h ψ = r)
    {z : ℝ × ℝ} (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) :
    z ∈ Dynamics.locallyMaxSet γ.h := by
  have hd1 : ∀ ψ : ℝ, deriv γ.h ψ = 0 := fun ψ ↦ by
    rw [show γ.h = fun _ ↦ r from funext hr_eq]; exact deriv_const ψ r
  have hd2 : ∀ ψ : ℝ, deriv (deriv γ.h) ψ = 0 := fun ψ ↦ by
    rw [show deriv γ.h = fun _ ↦ (0 : ℝ) from funext hd1]; exact deriv_const ψ 0
  have hS11 : ∀ w : ℝ × ℝ, Dynamics.billiardS11 γ.h w =
      -(r / 2) * Real.sin (Dynamics.angularOfSymplectic γ.h w).2 := fun w ↦ by
    rw [Dynamics.billiardS11_apply, Dynamics.bmS11_apply, hr_eq, hd1, hd2]; ring
  have hS22 : ∀ w : ℝ × ℝ, Dynamics.billiardS22 γ.h w =
      -(r / 2) * Real.sin (Dynamics.angularOfSymplectic γ.h w).2 := fun w ↦ by
    rw [Dynamics.billiardS22_apply, Dynamics.bmS22_apply, hr_eq, hd1, hd2]; ring
  have hS12 : ∀ w : ℝ × ℝ, Dynamics.billiardS12 γ.h w =
      (r / 2) * Real.sin (Dynamics.angularOfSymplectic γ.h w).2 := fun w ↦ by
    rw [Dynamics.billiardS12_apply, Dynamics.bmS12_apply, hr_eq, hd2]; ring
  let u : ℤ → ℝ := fun _ ↦ 1
  have hu_jac : Dynamics.IsJacobiField γ.h z u := by
    intro n
    dsimp only [u]
    rw [Dynamics.jacobiOff_apply, Dynamics.jacobiDiag_apply, Dynamics.jacobiOff_apply,
      hS12, hS22, hS11, hS12]
    ring
  exact Dynamics.isLocallyMaxOrbit_of_forall_jacobiQuadForm_neg
    γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz
    fun M K hK v hv ↦ Dynamics.jacobiQuadForm_neg_of_pos_jacobiField
      γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz hu_jac (fun _ ↦ zero_lt_one) M hK hv

/-- **Corollary `\label{circle}` (empty complement form)**: the non-maximizing set
$\Delta_{\mathcal{B}} = \mathcal{B} \setminus \mathcal{M}_{\mathcal{B}}$ is empty if and only if
$\gamma$ is a circle. -/
theorem nonMaximizingBetweenRegion_eq_empty_iff_isCircle
    {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ)
    (hcs : γ.IsCentrallySymmetric) :
    nonMaximizingBetweenRegion γ α = ∅ ↔ γ.IsCircle := by
  constructor
  · intro hempty
    have hvol0 : (volume (phaseStrip (nonMaximizingBetweenRegion γ α))).toReal = 0 := by
      have hstrip : phaseStrip (nonMaximizingBetweenRegion γ α) = ∅ := by
        ext z; simp [hempty]
      rw [hstrip, measure_empty, ENNReal.toReal_zero]
    have hbound := effective_rigidity_isoperimetric_defect α hcs
    rw [hvol0] at hbound
    have hcoeff : 0 < 3 * γ.minCurvature / 16 := by
      have := γ.minCurvature_pos; positivity
    have hdef_nonpos : γ.perimeter ^ 2 - 4 * Real.pi * γ.area ≤ 0 :=
      nonpos_of_mul_nonpos_right hbound hcoeff
    have hdef0 : γ.perimeter ^ 2 - 4 * Real.pi * γ.area = 0 :=
      le_antisymm hdef_nonpos γ.isoperimetric_defect_nonneg
    exact γ.isoperimetric_defect_eq_zero_iff_isCircle.mp hdef0
  · intro hcirc
    obtain ⟨r, hr, hr_eq⟩ := hcs.isCircle_iff_const.mp hcirc
    ext z
    simp only [mem_nonMaximizingBetweenRegion_iff, mem_empty_iff_false, iff_false, not_and,
      not_not]
    intro hzB
    exact isLocallyMaxOrbit_all_of_const_h hr hr_eq hzB.1

/-- **Corollary `\label{circle}` (full occupation form)**: $\mathcal{M}_{\mathcal{B}}$ occupies
the entire region $\mathcal{B}$ if and only if $\gamma$ is a circle. -/
theorem locallyMaxBetweenRegion_eq_betweenRegion_iff_isCircle
    {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ)
    (hcs : γ.IsCentrallySymmetric) :
    locallyMaxBetweenRegion γ α = betweenRegion γ α ↔ γ.IsCircle := by
  rw [← nonMaximizingBetweenRegion_eq_empty_iff_isCircle α hcs, nonMaximizingBetweenRegion_def,
    Set.sdiff_eq_empty]
  constructor
  · intro heq
    exact heq.symm.subset
  · intro hsub
    exact subset_antisymm (fun (z : ℝ × ℝ) (hz : z ∈ locallyMaxBetweenRegion γ α) ↦ hz.2) hsub

/-- **Corollary `\label{main2}`**: if the restriction of the billiard map $T$ to $\mathcal{B}$
preserves a non-vertical oriented line field (tangent vectors $(w(z), 1)$ mapped to positive
multiples of $(w(Tz), 1)$), then $\gamma$ is a circle. -/
theorem isCircle_of_invariant_nonvertical_lineField
    {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ)
    (hcs : γ.IsCentrallySymmetric) {w : ℝ × ℝ → ℝ}
    (hw_pos : ∀ z ∈ betweenRegion γ α,
      0 < (fderiv ℝ (Dynamics.billiardMap γ.h) z (w z, 1)).2)
    (hw_inv : ∀ z ∈ betweenRegion γ α,
      (fderiv ℝ (Dynamics.billiardMap γ.h) z (w z, 1)).1 =
        w (Dynamics.billiardMap γ.h z) *
          (fderiv ℝ (Dynamics.billiardMap γ.h) z (w z, 1)).2) :
    γ.IsCircle := by
  have hB_inv : ∀ z ∈ betweenRegion γ α,
      Dynamics.billiardMap γ.h z ∈ betweenRegion γ α ∧
        Dynamics.billiardMapInv γ.h z ∈ betweenRegion γ α := fun z hz ↦
    ⟨(betweenRegion_invariant α z).mp hz,
      (betweenRegion_invariant α (Dynamics.billiardMapInv γ.h z)).mpr
        (by rwa [Dynamics.billiardMap_billiardMapInv
          γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz.1])⟩
  have hsub := Dynamics.isLocallyMaxOrbit_of_invariant_nonvertical_lineField
    γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos
    (fun (z : ℝ × ℝ) (hz : z ∈ betweenRegion γ α) ↦ hz.1) hB_inv hw_pos hw_inv
  exact (locallyMaxBetweenRegion_eq_betweenRegion_iff_isCircle α hcs).mp
    (subset_antisymm (fun (z : ℝ × ℝ) (hz : z ∈ locallyMaxBetweenRegion γ α) ↦ hz.2)
      fun z hz ↦ ⟨hsub hz, hz⟩)

private lemma curveSet_subset_locallyMaxSet
    {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ)
    (hcs : γ.IsCentrallySymmetric) :
    α.curveSet ⊆ Dynamics.locallyMaxSet γ.h := by
  have hC_sub : α.curveSet ⊆ Dynamics.billiardPhaseSpace γ.h := by
    rintro ⟨p, φ⟩ hz
    rw [FourPeriodicInvariantCurve.mem_curveSet_iff] at hz
    dsimp only at hz; subst hz
    exact α.mem_phaseSpace φ
  have hC_inv : ∀ z ∈ α.curveSet,
      Dynamics.billiardMap γ.h z ∈ α.curveSet ∧
        Dynamics.billiardMapInv γ.h z ∈ α.curveSet := by
    rintro ⟨p, φ⟩ hz
    rw [FourPeriodicInvariantCurve.mem_curveSet_iff] at hz
    dsimp only at hz; subst hz
    refine ⟨?_, ?_⟩
    · rw [FourPeriodicInvariantCurve.mem_curveSet_iff, α.billiardMap_graph]
    · obtain ⟨φ₀, hφ₀⟩ := α.bijective_stepAngle.surjective φ
      have hT₀ : Dynamics.billiardMap γ.h (α.pα φ₀, φ₀) = (α.pα φ, φ) := by
        rw [α.billiardMap_graph, hφ₀]
      rw [← hT₀, Dynamics.billiardMapInv_billiardMap
        γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos (α.mem_phaseSpace φ₀),
        FourPeriodicInvariantCurve.mem_curveSet_iff]
  refine Dynamics.isLocallyMaxOrbit_of_invariant_nonvertical_lineField
    γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos
    hC_sub hC_inv (w := fun z ↦ deriv α.pα z.2) ?_ ?_
  · rintro ⟨p, φ⟩ hz
    rw [FourPeriodicInvariantCurve.mem_curveSet_iff] at hz
    dsimp only at hz; subst hz
    obtain ⟨hvec, _, hpos⟩ := α.tangent_invariant hcs φ
    have hsnd : (fderiv ℝ (Dynamics.billiardMap γ.h) (α.pα φ, φ) (deriv α.pα φ, 1)).2 =
        deriv α.stepAngle φ := by
      have h2 := congrArg Prod.snd hvec
      simpa using h2
    rwa [hsnd]
  · rintro ⟨p, φ⟩ hz
    rw [FourPeriodicInvariantCurve.mem_curveSet_iff] at hz
    dsimp only at hz; subst hz
    obtain ⟨hvec, _, _⟩ := α.tangent_invariant hcs φ
    have hT_snd : (Dynamics.billiardMap γ.h (α.pα φ, φ)).2 = α.stepAngle φ := by
      rw [α.billiardMap_graph]
    have h1 := congrArg Prod.fst hvec
    have h2 := congrArg Prod.snd hvec
    dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    rw [hT_snd, h1, h2]
    ring

/-- **Corollary `\label{cor:vertical}`**: if $\gamma$ is not a circle, then $\mathcal{B}$
contains conjugate points along the vertical foliation $\{\varphi = \mathrm{const}\}$, i.e., there
exist $z \in \mathcal{B}$ and $n \ge 1$ such that $D(T^n)(z)(1, 0)$ is vertical. -/
theorem exists_conjugate_point_in_betweenRegion_of_not_isCircle
    {γ : Geometry.SupportConvexCurve} (α : FourPeriodicInvariantCurve γ)
    (hcs : γ.IsCentrallySymmetric) (hnot : ¬ γ.IsCircle) :
    ∃ z ∈ betweenRegion γ α, ∃ n : ℕ, 1 ≤ n ∧
      (fderiv ℝ ((Dynamics.billiardMap γ.h)^[n]) z (1, 0)).2 = 0 := by
  by_contra hno
  push Not at hno
  have hnoconj : Dynamics.HasNoConjugatePoints γ.h (betweenRegion γ α) := fun z hz n hn ↦
    hno z hz n hn
  have hB_inv : ∀ z ∈ betweenRegion γ α,
      Dynamics.billiardMap γ.h z ∈ betweenRegion γ α ∧
        Dynamics.billiardMapInv γ.h z ∈ betweenRegion γ α := fun z hz ↦
    ⟨(betweenRegion_invariant α z).mp hz,
      (betweenRegion_invariant α (Dynamics.billiardMapInv γ.h z)).mpr
        (by rwa [Dynamics.billiardMap_billiardMapInv
          γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz.1])⟩
  have h0_mem : (α.pα 0, (0 : ℝ)) ∈ α.curveSet :=
    (FourPeriodicInvariantCurve.mem_curveSet_iff α).mpr rfl
  have hbase : ∃ z₀ ∈ betweenRegion γ α, z₀ ∈ Dynamics.locallyMaxSet γ.h :=
    ⟨(α.pα 0, 0), curveSet_subset_betweenRegion α hcs h0_mem,
      curveSet_subset_locallyMaxSet α hcs h0_mem⟩
  have hsub := Dynamics.isLocallyMaxOrbit_of_connected_no_conjugate
    γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos
    (fun (z : ℝ × ℝ) (hz : z ∈ betweenRegion γ α) ↦ hz.1)
    (isConnected_betweenRegion α hcs) hB_inv hbase hnoconj
  exact hnot ((locallyMaxBetweenRegion_eq_betweenRegion_iff_isCircle α hcs).mp
    (subset_antisymm (fun (z : ℝ × ℝ) (hz : z ∈ locallyMaxBetweenRegion γ α) ↦ hz.2)
      fun z hz ↦ ⟨hsub hz, hz⟩))

/-! ### Part 4: Concrete Circle and Ellipse Witnesses -/

/-- For a circle of radius `r > 0`, the non-maximizing set `Δ_B` is empty. -/
theorem circle_nonMaximizingBetweenRegion_eq_empty (r : ℝ) (hr : 0 < r) :
    nonMaximizingBetweenRegion (Geometry.SupportConvexCurve.circle r hr)
      (circleFourPeriodicCurve r hr) = ∅ :=
  (nonMaximizingBetweenRegion_eq_empty_iff_isCircle (circleFourPeriodicCurve r hr)
    (Geometry.SupportConvexCurve.circle_isCentrallySymmetric r hr)).mpr
    (Geometry.SupportConvexCurve.circle_isCircle r hr)

/-- Non-degenerate witness: for any non-circular ellipse (`a ≠ b`), the non-maximizing region
`Δ_B` inside `betweenRegion` is nonempty. -/
theorem ellipse_nonMaximizingBetweenRegion_nonempty_of_ne
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    (nonMaximizingBetweenRegion (Geometry.SupportConvexCurve.ellipse a b ha hb)
      (ellipseFourPeriodicCurve a b ha hb)).Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun hempty ↦
    Geometry.SupportConvexCurve.not_isCircle_ellipse_of_ne a b ha hb hne
      ((nonMaximizingBetweenRegion_eq_empty_iff_isCircle (ellipseFourPeriodicCurve a b ha hb)
        (Geometry.SupportConvexCurve.ellipse_isCentrallySymmetric a b ha hb)).mp hempty)

end Papers.arxiv_2209_12743
