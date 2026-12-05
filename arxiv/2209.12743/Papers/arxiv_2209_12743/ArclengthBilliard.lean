module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Misha Bialy, "Effective rigidity away from the boundary for centrally-symmetric billiards",
arXiv:2209.12743, https://arxiv.org/abs/2209.12743 (published in Ergodic Theory and Dynamical
Systems, https://doi.org/10.1017/etds.2023.70). Original paper copyright (c) 2022 Misha Bialy,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Dynamics.Billiard.AngularTwist
public import PaperLib.Dynamics.Billiard.JacobiHopf
public import PaperLib.Geometry.PlanarCurve.SupportFunction
public import Papers.arxiv_2209_12743.FourPeriodicCurve

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Arclength Birkhoff Coordinates, Chord Generating Function, and Tangent Bridge

This module establishes the 1:1 section recalls for the non-standard generating function $S$,
the orthoptic circle remark, and the E. Hopf function $\omega$, followed by the arclength
parametrization $s(\psi)$ and $\tilde{\gamma}(s)$, the chord-length generating function
$L(s, s_1) = \|\tilde{\gamma}(s_1) - \tilde{\gamma}(s)\|$, its first and second partial
derivatives, the negative-twist positivity $L_{12} > 0$ (Equation `\label{eq:twist}`), and the
exact tangent-space bridge identity relating $d\varphi_1$ and $ds$.

## Main declarations

- `Papers.arxiv_2209_12743.generating_relations`,
  `Papers.arxiv_2209_12743.second_partial_derivatives_S`,
  `Papers.arxiv_2209_12743.twist_S12_pos`,
  `Papers.arxiv_2209_12743.orthopticPoint`,
  `Papers.arxiv_2209_12743.orthopticPoint_mem_sphere`,
  `Papers.arxiv_2209_12743.hopf_omega_ineq`,
  `Papers.arxiv_2209_12743.hopf_omega_between_S22_and_neg_S11`: exact recalls of Section 2
  generating relations, second partial derivatives of $S$, twist positivity, orthoptic circle,
  and E. Hopf slope bounds.
- `Papers.arxiv_2209_12743.arclengthParam`, `Papers.arxiv_2209_12743.arclengthHomeomorph`,
  `Papers.arxiv_2209_12743.angleOfArclength`, `Papers.arxiv_2209_12743.arclengthCurve`:
  $C^1$ arclength diffeomorphism $s(\psi) = \int_0^\psi \rho(\tau)\,d\tau$, its $C^1$ inverse
  $\psi(s)$, and the $C^2$ unit-speed curve $\tilde{\gamma}(s) = \gamma(\psi(s))$.
- `Papers.arxiv_2209_12743.chordLengthGenFunc`,
  `Papers.arxiv_2209_12743.chord_vec_eq_length_smul_unitTangent`,
  `Papers.arxiv_2209_12743.chordStepLength`, `Papers.arxiv_2209_12743.chordL12`,
  `Papers.arxiv_2209_12743.chordL11`, `Papers.arxiv_2209_12743.chordL22`,
  `Papers.arxiv_2209_12743.chordL12_pos`: chord-length generating function $L(s, s_1)$,
  explicit first and second partial derivatives, and twist condition $L_{12} > 0$.
- `Papers.arxiv_2209_12743.arclengthCoord`,
  `Papers.arxiv_2209_12743.hasFDerivAt_arclengthCoord`,
  `Papers.arxiv_2209_12743.chordStepLength_mul_fderiv_billiardMap_snd`: arclength phase-space
  coordinate $s(z)$ and differential tangent bridge between $(p, \varphi)$ and $(\cos\delta, s)$.
-/

public section

namespace Papers.arxiv_2209_12743

open Filter Function Set Topology
open scoped ContDiff Real RealInnerProductSpace

/-! ### Part 1: Section 2 Exact Recalls and Orthoptic Circle -/

/-- Equation `\label{generating}`: generating-function relations for `Dynamics.billiardMap γ.h`
via `Dynamics.bialyMironovGenFunc γ.h`. -/
theorem generating_relations (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) :
    (Dynamics.billiardMap γ.h z).2 - z.2 ∈ Ioo 0 (2 * Real.pi) ∧
      z.1 = -deriv (fun u ↦ Dynamics.bialyMironovGenFunc γ.h u
        (Dynamics.billiardMap γ.h z).2) z.2 ∧
      (Dynamics.billiardMap γ.h z).1 =
        deriv (fun u ↦ Dynamics.bialyMironovGenFunc γ.h z.2 u)
          (Dynamics.billiardMap γ.h z).2 :=
  Dynamics.billiardMap_generating_relations γ.contDiff_h γ.radiusOfCurvature_pos hz

/-- Proposition `\label{derivatives }`: explicit second partial derivatives $S_{11}$, $S_{22}$,
and $S_{12}$ of `Dynamics.bialyMironovGenFunc γ.h`. -/
theorem second_partial_derivatives_S (γ : Geometry.SupportConvexCurve) (φ φ₁ : ℝ) :
    let ψ := Dynamics.bmPsi φ φ₁
    let δ := Dynamics.bmDelta φ φ₁
    deriv (fun u ↦ deriv (fun v ↦ Dynamics.bialyMironovGenFunc γ.h v φ₁) u) φ =
        (1 / 2) * (deriv (deriv γ.h) ψ - γ.h ψ) * Real.sin δ - deriv γ.h ψ * Real.cos δ ∧
      deriv (fun u ↦ deriv (fun v ↦ Dynamics.bialyMironovGenFunc γ.h φ v) u) φ₁ =
        (1 / 2) * (deriv (deriv γ.h) ψ - γ.h ψ) * Real.sin δ + deriv γ.h ψ * Real.cos δ ∧
      deriv (fun u ↦ deriv (fun v ↦ Dynamics.bialyMironovGenFunc γ.h v u) φ) φ₁ =
        (1 / 2) * (deriv (deriv γ.h) ψ + γ.h ψ) * Real.sin δ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Dynamics.deriv_fst_deriv_fst_bialyMironovGenFunc γ.contDiff_h φ φ₁, Dynamics.bmS11_apply]
  · rw [Dynamics.deriv_snd_deriv_snd_bialyMironovGenFunc γ.contDiff_h φ φ₁, Dynamics.bmS22_apply]
  · rw [Dynamics.deriv_snd_deriv_fst_bialyMironovGenFunc γ.contDiff_h φ φ₁, Dynamics.bmS12_apply]
    ring

/-- Twist condition $S_{12}(\varphi, \varphi_1) > 0$ when $\delta = (\varphi_1 - \varphi)/2 \in
(0, \pi)$. -/
theorem twist_S12_pos (γ : Geometry.SupportConvexCurve) {φ φ₁ : ℝ}
    (hδ : Dynamics.bmDelta φ φ₁ ∈ Ioo 0 Real.pi) :
    0 < deriv (fun u ↦ deriv (fun v ↦ Dynamics.bialyMironovGenFunc γ.h v u) φ) φ₁ := by
  rw [Dynamics.deriv_snd_deriv_fst_bialyMironovGenFunc γ.contDiff_h φ φ₁]
  exact Dynamics.bmS12_pos (γ.radiusOfCurvature_pos _) (Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2)

/-- Intersection point of the two orthogonal support lines to `γ` at outer normal angles `ψ` and
`ψ + π / 2` (the orthoptic curve parametrization). -/
noncomputable def orthopticPoint (γ : Geometry.SupportConvexCurve) (ψ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  γ.h ψ • Geometry.unitOuterNormal ψ + γ.h (ψ + Real.pi / 2) • Geometry.unitTangent ψ

/-- Definitional unfolding of `orthopticPoint`. -/
theorem orthopticPoint_def (γ : Geometry.SupportConvexCurve) :
    orthopticPoint γ = fun ψ ↦
      γ.h ψ • Geometry.unitOuterNormal ψ +
        γ.h (ψ + Real.pi / 2) • Geometry.unitTangent ψ := by
  rfl

/-- Evaluation formula for `orthopticPoint`. -/
@[simp, grind =]
theorem orthopticPoint_apply (γ : Geometry.SupportConvexCurve) (ψ : ℝ) :
    orthopticPoint γ ψ =
      γ.h ψ • Geometry.unitOuterNormal ψ +
        γ.h (ψ + Real.pi / 2) • Geometry.unitTangent ψ := by
  rfl

/-- `orthopticPoint γ ψ` lies on both orthogonal tangent lines to `γ` at normal angles `ψ` and
`ψ + π / 2`. -/
theorem orthopticPoint_on_tangents (γ : Geometry.SupportConvexCurve) (ψ : ℝ) :
    ⟪orthopticPoint γ ψ, Geometry.unitOuterNormal ψ⟫ = γ.h ψ ∧
      ⟪orthopticPoint γ ψ, Geometry.unitOuterNormal (ψ + Real.pi / 2)⟫ =
        γ.h (ψ + Real.pi / 2) := by
  have hut : ⟪Geometry.unitTangent ψ, Geometry.unitOuterNormal ψ⟫ = 0 := by
    rw [real_inner_comm, Geometry.inner_unitOuterNormal_unitTangent]
  refine ⟨?_, ?_⟩
  · simp [orthopticPoint_apply, inner_add_left, real_inner_smul_left, hut]
  · rw [Geometry.unitOuterNormal_add_pi_div_two]
    simp [orthopticPoint_apply, inner_add_left, real_inner_smul_left,
      Geometry.inner_unitOuterNormal_unitTangent]

/-- Remark after Theorem `\label{4-periodic}`: when centrally symmetric `γ` admits a `4`-periodic
invariant curve `α`, every `orthopticPoint γ ψ` lies on the orthoptic circle of radius
`FourPeriodicInvariantCurve.orthopticRadius γ`. -/
theorem orthopticPoint_mem_sphere {γ : Geometry.SupportConvexCurve}
    (α : FourPeriodicInvariantCurve γ) (hcs : γ.IsCentrallySymmetric) (ψ : ℝ) :
    orthopticPoint γ ψ ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2))
        (FourPeriodicInvariantCurve.orthopticRadius γ) := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hu : ⟪Geometry.unitOuterNormal ψ, Geometry.unitOuterNormal ψ⟫ = 1 := by
    rw [Geometry.inner_unitOuterNormal_unitOuterNormal, sub_self, Real.cos_zero]
  have ht : ⟪Geometry.unitTangent ψ, Geometry.unitTangent ψ⟫ = 1 := by
    rw [Geometry.inner_unitTangent_unitTangent, sub_self, Real.cos_zero]
  have hut1 : ⟪Geometry.unitOuterNormal ψ, Geometry.unitTangent ψ⟫ = 0 :=
    Geometry.inner_unitOuterNormal_unitTangent ψ
  have hut2 : ⟪Geometry.unitTangent ψ, Geometry.unitOuterNormal ψ⟫ = 0 := by
    rw [real_inner_comm, hut1]
  have hsq : ‖orthopticPoint γ ψ‖ ^ 2 = FourPeriodicInvariantCurve.orthopticRadius γ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [orthopticPoint_apply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hu, ht, hut1, hut2, mul_one, mul_zero, add_zero, zero_add]
    have hrad := α.h_sq_add_shift_eq_orthopticRadius hcs ψ
    linarith
  have hR_nonneg : 0 ≤ FourPeriodicInvariantCurve.orthopticRadius γ :=
    (FourPeriodicInvariantCurve.orthopticRadius_pos hcs).le
  exact (sq_eq_sq₀ (norm_nonneg _) hR_nonneg).mp hsq

/-- Equation `\label{ineq:S}`: E. Hopf's finite-difference inequality for `Dynamics.hopfOmega` on
`Dynamics.locallyMaxSet γ.h`. -/
theorem hopf_omega_ineq (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.locallyMaxSet γ.h) :
    Dynamics.billiardS11 γ.h z + Dynamics.billiardS22 γ.h z + 2 * Dynamics.billiardS12 γ.h z ≤
      Dynamics.hopfOmega γ.h (Dynamics.billiardMap γ.h z) - Dynamics.hopfOmega γ.h z :=
  Dynamics.hopfOmega_sub_ge γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz

/-- Strict two-sided bound $S_{22}(T^{-1} z) < \omega(z) < -S_{11}(z)$ on
`Dynamics.locallyMaxSet γ.h`. -/
theorem hopf_omega_between_S22_and_neg_S11 (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.locallyMaxSet γ.h) :
    Dynamics.billiardS22 γ.h (Dynamics.billiardMapInv γ.h z) < Dynamics.hopfOmega γ.h z ∧
      Dynamics.hopfOmega γ.h z < -Dynamics.billiardS11 γ.h z :=
  ⟨Dynamics.hopfOmega_gt_S22 γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz,
    Dynamics.hopfOmega_lt_neg_S11 γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz⟩

/-! ### Part 2: Arclength Parametrization and Inverse `angleOfArclength` -/

private lemma continuous_radiusOfCurvature (γ : Geometry.SupportConvexCurve) :
    Continuous γ.radiusOfCurvature := by
  rw [Geometry.SupportConvexCurve.radiusOfCurvature_def]
  exact γ.continuous_h.add γ.continuous_deriv_deriv_h

/-- Counterclockwise arclength parametrization $s(\psi) = \int_0^\psi \rho(\tau)\,d\tau$. -/
noncomputable def arclengthParam (γ : Geometry.SupportConvexCurve) (ψ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..ψ, γ.radiusOfCurvature τ

/-- Definitional unfolding of `arclengthParam`. -/
theorem arclengthParam_def (γ : Geometry.SupportConvexCurve) :
    arclengthParam γ = fun ψ ↦ ∫ τ in (0 : ℝ)..ψ, γ.radiusOfCurvature τ := by
  rfl

/-- Evaluation formula for `arclengthParam`. -/
theorem arclengthParam_apply (γ : Geometry.SupportConvexCurve) (ψ : ℝ) :
    arclengthParam γ ψ = ∫ τ in (0 : ℝ)..ψ, γ.radiusOfCurvature τ := by
  rfl

/-- At `ψ = 0`, `arclengthParam γ 0 = 0`. -/
@[simp, grind =]
theorem arclengthParam_zero (γ : Geometry.SupportConvexCurve) : arclengthParam γ 0 = 0 := by
  simp [arclengthParam_apply]

/-- Derivative of `arclengthParam γ` is the radius of curvature `γ.radiusOfCurvature ψ`. -/
theorem hasDerivAt_arclengthParam (γ : Geometry.SupportConvexCurve) (ψ : ℝ) :
    HasDerivAt (arclengthParam γ) (γ.radiusOfCurvature ψ) ψ := by
  have hc := continuous_radiusOfCurvature γ
  simpa [arclengthParam_def] using
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 ψ)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- `arclengthParam γ` is $C^1$ smooth. -/
theorem contDiff_arclengthParam (γ : Geometry.SupportConvexCurve) :
    ContDiff ℝ 1 (arclengthParam γ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun ψ ↦ (hasDerivAt_arclengthParam γ ψ).differentiableAt, ?_⟩
  rw [show deriv (arclengthParam γ) = γ.radiusOfCurvature from
    funext fun ψ ↦ (hasDerivAt_arclengthParam γ ψ).deriv]
  exact continuous_radiusOfCurvature γ

/-- `arclengthParam γ` is strictly increasing on `ℝ`. -/
theorem strictMono_arclengthParam (γ : Geometry.SupportConvexCurve) :
    StrictMono (arclengthParam γ) :=
  strictMono_of_deriv_pos fun ψ ↦ by
    rw [(hasDerivAt_arclengthParam γ ψ).deriv]
    exact γ.radiusOfCurvature_pos ψ

/-- Advancing the normal angle by `2π` increases `arclengthParam` by `γ.perimeter`. -/
theorem arclengthParam_add_two_pi (γ : Geometry.SupportConvexCurve) (ψ : ℝ) :
    arclengthParam γ (ψ + 2 * Real.pi) = arclengthParam γ ψ + γ.perimeter := by
  have hc := continuous_radiusOfCurvature γ
  rw [arclengthParam_apply, arclengthParam_apply,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (0 : ℝ) ψ) (hc.intervalIntegrable ψ (ψ + 2 * Real.pi))]
  congr 1
  have hper := γ.periodic_radiusOfCurvature.intervalIntegral_add_eq ψ 0
  rw [zero_add] at hper
  rw [hper, γ.perimeter_eq_integral_norm_deriv]
  exact intervalIntegral.integral_congr fun τ _ ↦ (γ.norm_deriv_point τ).symm

private lemma arclengthParam_add_two_pi_int_mul (γ : Geometry.SupportConvexCurve) (k : ℤ)
    (ψ : ℝ) : arclengthParam γ (ψ + (k : ℝ) * (2 * Real.pi)) =
      arclengthParam γ ψ + (k : ℝ) * γ.perimeter := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have ih' : arclengthParam γ (ψ + (k : ℝ) * (2 * Real.pi)) =
        arclengthParam γ ψ + (k : ℝ) * γ.perimeter := by
      simpa using ih
    rw [show ψ + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) =
        (ψ + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring,
      arclengthParam_add_two_pi, ih']
    push_cast; ring
  | pred k ih =>
    have ih' : arclengthParam γ (ψ + (-(k : ℤ) : ℝ) * (2 * Real.pi)) =
        arclengthParam γ ψ + (-(k : ℤ) : ℝ) * γ.perimeter := by
      simpa using ih
    have hk : ψ + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
        ψ + (-(k : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    have hsh := arclengthParam_add_two_pi γ (ψ + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
    rw [hk, ih'] at hsh
    push_cast at hsh ⊢; linarith

/-- `arclengthParam γ` is surjective onto `ℝ`. -/
theorem surjective_arclengthParam (γ : Geometry.SupportConvexCurve) :
    Surjective (arclengthParam γ) := by
  have hP : 0 < γ.perimeter := γ.perimeter_pos
  have hcont : Continuous (arclengthParam γ) :=
    continuous_iff_continuousAt.mpr fun ψ ↦ (hasDerivAt_arclengthParam γ ψ).continuousAt
  have htop : Tendsto (arclengthParam γ) atTop atTop := tendsto_atTop_atTop.mpr fun b ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (b / γ.perimeter)
    refine ⟨(n : ℝ) * (2 * Real.pi), fun x hx ↦ ?_⟩
    have hlt : b < (n : ℝ) * γ.perimeter := (div_lt_iff₀ hP).mp hn
    have hi := arclengthParam_add_two_pi_int_mul γ n 0
    simp only [zero_add, arclengthParam_zero, Int.cast_natCast] at hi
    exact hlt.le.trans (hi ▸ (strictMono_arclengthParam γ).monotone hx)
  have hbot : Tendsto (arclengthParam γ) atBot atBot := tendsto_atBot_atBot.mpr fun b ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (-b / γ.perimeter)
    refine ⟨-((n : ℝ) * (2 * Real.pi)), fun x hx ↦ ?_⟩
    have hlt : -b < (n : ℝ) * γ.perimeter := (div_lt_iff₀ hP).mp hn
    have hi := arclengthParam_add_two_pi_int_mul γ (-(n : ℤ)) 0
    simp only [zero_add, arclengthParam_zero, Int.cast_neg, Int.cast_natCast, neg_mul] at hi
    exact ((strictMono_arclengthParam γ).monotone hx).trans (by linarith)
  exact hcont.surjective htop hbot

/-- Homeomorphism `ℝ ≃ₜ ℝ` induced by the strictly monotone diffeomorphism
`arclengthParam γ`. -/
noncomputable def arclengthHomeomorph (γ : Geometry.SupportConvexCurve) : ℝ ≃ₜ ℝ :=
  ((strictMono_arclengthParam γ).orderIsoOfSurjective (arclengthParam γ)
    (surjective_arclengthParam γ)).toHomeomorph

/-- Definitional unfolding of `arclengthHomeomorph`. -/
theorem arclengthHomeomorph_def (γ : Geometry.SupportConvexCurve) :
    arclengthHomeomorph γ =
      ((strictMono_arclengthParam γ).orderIsoOfSurjective (arclengthParam γ)
        (surjective_arclengthParam γ)).toHomeomorph := by
  rfl

/-- Evaluation formula for `arclengthHomeomorph`. -/
@[simp, grind =]
theorem arclengthHomeomorph_apply (γ : Geometry.SupportConvexCurve) (ψ : ℝ) :
    arclengthHomeomorph γ ψ = arclengthParam γ ψ := by
  rfl

/-- Outer normal angle `ψ(s)` as a function of arclength `s`. -/
noncomputable def angleOfArclength (γ : Geometry.SupportConvexCurve) (s : ℝ) : ℝ :=
  (arclengthHomeomorph γ).symm s

/-- Definitional unfolding of `angleOfArclength`. -/
theorem angleOfArclength_def (γ : Geometry.SupportConvexCurve) :
    angleOfArclength γ = (arclengthHomeomorph γ).symm := by
  rfl

/-- Evaluation formula for `angleOfArclength`. -/
theorem angleOfArclength_apply (γ : Geometry.SupportConvexCurve) (s : ℝ) :
    angleOfArclength γ s = (arclengthHomeomorph γ).symm s := by
  rfl

/-- Inverse simplification lemma rewriting `(arclengthHomeomorph γ).symm` to
`angleOfArclength γ`. -/
@[simp, grind =]
theorem arclengthHomeomorph_symm_apply (γ : Geometry.SupportConvexCurve) (s : ℝ) :
    (arclengthHomeomorph γ).symm s = angleOfArclength γ s := by
  rfl

/-- Right-inverse identity `arclengthParam γ (angleOfArclength γ s) = s`. -/
@[simp, grind =]
theorem arclengthParam_angleOfArclength (γ : Geometry.SupportConvexCurve) (s : ℝ) :
    arclengthParam γ (angleOfArclength γ s) = s :=
  (arclengthHomeomorph γ).apply_symm_apply s

/-- Left-inverse identity `angleOfArclength γ (arclengthParam γ ψ) = ψ`. -/
@[simp, grind =]
theorem angleOfArclength_arclengthParam (γ : Geometry.SupportConvexCurve) (ψ : ℝ) :
    angleOfArclength γ (arclengthParam γ ψ) = ψ :=
  (arclengthHomeomorph γ).symm_apply_apply ψ

/-- `angleOfArclength γ` is strictly increasing on `ℝ`. -/
theorem strictMono_angleOfArclength (γ : Geometry.SupportConvexCurve) :
    StrictMono (angleOfArclength γ) :=
  ((strictMono_arclengthParam γ).orderIsoOfSurjective (arclengthParam γ)
    (surjective_arclengthParam γ)).symm.strictMono

/-- Advancing arclength by `γ.perimeter` increases `angleOfArclength` by `2π`. -/
theorem angleOfArclength_add_perimeter (γ : Geometry.SupportConvexCurve) (s : ℝ) :
    angleOfArclength γ (s + γ.perimeter) = angleOfArclength γ s + 2 * Real.pi := by
  apply (strictMono_arclengthParam γ).injective
  rw [arclengthParam_angleOfArclength, arclengthParam_add_two_pi, arclengthParam_angleOfArclength]

/-- Derivative of `angleOfArclength γ` is the curvature $k(\psi(s)) = \rho(\psi(s))^{-1}$. -/
theorem hasDerivAt_angleOfArclength (γ : Geometry.SupportConvexCurve) (s : ℝ) :
    HasDerivAt (angleOfArclength γ) (γ.curvature (angleOfArclength γ s)) s := by
  have hcont : ContinuousAt (angleOfArclength γ) s :=
    (arclengthHomeomorph γ).symm.continuous.continuousAt
  have hinv : ∀ᶠ y in 𝓝 s, arclengthParam γ (angleOfArclength γ y) = y :=
    Filter.Eventually.of_forall (arclengthParam_angleOfArclength γ)
  have hd := HasDerivAt.of_local_left_inverse hcont
    (hasDerivAt_arclengthParam γ (angleOfArclength γ s))
    (γ.radiusOfCurvature_pos (angleOfArclength γ s)).ne' hinv
  rwa [← γ.curvature_apply] at hd

/-- `angleOfArclength γ` is $C^1$ smooth. -/
theorem contDiff_angleOfArclength (γ : Geometry.SupportConvexCurve) :
    ContDiff ℝ 1 (angleOfArclength γ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_angleOfArclength γ s).differentiableAt, ?_⟩
  rw [show deriv (angleOfArclength γ) = fun s ↦ γ.curvature (angleOfArclength γ s) from
    funext fun s ↦ (hasDerivAt_angleOfArclength γ s).deriv]
  have hc_k : Continuous γ.curvature := by
    rw [Geometry.SupportConvexCurve.curvature_def]
    exact (continuous_radiusOfCurvature γ).inv₀ fun ψ ↦ (γ.radiusOfCurvature_pos ψ).ne'
  exact hc_k.comp (arclengthHomeomorph γ).symm.continuous

/-- Unit-speed arclength parametrization $\tilde{\gamma}(s) = \gamma(\psi(s))$ of `γ`. -/
noncomputable def arclengthCurve (γ : Geometry.SupportConvexCurve) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  γ.point (angleOfArclength γ s)

/-- Definitional unfolding of `arclengthCurve`. -/
theorem arclengthCurve_def (γ : Geometry.SupportConvexCurve) :
    arclengthCurve γ = fun s ↦ γ.point (angleOfArclength γ s) := by
  rfl

/-- Evaluation formula for `arclengthCurve`. -/
theorem arclengthCurve_apply (γ : Geometry.SupportConvexCurve) (s : ℝ) :
    arclengthCurve γ s = γ.point (angleOfArclength γ s) := by
  rfl

/-- Evaluating `arclengthCurve γ` at `arclengthParam γ ψ` recovers `γ.point ψ`. -/
@[simp, grind =]
theorem arclengthCurve_arclengthParam (γ : Geometry.SupportConvexCurve) (ψ : ℝ) :
    arclengthCurve γ (arclengthParam γ ψ) = γ.point ψ := by
  rw [arclengthCurve_apply, angleOfArclength_arclengthParam]

/-- `arclengthCurve γ` is periodic with period `γ.perimeter`. -/
theorem periodic_arclengthCurve (γ : Geometry.SupportConvexCurve) :
    Function.Periodic (arclengthCurve γ) γ.perimeter := fun s ↦ by
  rw [arclengthCurve_apply, arclengthCurve_apply, angleOfArclength_add_perimeter,
    γ.periodic_point]

/-- First derivative of `arclengthCurve γ` is the unit tangent `Geometry.unitTangent (ψ(s))`. -/
theorem hasDerivAt_arclengthCurve (γ : Geometry.SupportConvexCurve) (s : ℝ) :
    HasDerivAt (arclengthCurve γ) (Geometry.unitTangent (angleOfArclength γ s)) s := by
  have hcomp := (γ.hasDerivAt_point (angleOfArclength γ s)).scomp s
    (hasDerivAt_angleOfArclength γ s)
  refine hcomp.congr_deriv ?_
  have hpos : 0 < γ.radiusOfCurvature (angleOfArclength γ s) :=
    γ.radiusOfCurvature_pos (angleOfArclength γ s)
  rw [smul_smul, γ.curvature_apply, inv_mul_cancel₀ hpos.ne', one_smul]

/-- Second derivative of `arclengthCurve γ` is
`-γ.curvature (ψ(s)) • Geometry.unitOuterNormal (ψ(s))`. -/
theorem hasDerivAt_deriv_arclengthCurve (γ : Geometry.SupportConvexCurve) (s : ℝ) :
    HasDerivAt (deriv (arclengthCurve γ))
      (-γ.curvature (angleOfArclength γ s) •
        Geometry.unitOuterNormal (angleOfArclength γ s)) s := by
  rw [show deriv (arclengthCurve γ) = fun t ↦ Geometry.unitTangent (angleOfArclength γ t) from
    funext fun t ↦ (hasDerivAt_arclengthCurve γ t).deriv]
  have hcomp := (Geometry.hasDerivAt_unitTangent (angleOfArclength γ s)).scomp s
    (hasDerivAt_angleOfArclength γ s)
  refine hcomp.congr_deriv ?_
  rw [smul_neg, neg_smul]

/-- `arclengthCurve γ` is $C^2$ smooth. -/
theorem contDiff_arclengthCurve (γ : Geometry.SupportConvexCurve) :
    ContDiff ℝ 2 (arclengthCurve γ) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_arclengthCurve γ s).differentiableAt,
    fun h ↦ absurd h (by simp), ?_⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_deriv_arclengthCurve γ s).differentiableAt, ?_⟩
  rw [show deriv (deriv (arclengthCurve γ)) = fun s ↦
      -γ.curvature (angleOfArclength γ s) • Geometry.unitOuterNormal (angleOfArclength γ s) from
    funext fun s ↦ (hasDerivAt_deriv_arclengthCurve γ s).deriv]
  have hc_k : Continuous γ.curvature := by
    rw [Geometry.SupportConvexCurve.curvature_def]
    exact (continuous_radiusOfCurvature γ).inv₀ fun ψ ↦ (γ.radiusOfCurvature_pos ψ).ne'
  have hc_u : Continuous Geometry.unitOuterNormal :=
    continuous_iff_continuousAt.mpr fun ψ ↦ (Geometry.hasDerivAt_unitOuterNormal ψ).continuousAt
  exact (hc_k.comp (arclengthHomeomorph γ).symm.continuous).neg.smul
    (hc_u.comp (arclengthHomeomorph γ).symm.continuous)

/-- Distinctness of `arclengthCurve γ` on `(0, γ.perimeter)` separation:
if `s₁ - s₀ ∈ (0, γ.perimeter)`, then `arclengthCurve γ s₁ ≠ arclengthCurve γ s₀`. -/
theorem arclengthCurve_ne_of_sub_mem_Ioo {γ : Geometry.SupportConvexCurve} {s₀ s₁ : ℝ}
    (hs : s₁ - s₀ ∈ Ioo 0 γ.perimeter) :
    arclengthCurve γ s₁ ≠ arclengthCurve γ s₀ := by
  set ψ₀ := angleOfArclength γ s₀
  set ψ₁ := angleOfArclength γ s₁
  have hlt1 : ψ₀ < ψ₁ := strictMono_angleOfArclength γ (by linarith [hs.1])
  have hlt2 : ψ₁ < ψ₀ + 2 * Real.pi := by
    rw [← angleOfArclength_add_perimeter]
    exact strictMono_angleOfArclength γ (by linarith [hs.2])
  have hno : ¬ ∃ k : ℤ, ψ₁ = ψ₀ + (k : ℝ) * (2 * Real.pi) := by
    rintro ⟨k, hk⟩
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    rcases le_or_gt k 0 with hk0 | hk1
    · have : (k : ℝ) * (2 * Real.pi) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hk0) h2pi.le
      linarith
    · have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have : 2 * Real.pi ≤ (k : ℝ) * (2 * Real.pi) := by nlinarith
      linarith
  have hlt_inner := γ.inner_point_unitOuterNormal_lt hno
  have heq_inner : ⟪γ.point ψ₀, Geometry.unitOuterNormal ψ₀⟫ = γ.h ψ₀ := by
    rw [γ.inner_point_unitOuterNormal, sub_self, Real.cos_zero, Real.sin_zero]; ring
  intro heq
  have heq' : γ.point ψ₁ = γ.point ψ₀ := by simpa [arclengthCurve_apply] using heq
  rw [heq', heq_inner] at hlt_inner
  exact lt_irrefl _ hlt_inner

/-- Arclength coordinate `s(z) = arclengthParam γ (angularOfSymplectic γ.h z).1` on phase space. -/
noncomputable def arclengthCoord (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) : ℝ :=
  arclengthParam γ (Dynamics.angularOfSymplectic γ.h z).1

/-- Definitional unfolding of `arclengthCoord`. -/
theorem arclengthCoord_def (γ : Geometry.SupportConvexCurve) :
    arclengthCoord γ = fun z ↦ arclengthParam γ (Dynamics.angularOfSymplectic γ.h z).1 := by
  rfl

/-- Evaluation formula for `arclengthCoord`. -/
theorem arclengthCoord_apply (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) :
    arclengthCoord γ z = arclengthParam γ (Dynamics.angularOfSymplectic γ.h z).1 := by
  rfl

/-! ### Part 3: Chord-Length Generating Function `L(s, s₁)` and Twist `L₁₂ > 0` -/

/-- The chord-length generating function $L(s_0, s_1) = \|\tilde{\gamma}(s_1) -
\tilde{\gamma}(s_0)\|$. -/
noncomputable def chordLengthGenFunc (γ : Geometry.SupportConvexCurve) (s₀ s₁ : ℝ) : ℝ :=
  ‖arclengthCurve γ s₁ - arclengthCurve γ s₀‖

/-- Definitional unfolding of `chordLengthGenFunc`. -/
theorem chordLengthGenFunc_def (γ : Geometry.SupportConvexCurve) :
    chordLengthGenFunc γ = fun s₀ s₁ ↦ ‖arclengthCurve γ s₁ - arclengthCurve γ s₀‖ := by
  rfl

/-- Evaluation formula for `chordLengthGenFunc`. -/
theorem chordLengthGenFunc_apply (γ : Geometry.SupportConvexCurve) (s₀ s₁ : ℝ) :
    chordLengthGenFunc γ s₀ s₁ = ‖arclengthCurve γ s₁ - arclengthCurve γ s₀‖ := by
  rfl

/-- Strict positivity of `chordLengthGenFunc γ s₀ s₁` when `s₁ - s₀ ∈ (0, γ.perimeter)`. -/
theorem chordLengthGenFunc_pos_of_sub_mem_Ioo {γ : Geometry.SupportConvexCurve} {s₀ s₁ : ℝ}
    (hs : s₁ - s₀ ∈ Ioo 0 γ.perimeter) :
    0 < chordLengthGenFunc γ s₀ s₁ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (arclengthCurve_ne_of_sub_mem_Ioo hs))

/-- `chordLengthGenFunc` is $C^2$ on the open strip `{(s₀, s₁) | s₁ - s₀ ∈ (0, γ.perimeter)}`. -/
theorem contDiffOn_chordLengthGenFunc (γ : Geometry.SupportConvexCurve) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ chordLengthGenFunc γ p.1 p.2)
      {p : ℝ × ℝ | p.2 - p.1 ∈ Ioo 0 γ.perimeter} := by
  have hdiff : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ arclengthCurve γ p.2 - arclengthCurve γ p.1) :=
    ((contDiff_arclengthCurve γ).comp contDiff_snd).sub
      ((contDiff_arclengthCurve γ).comp contDiff_fst)
  intro p hp
  have hne : arclengthCurve γ p.2 - arclengthCurve γ p.1 ≠ 0 :=
    sub_ne_zero.mpr (arclengthCurve_ne_of_sub_mem_Ioo hp)
  exact ((hdiff.contDiffAt).norm ℝ hne).contDiffWithinAt

private lemma eq_inner_unitOuterNormal_add_inner_unitTangent (ψ : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    v = ⟪v, Geometry.unitOuterNormal ψ⟫ • Geometry.unitOuterNormal ψ +
      ⟪v, Geometry.unitTangent ψ⟫ • Geometry.unitTangent ψ := by
  have h0 : ⟪v, Geometry.unitOuterNormal ψ⟫ =
      v.ofLp 0 * Real.cos ψ + v.ofLp 1 * Real.sin ψ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [Geometry.unitOuterNormal_ofLp_zero, Geometry.unitOuterNormal_ofLp_one, mul_comm]
  have h1 : ⟪v, Geometry.unitTangent ψ⟫ =
      -v.ofLp 0 * Real.sin ψ + v.ofLp 1 * Real.cos ψ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [Geometry.unitTangent_ofLp_zero, Geometry.unitTangent_ofLp_one]
    ring
  have hcs : Real.sin ψ ^ 2 + Real.cos ψ ^ 2 = 1 := Real.sin_sq_add_cos_sq ψ
  ext i; fin_cases i
  · simp [h0, h1, Geometry.unitOuterNormal_ofLp_zero, Geometry.unitTangent_ofLp_zero]
    linear_combination -v.ofLp 0 * hcs
  · simp [h0, h1, Geometry.unitOuterNormal_ofLp_one, Geometry.unitTangent_ofLp_one]
    linear_combination -v.ofLp 1 * hcs

/-- Chord geometry along a single billiard reflection step from `z ∈ Dynamics.billiardPhaseSpace`:
the outer-normal angle difference is `q₀.2 + q₁.2 ∈ (0, 2π)`, the arclength difference lies in
`(0, γ.perimeter)`, the chord length `ℓ` is positive, and `γ.point q₁.1 - γ.point q₀.1 =
ℓ • unitTangent φ₁`. -/
theorem chord_vec_eq_length_smul_unitTangent (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) :
    let q₀ := Dynamics.angularOfSymplectic γ.h z
    let q₁ := Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)
    let φ₁ := (Dynamics.billiardMap γ.h z).2
    let ℓ := ‖γ.point q₁.1 - γ.point q₀.1‖
    q₁.1 - q₀.1 = q₀.2 + q₁.2 ∧
      q₁.1 - q₀.1 ∈ Ioo 0 (2 * Real.pi) ∧
      arclengthParam γ q₁.1 - arclengthParam γ q₀.1 ∈ Ioo 0 γ.perimeter ∧
      0 < ℓ ∧
      γ.point q₁.1 - γ.point q₀.1 = ℓ • Geometry.unitTangent φ₁ := by
  set q₀ := Dynamics.angularOfSymplectic γ.h z
  set Tz := Dynamics.billiardMap γ.h z
  set q₁ := Dynamics.angularOfSymplectic γ.h Tz
  set φ₁ := Tz.2
  set ℓ := ‖γ.point q₁.1 - γ.point q₀.1‖
  have hTz : Tz ∈ Dynamics.billiardPhaseSpace γ.h :=
    (Dynamics.bijOn_billiardMap γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos).mapsTo hz
  obtain ⟨hq₀, hqz₀⟩ := Dynamics.angularToSymplectic_angularOfSymplectic
    γ.contDiff_h γ.radiusOfCurvature_pos hz
  obtain ⟨hq₁, hqz₁⟩ := Dynamics.angularToSymplectic_angularOfSymplectic
    γ.contDiff_h γ.radiusOfCurvature_pos hTz
  have hT_eq : Tz = Dynamics.angularToNextSymplectic γ.h q₀ := rfl
  have hφ₁_0 : φ₁ = q₀.1 + q₀.2 := by
    simp [φ₁, hT_eq, Dynamics.angularToNextSymplectic_apply]
  have hφ₁_1 : φ₁ = q₁.1 - q₁.2 := by
    simpa [φ₁, Dynamics.angularToSymplectic_apply] using (congrArg Prod.snd hqz₁).symm
  have hdiff_eq : q₁.1 - q₀.1 = q₀.2 + q₁.2 := by linarith
  have hdiff_mem : q₁.1 - q₀.1 ∈ Ioo 0 (2 * Real.pi) :=
    ⟨by linarith [hq₀.1, hq₁.1], by linarith [hq₀.2, hq₁.2]⟩
  have hs_mem : arclengthParam γ q₁.1 - arclengthParam γ q₀.1 ∈ Ioo 0 γ.perimeter := by
    refine ⟨sub_pos.mpr (strictMono_arclengthParam γ (by linarith [hdiff_mem.1])), ?_⟩
    have hlt := strictMono_arclengthParam γ
      (show q₁.1 < q₀.1 + 2 * Real.pi by linarith [hdiff_mem.2])
    rw [arclengthParam_add_two_pi] at hlt
    linarith
  have hℓ_pos : 0 < ℓ := by
    have hne := arclengthCurve_ne_of_sub_mem_Ioo hs_mem
    rw [arclengthCurve_arclengthParam, arclengthCurve_arclengthParam] at hne
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hp₁_0 : Tz.1 = Dynamics.bmMomentumPPrime (γ.h q₀.1) (deriv γ.h q₀.1) q₀.2 := by
    simp [Tz, Dynamics.billiardMap_apply, Dynamics.angularToNextSymplectic_apply, q₀]
  have hp₁_1 : Tz.1 = Dynamics.bmMomentumP (γ.h q₁.1) (deriv γ.h q₁.1) q₁.2 := by
    simpa [Dynamics.angularToSymplectic_apply] using (congrArg Prod.fst hqz₁).symm
  have hdot0 : ⟪γ.point q₀.1, Geometry.unitOuterNormal φ₁⟫ = Tz.1 := by
    rw [γ.inner_point_unitOuterNormal, show φ₁ - q₀.1 = q₀.2 by linarith, hp₁_0,
      Dynamics.bmMomentumPPrime_apply]
  have hdot1 : ⟪γ.point q₁.1, Geometry.unitOuterNormal φ₁⟫ = Tz.1 := by
    rw [γ.inner_point_unitOuterNormal, show φ₁ - q₁.1 = -q₁.2 by linarith,
      Real.cos_neg, Real.sin_neg, hp₁_1, Dynamics.bmMomentumP_apply]
    ring
  have hperp : ⟪γ.point q₁.1 - γ.point q₀.1, Geometry.unitOuterNormal φ₁⟫ = 0 := by
    rw [inner_sub_left, hdot1, hdot0, sub_self]
  set c := ⟪γ.point q₁.1 - γ.point q₀.1, Geometry.unitTangent φ₁⟫
  have hvec : γ.point q₁.1 - γ.point q₀.1 = c • Geometry.unitTangent φ₁ := by
    have hdecomp := eq_inner_unitOuterNormal_add_inner_unitTangent φ₁ (γ.point q₁.1 - γ.point q₀.1)
    rwa [hperp, zero_smul, zero_add] at hdecomp
  have hc_pos : 0 < c := by
    have hno : ¬ ∃ k : ℤ, q₁.1 = q₀.1 + (k : ℝ) * (2 * Real.pi) := by
      rintro ⟨k, hk⟩
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      rcases le_or_gt k 0 with hk0 | hk1
      · have : (k : ℝ) * (2 * Real.pi) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hk0) h2pi.le
        linarith [hdiff_mem.1]
      · have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        have : 2 * Real.pi ≤ (k : ℝ) * (2 * Real.pi) := by nlinarith
        linarith [hdiff_mem.2]
    have hlt_n : ⟪γ.point q₁.1 - γ.point q₀.1, Geometry.unitOuterNormal q₀.1⟫ < 0 := by
      rw [inner_sub_left]
      have h1 := γ.inner_point_unitOuterNormal_lt hno
      have h0 : ⟪γ.point q₀.1, Geometry.unitOuterNormal q₀.1⟫ = γ.h q₀.1 := by
        rw [γ.inner_point_unitOuterNormal, sub_self, Real.cos_zero, Real.sin_zero]; ring
      linarith
    rw [hvec, real_inner_smul_left, Geometry.inner_unitTangent_unitOuterNormal,
      show q₀.1 - φ₁ = -q₀.2 by linarith, Real.sin_neg] at hlt_n
    have hsin : 0 < Real.sin q₀.2 := Real.sin_pos_of_pos_of_lt_pi hq₀.1 hq₀.2
    nlinarith
  have hc_eq_ℓ : c = ℓ := by
    have hnorm : ℓ = |c| := by
      dsimp only [ℓ]
      rw [hvec, norm_smul, Real.norm_eq_abs, Geometry.norm_unitTangent, mul_one]
    rw [hnorm, abs_of_pos hc_pos]
  exact ⟨hdiff_eq, hdiff_mem, hs_mem, hℓ_pos, by rw [hc_eq_ℓ] at hvec; exact hvec⟩

/-- General first partial derivative of `chordLengthGenFunc` in its first argument on
`s₁ - s₀ ∈ (0, γ.perimeter)`. -/
theorem hasDerivAt_chordLengthGenFunc_fst {γ : Geometry.SupportConvexCurve} {s₀ s₁ : ℝ}
    (hs : s₁ - s₀ ∈ Ioo 0 γ.perimeter) :
    HasDerivAt (fun u ↦ chordLengthGenFunc γ u s₁)
      (-⟪Geometry.unitTangent (angleOfArclength γ s₀),
        (chordLengthGenFunc γ s₀ s₁)⁻¹ • (arclengthCurve γ s₁ - arclengthCurve γ s₀)⟫) s₀ := by
  have hL : 0 < chordLengthGenFunc γ s₀ s₁ := chordLengthGenFunc_pos_of_sub_mem_Ioo hs
  have hv : HasDerivAt (fun u ↦ arclengthCurve γ s₁ - arclengthCurve γ u)
      (-Geometry.unitTangent (angleOfArclength γ s₀)) s₀ := by
    simpa using (hasDerivAt_const s₀ (arclengthCurve γ s₁)).fun_sub (hasDerivAt_arclengthCurve γ s₀)
  have hsq : HasDerivAt (fun u ↦ ⟪arclengthCurve γ s₁ - arclengthCurve γ u,
      arclengthCurve γ s₁ - arclengthCurve γ u⟫)
      (2 * ⟪arclengthCurve γ s₁ - arclengthCurve γ s₀,
        -Geometry.unitTangent (angleOfArclength γ s₀)⟫) s₀ := by
    refine (hv.inner ℝ hv).congr_deriv ?_
    rw [real_inner_comm (arclengthCurve γ s₁ - arclengthCurve γ s₀)
      (-Geometry.unitTangent (angleOfArclength γ s₀))]; ring
  have hne_inner : ⟪arclengthCurve γ s₁ - arclengthCurve γ s₀,
      arclengthCurve γ s₁ - arclengthCurve γ s₀⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact (sq_pos_of_pos hL).ne'
  have hsqrt := (hsq.sqrt hne_inner).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ norm_eq_sqrt_real_inner _)
  refine hsqrt.congr_deriv ?_
  rw [← norm_eq_sqrt_real_inner, ← chordLengthGenFunc_apply, inner_neg_right, real_inner_smul_right,
    real_inner_comm (Geometry.unitTangent (angleOfArclength γ s₀))]
  field_simp [hL.ne']

/-- General first partial derivative of `chordLengthGenFunc` in its second argument on
`s₁ - s₀ ∈ (0, γ.perimeter)`. -/
theorem hasDerivAt_chordLengthGenFunc_snd {γ : Geometry.SupportConvexCurve} {s₀ s₁ : ℝ}
    (hs : s₁ - s₀ ∈ Ioo 0 γ.perimeter) :
    HasDerivAt (fun u ↦ chordLengthGenFunc γ s₀ u)
      (⟪Geometry.unitTangent (angleOfArclength γ s₁),
        (chordLengthGenFunc γ s₀ s₁)⁻¹ • (arclengthCurve γ s₁ - arclengthCurve γ s₀)⟫) s₁ := by
  have hL : 0 < chordLengthGenFunc γ s₀ s₁ := chordLengthGenFunc_pos_of_sub_mem_Ioo hs
  have hv : HasDerivAt (fun u ↦ arclengthCurve γ u - arclengthCurve γ s₀)
      (Geometry.unitTangent (angleOfArclength γ s₁)) s₁ := by
    simpa using (hasDerivAt_arclengthCurve γ s₁).fun_sub (hasDerivAt_const s₁ (arclengthCurve γ s₀))
  have hsq : HasDerivAt (fun u ↦ ⟪arclengthCurve γ u - arclengthCurve γ s₀,
      arclengthCurve γ u - arclengthCurve γ s₀⟫)
      (2 * ⟪arclengthCurve γ s₁ - arclengthCurve γ s₀,
        Geometry.unitTangent (angleOfArclength γ s₁)⟫) s₁ := by
    refine (hv.inner ℝ hv).congr_deriv ?_
    rw [real_inner_comm (arclengthCurve γ s₁ - arclengthCurve γ s₀)
      (Geometry.unitTangent (angleOfArclength γ s₁))]; ring
  have hne_inner : ⟪arclengthCurve γ s₁ - arclengthCurve γ s₀,
      arclengthCurve γ s₁ - arclengthCurve γ s₀⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact (sq_pos_of_pos hL).ne'
  have hsqrt := (hsq.sqrt hne_inner).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ norm_eq_sqrt_real_inner _)
  refine hsqrt.congr_deriv ?_
  rw [← norm_eq_sqrt_real_inner, ← chordLengthGenFunc_apply, real_inner_smul_right,
    real_inner_comm (Geometry.unitTangent (angleOfArclength γ s₁))]
  field_simp [hL.ne']

private lemma hasDerivAt_unitChord_fst {γ : Geometry.SupportConvexCurve} {s₀ s₁ : ℝ}
    (hs : s₁ - s₀ ∈ Ioo 0 γ.perimeter) :
    let e := (chordLengthGenFunc γ s₀ s₁)⁻¹ • (arclengthCurve γ s₁ - arclengthCurve γ s₀)
    let t₀ := Geometry.unitTangent (angleOfArclength γ s₀)
    HasDerivAt (fun u ↦ (chordLengthGenFunc γ u s₁)⁻¹ • (arclengthCurve γ s₁ - arclengthCurve γ u))
      ((⟪t₀, e⟫ / chordLengthGenFunc γ s₀ s₁) • e - (chordLengthGenFunc γ s₀ s₁)⁻¹ • t₀) s₀ := by
  have hL : 0 < chordLengthGenFunc γ s₀ s₁ := chordLengthGenFunc_pos_of_sub_mem_Ioo hs
  have hv : HasDerivAt (fun u ↦ arclengthCurve γ s₁ - arclengthCurve γ u)
      (-Geometry.unitTangent (angleOfArclength γ s₀)) s₀ := by
    simpa using (hasDerivAt_const s₀ (arclengthCurve γ s₁)).fun_sub (hasDerivAt_arclengthCurve γ s₀)
  have hinv := (hasDerivAt_chordLengthGenFunc_fst hs).inv hL.ne'
  refine (hinv.smul hv).congr_deriv ?_
  set L := chordLengthGenFunc γ s₀ s₁
  set v := arclengthCurve γ s₁ - arclengthCurve γ s₀
  set e := L⁻¹ • v
  set t₀ := Geometry.unitTangent (angleOfArclength γ s₀)
  have hv_eq : v = L • e := by dsimp [e]; rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  calc L⁻¹ • (-t₀) + (-(-⟪t₀, e⟫) / L ^ 2) • v
      = (⟪t₀, e⟫ / L ^ 2) • (L • e) - L⁻¹ • t₀ := by
        rw [neg_neg, hv_eq, smul_neg, add_comm, ← sub_eq_add_neg]
    _ = (⟪t₀, e⟫ / L) • e - L⁻¹ • t₀ := by
        rw [smul_smul]
        congr 1
        field_simp [hL.ne']

private lemma hasDerivAt_unitChord_snd {γ : Geometry.SupportConvexCurve} {s₀ s₁ : ℝ}
    (hs : s₁ - s₀ ∈ Ioo 0 γ.perimeter) :
    let e := (chordLengthGenFunc γ s₀ s₁)⁻¹ • (arclengthCurve γ s₁ - arclengthCurve γ s₀)
    let t₁ := Geometry.unitTangent (angleOfArclength γ s₁)
    HasDerivAt (fun u ↦ (chordLengthGenFunc γ s₀ u)⁻¹ • (arclengthCurve γ u - arclengthCurve γ s₀))
      ((chordLengthGenFunc γ s₀ s₁)⁻¹ • t₁ - (⟪t₁, e⟫ / chordLengthGenFunc γ s₀ s₁) • e) s₁ := by
  have hL : 0 < chordLengthGenFunc γ s₀ s₁ := chordLengthGenFunc_pos_of_sub_mem_Ioo hs
  have hv : HasDerivAt (fun u ↦ arclengthCurve γ u - arclengthCurve γ s₀)
      (Geometry.unitTangent (angleOfArclength γ s₁)) s₁ := by
    simpa using (hasDerivAt_arclengthCurve γ s₁).fun_sub (hasDerivAt_const s₁ (arclengthCurve γ s₀))
  have hinv := (hasDerivAt_chordLengthGenFunc_snd hs).inv hL.ne'
  refine (hinv.smul hv).congr_deriv ?_
  set L := chordLengthGenFunc γ s₀ s₁
  set v := arclengthCurve γ s₁ - arclengthCurve γ s₀
  set e := L⁻¹ • v
  set t₁ := Geometry.unitTangent (angleOfArclength γ s₁)
  have hv_eq : v = L • e := by dsimp [e]; rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  calc L⁻¹ • t₁ + (-⟪t₁, e⟫ / L ^ 2) • v
      = L⁻¹ • t₁ - (⟪t₁, e⟫ / L ^ 2) • (L • e) := by rw [hv_eq, neg_div, neg_smul]; abel
    _ = L⁻¹ • t₁ - (⟪t₁, e⟫ / L) • e := by
        congr 1; rw [smul_smul]; congr 1; field_simp [hL.ne']

/-- General second mixed partial derivative $L_{12}(s_0, s_1)$ on `s₁ - s₀ ∈ (0, γ.perimeter)`. -/
theorem hasDerivAt_deriv_chordLengthGenFunc_fst_snd {γ : Geometry.SupportConvexCurve}
    {s₀ s₁ : ℝ} (hs : s₁ - s₀ ∈ Ioo 0 γ.perimeter) :
    let e := (chordLengthGenFunc γ s₀ s₁)⁻¹ • (arclengthCurve γ s₁ - arclengthCurve γ s₀)
    let t₀ := Geometry.unitTangent (angleOfArclength γ s₀)
    let t₁ := Geometry.unitTangent (angleOfArclength γ s₁)
    HasDerivAt (fun u ↦ deriv (fun v ↦ chordLengthGenFunc γ v u) s₀)
      ((⟪t₀, e⟫ * ⟪t₁, e⟫ - ⟪t₀, t₁⟫) / chordLengthGenFunc γ s₀ s₁) s₁ := by
  have hev_mem : ∀ᶠ u in 𝓝 s₁, u - s₀ ∈ Ioo 0 γ.perimeter :=
    (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hs)
  have hev_eq : (fun u ↦ deriv (fun v ↦ chordLengthGenFunc γ v u) s₀) =ᶠ[𝓝 s₁]
      fun u ↦ -⟪Geometry.unitTangent (angleOfArclength γ s₀),
        (chordLengthGenFunc γ s₀ u)⁻¹ • (arclengthCurve γ u - arclengthCurve γ s₀)⟫ := by
    filter_upwards [hev_mem] with u hu
    exact (hasDerivAt_chordLengthGenFunc_fst hu).deriv
  have hd_inner := ((hasDerivAt_const s₁
    (Geometry.unitTangent (angleOfArclength γ s₀))).inner ℝ (hasDerivAt_unitChord_snd hs)).neg
  refine (hd_inner.congr_of_eventuallyEq hev_eq).congr_deriv ?_
  simp only [inner_sub_right, real_inner_smul_right, inner_zero_left, add_zero]
  ring

/-- General pure second partial derivative $L_{11}(s_0, s_1)$ on `s₁ - s₀ ∈ (0, γ.perimeter)`. -/
theorem hasDerivAt_deriv_chordLengthGenFunc_fst_fst {γ : Geometry.SupportConvexCurve}
    {s₀ s₁ : ℝ} (hs : s₁ - s₀ ∈ Ioo 0 γ.perimeter) :
    let e := (chordLengthGenFunc γ s₀ s₁)⁻¹ • (arclengthCurve γ s₁ - arclengthCurve γ s₀)
    let t₀ := Geometry.unitTangent (angleOfArclength γ s₀)
    let n₀ := Geometry.unitOuterNormal (angleOfArclength γ s₀)
    HasDerivAt (fun u ↦ deriv (fun v ↦ chordLengthGenFunc γ v s₁) u)
      ((1 - ⟪t₀, e⟫ ^ 2) / chordLengthGenFunc γ s₀ s₁ +
        γ.curvature (angleOfArclength γ s₀) * ⟪n₀, e⟫) s₀ := by
  have hev_mem : ∀ᶠ u in 𝓝 s₀, s₁ - u ∈ Ioo 0 γ.perimeter :=
    (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hs)
  have hev_eq : (fun u ↦ deriv (fun v ↦ chordLengthGenFunc γ v s₁) u) =ᶠ[𝓝 s₀]
      fun u ↦ -⟪Geometry.unitTangent (angleOfArclength γ u),
        (chordLengthGenFunc γ u s₁)⁻¹ • (arclengthCurve γ s₁ - arclengthCurve γ u)⟫ := by
    filter_upwards [hev_mem] with u hu
    exact (hasDerivAt_chordLengthGenFunc_fst hu).deriv
  have hd_t : HasDerivAt (fun u ↦ Geometry.unitTangent (angleOfArclength γ u))
      (-γ.curvature (angleOfArclength γ s₀) •
        Geometry.unitOuterNormal (angleOfArclength γ s₀)) s₀ := by
    have heq : (fun u ↦ Geometry.unitTangent (angleOfArclength γ u)) =
        deriv (arclengthCurve γ) :=
      funext fun u ↦ (hasDerivAt_arclengthCurve γ u).deriv.symm
    rw [heq]
    exact hasDerivAt_deriv_arclengthCurve γ s₀
  have hd_inner := (hd_t.inner ℝ (hasDerivAt_unitChord_fst hs)).neg
  refine (hd_inner.congr_of_eventuallyEq hev_eq).congr_deriv ?_
  have ht_norm : ⟪Geometry.unitTangent (angleOfArclength γ s₀),
      Geometry.unitTangent (angleOfArclength γ s₀)⟫ = 1 := by
    rw [Geometry.inner_unitTangent_unitTangent, sub_self, Real.cos_zero]
  simp only [inner_sub_right, real_inner_smul_right, real_inner_smul_left, ht_norm, mul_one]
  ring

/-- General pure second partial derivative $L_{22}(s_0, s_1)$ on `s₁ - s₀ ∈ (0, γ.perimeter)`. -/
theorem hasDerivAt_deriv_chordLengthGenFunc_snd_snd {γ : Geometry.SupportConvexCurve}
    {s₀ s₁ : ℝ} (hs : s₁ - s₀ ∈ Ioo 0 γ.perimeter) :
    let e := (chordLengthGenFunc γ s₀ s₁)⁻¹ • (arclengthCurve γ s₁ - arclengthCurve γ s₀)
    let t₁ := Geometry.unitTangent (angleOfArclength γ s₁)
    let n₁ := Geometry.unitOuterNormal (angleOfArclength γ s₁)
    HasDerivAt (fun u ↦ deriv (fun v ↦ chordLengthGenFunc γ s₀ v) u)
      ((1 - ⟪t₁, e⟫ ^ 2) / chordLengthGenFunc γ s₀ s₁ -
        γ.curvature (angleOfArclength γ s₁) * ⟪n₁, e⟫) s₁ := by
  have hev_mem : ∀ᶠ u in 𝓝 s₁, u - s₀ ∈ Ioo 0 γ.perimeter :=
    (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hs)
  have hev_eq : (fun u ↦ deriv (fun v ↦ chordLengthGenFunc γ s₀ v) u) =ᶠ[𝓝 s₁]
      fun u ↦ ⟪Geometry.unitTangent (angleOfArclength γ u),
        (chordLengthGenFunc γ s₀ u)⁻¹ • (arclengthCurve γ u - arclengthCurve γ s₀)⟫ := by
    filter_upwards [hev_mem] with u hu
    exact (hasDerivAt_chordLengthGenFunc_snd hu).deriv
  have hd_t : HasDerivAt (fun u ↦ Geometry.unitTangent (angleOfArclength γ u))
      (-γ.curvature (angleOfArclength γ s₁) •
        Geometry.unitOuterNormal (angleOfArclength γ s₁)) s₁ := by
    have heq : (fun u ↦ Geometry.unitTangent (angleOfArclength γ u)) =
        deriv (arclengthCurve γ) :=
      funext fun u ↦ (hasDerivAt_arclengthCurve γ u).deriv.symm
    rw [heq]
    exact hasDerivAt_deriv_arclengthCurve γ s₁
  have hd_inner := hd_t.inner ℝ (hasDerivAt_unitChord_snd hs)
  refine (hd_inner.congr_of_eventuallyEq hev_eq).congr_deriv ?_
  have ht_norm : ⟪Geometry.unitTangent (angleOfArclength γ s₁),
      Geometry.unitTangent (angleOfArclength γ s₁)⟫ = 1 := by
    rw [Geometry.inner_unitTangent_unitTangent, sub_self, Real.cos_zero]
  simp only [inner_sub_right, real_inner_smul_right, real_inner_smul_left, ht_norm, mul_one]
  ring

/-- Chord length `‖γ(ψ₁) - γ(ψ₀)‖` along the billiard step `z ↦ Dynamics.billiardMap γ.h z`. -/
noncomputable def chordStepLength (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) : ℝ :=
  ‖γ.point (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).1 -
    γ.point (Dynamics.angularOfSymplectic γ.h z).1‖

/-- Definitional unfolding of `chordStepLength`. -/
theorem chordStepLength_def (γ : Geometry.SupportConvexCurve) :
    chordStepLength γ = fun z ↦
      ‖γ.point (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).1 -
        γ.point (Dynamics.angularOfSymplectic γ.h z).1‖ := by
  rfl

/-- Evaluation formula for `chordStepLength`. -/
theorem chordStepLength_apply (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) :
    chordStepLength γ z =
      ‖γ.point (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).1 -
        γ.point (Dynamics.angularOfSymplectic γ.h z).1‖ := by
  rfl

/-- Explicit mixed second partial derivative $L_{12}(z) = \frac{\sin\delta_0 \sin\delta_1}{\ell}$
of `chordLengthGenFunc` at a billiard step `z ↦ Dynamics.billiardMap γ.h z`. -/
noncomputable def chordL12 (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) : ℝ :=
  Real.sin (Dynamics.angularOfSymplectic γ.h z).2 *
    Real.sin (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).2 /
    chordStepLength γ z

/-- Definitional unfolding of `chordL12`. -/
theorem chordL12_def (γ : Geometry.SupportConvexCurve) :
    chordL12 γ = fun z ↦
      Real.sin (Dynamics.angularOfSymplectic γ.h z).2 *
        Real.sin (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).2 /
        chordStepLength γ z := by
  rfl

/-- Evaluation formula for `chordL12`. -/
theorem chordL12_apply (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) :
    chordL12 γ z =
      Real.sin (Dynamics.angularOfSymplectic γ.h z).2 *
        Real.sin (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).2 /
        chordStepLength γ z := by
  rfl

/-- Explicit pure second partial derivative $L_{11}(z) = \frac{\sin^2\delta_0}{\ell} -
k(\psi_0)\sin\delta_0$ at a billiard step `z ↦ Dynamics.billiardMap γ.h z`. -/
noncomputable def chordL11 (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) : ℝ :=
  Real.sin (Dynamics.angularOfSymplectic γ.h z).2 ^ 2 / chordStepLength γ z -
    γ.curvature (Dynamics.angularOfSymplectic γ.h z).1 *
      Real.sin (Dynamics.angularOfSymplectic γ.h z).2

/-- Definitional unfolding of `chordL11`. -/
theorem chordL11_def (γ : Geometry.SupportConvexCurve) :
    chordL11 γ = fun z ↦
      Real.sin (Dynamics.angularOfSymplectic γ.h z).2 ^ 2 / chordStepLength γ z -
        γ.curvature (Dynamics.angularOfSymplectic γ.h z).1 *
          Real.sin (Dynamics.angularOfSymplectic γ.h z).2 := by
  rfl

/-- Evaluation formula for `chordL11`. -/
theorem chordL11_apply (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) :
    chordL11 γ z =
      Real.sin (Dynamics.angularOfSymplectic γ.h z).2 ^ 2 / chordStepLength γ z -
        γ.curvature (Dynamics.angularOfSymplectic γ.h z).1 *
          Real.sin (Dynamics.angularOfSymplectic γ.h z).2 := by
  rfl

/-- Explicit pure second partial derivative $L_{22}(z) = \frac{\sin^2\delta_1}{\ell} -
k(\psi_1)\sin\delta_1$ at a billiard step `z ↦ Dynamics.billiardMap γ.h z`. -/
noncomputable def chordL22 (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) : ℝ :=
  Real.sin (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).2 ^ 2 /
      chordStepLength γ z -
    γ.curvature (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).1 *
      Real.sin (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).2

/-- Definitional unfolding of `chordL22`. -/
theorem chordL22_def (γ : Geometry.SupportConvexCurve) :
    chordL22 γ = fun z ↦
      Real.sin (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).2 ^ 2 /
          chordStepLength γ z -
        γ.curvature (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).1 *
          Real.sin (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).2 := by
  rfl

/-- Evaluation formula for `chordL22`. -/
theorem chordL22_apply (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) :
    chordL22 γ z =
      Real.sin (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).2 ^ 2 /
          chordStepLength γ z -
        γ.curvature (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).1 *
          Real.sin (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).2 := by
  rfl

private lemma step_chord_quantities (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) :
    let q₀ := Dynamics.angularOfSymplectic γ.h z
    let q₁ := Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)
    let s₀ := arclengthCoord γ z
    let s₁ := arclengthCoord γ (Dynamics.billiardMap γ.h z)
    let φ₁ := (Dynamics.billiardMap γ.h z).2
    s₁ - s₀ ∈ Ioo 0 γ.perimeter ∧
      chordLengthGenFunc γ s₀ s₁ = chordStepLength γ z ∧
      0 < chordStepLength γ z ∧
      (chordLengthGenFunc γ s₀ s₁)⁻¹ • (arclengthCurve γ s₁ - arclengthCurve γ s₀) =
        Geometry.unitTangent φ₁ ∧
      φ₁ - q₀.1 = q₀.2 ∧
      φ₁ - q₁.1 = -q₁.2 := by
  obtain ⟨hdiff, _, hs_mem, hℓ_pos, hvec⟩ := chord_vec_eq_length_smul_unitTangent γ hz
  set q₀ := Dynamics.angularOfSymplectic γ.h z
  set q₁ := Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)
  set s₀ := arclengthCoord γ z
  set s₁ := arclengthCoord γ (Dynamics.billiardMap γ.h z)
  set φ₁ := (Dynamics.billiardMap γ.h z).2
  set ℓ := ‖γ.point q₁.1 - γ.point q₀.1‖
  have hs₀ : s₀ = arclengthParam γ q₀.1 := arclengthCoord_apply γ z
  have hs₁ : s₁ = arclengthParam γ q₁.1 := arclengthCoord_apply γ (Dynamics.billiardMap γ.h z)
  have hL_norm : chordLengthGenFunc γ s₀ s₁ = ℓ := by
    rw [chordLengthGenFunc_apply, hs₀, hs₁,
      arclengthCurve_arclengthParam, arclengthCurve_arclengthParam]
  have hL_eq : chordLengthGenFunc γ s₀ s₁ = chordStepLength γ z := by
    rw [hL_norm, chordStepLength_apply]
  have hℓ_step_pos : 0 < chordStepLength γ z := by rw [chordStepLength_apply]; exact hℓ_pos
  have he_eq : (chordLengthGenFunc γ s₀ s₁)⁻¹ •
      (arclengthCurve γ s₁ - arclengthCurve γ s₀) = Geometry.unitTangent φ₁ := by
    rw [hL_norm, hs₀, hs₁, arclengthCurve_arclengthParam, arclengthCurve_arclengthParam, hvec,
      smul_smul, inv_mul_cancel₀ hℓ_pos.ne', one_smul]
  have hφ₁_0 : φ₁ = q₀.1 + q₀.2 := by
    simp [φ₁, Dynamics.billiardMap_apply, Dynamics.angularToNextSymplectic_apply, q₀]
  exact ⟨hs_mem, hL_eq, hℓ_step_pos, he_eq, by linarith, by linarith⟩

/-- First partial derivative $\partial_1 L(s_0, s_1) = -\cos \delta_0$ along a billiard step. -/
theorem hasDerivAt_chordLengthGenFunc_fst_step (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) :
    let s₀ := arclengthCoord γ z
    let s₁ := arclengthCoord γ (Dynamics.billiardMap γ.h z)
    let q₀ := Dynamics.angularOfSymplectic γ.h z
    HasDerivAt (fun u ↦ chordLengthGenFunc γ u s₁) (-Real.cos q₀.2) s₀ := by
  obtain ⟨hs_mem, _, _, he_eq, hφ₀, _⟩ := step_chord_quantities γ hz
  refine (hasDerivAt_chordLengthGenFunc_fst hs_mem).congr_deriv ?_
  rw [he_eq, arclengthCoord_apply, angleOfArclength_arclengthParam,
    Geometry.inner_unitTangent_unitTangent, hφ₀]

/-- Second-variable first partial derivative $\partial_2 L(s_0, s_1) = \cos \delta_1$ along a
billiard step. -/
theorem hasDerivAt_chordLengthGenFunc_snd_step (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) :
    let s₀ := arclengthCoord γ z
    let s₁ := arclengthCoord γ (Dynamics.billiardMap γ.h z)
    let q₁ := Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)
    HasDerivAt (fun u ↦ chordLengthGenFunc γ s₀ u) (Real.cos q₁.2) s₁ := by
  obtain ⟨hs_mem, _, _, he_eq, _, hφ₁⟩ := step_chord_quantities γ hz
  refine (hasDerivAt_chordLengthGenFunc_snd hs_mem).congr_deriv ?_
  rw [he_eq, arclengthCoord_apply, angleOfArclength_arclengthParam,
    Geometry.inner_unitTangent_unitTangent, hφ₁, Real.cos_neg]

/-- Mixed second partial derivative $L_{12}(s_0, s_1) = \text{chordL12}$ along a billiard step. -/
theorem hasDerivAt_deriv_chordLengthGenFunc_fst_snd_step (γ : Geometry.SupportConvexCurve)
    {z : ℝ × ℝ} (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) :
    let s₀ := arclengthCoord γ z
    let s₁ := arclengthCoord γ (Dynamics.billiardMap γ.h z)
    HasDerivAt (fun u ↦ deriv (fun v ↦ chordLengthGenFunc γ v u) s₀) (chordL12 γ z) s₁ := by
  obtain ⟨hs_mem, hL_eq, _, he_eq, hφ₀, hφ₁⟩ := step_chord_quantities γ hz
  refine (hasDerivAt_deriv_chordLengthGenFunc_fst_snd hs_mem).congr_deriv ?_
  rw [he_eq, hL_eq, arclengthCoord_apply, arclengthCoord_apply,
    angleOfArclength_arclengthParam, angleOfArclength_arclengthParam,
    Geometry.inner_unitTangent_unitTangent, Geometry.inner_unitTangent_unitTangent,
    Geometry.inner_unitTangent_unitTangent, hφ₀, hφ₁, Real.cos_neg,
    show (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).1 -
        (Dynamics.angularOfSymplectic γ.h z).1 =
      (Dynamics.angularOfSymplectic γ.h z).2 +
        (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).2 by linarith,
    Real.cos_add, chordL12_apply]
  ring

/-- Pure first-variable second partial derivative $L_{11}(s_0, s_1) = \text{chordL11}$ along a
billiard step. -/
theorem hasDerivAt_deriv_chordLengthGenFunc_fst_fst_step (γ : Geometry.SupportConvexCurve)
    {z : ℝ × ℝ} (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) :
    let s₀ := arclengthCoord γ z
    let s₁ := arclengthCoord γ (Dynamics.billiardMap γ.h z)
    HasDerivAt (fun u ↦ deriv (fun v ↦ chordLengthGenFunc γ v s₁) u) (chordL11 γ z) s₀ := by
  obtain ⟨hs_mem, hL_eq, _, he_eq, hφ₀, _⟩ := step_chord_quantities γ hz
  refine (hasDerivAt_deriv_chordLengthGenFunc_fst_fst hs_mem).congr_deriv ?_
  rw [he_eq, hL_eq, arclengthCoord_apply, angleOfArclength_arclengthParam,
    Geometry.inner_unitTangent_unitTangent, real_inner_comm,
    Geometry.inner_unitTangent_unitOuterNormal, hφ₀,
    show (Dynamics.angularOfSymplectic γ.h z).1 - (Dynamics.billiardMap γ.h z).2 =
      -(Dynamics.angularOfSymplectic γ.h z).2 by linarith,
    Real.sin_neg, chordL11_apply]
  have hcs := Real.sin_sq_add_cos_sq (Dynamics.angularOfSymplectic γ.h z).2
  rw [show 1 - Real.cos (Dynamics.angularOfSymplectic γ.h z).2 ^ 2 =
    Real.sin (Dynamics.angularOfSymplectic γ.h z).2 ^ 2 by linarith]
  ring

/-- Pure second-variable second partial derivative $L_{22}(s_0, s_1) = \text{chordL22}$ along a
billiard step. -/
theorem hasDerivAt_deriv_chordLengthGenFunc_snd_snd_step (γ : Geometry.SupportConvexCurve)
    {z : ℝ × ℝ} (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) :
    let s₀ := arclengthCoord γ z
    let s₁ := arclengthCoord γ (Dynamics.billiardMap γ.h z)
    HasDerivAt (fun u ↦ deriv (fun v ↦ chordLengthGenFunc γ s₀ v) u) (chordL22 γ z) s₁ := by
  obtain ⟨hs_mem, hL_eq, _, he_eq, _, hφ₁⟩ := step_chord_quantities γ hz
  refine (hasDerivAt_deriv_chordLengthGenFunc_snd_snd hs_mem).congr_deriv ?_
  rw [he_eq, hL_eq, arclengthCoord_apply, angleOfArclength_arclengthParam,
    Geometry.inner_unitTangent_unitTangent, real_inner_comm,
    Geometry.inner_unitTangent_unitOuterNormal, hφ₁, Real.cos_neg,
    show (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).1 -
        (Dynamics.billiardMap γ.h z).2 =
      (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).2 by linarith,
    chordL22_apply]
  have hcs := Real.sin_sq_add_cos_sq
    (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).2
  rw [show 1 - Real.cos (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).2 ^ 2 =
    Real.sin (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).2 ^ 2 by linarith]

/-- Equation `\label{eq:twist}`: strict positive twist $L_{12}(s_0, s_1) > 0$ along every billiard
step `z ∈ Dynamics.billiardPhaseSpace γ.h`. -/
theorem chordL12_pos (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) :
    0 < chordL12 γ z := by
  have hTz : Dynamics.billiardMap γ.h z ∈ Dynamics.billiardPhaseSpace γ.h :=
    (Dynamics.bijOn_billiardMap γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos).mapsTo hz
  obtain ⟨hq₀, _⟩ := Dynamics.angularToSymplectic_angularOfSymplectic
    γ.contDiff_h γ.radiusOfCurvature_pos hz
  obtain ⟨hq₁, _⟩ := Dynamics.angularToSymplectic_angularOfSymplectic
    γ.contDiff_h γ.radiusOfCurvature_pos hTz
  obtain ⟨_, _, hℓ_pos, _⟩ := step_chord_quantities γ hz
  rw [chordL12_apply]
  exact div_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi hq₀.1 hq₀.2)
    (Real.sin_pos_of_pos_of_lt_pi hq₁.1 hq₁.2)) hℓ_pos

/-! ### Part 4: Arclength Phase-Space Coordinate `s(z)` and Tangent Bridge Identity -/

/-- Differentiability and explicit differential of `arclengthCoord γ` on the open phase space
`Dynamics.billiardPhaseSpace γ.h`:
$ds(w) = \frac{\rho(\psi(z))}{2}(d\varphi(w) + d\varphi_1(w))$. -/
theorem hasFDerivAt_arclengthCoord (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) :
    DifferentiableAt ℝ (arclengthCoord γ) z ∧
      ∀ w : ℝ × ℝ, fderiv ℝ (arclengthCoord γ) z w =
        (γ.radiusOfCurvature (Dynamics.angularOfSymplectic γ.h z).1 / 2) *
          (w.2 + (fderiv ℝ (Dynamics.billiardMap γ.h) z w).2) := by
  have hU_open := Dynamics.isOpen_billiardPhaseSpace γ.continuous_h
  have hloc : arclengthCoord γ =ᶠ[𝓝 z] fun y : ℝ × ℝ ↦
      arclengthParam γ ((y.2 + (Dynamics.billiardMap γ.h y).2) / 2) := by
    filter_upwards [hU_open.mem_nhds hz] with y hy
    obtain ⟨_, hqy⟩ := Dynamics.angularToSymplectic_angularOfSymplectic
      γ.contDiff_h γ.radiusOfCurvature_pos hy
    have hy2 : y.2 = (Dynamics.angularOfSymplectic γ.h y).1 -
        (Dynamics.angularOfSymplectic γ.h y).2 := by
      simpa [Dynamics.angularToSymplectic_apply] using (congrArg Prod.snd hqy).symm
    have hTy2 : (Dynamics.billiardMap γ.h y).2 = (Dynamics.angularOfSymplectic γ.h y).1 +
        (Dynamics.angularOfSymplectic γ.h y).2 := by
      simp [Dynamics.billiardMap_apply, Dynamics.angularToNextSymplectic_apply]
    rw [arclengthCoord_apply, show (y.2 + (Dynamics.billiardMap γ.h y).2) / 2 =
      (Dynamics.angularOfSymplectic γ.h y).1 by linarith]
  have hT_cd : ContDiffAt ℝ 1 (Dynamics.billiardMap γ.h) z :=
    (Dynamics.contDiffOn_billiardMap γ.contDiff_h γ.radiusOfCurvature_pos).contDiffAt
      (hU_open.mem_nhds hz)
  have hT_diff : HasFDerivAt (Dynamics.billiardMap γ.h)
      (fderiv ℝ (Dynamics.billiardMap γ.h) z) z :=
    (hT_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hsum : HasFDerivAt (fun y : ℝ × ℝ ↦ y.2 + (Dynamics.billiardMap γ.h y).2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ (Dynamics.billiardMap γ.h) z)) z :=
    hasFDerivAt_snd.fun_add ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z hT_diff)
  have hmid : HasFDerivAt (fun y : ℝ × ℝ ↦ (y.2 + (Dynamics.billiardMap γ.h y).2) / 2)
      ((1 / 2 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ (Dynamics.billiardMap γ.h) z))) z :=
    (hsum.const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [Pi.smul_apply, smul_eq_mul]; ring)
  have hmid_val : (z.2 + (Dynamics.billiardMap γ.h z).2) / 2 =
      (Dynamics.angularOfSymplectic γ.h z).1 := by
    obtain ⟨_, hqz⟩ := Dynamics.angularToSymplectic_angularOfSymplectic
      γ.contDiff_h γ.radiusOfCurvature_pos hz
    have hz2 : z.2 = (Dynamics.angularOfSymplectic γ.h z).1 -
        (Dynamics.angularOfSymplectic γ.h z).2 := by
      simpa [Dynamics.angularToSymplectic_apply] using (congrArg Prod.snd hqz).symm
    have hTz2 : (Dynamics.billiardMap γ.h z).2 = (Dynamics.angularOfSymplectic γ.h z).1 +
        (Dynamics.angularOfSymplectic γ.h z).2 := by
      simp [Dynamics.billiardMap_apply, Dynamics.angularToNextSymplectic_apply]
    linarith
  have harc := (hmid_val ▸ hasDerivAt_arclengthParam γ
    (Dynamics.angularOfSymplectic γ.h z).1).comp_hasFDerivAt z hmid
  have hres := harc.congr_of_eventuallyEq hloc
  refine ⟨hres.differentiableAt, fun w ↦ ?_⟩
  rw [hres.fderiv]
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  rw [hmid_val]
  ring

/-- Tangent bridge identity relating the outgoing angle differential `dφ₁` and the arclength
differentials `ds₀, ds₁` along any tangent vector `w : ℝ × ℝ` at `z ∈ Dynamics.billiardPhaseSpace`:
$\ell(z)\,d\varphi_1(w) = ds(z)(w)\,\sin\delta_0 + ds(T z)(DT_z w)\,\sin\delta_1$. -/
theorem chordStepLength_mul_fderiv_billiardMap_snd (γ : Geometry.SupportConvexCurve)
    {z : ℝ × ℝ} (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) (w : ℝ × ℝ) :
    chordStepLength γ z * (fderiv ℝ (Dynamics.billiardMap γ.h) z w).2 =
      fderiv ℝ (arclengthCoord γ) z w * Real.sin (Dynamics.angularOfSymplectic γ.h z).2 +
        fderiv ℝ (arclengthCoord γ) (Dynamics.billiardMap γ.h z)
            (fderiv ℝ (Dynamics.billiardMap γ.h) z w) *
          Real.sin (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).2 := by
  have hU_open := Dynamics.isOpen_billiardPhaseSpace γ.continuous_h
  have hTz : Dynamics.billiardMap γ.h z ∈ Dynamics.billiardPhaseSpace γ.h :=
    (Dynamics.bijOn_billiardMap γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos).mapsTo hz
  let g : ℝ × ℝ → ℝ := fun y ↦
    ⟪arclengthCurve γ (arclengthCoord γ (Dynamics.billiardMap γ.h y)) -
        arclengthCurve γ (arclengthCoord γ y),
      Geometry.unitOuterNormal (Dynamics.billiardMap γ.h y).2⟫
  have hg_zero : g =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hU_open.mem_nhds hz] with y hy
    obtain ⟨_, _, _, _, hvec⟩ := chord_vec_eq_length_smul_unitTangent γ hy
    dsimp only [g]
    rw [arclengthCoord_apply, arclengthCoord_apply,
      arclengthCurve_arclengthParam, arclengthCurve_arclengthParam, hvec, real_inner_smul_left,
      real_inner_comm, Geometry.inner_unitOuterNormal_unitTangent, mul_zero]
  have hT_cd : ContDiffAt ℝ 1 (Dynamics.billiardMap γ.h) z :=
    (Dynamics.contDiffOn_billiardMap γ.contDiff_h γ.radiusOfCurvature_pos).contDiffAt
      (hU_open.mem_nhds hz)
  have hT_diff : HasFDerivAt (Dynamics.billiardMap γ.h)
      (fderiv ℝ (Dynamics.billiardMap γ.h) z) z :=
    (hT_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hs₀_diff : HasFDerivAt (arclengthCoord γ) (fderiv ℝ (arclengthCoord γ) z) z :=
    (hasFDerivAt_arclengthCoord γ hz).1.hasFDerivAt
  have hs₁_diff : HasFDerivAt (arclengthCoord γ)
      (fderiv ℝ (arclengthCoord γ) (Dynamics.billiardMap γ.h z)) (Dynamics.billiardMap γ.h z) :=
    (hasFDerivAt_arclengthCoord γ hTz).1.hasFDerivAt
  have hs₁T_diff : HasFDerivAt (fun y ↦ arclengthCoord γ (Dynamics.billiardMap γ.h y))
      ((fderiv ℝ (arclengthCoord γ) (Dynamics.billiardMap γ.h z)).comp
        (fderiv ℝ (Dynamics.billiardMap γ.h) z)) z :=
    hs₁_diff.comp z hT_diff
  have hγ₀ : HasFDerivAt (fun y ↦ arclengthCurve γ (arclengthCoord γ y))
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (Geometry.unitTangent (angleOfArclength γ (arclengthCoord γ z)))).comp
          (fderiv ℝ (arclengthCoord γ) z)) z :=
    (hasDerivAt_arclengthCurve γ (arclengthCoord γ z)).hasFDerivAt.comp z hs₀_diff
  have hγ₁ : HasFDerivAt (fun y ↦ arclengthCurve γ (arclengthCoord γ (Dynamics.billiardMap γ.h y)))
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (Geometry.unitTangent
          (angleOfArclength γ (arclengthCoord γ (Dynamics.billiardMap γ.h z))))).comp
          ((fderiv ℝ (arclengthCoord γ) (Dynamics.billiardMap γ.h z)).comp
            (fderiv ℝ (Dynamics.billiardMap γ.h) z))) z := by
    have hd := (hasDerivAt_arclengthCurve γ
      (arclengthCoord γ (Dynamics.billiardMap γ.h z))).hasFDerivAt
    have hcomp := hd.comp z hs₁T_diff
    exact hcomp
  have hu : HasFDerivAt (fun y ↦ Geometry.unitOuterNormal (Dynamics.billiardMap γ.h y).2)
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (Geometry.unitTangent (Dynamics.billiardMap γ.h z).2)).comp
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ (Dynamics.billiardMap γ.h) z))) z := by
    have hd := (Geometry.hasDerivAt_unitOuterNormal (Dynamics.billiardMap γ.h z).2).hasFDerivAt
    have hcomp := hd.comp z ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z hT_diff)
    exact hcomp
  have hg_fderiv := (hγ₁.sub hγ₀).inner ℝ hu
  have hzero_fderiv : HasFDerivAt (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (0 : ℝ × ℝ →L[ℝ] ℝ) z :=
    hasFDerivAt_const (0 : ℝ) z
  have hder_eq := hg_fderiv.unique (hzero_fderiv.congr_of_eventuallyEq hg_zero)
  have hw_eq := DFunLike.congr_fun hder_eq w
  simp only [zero_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, sub_apply,
    Pi.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.toSpanSingleton_apply] at hw_eq
  rw [arclengthCoord_apply, arclengthCoord_apply, angleOfArclength_arclengthParam,
    angleOfArclength_arclengthParam, arclengthCurve_arclengthParam,
    arclengthCurve_arclengthParam] at hw_eq
  obtain ⟨_, _, _, _, hvec⟩ := chord_vec_eq_length_smul_unitTangent γ hz
  have hφ₀ : (Dynamics.billiardMap γ.h z).2 - (Dynamics.angularOfSymplectic γ.h z).1 =
      (Dynamics.angularOfSymplectic γ.h z).2 := by
    have hT2 : (Dynamics.billiardMap γ.h z).2 =
        (Dynamics.angularOfSymplectic γ.h z).1 + (Dynamics.angularOfSymplectic γ.h z).2 := by
      simp [Dynamics.billiardMap_apply, Dynamics.angularToNextSymplectic_apply]
    linarith
  have hφ₁ : (Dynamics.billiardMap γ.h z).2 -
      (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).1 =
      -(Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).2 := by
    obtain ⟨_, hqz₁⟩ := Dynamics.angularToSymplectic_angularOfSymplectic
      γ.contDiff_h γ.radiusOfCurvature_pos hTz
    have hz1 : (Dynamics.billiardMap γ.h z).2 =
        (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).1 -
          (Dynamics.angularOfSymplectic γ.h (Dynamics.billiardMap γ.h z)).2 := by
      simpa [Dynamics.angularToSymplectic_apply] using (congrArg Prod.snd hqz₁).symm
    linarith
  have ht_norm : ⟪Geometry.unitTangent (Dynamics.billiardMap γ.h z).2,
      Geometry.unitTangent (Dynamics.billiardMap γ.h z).2⟫ = 1 := by
    rw [Geometry.inner_unitTangent_unitTangent, sub_self, Real.cos_zero]
  rw [hvec, real_inner_smul_left, real_inner_smul_right, ht_norm, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, Geometry.inner_unitTangent_unitOuterNormal,
    Geometry.inner_unitTangent_unitOuterNormal, hφ₀, hφ₁, Real.sin_neg, ← chordStepLength_apply]
    at hw_eq
  linarith

end Papers.arxiv_2209_12743
