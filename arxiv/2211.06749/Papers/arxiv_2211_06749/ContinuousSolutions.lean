module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "Bertrand's paradox on a
   monitor", arXiv:2211.06749, https://arxiv.org/abs/2211.06749. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Continuous Probability Models of Bertrand's Paradox (Solutions 1–3)

This module formalizes the unified continuous Bertrand probability framework and Solutions 1, 2, 3,
and extended Solution 3 from Section 1 of Martin Klazar, *Bertrand's paradox on a monitor*
(`arXiv:2211.06749v1`), in Lean with standard Lean axioms. (Solution 4 appears in
`ChordModels`, Solutions 5–7 in `CoinAndContinuumModels`, and the Section 4 limiting density in
`MonitorDensityIntegral`.)

## Main declarations

* `GeometricChord`, `longGeometricChords`, `bertrandProb`: chords $\mathcal{CH}$, long chords
  $\mathcal{CH}_l$, and $\mathrm{Pr}_{\mathrm{Be}}$.
* `bertrandCirclePoint`, `circleAngle`, `circleArcMeasure`: $S^1$ parametrization, polar angle on
  $[0, 2\pi)$, and arc-length measure.
* `Solution1Space`, `solution1Measure`, `solution1Map`, `bertrandProb_solution1`: endpoint-pair
  model ($\mathrm{Pr}_{\mathrm{Be}} = 1/3$, two-to-one).
* `Solution2Space`, `solution2Measure`, `solution2Map`, `bertrandProb_solution2`: perpendicular
  diameter model (bijective, $\mathrm{Pr}_{\mathrm{Be}} = 1/2$).
* `Solution3Space`, `solution3Measure`, `solution3Map`, `bertrandProb_solution3`: midpoint model
  ($\mathrm{Pr}_{\mathrm{Be}} = 1/4$, non-diametral).
* `Solution3ExtSpace`, `solution3ExtMeasure`, `solution3ExtMap`, `bertrandProb_solution3Ext`:
  Klazar's bijective extension of Solution 3 ($\mathrm{Pr}_{\mathrm{Be}} = 1/4$).

## Source correspondence

Maps Section 1 (lines 57–143 of `main.tex` in `arXiv:2211.06749`):
* $\mathcal{CH}$, $\mathcal{CH}_l$, $\mathrm{Pr}_{\mathrm{Be}}$ (57–63, 95–107): `GeometricChord`,
  `longGeometricChords`, `bertrandProb`.
* Solution 1 (65–66, 92–94, 111, 122–130): `Solution1Space`, `solution1Measure`, `solution1Map`,
  `solution1Map_surjective`, `ncard_preimage_solution1Map`, `not_injective_solution1Map`,
  `bertrandProb_solution1`.
* Solution 2 (67–68, 112, 122): `Solution2Space`, `solution2Measure`, `solution2Map`,
  `solution2Map_bijective`, `bertrandProb_solution2`.
* Solution 3 (69, 89–91, 113, 122, 132–134): `Solution3Space`, `solution3Measure`,
  `solution3Map`, `solution3Map_injective`, `range_solution3Map`, `not_surjective_solution3Map`,
  `bertrandProb_solution3`.
* Extended Solution 3 (134–140): `solution3DiameterSegment`, `Solution3ExtSpace`,
  `solution3ExtMeasure`, `solution3ExtMap`, `solution3ExtMap_bijective`,
  `bertrandProb_solution3Ext`.

## Formalization Notes

None in Solutions 1–3; see `ChordModels` for Solution 5.
-/

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace Cardinal

namespace Papers.arxiv_2211_06749

/-! ### Geometric Chords and Unified Bertrand Probability -/

/-- An unordered chord of the planar unit circle $C = S^1 \subseteq \mathbb{R}^2$, represented as a
two-element finite subset of `Metric.sphere 0 1`. -/
abbrev GeometricChord : Type :=
  {s : Finset (EuclideanSpace ℝ (Fin 2)) //
    (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.sphere 0 1 ∧ s.card = 2}

/-- A chord of the unit circle is long if the Euclidean distance between its endpoints exceeds
$\sqrt{3}$, the side length of an inscribed equilateral triangle. -/
def IsLongGeometricChord (T : GeometricChord) : Prop :=
  ∃ a ∈ T.1, ∃ b ∈ T.1, Real.sqrt 3 < dist a b

/-- Definitional characterization of `IsLongGeometricChord`. -/
theorem isLongGeometricChord_def (T : GeometricChord) :
    IsLongGeometricChord T ↔ ∃ a ∈ T.1, ∃ b ∈ T.1, Real.sqrt 3 < dist a b := by
  rfl

/-- The set of chords of the unit circle strictly longer than $\sqrt{3}$. -/
def longGeometricChords : Set GeometricChord :=
  {T | IsLongGeometricChord T}

/-- Definitional characterization of `longGeometricChords`. -/
theorem longGeometricChords_def :
    longGeometricChords = {T | IsLongGeometricChord T} := by
  rfl

@[simp, grind =]
theorem mem_longGeometricChords_iff (T : GeometricChord) :
    T ∈ longGeometricChords ↔ IsLongGeometricChord T := by
  rfl

/-- The Bertrand probability assigned to long chords by a map $F : \Omega \to \mathcal{CH}$ from a
measure space $(\Omega, \mu)$, valued in $\mathbb{R}$. -/
noncomputable def bertrandProb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → GeometricChord) : ℝ :=
  (μ (F ⁻¹' longGeometricChords)).toReal

/-- Definitional equation for `bertrandProb`. -/
theorem bertrandProb_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → GeometricChord) :
    bertrandProb μ F = (μ (F ⁻¹' longGeometricChords)).toReal := by rfl

/-- Evaluation formula for Bertrand probability `bertrandProb`. -/
@[simp, grind =]
theorem bertrandProb_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → GeometricChord) :
    bertrandProb μ F = (μ (F ⁻¹' longGeometricChords)).toReal := by rfl

/-- Constructs the unordered unit-circle chord with distinct endpoints $a, b \in S^1$. -/
noncomputable def mkGeometricChord (a b : EuclideanSpace ℝ (Fin 2))
    (ha : a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hb : b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hab : a ≠ b) : GeometricChord := by
  classical
  exact ⟨{a, b}, fun x hx ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption, Finset.card_pair hab⟩

/-- Endpoint membership characterization for `mkGeometricChord`. -/
@[simp]
theorem mem_mkGeometricChord_iff {x a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hb : b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (hab : a ≠ b) :
    x ∈ (mkGeometricChord a b ha hb hab).1 ↔ x = a ∨ x = b := by
  classical
  unfold mkGeometricChord
  simp

/-- The unordered chord determined by $a, b \in S^1$ coincides with that of $b, a$. -/
theorem mkGeometricChord_comm (a b : EuclideanSpace ℝ (Fin 2))
    (ha : a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hb : b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (hab : a ≠ b) :
    mkGeometricChord a b ha hb hab = mkGeometricChord b a hb ha hab.symm := by
  apply Subtype.ext; ext x; simp [or_comm]

/-- Extensional equality of two constructed geometric chords as unordered endpoint pairs. -/
@[simp, grind =]
theorem mkGeometricChord_eq_iff {a b c d : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hb : b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (hab : a ≠ b)
    (hc : c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hd : d ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (hcd : c ≠ d) :
    mkGeometricChord a b ha hb hab = mkGeometricChord c d hc hd hcd ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha_mem : a ∈ (mkGeometricChord c d hc hd hcd).1 :=
      h ▸ (mem_mkGeometricChord_iff ha hb hab).mpr (Or.inl rfl)
    have hb_mem : b ∈ (mkGeometricChord c d hc hd hcd).1 :=
      h ▸ (mem_mkGeometricChord_iff ha hb hab).mpr (Or.inr rfl)
    rw [mem_mkGeometricChord_iff] at ha_mem hb_mem
    rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hab
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact mkGeometricChord_comm _ _ _ _ _

/-- A chord with endpoints $a, b \in S^1$ is long iff $\sqrt{3} < \mathrm{dist}(a, b)$. -/
@[grind =]
theorem mkGeometricChord_mem_longGeometricChords_iff {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hb : b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (hab : a ≠ b) :
    mkGeometricChord a b ha hb hab ∈ longGeometricChords ↔ Real.sqrt 3 < dist a b := by
  rw [mem_longGeometricChords_iff, isLongGeometricChord_def]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    rw [mem_mkGeometricChord_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp only [dist_self] at hxy; linarith [Real.sqrt_nonneg 3]
    · exact hxy
    · rwa [dist_comm] at hxy
    · simp only [dist_self] at hxy; linarith [Real.sqrt_nonneg 3]
  · intro h
    exact ⟨a, (mem_mkGeometricChord_iff ha hb hab).mpr (Or.inl rfl),
      b, (mem_mkGeometricChord_iff ha hb hab).mpr (Or.inr rfl), h⟩

/-- Every geometric chord arises from two distinct endpoints on the unit circle. -/
theorem exists_eq_mkGeometricChord (T : GeometricChord) :
    ∃ (a b : EuclideanSpace ℝ (Fin 2))
      (ha : a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (hb : b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (hab : a ≠ b), T = mkGeometricChord a b ha hb hab := by
  obtain ⟨a, b, hab, hT⟩ := Finset.card_eq_two.mp T.2.2
  have ha : a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := T.2.1 (by simp [hT])
  have hb : b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := T.2.1 (by simp [hT])
  exact ⟨a, b, ha, hb, hab, Subtype.ext (by ext x; simp [hT])⟩

/-! ### Planar Vector Helpers and Normalized Circle Measure -/

private theorem ext_vec2 {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i; fin_cases i <;> assumption

private theorem neg_eq_self_vec2 {v : EuclideanSpace ℝ (Fin 2)} (h : -v = v) : v = 0 := by
  apply ext_vec2
  · have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    simp only [PiLp.zero_apply]; simp only [PiLp.neg_apply] at h0; linarith
  · have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h
    simp only [PiLp.zero_apply]; simp only [PiLp.neg_apply] at h1; linarith

private theorem norm_sq_eq_coords (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private theorem dist_sq_eq_coords (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs]

private theorem inner_eq_coords (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private def perpVec (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-v 1, v 0]

@[simp]
private theorem perpVec_zero (v : EuclideanSpace ℝ (Fin 2)) : perpVec v 0 = -v 1 := rfl

@[simp]
private theorem perpVec_one (v : EuclideanSpace ℝ (Fin 2)) : perpVec v 1 = v 0 := rfl

private theorem inner_perpVec_self (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v (perpVec v) = 0 := by
  rw [inner_eq_coords]; simp; ring

private theorem norm_perpVec (v : EuclideanSpace ℝ (Fin 2)) :
    ‖perpVec v‖ = ‖v‖ := by
  have hsq : ‖perpVec v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_coords, norm_sq_eq_coords]; simp; ring
  simpa [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hsq

private theorem mem_unitSphere_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ (p 0) ^ 2 + (p 1) ^ 2 = 1 := by
  rw [Metric.mem_sphere, dist_zero_right, ← norm_sq_eq_coords]
  exact ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith [norm_nonneg p]⟩

/-- Angular parametrization $\theta \mapsto (\cos \theta, \sin \theta)$ of the planar unit circle
`Metric.sphere 0 1`. -/
noncomputable def bertrandCirclePoint (θ : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨!₂[Real.cos θ, Real.sin θ], by rw [mem_unitSphere_iff]; simp⟩

/-- Underlying planar vector of `bertrandCirclePoint θ`. -/
@[simp]
theorem bertrandCirclePoint_coe (θ : ℝ) :
    (bertrandCirclePoint θ : EuclideanSpace ℝ (Fin 2)) = !₂[Real.cos θ, Real.sin θ] := by rfl

/-- First coordinate of `bertrandCirclePoint θ` is $\cos \theta$. -/
theorem bertrandCirclePoint_apply_zero (θ : ℝ) : (bertrandCirclePoint θ).1 0 = Real.cos θ := by rfl

/-- Second coordinate of `bertrandCirclePoint θ` is $\sin \theta$. -/
theorem bertrandCirclePoint_apply_one (θ : ℝ) : (bertrandCirclePoint θ).1 1 = Real.sin θ := by rfl

/-- The angular unit-circle parametrization `bertrandCirclePoint` is $2\pi$-periodic. -/
theorem bertrandCirclePoint_periodic :
    Function.Periodic bertrandCirclePoint (2 * Real.pi) := fun θ ↦ by
  apply Subtype.ext; apply ext_vec2
  · simp [Real.cos_add_two_pi]
  · simp [Real.sin_add_two_pi]

/-- Squared Euclidean distance between `bertrandCirclePoint θ₁` and `bertrandCirclePoint θ₂`
equals $2 - 2\cos(\theta_1 - \theta_2)$. -/
theorem dist_sq_bertrandCirclePoint (θ₁ θ₂ : ℝ) :
    dist (bertrandCirclePoint θ₁).1 (bertrandCirclePoint θ₂).1 ^ 2 =
      2 - 2 * Real.cos (θ₁ - θ₂) := by
  rw [dist_sq_eq_coords]
  simp_rw [bertrandCirclePoint_apply_zero, bertrandCirclePoint_apply_one]
  rw [Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq θ₁, Real.sin_sq_add_cos_sq θ₂]

/-- Continuity of the angular unit-circle parametrization `bertrandCirclePoint`. -/
@[continuity, fun_prop]
theorem continuous_bertrandCirclePoint : Continuous bertrandCirclePoint := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_) _
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

/-- Borel measurability of the angular unit-circle parametrization `bertrandCirclePoint`. -/
@[fun_prop]
theorem measurable_bertrandCirclePoint : Measurable bertrandCirclePoint :=
  continuous_bertrandCirclePoint.measurable

/-- Canonical polar angle in $[0, 2\pi)$ of a point on the unit circle `Metric.sphere 0 1`. -/
noncomputable def circleAngle (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℝ :=
  let z : ℂ := ⟨a.1 0, a.1 1⟩
  if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi

/-- Definitional equation for `circleAngle`. -/
theorem circleAngle_def (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleAngle a =
      let z : ℂ := ⟨a.1 0, a.1 1⟩
      if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi := by rfl

/-- The polar angle `circleAngle a` of any unit-circle point lies in $[0, 2\pi)$. -/
theorem circleAngle_mem_Ico (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleAngle a ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  dsimp only [circleAngle]
  set z : ℂ := ⟨a.1 0, a.1 1⟩
  split_ifs with h
  · exact ⟨h, lt_of_le_of_lt (Complex.arg_le_pi z) (by linarith [Real.pi_pos])⟩
  · push Not at h
    exact ⟨by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos], by linarith⟩

/-- Borel measurability of the polar-angle map `circleAngle`. -/
@[fun_prop]
theorem measurable_circleAngle : Measurable circleAngle := by
  have hz : Measurable fun a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      (⟨a.1 0, a.1 1⟩ : ℂ) := by
    have hsum : Continuous fun a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (a.1 0 : ℂ) + (a.1 1 : ℂ) * Complex.I :=
      (Complex.continuous_ofReal.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val)).add
        ((Complex.continuous_ofReal.comp
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_subtype_val)).mul
          continuous_const)
    convert hsum.measurable using 1
    funext a; apply Complex.ext <;> simp
  have harg : Measurable fun a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      (⟨a.1 0, a.1 1⟩ : ℂ).arg :=
    Complex.measurable_arg.comp hz
  exact Measurable.ite (measurableSet_le measurable_const harg) harg (harg.add_const _)

/-- On $[0, 2\pi)$, `circleAngle` is a left inverse to `bertrandCirclePoint`. -/
theorem circleAngle_bertrandCirclePoint {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    circleAngle (bertrandCirclePoint θ) = θ := by
  have hz : (⟨(bertrandCirclePoint θ).1 0, (bertrandCirclePoint θ).1 1⟩ : ℂ) =
      Complex.cos θ + Complex.sin θ * Complex.I := by
    apply Complex.ext <;>
      simp [bertrandCirclePoint, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  dsimp only [circleAngle]
  rw [hz]
  by_cases hle : θ ≤ Real.pi
  · rw [Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos, hθ.1], hle⟩]
    split_ifs with h
    · rfl
    · exact absurd hθ.1 h
  · push Not at hle
    have hshift : Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I =
        Complex.cos ((θ - 2 * Real.pi : ℝ) : ℂ) +
          Complex.sin ((θ - 2 * Real.pi : ℝ) : ℂ) * Complex.I := by
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_sub_two_pi, Real.sin_sub_two_pi]
    have harg : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I).arg =
        θ - 2 * Real.pi := by
      rw [hshift]
      exact Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith [hθ.2]⟩
    rw [harg]
    split_ifs with h
    · linarith [hθ.2]
    · ring

/-- The circle parametrization `bertrandCirclePoint` is injective on $[0, 2\pi)$. -/
theorem bertrandCirclePoint_injOn_Ico :
    Set.InjOn bertrandCirclePoint (Set.Ico 0 (2 * Real.pi)) := fun _ h₁ _ h₂ h ↦ by
  rw [← circleAngle_bertrandCirclePoint h₁, ← circleAngle_bertrandCirclePoint h₂, h]

/-- `bertrandCirclePoint` is a left inverse to `circleAngle` on `Metric.sphere 0 1`. -/
theorem bertrandCirclePoint_circleAngle
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    bertrandCirclePoint (circleAngle a) = a := by
  have ha : (a.1 0) ^ 2 + (a.1 1) ^ 2 = 1 := (mem_unitSphere_iff a.1).mp a.2
  set z : ℂ := ⟨a.1 0, a.1 1⟩
  have hnorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]
    have : a.1 0 * a.1 0 + a.1 1 * a.1 1 = 1 := by nlinarith
    simp [this]
  have hz : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hcos : Real.cos z.arg = a.1 0 := by rw [Complex.cos_arg hz, hnorm]; simp [z]
  have hsin : Real.sin z.arg = a.1 1 := by rw [Complex.sin_arg, hnorm]; simp [z]
  apply Subtype.ext; apply ext_vec2
  · change Real.cos (circleAngle a) = a.1 0
    dsimp only [circleAngle]; split_ifs <;> simp [z, hcos, Real.cos_add_two_pi]
  · change Real.sin (circleAngle a) = a.1 1
    dsimp only [circleAngle]; split_ifs <;> simp [z, hsin, Real.sin_add_two_pi]

/-- The polar-angle map `circleAngle` is injective on `Metric.sphere 0 1`. -/
theorem circleAngle_injective : Function.Injective circleAngle := fun a b h ↦ by
  rw [← bertrandCirclePoint_circleAngle a, ← bertrandCirclePoint_circleAngle b, h]

/-- The angular parametrization `bertrandCirclePoint` maps $\mathbb{R}$ surjectively onto
`Metric.sphere 0 1`. -/
theorem bertrandCirclePoint_surjective : Function.Surjective bertrandCirclePoint :=
  fun a ↦ ⟨circleAngle a, bertrandCirclePoint_circleAngle a⟩

/-- Normalized arc-length probability measure on the unit circle `Metric.sphere 0 1`, defined as
the pushforward of normalized Lebesgue measure on $[0, 2\pi)$ under $\theta \mapsto (\cos \theta,
\sin \theta)$. -/
noncomputable def circleArcMeasure : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  Measure.map bertrandCirclePoint
    ((ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ico 0 (2 * Real.pi)))

/-- Definitional equation for `circleArcMeasure`. -/
theorem circleArcMeasure_def :
    circleArcMeasure =
      Measure.map bertrandCirclePoint
        ((ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ico 0 (2 * Real.pi))) := by rfl

/-- The normalized arc-length measure `circleArcMeasure` is a probability measure on $S^1$. -/
instance : IsProbabilityMeasure circleArcMeasure := by
  constructor
  rw [circleArcMeasure, Measure.map_apply measurable_bertrandCirclePoint MeasurableSet.univ]
  simp only [Set.preimage_univ, smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ico, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top

/-- Singletons on the unit circle have zero `circleArcMeasure`. -/
theorem circleArcMeasure_singleton
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleArcMeasure {a} = 0 := by
  rw [circleArcMeasure,
    Measure.map_apply measurable_bertrandCirclePoint (measurableSet_singleton a)]
  simp only [smul_apply, Measure.restrict_apply' measurableSet_Ico, smul_eq_mul]
  have hsub : (bertrandCirclePoint ⁻¹' {a} ∩ Set.Ico 0 (2 * Real.pi)).Subsingleton :=
    fun _ ⟨h₁, hθ₁⟩ _ ⟨h₂, hθ₂⟩ ↦ bertrandCirclePoint_injOn_Ico hθ₁ hθ₂ (h₁.trans h₂.symm)
  simp [hsub.measure_zero volume]

/-- Evaluation of `circleArcMeasure` on a measurable subset of `Metric.sphere 0 1` via its
angular preimage in $[0, 2\pi)$. -/
theorem circleArcMeasure_apply {s : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)}
    (hs : MeasurableSet s) :
    circleArcMeasure s =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        volume (bertrandCirclePoint ⁻¹' s ∩ Set.Ico 0 (2 * Real.pi)) := by
  rw [circleArcMeasure_def, Measure.map_apply measurable_bertrandCirclePoint hs,
    smul_apply, Measure.restrict_apply' measurableSet_Ico, smul_eq_mul]

/-- Change-of-variables formula for Lebesgue integrals against `circleArcMeasure`. -/
theorem lintegral_circleArcMeasure
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f a ∂circleArcMeasure =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        ∫⁻ θ in Set.Ico 0 (2 * Real.pi), f (bertrandCirclePoint θ) := by
  rw [circleArcMeasure_def, lintegral_map hf measurable_bertrandCirclePoint,
    lintegral_smul_measure]; rfl

/-! ### Solution 1: Ordered Pairs of Distinct Circle Points ($\mathrm{Pr}_{\mathrm{Be}} = 1 / 3$) -/

/-- Sample space $S = (C \times C) \setminus \{(a, a) \mid a \in C\}$ of ordered pairs of distinct
points on the unit circle. -/
abbrev Solution1Space : Type :=
  {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 // p.1 ≠ p.2}

/-- Product probability measure on `Solution1Space` induced by `circleArcMeasure`. -/
noncomputable def solution1Measure : Measure Solution1Space :=
  Measure.comap Subtype.val (circleArcMeasure.prod circleArcMeasure)

/-- Definitional equation for `solution1Measure`. -/
theorem solution1Measure_def :
    solution1Measure = Measure.comap Subtype.val (circleArcMeasure.prod circleArcMeasure) := by
  rfl

/-- Endpoint chord map $F_1 : S \to \mathcal{CH}$ sending $(a, b) \mapsto \{a, b\}$. -/
noncomputable def solution1Map (p : Solution1Space) : GeometricChord :=
  mkGeometricChord p.1.1.1 p.1.2.1 p.1.1.2 p.1.2.2 (Subtype.coe_ne_coe.mpr p.2)

/-- Definitional equation for `solution1Map`. -/
theorem solution1Map_def (p : Solution1Space) :
    solution1Map p =
      mkGeometricChord p.1.1.1 p.1.2.1 p.1.1.2 p.1.2.2 (Subtype.coe_ne_coe.mpr p.2) := by
  rfl

private theorem measurableEmbedding_solution1 :
    MeasurableEmbedding (Subtype.val : Solution1Space → _) :=
  MeasurableEmbedding.subtype_coe (isOpen_ne_fun continuous_fst continuous_snd).measurableSet

/-- The normalized product measure `solution1Measure` on $(C \times C) \setminus \Delta$ is a
probability measure. -/
instance : IsProbabilityMeasure solution1Measure := by
  constructor
  rw [solution1Measure, measurableEmbedding_solution1.comap_apply, Set.image_univ,
    Subtype.range_coe_subtype]
  have hdiag : (circleArcMeasure.prod circleArcMeasure) {p | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
    have h0 : (fun a ↦ circleArcMeasure (Prod.mk a ⁻¹' {p | p.1 = p.2})) = fun _ ↦ 0 := by
      ext a
      have : Prod.mk a ⁻¹' {p | p.1 = p.2} = {a} := by ext b; simp [eq_comm]
      rw [this, circleArcMeasure_singleton]
    rw [h0, lintegral_const, zero_mul]
  have hcompl : {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | p.1 ≠ p.2} = {p | p.1 = p.2}ᶜ := by
    ext p; simp
  rw [hcompl, prob_compl_eq_one_iff (isClosed_eq continuous_fst continuous_snd).measurableSet]
  exact hdiag

/-- Every unordered chord in `GeometricChord` arises from an ordered pair in `Solution1Space`. -/
theorem solution1Map_surjective : Function.Surjective solution1Map := fun T ↦ by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := exists_eq_mkGeometricChord T
  exact ⟨⟨(⟨a, ha⟩, ⟨b, hb⟩), fun h ↦ hab (congrArg Subtype.val h)⟩, rfl⟩

/-- The endpoint map `solution1Map` is globally two-to-one on `Solution1Space`. -/
theorem ncard_preimage_solution1Map (T : GeometricChord) :
    (solution1Map ⁻¹' {T}).ncard = 2 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := exists_eq_mkGeometricChord T
  let p₁ : Solution1Space := ⟨(⟨a, ha⟩, ⟨b, hb⟩), fun h ↦ hab (congrArg Subtype.val h)⟩
  let p₂ : Solution1Space := ⟨(⟨b, hb⟩, ⟨a, ha⟩), fun h ↦ hab.symm (congrArg Subtype.val h)⟩
  have hpne : p₁ ≠ p₂ := fun h ↦ hab (congrArg (fun q : Solution1Space ↦ q.1.1.1) h)
  have hset : solution1Map ⁻¹' {mkGeometricChord a b ha hb hab} = {p₁, p₂} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, solution1Map, mkGeometricChord_eq_iff,
      Set.mem_insert_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl (Subtype.ext (Prod.ext (Subtype.ext h1)
      (Subtype.ext h2)))) (fun ⟨h1, h2⟩ ↦ Or.inr (Subtype.ext (Prod.ext (Subtype.ext h1)
      (Subtype.ext h2)))), fun h ↦ h.elim (fun hp ↦ hp ▸ Or.inl ⟨rfl, rfl⟩)
      (fun hp ↦ hp ▸ Or.inr ⟨rfl, rfl⟩)⟩
  rw [hset, Set.ncard_pair hpne]

/-- The endpoint map `solution1Map` is not injective. -/
theorem not_injective_solution1Map : ¬ Function.Injective solution1Map := by
  intro hinj
  have ha : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.sphere 0 1 := by
    rw [mem_unitSphere_iff]; norm_num
  have hb : (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.sphere 0 1 := by
    rw [mem_unitSphere_iff]; norm_num
  have hab : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[-1, 0] := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num at this
  let T := mkGeometricChord !₂[1, 0] !₂[-1, 0] ha hb hab
  obtain ⟨p, hp⟩ := solution1Map_surjective T
  have hsub : solution1Map ⁻¹' {T} = {p} := Set.ext fun q ↦
    ⟨fun hq ↦ hinj (hq.trans hp.symm), fun hq ↦ hq.symm ▸ hp⟩
  have hc := ncard_preimage_solution1Map T
  rw [hsub, Set.ncard_singleton] at hc
  norm_num at hc

/-- The preimage of `longGeometricChords` under `solution1Map` is measurable. -/
theorem measurableSet_preimage_solution1Map :
    MeasurableSet (solution1Map ⁻¹' longGeometricChords) := by
  have h_eq : solution1Map ⁻¹' longGeometricChords =
      {p : Solution1Space | Real.sqrt 3 < dist p.1.1.1 p.1.2.1} := by
    ext p; rw [Set.mem_preimage, solution1Map, mkGeometricChord_mem_longGeometricChords_iff]; rfl
  rw [h_eq]
  exact (isOpen_lt continuous_const
    ((continuous_fst.comp continuous_subtype_val).subtype_val.dist
      (continuous_snd.comp continuous_subtype_val).subtype_val)).measurableSet

private theorem cos_lt_neg_half_iff_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    Real.cos u < -1 / 2 ↔ u ∈ Set.Ioo (2 * Real.pi / 3) (4 * Real.pi / 3) := by
  have hc23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [(by ring : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3),
      Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases hle : u ≤ Real.pi
  · rw [← hc23]
    refine ⟨fun hlt ↦ ⟨?_, by linarith⟩, fun hm ↦ Real.strictAntiOn_cos
      ⟨by positivity, by linarith⟩ ⟨hu.1, hle⟩ hm.1⟩
    by_contra hnot; push Not at hnot
    linarith [Real.strictAntiOn_cos.antitoneOn ⟨hu.1, hle⟩ ⟨by positivity, by linarith⟩ hnot]
  · push Not at hle
    rw [← Real.cos_two_pi_sub u, ← hc23]
    refine ⟨fun hlt ↦ ⟨by linarith, ?_⟩, fun hm ↦ Real.strictAntiOn_cos
      ⟨by positivity, by linarith⟩ ⟨by linarith [hu.2], by linarith⟩ (by linarith [hm.2])⟩
    by_contra hnot; push Not at hnot
    have hmono := Real.strictAntiOn_cos.antitoneOn
      (a := 2 * Real.pi - u) (b := 2 * Real.pi / 3)
      ⟨by linarith [hu.2], by linarith⟩ ⟨by positivity, by linarith⟩ (by linarith)
    linarith

private theorem circleArcMeasure_long_fiber
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleArcMeasure {b | Real.sqrt 3 < dist a.1 b.1} = ENNReal.ofReal (1 / 3) := by
  have hm : MeasurableSet {b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      Real.sqrt 3 < dist a.1 b.1} :=
    (isOpen_lt continuous_const (continuous_const.dist continuous_subtype_val)).measurableSet
  rw [circleArcMeasure, Measure.map_apply measurable_bertrandCirclePoint hm]
  simp only [smul_apply, smul_eq_mul]
  set θ₀ := circleAngle a
  have ha_eq : a = bertrandCirclePoint θ₀ := (bertrandCirclePoint_circleAngle a).symm
  let S : Set ℝ := {θ : ℝ | Real.cos (θ - θ₀) < -1 / 2}
  have hS_meas : MeasurableSet S :=
    (isOpen_lt (Real.continuous_cos.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  have hpre : bertrandCirclePoint ⁻¹' {b | Real.sqrt 3 < dist a.1 b.1} = S := by
    ext θ; rw [ha_eq]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]
    have hdist : dist (bertrandCirclePoint θ₀).1 (bertrandCirclePoint θ).1 ^ 2 =
        2 - 2 * Real.cos (θ - θ₀) := by
      rw [dist_comm, dist_sq_bertrandCirclePoint]
    exact ⟨fun hlt ↦ by
      have : 3 < dist (bertrandCirclePoint θ₀).1 (bertrandCirclePoint θ).1 ^ 2 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
      linarith, fun hlt ↦ lt_of_pow_lt_pow_left₀ 2 dist_nonneg (by
      rw [Real.sq_sqrt (by norm_num)]; linarith)⟩
  rw [hpre]
  let g : ℝ → ℝ := S.indicator fun _ ↦ (1 : ℝ)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    have hmem : θ + 2 * Real.pi ∈ S ↔ θ ∈ S := by
      simp only [S, Set.mem_ofPred_eq]
      rw [(by ring : θ + 2 * Real.pi - θ₀ = (θ - θ₀) + 2 * Real.pi), Real.cos_add_two_pi]
    simp only [g, Set.indicator_apply, hmem]
  have hvol_eq : (volume.restrict (Set.Ico 0 (2 * Real.pi)) S).toReal = 2 * Real.pi / 3 := by
    have hint1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
        (volume.restrict (Set.Ioc 0 (2 * Real.pi)) S).toReal := by
      rw [intervalIntegral.integral_of_le (by positivity), MeasureTheory.integral_indicator hS_meas]
      simp [Measure.restrict_restrict hS_meas, Measure.real]
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc, ← hint1]
    have hshift : ∫ x in (0 : ℝ)..(2 * Real.pi), g x =
        ∫ u in (0 : ℝ)..(2 * Real.pi), g (u + θ₀) := by
      have h1 := (hg_per.intervalIntegral_add_eq θ₀ 0).symm
      have h2 := intervalIntegral.integral_comp_add_right g θ₀ (a := 0) (b := 2 * Real.pi)
      rw [zero_add, add_comm (2 * Real.pi) θ₀] at h2
      simpa using h1.trans h2.symm
    rw [hshift]
    let S₀ : Set ℝ := {u : ℝ | Real.cos u < -1 / 2}
    have hS₀_meas : MeasurableSet S₀ :=
      (isOpen_lt Real.continuous_cos continuous_const).measurableSet
    have hfun : (fun u ↦ g (u + θ₀)) = S₀.indicator fun _ ↦ (1 : ℝ) := by
      ext u; simp [g, S, S₀, Set.indicator_apply]
    rw [hfun, intervalIntegral.integral_of_le (by positivity),
      MeasureTheory.integral_indicator hS₀_meas]
    simp only [integral_const, smul_eq_mul, mul_one, Measure.real,
      Measure.restrict_restrict hS₀_meas, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter]
    have hinter : S₀ ∩ Set.Ioc 0 (2 * Real.pi) = Set.Ioo (2 * Real.pi / 3) (4 * Real.pi / 3) := by
      ext u
      simp only [Set.mem_inter_iff, S₀, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ioo]
      refine ⟨fun ⟨hc, h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨(cos_lt_neg_half_iff_mem_Ioo
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).mpr ⟨h1, h2⟩,
        by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
      have hne : u ≠ 2 * Real.pi := by rintro rfl; norm_num [Real.cos_two_pi] at hc
      exact (cos_lt_neg_half_iff_mem_Ioo ⟨h1.le, lt_of_le_of_ne h2 hne⟩).mp hc
    rw [hinter, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  have hfin : volume.restrict (Set.Ico 0 (2 * Real.pi)) S ≠ ⊤ := by
    rw [Measure.restrict_apply hS_meas]
    exact ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_right)
  rw [← ENNReal.ofReal_toReal hfin, hvol_eq, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

/-- The `solution1Measure` of the long-chord preimage under `solution1Map` equals $1 / 3$. -/
theorem solution1Measure_longGeometricChords :
    solution1Measure (solution1Map ⁻¹' longGeometricChords) = ENNReal.ofReal (1 / 3) := by
  rw [solution1Measure, measurableEmbedding_solution1.comap_apply]
  have himg : Subtype.val '' (solution1Map ⁻¹' longGeometricChords) =
      {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        Real.sqrt 3 < dist q.1.1 q.2.1} := by
    ext q
    simp only [Set.mem_image, Set.mem_preimage, solution1Map,
      mkGeometricChord_mem_longGeometricChords_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hp, hq⟩ ↦ hq ▸ hp, fun h ↦ ⟨⟨q, fun heq ↦ by
      rw [heq, dist_self] at h; linarith [Real.sqrt_nonneg 3]⟩, h, rfl⟩⟩
  rw [himg, Measure.prod_apply (isOpen_lt continuous_const
    (continuous_fst.subtype_val.dist continuous_snd.subtype_val)).measurableSet]
  have hconst : (fun a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      circleArcMeasure (Prod.mk a ⁻¹' {q | Real.sqrt 3 < dist q.1.1 q.2.1})) =
      fun _ ↦ ENNReal.ofReal (1 / 3) := funext circleArcMeasure_long_fiber
  rw [hconst, lintegral_const, measure_univ, mul_one]

/-- Bertrand's random-endpoints model yields $\mathrm{Pr}_{\mathrm{Be}} = 1 / 3$. -/
theorem bertrandProb_solution1 :
    bertrandProb solution1Measure solution1Map = 1 / 3 := by
  rw [bertrandProb, solution1Measure_longGeometricChords, ENNReal.toReal_ofReal (by norm_num)]

/-! ### Solution 2: Perpendicular Diameter Parametrization ($\mathrm{Pr}_{\mathrm{Be}} = 1 / 2$) -/

private noncomputable def chordPos (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  t • u + Real.sqrt (1 - t ^ 2) • perpVec u

private noncomputable def chordNeg (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  t • u - Real.sqrt (1 - t ^ 2) • perpVec u

@[simp]
private theorem chordPos_zero (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    chordPos u t 0 = t * u 0 - Real.sqrt (1 - t ^ 2) * u 1 := by
  simp [chordPos]; ring

@[simp]
private theorem chordPos_one (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    chordPos u t 1 = t * u 1 + Real.sqrt (1 - t ^ 2) * u 0 := by
  simp [chordPos]

@[simp]
private theorem chordNeg_zero (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    chordNeg u t 0 = t * u 0 + Real.sqrt (1 - t ^ 2) * u 1 := by
  simp [chordNeg]

@[simp]
private theorem chordNeg_one (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    chordNeg u t 1 = t * u 1 - Real.sqrt (1 - t ^ 2) * u 0 := by
  simp [chordNeg]

private theorem chordPos_add_chordNeg (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    chordPos u t + chordNeg u t = (2 * t) • u := by
  apply ext_vec2 <;> (simp; ring)

private theorem norm_chord_pm {u : EuclideanSpace ℝ (Fin 2)} {t s : ℝ}
    (hu : ‖u‖ = 1) (hs : s ^ 2 = 1 - t ^ 2) :
    t • u + s • perpVec u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖t • u + s • perpVec u‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, inner_perpVec_self,
      mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, norm_perpVec, hu, mul_one,
      mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hs]
    ring
  nlinarith [norm_nonneg (t • u + s • perpVec u)]

private theorem chordPos_mem_sphere {u : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hu : ‖u‖ = 1) (ht : t ^ 2 < 1) :
    chordPos u t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  norm_chord_pm hu (Real.sq_sqrt (by linarith))

private theorem chordNeg_mem_sphere {u : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hu : ‖u‖ = 1) (ht : t ^ 2 < 1) :
    chordNeg u t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have h : chordNeg u t = t • u + (-Real.sqrt (1 - t ^ 2)) • perpVec u := by
    rw [chordNeg, neg_smul, sub_eq_add_neg]
  rw [h]
  exact norm_chord_pm hu (by rw [neg_sq, Real.sq_sqrt (by linarith)])

private theorem dist_chordPos_chordNeg {u : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hu : ‖u‖ = 1) (ht : t ^ 2 < 1) :
    dist (chordPos u t) (chordNeg u t) = 2 * Real.sqrt (1 - t ^ 2) := by
  rw [dist_eq_norm]
  have hsub : chordPos u t - chordNeg u t = (2 * Real.sqrt (1 - t ^ 2)) • perpVec u := by
    apply ext_vec2 <;> (simp; ring)
  rw [hsub, norm_smul, norm_perpVec, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private theorem chordPos_ne_chordNeg {u : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hu : ‖u‖ = 1) (ht : t ^ 2 < 1) :
    chordPos u t ≠ chordNeg u t := by
  intro h
  have hd := dist_chordPos_chordNeg hu ht
  rw [h, dist_self] at hd
  linarith [Real.sqrt_pos.mpr (show 0 < 1 - t ^ 2 by linarith)]

private theorem chord_eq_of_sum {a b u : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ha : a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hb : b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (hab : a ≠ b)
    (hu : ‖u‖ = 1) (ht : t ^ 2 < 1)
    (hsum : a + b = (2 * t) • u) (horth0 : t = 0 → inner ℝ u (a - b) = 0) :
    mkGeometricChord (chordPos u t) (chordNeg u t)
      (chordPos_mem_sphere hu ht) (chordNeg_mem_sphere hu ht) (chordPos_ne_chordNeg hu ht) =
      mkGeometricChord a b ha hb hab := by
  have ha1 : (a 0) ^ 2 + (a 1) ^ 2 = 1 := (mem_unitSphere_iff a).mp ha
  have hb1 : (b 0) ^ 2 + (b 1) ^ 2 = 1 := (mem_unitSphere_iff b).mp hb
  have hu1 : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by rw [← norm_sq_eq_coords, hu, one_pow]
  have hs0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum
  have hs1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsum
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hs0 hs1
  have horth : u 0 * (a 0 - b 0) + u 1 * (a 1 - b 1) = 0 := by
    by_cases ht0 : t = 0
    · have h0 := horth0 ht0; rw [inner_eq_coords] at h0; simpa using h0
    · have hprod : (2 * t) * (u 0 * (a 0 - b 0) + u 1 * (a 1 - b 1)) =
          ((a 0) ^ 2 + (a 1) ^ 2) - ((b 0) ^ 2 + (b 1) ^ 2) := by
        linear_combination (a 0 - b 0) * hs0.symm + (a 1 - b 1) * hs1.symm
      rw [ha1, hb1, sub_self] at hprod
      exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero two_ne_zero ht0)
  let s : ℝ := 2⁻¹ * (-u 1 * (a 0 - b 0) + u 0 * (a 1 - b 1))
  have hs_sq : s ^ 2 = 1 - t ^ 2 := by
    have hnorm_diff : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = 4 * (1 - t ^ 2) := by
      have hsum_sq : (a 0 + b 0) ^ 2 + (a 1 + b 1) ^ 2 = 4 * t ^ 2 := by
        rw [hs0, hs1]; linear_combination 4 * t ^ 2 * hu1
      linear_combination 2 * ha1 + 2 * hb1 - hsum_sq
    calc s ^ 2 = 4⁻¹ * ((-u 1 * (a 0 - b 0) + u 0 * (a 1 - b 1)) ^ 2 +
          (u 0 * (a 0 - b 0) + u 1 * (a 1 - b 1)) ^ 2) := by rw [horth]; ring
      _ = 4⁻¹ * ((u 0 ^ 2 + u 1 ^ 2) * ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2)) := by ring
      _ = 1 - t ^ 2 := by rw [hu1, hnorm_diff]; ring
  have hd0 : a 0 - b 0 = 2 * s * (-u 1) := by
    dsimp [s]; linear_combination -(a 0 - b 0) * hu1 + u 0 * horth
  have hd1 : a 1 - b 1 = 2 * s * u 0 := by
    dsimp [s]; linear_combination -(a 1 - b 1) * hu1 + u 1 * horth
  rw [mkGeometricChord_eq_iff]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (hs_sq.trans (Real.sq_sqrt (by linarith)).symm) with hs_eq | hs_eq
  · left
    have hs' : Real.sqrt (1 - t ^ 2) = s := hs_eq.symm
    exact ⟨by apply ext_vec2 <;> (simp [hs']; linarith),
      by apply ext_vec2 <;> (simp [hs']; linarith)⟩
  · right
    have hs' : Real.sqrt (1 - t ^ 2) = -s := by linarith
    exact ⟨by apply ext_vec2 <;> (simp [hs']; linarith),
      by apply ext_vec2 <;> (simp [hs']; linarith)⟩

/-- Sample space $\Omega_2 = [0, \pi) \times (0, 2)$ for Bertrand's perpendicular-diameter
parametrization. -/
abbrev Solution2Space : Type :=
  Set.Ico (0 : ℝ) Real.pi × Set.Ioo (0 : ℝ) 2

/-- Normalized product Lebesgue probability measure on $[0, \pi) \times (0, 2)$. -/
noncomputable def solution2Measure : Measure Solution2Space :=
  (Measure.comap Subtype.val ((ENNReal.ofReal Real.pi)⁻¹ • volume)).prod
    (Measure.comap Subtype.val ((ENNReal.ofReal 2)⁻¹ • volume))

/-- Definitional equation for `solution2Measure`. -/
theorem solution2Measure_def :
    solution2Measure =
      (Measure.comap Subtype.val ((ENNReal.ofReal Real.pi)⁻¹ • volume)).prod
        (Measure.comap Subtype.val ((ENNReal.ofReal 2)⁻¹ • volume)) := by rfl

private theorem isProbabilityMeasure_comap_volume {s : Set ℝ} {L : ℝ}
    (hs : MeasurableSet s) (hL : 0 < L) (hvol : volume s = ENNReal.ofReal L) :
    IsProbabilityMeasure
      (Measure.comap (Subtype.val : s → ℝ) ((ENNReal.ofReal L)⁻¹ • volume)) := by
  constructor
  rw [(MeasurableEmbedding.subtype_coe hs).comap_apply, Set.image_univ, Subtype.range_coe_subtype]
  simp only [Set.ofPred_mem_eq, smul_apply, hvol, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top

/-- The normalized product Lebesgue measure `solution2Measure` on $[0, \pi) \times (0, 2)$ is a
probability measure. -/
instance : IsProbabilityMeasure solution2Measure :=
  @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _
    (isProbabilityMeasure_comap_volume measurableSet_Ico Real.pi_pos
      (by rw [Real.volume_Ico, sub_zero]))
    (isProbabilityMeasure_comap_volume measurableSet_Ioo zero_lt_two
      (by rw [Real.volume_Ioo, sub_zero]))

private theorem norm_unitAngleVec (φ : ℝ) :
    ‖(!₂[Real.cos φ, Real.sin φ] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have : (!₂[Real.cos φ, Real.sin φ] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.sphere 0 1 :=
    (bertrandCirclePoint φ).2
  simpa using this

/-- Perpendicular-diameter chord map $F_2 : [0, \pi) \times (0, 2) \to \mathcal{CH}$. -/
noncomputable def solution2Map (ω : Solution2Space) : GeometricChord :=
  have ht : (ω.2.1 - 1) ^ 2 < 1 := by nlinarith [ω.2.2.1, ω.2.2.2]
  mkGeometricChord
    (chordPos !₂[Real.cos ω.1.1, Real.sin ω.1.1] (ω.2.1 - 1))
    (chordNeg !₂[Real.cos ω.1.1, Real.sin ω.1.1] (ω.2.1 - 1))
    (chordPos_mem_sphere (norm_unitAngleVec ω.1.1) ht)
    (chordNeg_mem_sphere (norm_unitAngleVec ω.1.1) ht)
    (chordPos_ne_chordNeg (norm_unitAngleVec ω.1.1) ht)

/-- Endpoint membership characterization for `solution2Map`. -/
theorem mem_solution2Map_iff (ω : Solution2Space) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ (solution2Map ω).1 ↔
      x = (ω.2.1 - 1) • !₂[Real.cos ω.1.1, Real.sin ω.1.1] +
        Real.sqrt (1 - (ω.2.1 - 1) ^ 2) • !₂[-Real.sin ω.1.1, Real.cos ω.1.1] ∨
      x = (ω.2.1 - 1) • !₂[Real.cos ω.1.1, Real.sin ω.1.1] -
        Real.sqrt (1 - (ω.2.1 - 1) ^ 2) • !₂[-Real.sin ω.1.1, Real.cos ω.1.1] := by
  unfold solution2Map; rw [mem_mkGeometricChord_iff]
  have hp : chordPos !₂[Real.cos ω.1.1, Real.sin ω.1.1] (ω.2.1 - 1) =
      (ω.2.1 - 1) • !₂[Real.cos ω.1.1, Real.sin ω.1.1] +
        Real.sqrt (1 - (ω.2.1 - 1) ^ 2) • !₂[-Real.sin ω.1.1, Real.cos ω.1.1] := by
    apply ext_vec2 <;> simp [chordPos]
  have hn : chordNeg !₂[Real.cos ω.1.1, Real.sin ω.1.1] (ω.2.1 - 1) =
      (ω.2.1 - 1) • !₂[Real.cos ω.1.1, Real.sin ω.1.1] -
        Real.sqrt (1 - (ω.2.1 - 1) ^ 2) • !₂[-Real.sin ω.1.1, Real.cos ω.1.1] := by
    apply ext_vec2 <;> simp [chordNeg]
  rw [hp, hn]

private theorem unitVec_ne_neg_on_Ico_pi {φ₁ φ₂ : ℝ}
    (h₁ : φ₁ ∈ Set.Ico 0 Real.pi) (h₂ : φ₂ ∈ Set.Ico 0 Real.pi)
    (hc : Real.cos φ₁ = -Real.cos φ₂) (hs : Real.sin φ₁ = -Real.sin φ₂) : False := by
  have hs1 := Real.sin_nonneg_of_nonneg_of_le_pi h₁.1 h₁.2.le
  have hs2 := Real.sin_nonneg_of_nonneg_of_le_pi h₂.1 h₂.2.le
  have hφ1 : φ₁ = 0 := by
    by_contra hne
    linarith [Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne h₁.1 (Ne.symm hne)) h₁.2]
  have hφ2 : φ₂ = 0 := by
    by_contra hne
    linarith [Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne h₂.1 (Ne.symm hne)) h₂.2]
  rw [hφ1, hφ2, Real.cos_zero] at hc
  linarith

private theorem exists_angle_in_Ico_pi_of_unit {u : EuclideanSpace ℝ (Fin 2)}
    (hu : (u 0) ^ 2 + (u 1) ^ 2 = 1) (hpos : 0 < u 1 ∨ (u 1 = 0 ∧ 0 < u 0)) :
    ∃ φ ∈ Set.Ico (0 : ℝ) Real.pi, !₂[Real.cos φ, Real.sin φ] = u := by
  have hu_bdd : -1 ≤ u 0 ∧ u 0 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  refine ⟨Real.arccos (u 0), ⟨Real.arccos_nonneg _, ?_⟩, ?_⟩
  · by_contra hge; push Not at hge
    have hu0 : u 0 = -1 := by
      have := congrArg Real.cos (le_antisymm (Real.arccos_le_pi _) hge)
      rwa [Real.cos_arccos hu_bdd.1 hu_bdd.2, Real.cos_pi] at this
    have hu1 : u 1 = 0 := by nlinarith
    rcases hpos with h1 | ⟨_, h2⟩ <;> linarith
  · apply ext_vec2
    · change Real.cos (Real.arccos (u 0)) = u 0
      exact Real.cos_arccos hu_bdd.1 hu_bdd.2
    · change Real.sin (Real.arccos (u 0)) = u 1
      rw [Real.sin_arccos, (by linarith : 1 - (u 0) ^ 2 = (u 1) ^ 2),
        Real.sqrt_sq (by rcases hpos with h | ⟨h, _⟩ <;> linarith)]

/-- The perpendicular-diameter chord map `solution2Map` is injective on $[0, \pi) \times (0, 2)$. -/
theorem solution2Map_injective : Function.Injective solution2Map := by
  rintro ⟨⟨φ₁, hφ₁⟩, ⟨r₁, hr₁⟩⟩ ⟨⟨φ₂, hφ₂⟩, ⟨r₂, hr₂⟩⟩ h
  unfold solution2Map at h
  rw [mkGeometricChord_eq_iff] at h
  have hsum : chordPos !₂[Real.cos φ₁, Real.sin φ₁] (r₁ - 1) +
      chordNeg !₂[Real.cos φ₁, Real.sin φ₁] (r₁ - 1) =
      chordPos !₂[Real.cos φ₂, Real.sin φ₂] (r₂ - 1) +
      chordNeg !₂[Real.cos φ₂, Real.sin φ₂] (r₂ - 1) := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, add_comm]
  rw [chordPos_add_chordNeg, chordPos_add_chordNeg] at hsum
  have hmid0 : (r₁ - 1) * Real.cos φ₁ = (r₂ - 1) * Real.cos φ₂ := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum
    simp only [PiLp.smul_apply, smul_eq_mul] at h0
    change 2 * (r₁ - 1) * Real.cos φ₁ = 2 * (r₂ - 1) * Real.cos φ₂ at h0; linarith
  have hmid1 : (r₁ - 1) * Real.sin φ₁ = (r₂ - 1) * Real.sin φ₂ := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsum
    simp only [PiLp.smul_apply, smul_eq_mul] at h1
    change 2 * (r₁ - 1) * Real.sin φ₁ = 2 * (r₂ - 1) * Real.sin φ₂ at h1; linarith
  have hr_sq : (r₁ - 1) ^ 2 = (r₂ - 1) ^ 2 := by
    calc (r₁ - 1) ^ 2 = ((r₁ - 1) * Real.sin φ₁) ^ 2 + ((r₁ - 1) * Real.cos φ₁) ^ 2 := by
          linear_combination -(r₁ - 1) ^ 2 * Real.sin_sq_add_cos_sq φ₁
      _ = ((r₂ - 1) * Real.sin φ₂) ^ 2 + ((r₂ - 1) * Real.cos φ₂) ^ 2 := by rw [hmid0, hmid1]
      _ = (r₂ - 1) ^ 2 := by linear_combination (r₂ - 1) ^ 2 * Real.sin_sq_add_cos_sq φ₂
  by_cases hr1_eq : r₁ = 1
  · have hr2_eq : r₂ = 1 := by subst hr1_eq; nlinarith
    subst hr1_eq hr2_eq
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hc : Real.cos φ₁ = Real.cos φ₂ := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h1
      exact Prod.ext (Subtype.ext (Real.injOn_cos ⟨hφ₁.1, hφ₁.2.le⟩ ⟨hφ₂.1, hφ₂.2.le⟩ hc)) rfl
    · have hs : -Real.sin φ₁ = Real.sin φ₂ := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h1
      have hc : Real.cos φ₁ = -Real.cos φ₂ := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h1
      exact False.elim (unitVec_ne_neg_on_Ico_pi hφ₁ hφ₂ hc (by linarith))
  · have hne0 : r₁ - 1 ≠ 0 := sub_ne_zero.mpr hr1_eq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr_sq with hreq | hrneg
    · have hc : Real.cos φ₁ = Real.cos φ₂ := mul_left_cancel₀ hne0 (by rw [hmid0, hreq])
      exact Prod.ext (Subtype.ext (Real.injOn_cos ⟨hφ₁.1, hφ₁.2.le⟩ ⟨hφ₂.1, hφ₂.2.le⟩ hc))
        (Subtype.ext (by linarith))
    · have hc : Real.cos φ₁ = -Real.cos φ₂ :=
        mul_left_cancel₀ hne0 (by linear_combination hmid0 + Real.cos φ₂ * hrneg)
      have hs : Real.sin φ₁ = -Real.sin φ₂ :=
        mul_left_cancel₀ hne0 (by linear_combination hmid1 + Real.sin φ₂ * hrneg)
      exact False.elim (unitVec_ne_neg_on_Ico_pi hφ₁ hφ₂ hc hs)

private theorem exists_signed_angle_of_unit {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ = 1) :
    ∃ (φ : ℝ) (_ : φ ∈ Set.Ico (0 : ℝ) Real.pi) (ε : ℝ),
      (ε = 1 ∨ ε = -1) ∧ w = ε • !₂[Real.cos φ, Real.sin φ] := by
  have hw1 : (w 0) ^ 2 + (w 1) ^ 2 = 1 := by rw [← norm_sq_eq_coords, hw, one_pow]
  by_cases hpos : 0 < w 1 ∨ (w 1 = 0 ∧ 0 < w 0)
  · obtain ⟨φ, hφ, hφw⟩ := exists_angle_in_Ico_pi_of_unit hw1 hpos
    exact ⟨φ, hφ, 1, Or.inl rfl, by simp [hφw]⟩
  · have hnw1 : ((-w) 0) ^ 2 + ((-w) 1) ^ 2 = 1 := by simp; linarith
    have hnw_pos : 0 < (-w) 1 ∨ ((-w) 1 = 0 ∧ 0 < (-w) 0) := by
      simp only [PiLp.neg_apply] at hpos ⊢; push Not at hpos
      by_cases hw1_0 : w 1 = 0
      · right; exact ⟨by linarith, by nlinarith [hpos.2 hw1_0]⟩
      · left; exact lt_of_le_of_ne (by linarith [hpos.1]) (fun h ↦ hw1_0 (by linarith))
    obtain ⟨φ, hφ, hφw⟩ := exists_angle_in_Ico_pi_of_unit hnw1 hnw_pos
    refine ⟨φ, hφ, -1, Or.inr rfl, ?_⟩
    rw [neg_one_smul, hφw, neg_neg]

private theorem midpoint_mem_ball {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hb : b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (hab : a ≠ b) :
    (2 : ℝ)⁻¹ • (a + b) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  have ha1 := (mem_unitSphere_iff a).mp ha
  have hb1 := (mem_unitSphere_iff b).mp hb
  have hd_pos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hpar : 4 * ‖(2 : ℝ)⁻¹ • (a + b)‖ ^ 2 + ‖a - b‖ ^ 2 = 4 := by
    rw [norm_sq_eq_coords, norm_sq_eq_coords]
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]; linarith
  nlinarith [norm_nonneg ((2 : ℝ)⁻¹ • (a + b)), sq_pos_of_pos hd_pos]

private theorem sqrt3_lt_two_sqrt_one_sub_sq {t : ℝ} (ht : t ^ 2 < 1) :
    Real.sqrt 3 < 2 * Real.sqrt (1 - t ^ 2) ↔ t ^ 2 < 1 / 4 := by
  have hnonneg : 0 ≤ 1 - t ^ 2 := by linarith
  constructor
  · intro h
    have : 3 < (2 * Real.sqrt (1 - t ^ 2)) ^ 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    nlinarith [Real.sq_sqrt hnonneg]
  · intro h
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [Real.sq_sqrt (by norm_num)]; nlinarith [Real.sq_sqrt hnonneg]

/-- The perpendicular-diameter chord map `solution2Map` is surjective onto `GeometricChord`. -/
theorem solution2Map_surjective : Function.Surjective solution2Map := by
  intro T
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := exists_eq_mkGeometricChord T
  let m : EuclideanSpace ℝ (Fin 2) := (2 : ℝ)⁻¹ • (a + b)
  have hm_lt : ‖m‖ < 1 := by
    have hball := midpoint_mem_ball ha hb hab; rwa [Metric.mem_ball, dist_zero_right] at hball
  by_cases hm0 : m = 0
  · have hnorm_perp : ‖perpVec a‖ = 1 := by
      rw [norm_perpVec]; simpa [Metric.mem_sphere, dist_zero_right] using ha
    obtain ⟨φ, hφ, ε, hε, hperp⟩ := exists_signed_angle_of_unit hnorm_perp
    refine ⟨(⟨φ, hφ⟩, ⟨1, by norm_num⟩), ?_⟩
    unfold solution2Map
    have hab0 : a + b = 0 := (smul_eq_zero.mp hm0).resolve_left (by norm_num)
    refine chord_eq_of_sum ha hb hab (norm_unitAngleVec φ)
      (show ((1 : ℝ) - 1) ^ 2 < 1 by norm_num) (by simpa using hab0) (fun _ ↦ ?_)
    have hba : b = -a := eq_neg_of_add_eq_zero_right hab0
    have hu_eq : (!₂[Real.cos φ, Real.sin φ] : EuclideanSpace ℝ (Fin 2)) = ε • perpVec a := by
      rcases hε with rfl | rfl <;> simp [hperp]
    rw [hu_eq, hba, sub_neg_eq_add, (by module : a + a = (2 : ℝ) • a),
      inner_smul_left, inner_smul_right, real_inner_comm, inner_perpVec_self]
    simp
  · have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm0
    let w : EuclideanSpace ℝ (Fin 2) := ‖m‖⁻¹ • m
    have hw : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ hm_pos.ne']
    obtain ⟨φ, hφ, ε, hε, hw_eq⟩ := exists_signed_angle_of_unit hw
    have hr : 1 + ε * ‖m‖ ∈ Set.Ioo (0 : ℝ) 2 := by
      rcases hε with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    refine ⟨(⟨φ, hφ⟩, ⟨1 + ε * ‖m‖, hr⟩), ?_⟩
    unfold solution2Map
    have ht_ne : 1 + ε * ‖m‖ - 1 ≠ 0 := by rcases hε with rfl | rfl <;> linarith
    refine chord_eq_of_sum ha hb hab (norm_unitAngleVec φ)
      (by nlinarith [hr.1, hr.2]) ?_ (fun h0 ↦ absurd h0 ht_ne)
    calc a + b = (2 : ℝ) • m := by simp [m, smul_smul]
      _ = (2 : ℝ) • (‖m‖ • w) := by simp [w, smul_smul, mul_inv_cancel₀ hm_pos.ne']
      _ = (2 * (1 + ε * ‖m‖ - 1)) • !₂[Real.cos φ, Real.sin φ] := by
        rw [hw_eq, smul_smul, smul_smul]; exact congrArg (· • !₂[Real.cos φ, Real.sin φ]) (by ring)

/-- The perpendicular-diameter chord map `solution2Map` is a bijection onto `GeometricChord`. -/
theorem solution2Map_bijective : Function.Bijective solution2Map :=
  ⟨solution2Map_injective, solution2Map_surjective⟩

/-- A chord in the perpendicular-diameter model is long iff its diameter coordinate lies in
$(1/2, 3/2)$. -/
theorem solution2Map_mem_longGeometricChords_iff (ω : Solution2Space) :
    solution2Map ω ∈ longGeometricChords ↔ ω.2.1 ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) := by
  have ht : (ω.2.1 - 1) ^ 2 < 1 := by nlinarith [ω.2.2.1, ω.2.2.2]
  unfold solution2Map
  rw [mkGeometricChord_mem_longGeometricChords_iff,
    dist_chordPos_chordNeg (norm_unitAngleVec ω.1.1) ht, sqrt3_lt_two_sqrt_one_sub_sq ht]
  exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ by nlinarith⟩

private theorem preimage_solution2Map_eq :
    solution2Map ⁻¹' longGeometricChords =
      Set.univ ×ˢ {r : Set.Ioo (0 : ℝ) 2 | r.1 ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)} := by
  ext ω; rw [Set.mem_preimage, solution2Map_mem_longGeometricChords_iff]; simp

/-- The preimage of `longGeometricChords` under `solution2Map` is measurable. -/
theorem measurableSet_preimage_solution2Map :
    MeasurableSet (solution2Map ⁻¹' longGeometricChords) := by
  rw [preimage_solution2Map_eq]
  exact MeasurableSet.univ.prod (measurable_subtype_coe measurableSet_Ioo)

/-- The `solution2Measure` of the long-chord preimage under `solution2Map` equals $1 / 2$. -/
theorem solution2Measure_longGeometricChords :
    solution2Measure (solution2Map ⁻¹' longGeometricChords) = ENNReal.ofReal (1 / 2) := by
  let _ := isProbabilityMeasure_comap_volume measurableSet_Ico Real.pi_pos
    (by rw [Real.volume_Ico, sub_zero])
  let _ := isProbabilityMeasure_comap_volume measurableSet_Ioo zero_lt_two
    (by rw [Real.volume_Ioo, sub_zero])
  have himg : Subtype.val '' {r : Set.Ioo (0 : ℝ) 2 | r.1 ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)} =
      Set.Ioo (1 / 2 : ℝ) (3 / 2) := by
    rw [show {r : Set.Ioo (0 : ℝ) 2 | r.1 ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)} =
      Subtype.val ⁻¹' Set.Ioo (1 / 2 : ℝ) (3 / 2) from rfl,
      Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype]
    exact Set.inter_eq_left.mpr fun x ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
  rw [preimage_solution2Map_eq, solution2Measure, Measure.prod_prod, measure_univ, one_mul,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo).comap_apply, himg]
  simp only [smul_apply, Real.volume_Ioo, smul_eq_mul]
  rw [← ENNReal.ofReal_inv_of_pos zero_lt_two, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; norm_num

/-- Bertrand's perpendicular-diameter model yields $\mathrm{Pr}_{\mathrm{Be}} = 1 / 2$. -/
theorem bertrandProb_solution2 :
    bertrandProb solution2Measure solution2Map = 1 / 2 := by
  rw [bertrandProb, solution2Measure_longGeometricChords, ENNReal.toReal_ofReal (by norm_num)]

/-! ### Solution 3 and Extended Solution 3: Midpoint Models ($\mathrm{Pr}_{\mathrm{Be}} = 1 / 4$) -/

/-- Sample space $\Omega_3 = D \setminus \{0\}$ of nonzero chord midpoints inside the open unit
disc. -/
abbrev Solution3Space : Type :=
  {m : EuclideanSpace ℝ (Fin 2) //
    m ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ m ≠ 0}

/-- Normalized planar Lebesgue probability measure $\pi^{-1} \cdot \mathrm{volume}$ on
$D \setminus \{0\}$. -/
noncomputable def solution3Measure : Measure Solution3Space :=
  Measure.comap Subtype.val ((ENNReal.ofReal Real.pi)⁻¹ • volume)

/-- Definitional equation for `solution3Measure`. -/
theorem solution3Measure_def :
    solution3Measure = Measure.comap Subtype.val ((ENNReal.ofReal Real.pi)⁻¹ • volume) := by rfl

private theorem measurableEmbedding_solution3 :
    MeasurableEmbedding (Subtype.val : Solution3Space → EuclideanSpace ℝ (Fin 2)) :=
  MeasurableEmbedding.subtype_coe (Metric.isOpen_ball.inter isOpen_ne).measurableSet

/-- The normalized planar Lebesgue measure `solution3Measure` on $D \setminus \{0\}$ is a
probability measure. -/
instance : IsProbabilityMeasure solution3Measure := by
  constructor
  rw [solution3Measure, measurableEmbedding_solution3.comap_apply]
  have himg : Subtype.val '' (Set.univ : Set Solution3Space) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0} := by ext x; simp
  rw [himg, smul_apply, measure_sdiff_null (measure_singleton 0),
    EuclideanSpace.volume_ball_fin_two, smul_eq_mul]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' ENNReal.ofReal_ne_top

private theorem norm_unitMidpoint (m : Solution3Space) : ‖‖m.1‖⁻¹ • m.1‖ = 1 := by
  have hm_pos : 0 < ‖m.1‖ := norm_pos_iff.mpr m.2.2
  simp [norm_smul, inv_mul_cancel₀ hm_pos.ne']

private theorem norm_sq_lt_one_solution3 (m : Solution3Space) : ‖m.1‖ ^ 2 < 1 := by
  have hm_lt : ‖m.1‖ < 1 := by simpa using m.2.1
  nlinarith [norm_nonneg m.1]

/-- Midpoint chord map $F_3 : D \setminus \{0\} \to \mathcal{CH}$ sending $m$ to the unique chord
with midpoint $m$. -/
noncomputable def solution3Map (m : Solution3Space) : GeometricChord :=
  mkGeometricChord
    (chordPos (‖m.1‖⁻¹ • m.1) ‖m.1‖)
    (chordNeg (‖m.1‖⁻¹ • m.1) ‖m.1‖)
    (chordPos_mem_sphere (norm_unitMidpoint m) (norm_sq_lt_one_solution3 m))
    (chordNeg_mem_sphere (norm_unitMidpoint m) (norm_sq_lt_one_solution3 m))
    (chordPos_ne_chordNeg (norm_unitMidpoint m) (norm_sq_lt_one_solution3 m))

/-- Endpoint membership characterization for `solution3Map`. -/
theorem mem_solution3Map_iff (m : Solution3Space) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ (solution3Map m).1 ↔
      x = m.1 + Real.sqrt (1 - ‖m.1‖ ^ 2) • (‖m.1‖⁻¹ • !₂[-m.1 1, m.1 0]) ∨
      x = m.1 - Real.sqrt (1 - ‖m.1‖ ^ 2) • (‖m.1‖⁻¹ • !₂[-m.1 1, m.1 0]) := by
  have hm_ne : ‖m.1‖ ≠ 0 := norm_ne_zero_iff.mpr m.2.2
  unfold solution3Map; rw [mem_mkGeometricChord_iff]
  have hp : chordPos (‖m.1‖⁻¹ • m.1) ‖m.1‖ =
      m.1 + Real.sqrt (1 - ‖m.1‖ ^ 2) • (‖m.1‖⁻¹ • !₂[-m.1 1, m.1 0]) := by
    apply ext_vec2 <;> simp [chordPos, mul_inv_cancel_left₀ hm_ne]
  have hn : chordNeg (‖m.1‖⁻¹ • m.1) ‖m.1‖ =
      m.1 - Real.sqrt (1 - ‖m.1‖ ^ 2) • (‖m.1‖⁻¹ • !₂[-m.1 1, m.1 0]) := by
    apply ext_vec2 <;> simp [chordNeg, mul_inv_cancel_left₀ hm_ne]
  rw [hp, hn]

private theorem chordPos_add_chordNeg_solution3 (m : Solution3Space) :
    chordPos (‖m.1‖⁻¹ • m.1) ‖m.1‖ + chordNeg (‖m.1‖⁻¹ • m.1) ‖m.1‖ = (2 : ℝ) • m.1 := by
  rw [chordPos_add_chordNeg, smul_smul, mul_assoc,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr m.2.2), mul_one]

/-- The midpoint map `solution3Map` is injective on $D \setminus \{0\}$. -/
theorem solution3Map_injective : Function.Injective solution3Map := by
  intro m₁ m₂ h
  unfold solution3Map at h
  rw [mkGeometricChord_eq_iff] at h
  have hsum : chordPos (‖m₁.1‖⁻¹ • m₁.1) ‖m₁.1‖ + chordNeg (‖m₁.1‖⁻¹ • m₁.1) ‖m₁.1‖ =
      chordPos (‖m₂.1‖⁻¹ • m₂.1) ‖m₂.1‖ + chordNeg (‖m₂.1‖⁻¹ • m₂.1) ‖m₂.1‖ := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, add_comm]
  rw [chordPos_add_chordNeg_solution3, chordPos_add_chordNeg_solution3] at hsum
  exact Subtype.ext (smul_right_injective _ two_ne_zero hsum)

private theorem sphere_neg_ne_self {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (h : -x = x) : False := by
  rw [neg_eq_self_vec2 h, Metric.mem_sphere, dist_self] at hx; norm_num at hx

/-- The image of `solution3Map` consists precisely of all non-diametral unit-circle chords. -/
theorem range_solution3Map :
    Set.range solution3Map = {T : GeometricChord | ∀ a ∈ T.1, -a ∉ T.1} := by
  ext T
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := exists_eq_mkGeometricChord T
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, hm⟩
    unfold solution3Map at hm; rw [mkGeometricChord_eq_iff] at hm
    have hsum : a + b = (2 : ℝ) • m.1 := by
      rw [← chordPos_add_chordNeg_solution3 m]
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [add_comm]
    have h2m : (2 : ℝ) • m.1 ≠ 0 := smul_ne_zero two_ne_zero m.2.2
    intro x hx hnx
    rw [mem_mkGeometricChord_iff] at hx hnx
    rcases hx with rfl | rfl <;> rcases hnx with h1 | h1
    · exact sphere_neg_ne_self ha h1
    · exact h2m (by rw [← hsum, ← h1, add_neg_cancel])
    · exact h2m (by rw [← hsum, ← h1, neg_add_cancel])
    · exact sphere_neg_ne_self hb h1
  · intro hnodiam
    let m : EuclideanSpace ℝ (Fin 2) := (2 : ℝ)⁻¹ • (a + b)
    have hm_ne : m ≠ 0 := fun hm0 ↦ by
      have hab0 : a + b = 0 := (smul_eq_zero.mp hm0).resolve_left (by norm_num)
      exact hnodiam a ((mem_mkGeometricChord_iff ha hb hab).mpr (Or.inl rfl))
        ((mem_mkGeometricChord_iff ha hb hab).mpr (Or.inr (eq_neg_of_add_eq_zero_right hab0).symm))
    let mS : Solution3Space := ⟨m, midpoint_mem_ball ha hb hab, hm_ne⟩
    refine ⟨mS, ?_⟩
    unfold solution3Map
    have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm_ne
    refine chord_eq_of_sum ha hb hab (norm_unitMidpoint mS) (norm_sq_lt_one_solution3 mS) ?_
      (fun h0 ↦ absurd h0 hm_pos.ne')
    have h2m : a + b = (2 : ℝ) • m := by simp [m, smul_smul]
    have hsmul : (2 * ‖m‖) • (‖m‖⁻¹ • m) = (2 : ℝ) • m := by
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hm_pos.ne', mul_one]
    exact h2m.trans hsmul.symm

/-- The midpoint map `solution3Map` is not surjective onto `GeometricChord`. -/
theorem not_surjective_solution3Map : ¬ Function.Surjective solution3Map := by
  intro hsurj
  have ha : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.sphere 0 1 := by
    rw [mem_unitSphere_iff]; norm_num
  have hb : (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.sphere 0 1 := by
    rw [mem_unitSphere_iff]; norm_num
  have hab : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[-1, 0] := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num at this
  have hmem : mkGeometricChord !₂[1, 0] !₂[-1, 0] ha hb hab ∈ Set.range solution3Map := hsurj _
  rw [range_solution3Map] at hmem
  have hneg : -(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) = !₂[-1, 0] := by apply ext_vec2 <;> simp
  exact hmem !₂[1, 0] ((mem_mkGeometricChord_iff ha hb hab).mpr (Or.inl rfl))
    ((mem_mkGeometricChord_iff ha hb hab).mpr (Or.inr hneg))

/-- A non-diametral chord with midpoint $m \in D \setminus \{0\}$ is long iff $\|m\| < 1 / 2$. -/
theorem solution3Map_mem_longGeometricChords_iff (m : Solution3Space) :
    solution3Map m ∈ longGeometricChords ↔
      m.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
  unfold solution3Map
  rw [mkGeometricChord_mem_longGeometricChords_iff,
    dist_chordPos_chordNeg (norm_unitMidpoint m) (norm_sq_lt_one_solution3 m),
    sqrt3_lt_two_sqrt_one_sub_sq (norm_sq_lt_one_solution3 m), Metric.mem_ball, dist_zero_right]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg m.1], fun h ↦ by nlinarith [norm_nonneg m.1]⟩

/-- The preimage of `longGeometricChords` under `solution3Map` is measurable. -/
theorem measurableSet_preimage_solution3Map :
    MeasurableSet (solution3Map ⁻¹' longGeometricChords) := by
  have h_eq : solution3Map ⁻¹' longGeometricChords =
      Subtype.val ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
    ext m; rw [Set.mem_preimage, solution3Map_mem_longGeometricChords_iff]; rfl
  rw [h_eq]
  exact measurable_subtype_coe Metric.isOpen_ball.measurableSet

/-- The `solution3Measure` of the long-chord preimage under `solution3Map` equals $1 / 4$. -/
theorem solution3Measure_longGeometricChords :
    solution3Measure (solution3Map ⁻¹' longGeometricChords) = ENNReal.ofReal (1 / 4) := by
  rw [solution3Measure, measurableEmbedding_solution3.comap_apply]
  have himg : Subtype.val '' (solution3Map ⁻¹' longGeometricChords) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) \ {0} := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, solution3Map_mem_longGeometricChords_iff,
      Set.mem_sdiff, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff]
    exact ⟨fun ⟨m, hm, hmx⟩ ↦ ⟨hmx ▸ hm, hmx ▸ m.2.2⟩,
      fun ⟨hx, hne⟩ ↦ ⟨⟨x, by rw [Metric.mem_ball, dist_zero_right]; linarith, hne⟩, hx, rfl⟩⟩
  rw [himg, smul_apply, measure_sdiff_null (measure_singleton 0),
    EuclideanSpace.volume_ball_fin_two, smul_eq_mul,
    ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_inv_of_pos Real.pi_pos, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp [Real.pi_pos.ne']; ring

/-- Bertrand's punctured-disc midpoint model yields $\mathrm{Pr}_{\mathrm{Be}} = 1 / 4$. -/
theorem bertrandProb_solution3 :
    bertrandProb solution3Measure solution3Map = 1 / 4 := by
  rw [bertrandProb, solution3Measure_longGeometricChords, ENNReal.toReal_ofReal (by norm_num)]

/-- Horizontal plane segment $u = [0, \pi) \times \{2\} \subseteq \mathbb{R}^2$, disjoint from the
open unit disc $D$, used in Klazar's bijective extension of Solution 3 to include diameters. -/
def solution3DiameterSegment : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Ico (0 : ℝ) Real.pi ∧ p 1 = 2}

/-- Definitional equation for `solution3DiameterSegment`. -/
theorem solution3DiameterSegment_def :
    solution3DiameterSegment = {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Ico 0 Real.pi ∧ p 1 = 2} :=
  by rfl

@[simp, grind =]
theorem mem_solution3DiameterSegment_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ solution3DiameterSegment ↔ p 0 ∈ Set.Ico (0 : ℝ) Real.pi ∧ p 1 = 2 := by rfl

private noncomputable def planeMeasurableEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private theorem solution3DiameterSegment_preimage :
    solution3DiameterSegment =
      planeMeasurableEquiv ⁻¹' (Set.Ico (0 : ℝ) Real.pi ×ˢ ({2} : Set ℝ)) := by
  ext p; simp [solution3DiameterSegment, planeMeasurableEquiv]

private theorem measurableSet_solution3DiameterSegment :
    MeasurableSet solution3DiameterSegment := by
  rw [solution3DiameterSegment_preimage]
  exact planeMeasurableEquiv.measurable (measurableSet_Ico.prod (measurableSet_singleton 2))

private theorem volume_solution3DiameterSegment :
    volume solution3DiameterSegment = 0 := by
  have mp : MeasurePreserving planeMeasurableEquiv volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  rw [solution3DiameterSegment_preimage, mp.measure_preimage
    (measurableSet_Ico.prod (measurableSet_singleton 2)).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private theorem disjoint_ball_solution3DiameterSegment :
    Disjoint (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) solution3DiameterSegment := by
  rw [Set.disjoint_left]
  intro p hp ⟨_, hp1⟩
  rw [Metric.mem_ball, dist_zero_right] at hp
  have hsq : ‖p‖ ^ 2 < 1 := by nlinarith [norm_nonneg p]
  rw [norm_sq_eq_coords, hp1] at hsq
  nlinarith

/-- Extended sample space $\Omega_3^{\mathrm{ext}} = (D \setminus \{0\}) \cup u \subseteq
\mathbb{R}^2$ for Solution 3. -/
abbrev Solution3ExtSpace : Type :=
  {p : EuclideanSpace ℝ (Fin 2) //
    (p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ p ≠ 0) ∨ p ∈ solution3DiameterSegment}

/-- Normalized planar Lebesgue probability measure $\pi^{-1} \cdot \mathrm{volume}$ on
$\Omega_3^{\mathrm{ext}} = (D \setminus \{0\}) \cup u$. -/
noncomputable def solution3ExtMeasure : Measure Solution3ExtSpace :=
  Measure.comap Subtype.val ((ENNReal.ofReal Real.pi)⁻¹ • volume)

/-- Definitional equation for `solution3ExtMeasure`. -/
theorem solution3ExtMeasure_def :
    solution3ExtMeasure = Measure.comap Subtype.val ((ENNReal.ofReal Real.pi)⁻¹ • volume) := by rfl

private theorem measurableEmbedding_solution3Ext :
    MeasurableEmbedding (Subtype.val : Solution3ExtSpace → EuclideanSpace ℝ (Fin 2)) :=
  MeasurableEmbedding.subtype_coe
    ((Metric.isOpen_ball.inter isOpen_ne).measurableSet.union
      measurableSet_solution3DiameterSegment)

/-- The normalized planar Lebesgue measure `solution3ExtMeasure` on $(D \setminus \{0\}) \cup u$
is a probability measure. -/
instance : IsProbabilityMeasure solution3ExtMeasure := by
  constructor
  rw [solution3ExtMeasure, measurableEmbedding_solution3Ext.comap_apply]
  have himg : Subtype.val '' (Set.univ : Set Solution3ExtSpace) =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0}) ∪ solution3DiameterSegment := by
    ext x; simp
  have hvol : volume ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0}) ∪
      solution3DiameterSegment) = ENNReal.ofReal Real.pi := by
    rw [measure_union (Disjoint.mono_left Set.sdiff_subset disjoint_ball_solution3DiameterSegment)
        measurableSet_solution3DiameterSegment,
      volume_solution3DiameterSegment, add_zero, measure_sdiff_null (measure_singleton 0),
      EuclideanSpace.volume_ball_fin_two]
    simp
  rw [himg, smul_apply, hvol, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' ENNReal.ofReal_ne_top

/-- Extended chord map $F_3^{\mathrm{ext}} : (D \setminus \{0\}) \cup u \to \mathcal{CH}$, sending
$m \in D \setminus \{0\}$ to the chord with midpoint $m$ and $(x, 2) \in u$ to the diameter
perpendicular to $(\cos x, \sin x)$. -/
noncomputable def solution3ExtMap (p : Solution3ExtSpace) : GeometricChord := by
  classical
  exact if hp : p.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ p.1 ≠ 0 then
    solution3Map ⟨p.1, hp⟩
  else
    solution2Map (⟨p.1 0, (p.2.resolve_left hp).1⟩, ⟨1, by norm_num⟩)

/-- On $D \setminus \{0\}$, `solution3ExtMap` agrees with `solution3Map`. -/
theorem solution3ExtMap_of_ball (p : Solution3ExtSpace)
    (hp : p.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ p.1 ≠ 0) :
    solution3ExtMap p = solution3Map ⟨p.1, hp⟩ := by
  simp [solution3ExtMap, hp]

/-- On the segment $u = [0, \pi) \times \{2\}$, `solution3ExtMap` returns the diameter
perpendicular to $(\cos x, \sin x)$. -/
theorem solution3ExtMap_of_seg (p : Solution3ExtSpace)
    (hseg : p.1 ∈ solution3DiameterSegment) :
    solution3ExtMap p =
      solution2Map (⟨p.1 0, (mem_solution3DiameterSegment_iff.mp hseg).1⟩, ⟨1, by norm_num⟩) := by
  have hp : ¬ (p.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ p.1 ≠ 0) :=
    fun ⟨hb, _⟩ ↦ Set.disjoint_left.mp disjoint_ball_solution3DiameterSegment hb hseg
  classical
  exact dite_eq_right_of_eq_false (eq_false hp)

private theorem solution2_r_one_ne_solution3 (φ : Set.Ico (0 : ℝ) Real.pi) (m : Solution3Space)
    (h : solution3Map m = solution2Map (φ, ⟨1, by norm_num⟩)) : False := by
  let a := chordPos !₂[Real.cos φ.1, Real.sin φ.1] ((1 : ℝ) - 1)
  have hneg : -a = chordNeg !₂[Real.cos φ.1, Real.sin φ.1] ((1 : ℝ) - 1) := by
    apply ext_vec2 <;> simp [a]
  have ha : a ∈ (solution2Map (φ, ⟨1, by norm_num⟩)).1 := by
    unfold solution2Map; exact (mem_mkGeometricChord_iff _ _ _).mpr (Or.inl rfl)
  have hna : -a ∈ (solution2Map (φ, ⟨1, by norm_num⟩)).1 := by
    rw [hneg]; unfold solution2Map; exact (mem_mkGeometricChord_iff _ _ _).mpr (Or.inr rfl)
  rw [← h] at ha hna
  have hmem : solution3Map m ∈ Set.range solution3Map := ⟨m, rfl⟩
  rw [range_solution3Map] at hmem
  exact hmem a ha hna

/-- Klazar's extended midpoint map `solution3ExtMap` is a bijection onto `GeometricChord`. -/
theorem solution3ExtMap_bijective : Function.Bijective solution3ExtMap := by
  constructor
  · intro p₁ p₂ h
    rcases p₁.2 with hp₁ | hs₁ <;> rcases p₂.2 with hp₂ | hs₂
    · rw [solution3ExtMap_of_ball p₁ hp₁, solution3ExtMap_of_ball p₂ hp₂] at h
      exact Subtype.ext (congrArg (fun q : Solution3Space ↦ q.1) (solution3Map_injective h))
    · rw [solution3ExtMap_of_ball p₁ hp₁, solution3ExtMap_of_seg p₂ hs₂] at h
      exact False.elim (solution2_r_one_ne_solution3 ⟨p₂.1 0, hs₂.1⟩ ⟨p₁.1, hp₁⟩ h)
    · rw [solution3ExtMap_of_seg p₁ hs₁, solution3ExtMap_of_ball p₂ hp₂] at h
      exact False.elim (solution2_r_one_ne_solution3 ⟨p₁.1 0, hs₁.1⟩ ⟨p₂.1, hp₂⟩ h.symm)
    · rw [solution3ExtMap_of_seg p₁ hs₁, solution3ExtMap_of_seg p₂ hs₂] at h
      have hx : p₁.1 0 = p₂.1 0 :=
        congrArg (fun ω : Solution2Space ↦ ω.1.1) (solution2Map_injective h)
      exact Subtype.ext (ext_vec2 hx (hs₁.2.trans hs₂.2.symm))
  · intro T
    by_cases hdiam : ∀ a ∈ T.1, -a ∉ T.1
    · obtain ⟨⟨m, hm⟩, rfl⟩ := range_solution3Map.symm.subset hdiam
      exact ⟨⟨m, Or.inl hm⟩, solution3ExtMap_of_ball ⟨m, Or.inl hm⟩ hm⟩
    · push Not at hdiam
      obtain ⟨a, haT, hnaT⟩ := hdiam
      obtain ⟨ω, rfl⟩ := solution2Map_surjective T
      have hr1 : ω.2.1 = 1 := by
        have ht : (ω.2.1 - 1) ^ 2 < 1 := by nlinarith [ω.2.2.1, ω.2.2.2]
        have hu := norm_unitAngleVec ω.1.1
        unfold solution2Map at haT hnaT; rw [mem_mkGeometricChord_iff] at haT hnaT
        let u := (!₂[Real.cos ω.1.1, Real.sin ω.1.1] : EuclideanSpace ℝ (Fin 2))
        have hsum : chordPos u (ω.2.1 - 1) + chordNeg u (ω.2.1 - 1) = 0 := by
          rcases haT with rfl | rfl <;> rcases hnaT with h1 | h1
          · exact False.elim (sphere_neg_ne_self (chordPos_mem_sphere hu ht) h1)
          · rw [← h1, add_neg_cancel]
          · rw [← h1, neg_add_cancel]
          · exact False.elim (sphere_neg_ne_self (chordNeg_mem_sphere hu ht) h1)
        rw [chordPos_add_chordNeg] at hsum
        have h2 : 2 * (ω.2.1 - 1) = 0 := (smul_eq_zero.mp hsum).resolve_right fun h0 ↦ by
          dsimp only [u] at h0; rw [h0, norm_zero] at hu; norm_num at hu
        linarith
      let p : EuclideanSpace ℝ (Fin 2) := !₂[ω.1.1, 2]
      have hp_seg : p ∈ solution3DiameterSegment := ⟨ω.1.2, rfl⟩
      refine ⟨⟨p, Or.inr hp_seg⟩, ?_⟩
      rw [solution3ExtMap_of_seg ⟨p, Or.inr hp_seg⟩ hp_seg]
      congr 1; exact Prod.ext (Subtype.ext rfl) (Subtype.ext hr1.symm)

private theorem preimage_solution3ExtMap_eq :
    solution3ExtMap ⁻¹' longGeometricChords =
      Subtype.val ⁻¹'
        ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) \ {0}) ∪
          solution3DiameterSegment) := by
  ext p
  rcases p.2 with hp | hseg
  · rw [Set.mem_preimage, solution3ExtMap_of_ball p hp, solution3Map_mem_longGeometricChords_iff]
    have hnotseg : p.1 ∉ solution3DiameterSegment :=
      Set.disjoint_left.mp disjoint_ball_solution3DiameterSegment hp.1
    simp [hp.2, hnotseg]
  · rw [Set.mem_preimage, solution3ExtMap_of_seg p hseg, solution2Map_mem_longGeometricChords_iff]
    simp [hseg]; norm_num

/-- The preimage of `longGeometricChords` under `solution3ExtMap` is measurable. -/
theorem measurableSet_preimage_solution3ExtMap :
    MeasurableSet (solution3ExtMap ⁻¹' longGeometricChords) := by
  rw [preimage_solution3ExtMap_eq]
  exact measurable_subtype_coe
    ((Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton 0)).union
      measurableSet_solution3DiameterSegment)

/-- The `solution3ExtMeasure` of the long-chord preimage under `solution3ExtMap` equals $1 / 4$. -/
theorem solution3ExtMeasure_longGeometricChords :
    solution3ExtMeasure (solution3ExtMap ⁻¹' longGeometricChords) = ENNReal.ofReal (1 / 4) := by
  rw [preimage_solution3ExtMap_eq, solution3ExtMeasure,
    measurableEmbedding_solution3Ext.comap_apply, Set.image_preimage_eq_inter_range,
    Subtype.range_coe_subtype, Set.inter_eq_left.mpr (fun x hx ↦ by
      rcases hx with ⟨hb, hne⟩ | hseg
      · exact Or.inl ⟨Metric.ball_subset_ball (by norm_num) hb, hne⟩
      · exact Or.inr hseg)]
  have hdisj : Disjoint (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) \ {0})
      solution3DiameterSegment :=
    Disjoint.mono_left
      (Set.sdiff_subset.trans (Metric.ball_subset_ball (by norm_num)))
      disjoint_ball_solution3DiameterSegment
  have hvol : volume ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) \ {0}) ∪
      solution3DiameterSegment) = ENNReal.ofReal (1 / 2) ^ 2 * ENNReal.ofReal Real.pi := by
    rw [measure_union hdisj measurableSet_solution3DiameterSegment,
      volume_solution3DiameterSegment, add_zero, measure_sdiff_null (measure_singleton 0),
      EuclideanSpace.volume_ball_fin_two]
  rw [smul_apply, hvol, smul_eq_mul,
    ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_inv_of_pos Real.pi_pos, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp [Real.pi_pos.ne']; ring

/-- Klazar's bijective extension of the midpoint model yields
$\mathrm{Pr}_{\mathrm{Be}} = 1 / 4$. -/
theorem bertrandProb_solution3Ext :
    bertrandProb solution3ExtMeasure solution3ExtMap = 1 / 4 := by
  rw [bertrandProb, solution3ExtMeasure_longGeometricChords, ENNReal.toReal_ofReal (by norm_num)]

end Papers.arxiv_2211_06749
