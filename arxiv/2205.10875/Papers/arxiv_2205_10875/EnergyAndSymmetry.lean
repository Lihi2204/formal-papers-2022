module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. Rajagopal, Casey Rodriguez, "On an
   elastic strain-limiting special Cosserat rod model", arXiv:2205.10875 (v1),
   https://arxiv.org/abs/2205.10875. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2205_10875.Constitutive
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Energies, Small-Strain Moduli, Orientation Preservation, and Transverse Symmetry

This module formalizes the energetic structure and small-strain moduli of Section 3.1, the
one-dimensional and three-dimensional slender-body orientation-preservation criteria of
Section 3.2, and the transverse symmetry classification of Section 3.3 of K. R. Rajagopal and
Casey Rodriguez, *"On an elastic strain-limiting special Cosserat rod model"*
(`arXiv:2205.10875v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_10875.complementaryEnergy` and `Papers.arxiv_2205_10875.storedEnergy`:
  complementary energy density `W*(m, n)` and hyperelastic stored energy density `W(u, v)`,
  nonnegativity, positive definiteness, strict monotonicity of the scalar stored potential, and
  coordinate partial derivative identities (`hasDerivAt_complementaryEnergy_m`,
  `hasDerivAt_complementaryEnergy_n`, `hasDerivAt_storedEnergy_u`, `hasDerivAt_storedEnergy_v`).
- `Papers.arxiv_2205_10875.linearizedCoupleM` and `Papers.arxiv_2205_10875.linearizedForceN`:
  leading-order small-strain bending, twisting, shearing, dilatational, and twist-stretch coupling
  relations, proved as directional derivatives along rays from `(0, (0, 0, 1))` for all `p > 0`.
- `Papers.arxiv_2205_10875.extensionalBound_lt_one_iff`,
  `Papers.arxiv_2205_10875.IsStrainLimitedEquilibrium.isOrientationPreserving`,
  `Papers.arxiv_2205_10875.slenderBodyDomain`, `Papers.arxiv_2205_10875.slenderDeformation`,
  `Papers.arxiv_2205_10875.det_fderiv_slenderDeformation`,
  `Papers.arxiv_2205_10875.slenderDeformation_det_pos_iff`, and
  `Papers.arxiv_2205_10875.IsStrainLimitedEquilibrium.slenderDeformation_det_pos`:
  1D and 3D orientation preservation of the slender rod body.
- `Papers.arxiv_2205_10875.IsTransverselyHemitropic`,
  `Papers.arxiv_2205_10875.IsFlipSymmetric`, and
  `Papers.arxiv_2205_10875.IsTransverselyIsotropic`: transverse symmetry predicates and proofs
  that `storedEnergy P` is hemitropic and flip-symmetric for all `P`, and transversely isotropic
  (globally and on `{Q < 1}`) if and only if `P.ι = 0`.

## Source correspondence

- Section 3.1 (`Strain_Limited_SCRod.tex`, lines 612–676): complementary energy
  , hyperelastic stored energy , coordinate partial
  derivatives, and leading-order small-strain moduli (lines 668–676).
- Section 3.2 (`Strain_Limited_SCRod.tex`, lines 679–728): 1D orientation condition
   and parameter criterion ; 3D slender-body domain
  `\mathcal{B}`, constrained deformation `\boldsymbol{\chi}`, Jacobian determinant equivalence
  , and parameter-radius sufficiency .
- Section 3.3 (`Strain_Limited_SCRod.tex`, lines 729–758): transverse matrices `\mathsf{E}` and
  `\mathsf{R}_\psi`, hemitropy, flip-symmetry, and transverse isotropy iff `\iota = 0`.

## Formalization Notes

Three typographical slips in Sections 3.1 and 3.3 of `arXiv:2205.10875v1` are repaired and
accompanied by concrete counterexamples:
1. Line 580 prints `(1 / ζ ^ 2) * (v₁ ^ 2 + v₂ ^ 2)` in `Q*(m, n)`, under which `\partial W* /
   \partial n₁` vanishes identically instead of recovering `v₁`
   (`exists_printed_stressQuadForm_complementaryEnergy_counterexample`).
2. Line 672 prints `n_\mu = \gamma \zeta^2 n_\mu` instead of `n_\mu = \gamma \zeta^2 v_\mu` in
   the leading-order small-strain expansion (`exists_printed_smallStrain_shear_counterexample`).
3. Line 755 prints `\Phi(\mathsf{E} \mathfrak{u}, -\mathsf{E} \mathfrak{v}) =
   \Phi(\mathfrak{u}, \mathfrak{v})` instead of Healey's axial-polar reflection
   `\Phi(-\mathsf{E} \mathfrak{u}, \mathsf{E} \mathfrak{v}) = \Phi(\mathfrak{u}, \mathfrak{v})`,
   mapping the unstressed state `(0, (0, 0, 1))` to `(0, (0, 0, -1))` with positive energy even
   when `\iota = 0` (`exists_printed_isotropy_counterexample`).
-/

public section

namespace Papers.arxiv_2205_10875

open Matrix Real InnerProductSpace
open scoped RealInnerProductSpace

/-! ## Complementary and Stored Energy Densities -/

/-- Complementary energy density `W*(m, n)` dual to the strain-limiting constitutive law. -/
noncomputable def complementaryEnergy (P : RodMaterialConstants) (m n : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∫ t in (0 : ℝ)..(stressQuadForm P m n), (P.γ ^ P.p + t ^ (P.p / 2)) ^ (-(1 / P.p))

/-- Definitional formula for `complementaryEnergy`. -/
theorem complementaryEnergy_def (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    complementaryEnergy P m n =
      (1 / 2 : ℝ) *
        ∫ t in (0 : ℝ)..(stressQuadForm P m n), (P.γ ^ P.p + t ^ (P.p / 2)) ^ (-(1 / P.p)) := by
  rfl

/-- Hyperelastic stored energy density `W(u, v)` on the admissible strain domain `{Q(u, v) < 1}`. -/
noncomputable def storedEnergy (P : RodMaterialConstants) (u v : Fin 3 → ℝ) : ℝ :=
  (P.γ / 2) *
    ∫ t in (0 : ℝ)..(strainQuadForm P u v), (1 - t ^ (P.p / 2)) ^ (-(1 / P.p))

/-- Definitional formula for `storedEnergy`. -/
theorem storedEnergy_def (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    storedEnergy P u v =
      (P.γ / 2) *
        ∫ t in (0 : ℝ)..(strainQuadForm P u v), (1 - t ^ (P.p / 2)) ^ (-(1 / P.p)) := by
  rfl

@[simp]
theorem complementaryEnergy_zero (P : RodMaterialConstants) :
    complementaryEnergy P 0 0 = 0 := by
  rw [complementaryEnergy_def, stressQuadForm_zero, intervalIntegral.integral_same, mul_zero]

@[simp]
theorem storedEnergy_zero_unit (P : RodMaterialConstants) :
    storedEnergy P 0 ![0, 0, 1] = 0 := by
  rw [storedEnergy_def, strainQuadForm_zero_unit, intervalIntegral.integral_same, mul_zero]

private theorem complementaryIntegrand_pos (P : RodMaterialConstants) {t : ℝ} (ht : 0 ≤ t) :
    0 < (P.γ ^ P.p + t ^ (P.p / 2)) ^ (-(1 / P.p)) :=
  rpow_pos_of_pos (add_pos_of_pos_of_nonneg (rpow_pos_of_pos P.hγ P.p) (rpow_nonneg ht _)) _

private theorem complementaryIntegrand_continuousOn (P : RodMaterialConstants) {a b : ℝ}
    (ha : 0 ≤ a) :
    ContinuousOn (fun t : ℝ ↦ (P.γ ^ P.p + t ^ (P.p / 2)) ^ (-(1 / P.p))) (Set.Icc a b) := by
  have hp2 : 0 ≤ P.p / 2 := le_of_lt (half_pos P.hp)
  have hbase : Continuous fun t : ℝ ↦ P.γ ^ P.p + t ^ (P.p / 2) :=
    continuous_const.add (Real.continuous_rpow_const hp2)
  have hγp : 0 < P.γ ^ P.p := rpow_pos_of_pos P.hγ P.p
  intro t ht
  have hpos : 0 < P.γ ^ P.p + t ^ (P.p / 2) :=
    add_pos_of_pos_of_nonneg hγp (rpow_nonneg (le_trans ha ht.1) _)
  exact (hbase.continuousAt.rpow_const (Or.inl (ne_of_gt hpos))).continuousWithinAt

/-- Nonnegativity of the complementary energy density `W*(m, n)`. -/
theorem complementaryEnergy_nonneg (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    0 ≤ complementaryEnergy P m n := by
  rw [complementaryEnergy_def]
  refine mul_nonneg (by norm_num) ?_
  exact intervalIntegral.integral_nonneg (stressQuadForm_nonneg P m n) fun t ht ↦
    le_of_lt (complementaryIntegrand_pos P ht.1)

/-- Positive definiteness of `W*(m, n)`: `W*(m, n) = 0 ↔ m = 0 ∧ n = 0`. -/
theorem complementaryEnergy_eq_zero_iff (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    complementaryEnergy P m n = 0 ↔ m = 0 ∧ n = 0 := by
  constructor
  · intro hW
    suffices hq : stressQuadForm P m n = 0 from (stressQuadForm_eq_zero_iff P m n).mp hq
    rcases eq_or_lt_of_le (stressQuadForm_nonneg P m n) with hq0 | hq_pos
    · exact hq0.symm
    · exfalso
      have hint_pos :
          0 < ∫ t in (0 : ℝ)..(stressQuadForm P m n),
            (P.γ ^ P.p + t ^ (P.p / 2)) ^ (-(1 / P.p)) :=
        intervalIntegral.integral_pos hq_pos (complementaryIntegrand_continuousOn P le_rfl)
          (fun t ht ↦ le_of_lt (complementaryIntegrand_pos P (le_of_lt ht.1)))
          ⟨0, Set.left_mem_Icc.mpr (le_of_lt hq_pos), complementaryIntegrand_pos P le_rfl⟩
      rw [complementaryEnergy_def] at hW
      linarith
  · rintro ⟨rfl, rfl⟩
    exact complementaryEnergy_zero P

private theorem storedIntegrand_pos (P : RodMaterialConstants) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    0 < (1 - t ^ (P.p / 2)) ^ (-(1 / P.p)) := by
  have hlt : t ^ (P.p / 2) < (1 : ℝ) ^ (P.p / 2) := rpow_lt_rpow ht0 ht1 (half_pos P.hp)
  rw [one_rpow] at hlt
  exact rpow_pos_of_pos (by linarith) _

private theorem storedIntegrand_continuousOn (P : RodMaterialConstants) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b < 1) :
    ContinuousOn (fun t : ℝ ↦ (1 - t ^ (P.p / 2)) ^ (-(1 / P.p))) (Set.Icc a b) := by
  have hp2_pos : 0 < P.p / 2 := half_pos P.hp
  have hbase : Continuous fun t : ℝ ↦ 1 - t ^ (P.p / 2) :=
    continuous_const.sub (Real.continuous_rpow_const (le_of_lt hp2_pos))
  intro t ht
  have hlt : t ^ (P.p / 2) < (1 : ℝ) ^ (P.p / 2) :=
    rpow_lt_rpow (le_trans ha ht.1) (lt_of_le_of_lt ht.2 hb) hp2_pos
  rw [one_rpow] at hlt
  exact (hbase.continuousAt.rpow_const (Or.inl (ne_of_gt (by linarith)))).continuousWithinAt

private theorem storedPotential_lt_of_lt (P : RodMaterialConstants) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    (P.γ / 2) * ∫ t in (0 : ℝ)..a, (1 - t ^ (P.p / 2)) ^ (-(1 / P.p)) <
      (P.γ / 2) * ∫ t in (0 : ℝ)..b, (1 - t ^ (P.p / 2)) ^ (-(1 / P.p)) := by
  let f : ℝ → ℝ := fun t ↦ (1 - t ^ (P.p / 2)) ^ (-(1 / P.p))
  have h0b : ContinuousOn f (Set.Icc 0 b) := storedIntegrand_continuousOn P le_rfl hb
  have hint_0a : IntervalIntegrable f MeasureTheory.volume 0 a := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ha]
    exact h0b.mono (Set.Icc_subset_Icc_right (le_of_lt hab))
  have hint_ab : IntervalIntegrable f MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (le_of_lt hab)]
    exact h0b.mono (Set.Icc_subset_Icc_left ha)
  have hpos_ab : 0 < ∫ t in a..b, f t :=
    intervalIntegral.integral_pos hab (storedIntegrand_continuousOn P ha hb)
      (fun t ht ↦ le_of_lt (storedIntegrand_pos P (le_trans ha (le_of_lt ht.1))
        (lt_of_le_of_lt ht.2 hb)))
      ⟨a, Set.left_mem_Icc.mpr (le_of_lt hab), storedIntegrand_pos P ha (lt_trans hab hb)⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_0a hint_ab
  refine mul_lt_mul_of_pos_left ?_ (half_pos P.hγ)
  linarith

/-- Strict monotonicity of the scalar hyperelastic stored potential on `[0, 1)`. -/
theorem storedPotential_strictMonoOn (P : RodMaterialConstants) :
    StrictMonoOn
      (fun x : ℝ ↦ (P.γ / 2) * ∫ t in (0 : ℝ)..x, (1 - t ^ (P.p / 2)) ^ (-(1 / P.p)))
      (Set.Ico 0 1) :=
  fun _ ha _ hb hab ↦ storedPotential_lt_of_lt P ha.1 hab hb.2

/-- Nonnegativity of `W(u, v)` on the admissible strain domain `{Q(u, v) < 1}`. -/
theorem storedEnergy_nonneg (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) :
    0 ≤ storedEnergy P u v := by
  rw [storedEnergy_def]
  refine mul_nonneg (le_of_lt (half_pos P.hγ)) ?_
  exact intervalIntegral.integral_nonneg (strainQuadForm_nonneg P u v) fun t ht ↦
    le_of_lt (storedIntegrand_pos P ht.1 (lt_of_le_of_lt ht.2 hq))

/-- Positive definiteness of `W(u, v)` on `{Q(u, v) < 1}`:
`W(u, v) = 0 ↔ u = 0 ∧ v = ![0, 0, 1]`. -/
theorem storedEnergy_eq_zero_iff (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) :
    storedEnergy P u v = 0 ↔ u = 0 ∧ v = ![0, 0, 1] := by
  constructor
  · intro hW
    suffices hq0 : strainQuadForm P u v = 0 from (strainQuadForm_eq_zero_iff P u v).mp hq0
    rcases eq_or_lt_of_le (strainQuadForm_nonneg P u v) with hq0 | hq_pos
    · exact hq0.symm
    · exfalso
      have hpos := storedPotential_lt_of_lt P le_rfl hq_pos hq
      rw [intervalIntegral.integral_same, mul_zero, ← storedEnergy_def] at hpos
      linarith
  · rintro ⟨rfl, rfl⟩
    exact storedEnergy_zero_unit P

/-! ## Coordinate Partial Derivatives of `W*` and `W` -/

private theorem hasDerivAt_complementaryPotential (P : RodMaterialConstants) {b : ℝ}
    (hb : 0 ≤ b) :
    HasDerivAt
      (fun x : ℝ ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..x, (P.γ ^ P.p + t ^ (P.p / 2)) ^ (-(1 / P.p)))
      ((1 / 2 : ℝ) * (P.γ ^ P.p + b ^ (P.p / 2)) ^ (-(1 / P.p))) b := by
  have hp2 : 0 ≤ P.p / 2 := le_of_lt (half_pos P.hp)
  have hγp : 0 < P.γ ^ P.p := rpow_pos_of_pos P.hγ P.p
  have hbase_cont : Continuous fun t : ℝ ↦ P.γ ^ P.p + t ^ (P.p / 2) :=
    continuous_const.add (Real.continuous_rpow_const hp2)
  have hpos_of_nonneg : ∀ {t : ℝ}, 0 ≤ t → 0 < P.γ ^ P.p + t ^ (P.p / 2) := fun ht ↦
    add_pos_of_pos_of_nonneg hγp (rpow_nonneg ht _)
  have hint_contOn :
      ContinuousOn (fun t : ℝ ↦ (P.γ ^ P.p + t ^ (P.p / 2)) ^ (-(1 / P.p))) (Set.uIcc 0 b) := by
    rw [Set.uIcc_of_le hb]
    exact complementaryIntegrand_continuousOn P le_rfl
  have hcontAt : ContinuousAt (fun t : ℝ ↦ (P.γ ^ P.p + t ^ (P.p / 2)) ^ (-(1 / P.p))) b :=
    hbase_cont.continuousAt.rpow_const (Or.inl (ne_of_gt (hpos_of_nonneg hb)))
  have hmeas :
      StronglyMeasurableAtFilter
        (fun t : ℝ ↦ (P.γ ^ P.p + t ^ (P.p / 2)) ^ (-(1 / P.p))) (nhds b) :=
    ContinuousAt.stronglyMeasurableAtFilter (isOpen_lt continuous_const hbase_cont)
      (fun _ ht ↦ hbase_cont.continuousAt.rpow_const (Or.inl (ne_of_gt ht))) b (hpos_of_nonneg hb)
  have hftc :=
    intervalIntegral.integral_hasStrictDerivAt_right hint_contOn.intervalIntegrable hmeas hcontAt
  exact hftc.hasDerivAt.const_mul (1 / 2 : ℝ)

private theorem hasDerivAt_storedPotential (P : RodMaterialConstants) {b : ℝ} (hb0 : 0 ≤ b)
    (hb1 : b < 1) :
    HasDerivAt
      (fun x : ℝ ↦ (P.γ / 2) * ∫ t in (0 : ℝ)..x, (1 - t ^ (P.p / 2)) ^ (-(1 / P.p)))
      ((P.γ / 2) * (1 - b ^ (P.p / 2)) ^ (-(1 / P.p))) b := by
  have hp2_pos : 0 < P.p / 2 := half_pos P.hp
  have hbase_cont : Continuous fun t : ℝ ↦ 1 - t ^ (P.p / 2) :=
    continuous_const.sub (Real.continuous_rpow_const (le_of_lt hp2_pos))
  have hpos_of_lt : ∀ {t : ℝ}, 0 ≤ t → t < 1 → 0 < 1 - t ^ (P.p / 2) := by
    intro t ht0 ht1
    have hlt : t ^ (P.p / 2) < (1 : ℝ) ^ (P.p / 2) := rpow_lt_rpow ht0 ht1 hp2_pos
    rw [one_rpow] at hlt
    linarith
  have hint_contOn :
      ContinuousOn (fun t : ℝ ↦ (1 - t ^ (P.p / 2)) ^ (-(1 / P.p))) (Set.uIcc 0 b) := by
    rw [Set.uIcc_of_le hb0]
    exact storedIntegrand_continuousOn P le_rfl hb1
  have hcontAt : ContinuousAt (fun t : ℝ ↦ (1 - t ^ (P.p / 2)) ^ (-(1 / P.p))) b :=
    hbase_cont.continuousAt.rpow_const (Or.inl (ne_of_gt (hpos_of_lt hb0 hb1)))
  have hmeas :
      StronglyMeasurableAtFilter
        (fun t : ℝ ↦ (1 - t ^ (P.p / 2)) ^ (-(1 / P.p))) (nhds b) :=
    ContinuousAt.stronglyMeasurableAtFilter (isOpen_lt continuous_const hbase_cont)
      (fun _ ht ↦ hbase_cont.continuousAt.rpow_const (Or.inl (ne_of_gt ht))) b
      (hpos_of_lt hb0 hb1)
  have hftc :=
    intervalIntegral.integral_hasStrictDerivAt_right hint_contOn.intervalIntegrable hmeas hcontAt
  exact hftc.hasDerivAt.const_mul (P.γ / 2)

private theorem hasDerivAt_quad (a b c x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * s ^ 2 + b * s + c) (2 * a * x + b) x :=
  ((((hasDerivAt_pow 2 x).const_mul a).add ((hasDerivAt_id x).const_mul b)).add_const
    c).congr_deriv (by ring)

private theorem hasDerivAt_stressQuadForm_m (P : RodMaterialConstants) (m n : Fin 3 → ℝ)
    (k : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ stressQuadForm P (Function.update m k s) n)
      (match k with
       | 0 => 2 * ((1 / P.α ^ 2) * m 0)
       | 1 => 2 * ((1 / P.α ^ 2) * m 1)
       | 2 => 2 * ((1 / P.det23) * (P.η ^ 2 * m 2 - P.ι * n 2))) (m k) := by
  fin_cases k
  · refine (hasDerivAt_quad (1 / P.α ^ 2) 0
      ((1 / P.α ^ 2) * m 1 ^ 2 + (1 / P.ζ ^ 2) * (n 0 ^ 2 + n 1 ^ 2) +
        (P.η ^ 2 / P.det23) * m 2 ^ 2 + (P.β ^ 2 / P.det23) * n 2 ^ 2 -
        (2 * P.ι / P.det23) * m 2 * n 2) (m 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by rw [stressQuadForm_def]; simp [Function.update]; ring)
      |>.congr_deriv (by ring)
  · refine (hasDerivAt_quad (1 / P.α ^ 2) 0
      ((1 / P.α ^ 2) * m 0 ^ 2 + (1 / P.ζ ^ 2) * (n 0 ^ 2 + n 1 ^ 2) +
        (P.η ^ 2 / P.det23) * m 2 ^ 2 + (P.β ^ 2 / P.det23) * n 2 ^ 2 -
        (2 * P.ι / P.det23) * m 2 * n 2) (m 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by rw [stressQuadForm_def]; simp [Function.update]; ring)
      |>.congr_deriv (by ring)
  · refine (hasDerivAt_quad (P.η ^ 2 / P.det23) (-(2 * P.ι / P.det23) * n 2)
      ((1 / P.α ^ 2) * (m 0 ^ 2 + m 1 ^ 2) + (1 / P.ζ ^ 2) * (n 0 ^ 2 + n 1 ^ 2) +
        (P.β ^ 2 / P.det23) * n 2 ^ 2) (m 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by rw [stressQuadForm_def]; simp [Function.update]; ring)
      |>.congr_deriv (by dsimp; ring)

private theorem hasDerivAt_stressQuadForm_n (P : RodMaterialConstants) (m n : Fin 3 → ℝ)
    (k : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ stressQuadForm P m (Function.update n k s))
      (match k with
       | 0 => 2 * ((1 / P.ζ ^ 2) * n 0)
       | 1 => 2 * ((1 / P.ζ ^ 2) * n 1)
       | 2 => 2 * ((1 / P.det23) * (-P.ι * m 2 + P.β ^ 2 * n 2))) (n k) := by
  fin_cases k
  · refine (hasDerivAt_quad (1 / P.ζ ^ 2) 0
      ((1 / P.α ^ 2) * (m 0 ^ 2 + m 1 ^ 2) + (1 / P.ζ ^ 2) * n 1 ^ 2 +
        (P.η ^ 2 / P.det23) * m 2 ^ 2 + (P.β ^ 2 / P.det23) * n 2 ^ 2 -
        (2 * P.ι / P.det23) * m 2 * n 2) (n 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by rw [stressQuadForm_def]; simp [Function.update]; ring)
      |>.congr_deriv (by ring)
  · refine (hasDerivAt_quad (1 / P.ζ ^ 2) 0
      ((1 / P.α ^ 2) * (m 0 ^ 2 + m 1 ^ 2) + (1 / P.ζ ^ 2) * n 0 ^ 2 +
        (P.η ^ 2 / P.det23) * m 2 ^ 2 + (P.β ^ 2 / P.det23) * n 2 ^ 2 -
        (2 * P.ι / P.det23) * m 2 * n 2) (n 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by rw [stressQuadForm_def]; simp [Function.update]; ring)
      |>.congr_deriv (by ring)
  · refine (hasDerivAt_quad (P.β ^ 2 / P.det23) (-(2 * P.ι / P.det23) * m 2)
      ((1 / P.α ^ 2) * (m 0 ^ 2 + m 1 ^ 2) + (1 / P.ζ ^ 2) * (n 0 ^ 2 + n 1 ^ 2) +
        (P.η ^ 2 / P.det23) * m 2 ^ 2) (n 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by rw [stressQuadForm_def]; simp [Function.update]; ring)
      |>.congr_deriv (by dsimp; ring)

private theorem hasDerivAt_strainQuadForm_u (P : RodMaterialConstants) (u v : Fin 3 → ℝ)
    (k : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ strainQuadForm P (Function.update u k s) v)
      (match k with
       | 0 => 2 * (P.α ^ 2 * u 0)
       | 1 => 2 * (P.α ^ 2 * u 1)
       | 2 => 2 * (P.β ^ 2 * u 2 + P.ι * (v 2 - 1))) (u k) := by
  fin_cases k
  · refine (hasDerivAt_quad (P.α ^ 2) 0
      (P.α ^ 2 * u 1 ^ 2 + P.β ^ 2 * u 2 ^ 2 + P.ζ ^ 2 * (v 0 ^ 2 + v 1 ^ 2) +
        P.η ^ 2 * (v 2 - 1) ^ 2 + 2 * P.ι * u 2 * (v 2 - 1)) (u 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by rw [strainQuadForm_def]; simp [Function.update]; ring)
      |>.congr_deriv (by ring)
  · refine (hasDerivAt_quad (P.α ^ 2) 0
      (P.α ^ 2 * u 0 ^ 2 + P.β ^ 2 * u 2 ^ 2 + P.ζ ^ 2 * (v 0 ^ 2 + v 1 ^ 2) +
        P.η ^ 2 * (v 2 - 1) ^ 2 + 2 * P.ι * u 2 * (v 2 - 1)) (u 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by rw [strainQuadForm_def]; simp [Function.update]; ring)
      |>.congr_deriv (by ring)
  · refine (hasDerivAt_quad (P.β ^ 2) (2 * P.ι * (v 2 - 1))
      (P.α ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + P.ζ ^ 2 * (v 0 ^ 2 + v 1 ^ 2) +
        P.η ^ 2 * (v 2 - 1) ^ 2) (u 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by rw [strainQuadForm_def]; simp [Function.update]; ring)
      |>.congr_deriv (by dsimp; ring)

private theorem hasDerivAt_strainQuadForm_v (P : RodMaterialConstants) (u v : Fin 3 → ℝ)
    (k : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ strainQuadForm P u (Function.update v k s))
      (match k with
       | 0 => 2 * (P.ζ ^ 2 * v 0)
       | 1 => 2 * (P.ζ ^ 2 * v 1)
       | 2 => 2 * (P.ι * u 2 + P.η ^ 2 * (v 2 - 1))) (v k) := by
  fin_cases k
  · refine (hasDerivAt_quad (P.ζ ^ 2) 0
      (P.α ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + P.β ^ 2 * u 2 ^ 2 + P.ζ ^ 2 * v 1 ^ 2 +
        P.η ^ 2 * (v 2 - 1) ^ 2 + 2 * P.ι * u 2 * (v 2 - 1)) (v 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by rw [strainQuadForm_def]; simp [Function.update]; ring)
      |>.congr_deriv (by ring)
  · refine (hasDerivAt_quad (P.ζ ^ 2) 0
      (P.α ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + P.β ^ 2 * u 2 ^ 2 + P.ζ ^ 2 * v 0 ^ 2 +
        P.η ^ 2 * (v 2 - 1) ^ 2 + 2 * P.ι * u 2 * (v 2 - 1)) (v 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by rw [strainQuadForm_def]; simp [Function.update]; ring)
      |>.congr_deriv (by ring)
  · refine (hasDerivAt_quad (P.η ^ 2) (2 * P.ι * u 2 - 2 * P.η ^ 2)
      (P.α ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + P.β ^ 2 * u 2 ^ 2 +
        P.ζ ^ 2 * (v 0 ^ 2 + v 1 ^ 2) + P.η ^ 2 - 2 * P.ι * u 2) (v 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by rw [strainQuadForm_def]; simp [Function.update]; ring)
      |>.congr_deriv (by dsimp; ring)

/-- Coordinate partial derivatives of the complementary energy `W*(m, n)` with respect to `m_k`
recover `u_k(m, n)`. -/
theorem hasDerivAt_complementaryEnergy_m (P : RodMaterialConstants) (m n : Fin 3 → ℝ)
    (k : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ complementaryEnergy P (Function.update m k s) n)
      (strainFromStressU P m n k) (m k) := by
  have hout := hasDerivAt_complementaryPotential P (stressQuadForm_nonneg P m n)
  have hout' :
      HasDerivAt
        (fun x : ℝ ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..x, (P.γ ^ P.p + t ^ (P.p / 2)) ^ (-(1 / P.p)))
        ((1 / 2 : ℝ) * (P.γ ^ P.p + (stressQuadForm P m n) ^ (P.p / 2)) ^ (-(1 / P.p)))
        (stressQuadForm P (Function.update m k (m k)) n) := by
    rwa [Function.update_eq_self]
  refine (hout'.comp (m k) (hasDerivAt_stressQuadForm_m P m n k)).congr_deriv ?_
  fin_cases k <;> simp [complianceFactor_def] <;> ring

/-- Coordinate partial derivatives of the complementary energy `W*(m, n)` with respect to `n_k`
recover `v_k(m, n) - [0, 0, 1]_k`. -/
theorem hasDerivAt_complementaryEnergy_n (P : RodMaterialConstants) (m n : Fin 3 → ℝ)
    (k : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ complementaryEnergy P m (Function.update n k s))
      (strainFromStressV P m n k - (![0, 0, 1] : Fin 3 → ℝ) k) (n k) := by
  have hout := hasDerivAt_complementaryPotential P (stressQuadForm_nonneg P m n)
  have hout' :
      HasDerivAt
        (fun x : ℝ ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..x, (P.γ ^ P.p + t ^ (P.p / 2)) ^ (-(1 / P.p)))
        ((1 / 2 : ℝ) * (P.γ ^ P.p + (stressQuadForm P m n) ^ (P.p / 2)) ^ (-(1 / P.p)))
        (stressQuadForm P m (Function.update n k (n k))) := by
    rwa [Function.update_eq_self]
  refine (hout'.comp (n k) (hasDerivAt_stressQuadForm_n P m n k)).congr_deriv ?_
  fin_cases k <;> simp [complianceFactor_def] <;> ring

/-- Coordinate partial derivatives of the stored energy `W(u, v)` with respect to `u_k` recover
`m_k(u, v)` on `{Q(u, v) < 1}`. -/
theorem hasDerivAt_storedEnergy_u (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) (k : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ storedEnergy P (Function.update u k s) v)
      (stressFromStrainM P u v k) (u k) := by
  have hout := hasDerivAt_storedPotential P (strainQuadForm_nonneg P u v) hq
  have hout' :
      HasDerivAt
        (fun x : ℝ ↦ (P.γ / 2) * ∫ t in (0 : ℝ)..x, (1 - t ^ (P.p / 2)) ^ (-(1 / P.p)))
        ((P.γ / 2) * (1 - (strainQuadForm P u v) ^ (P.p / 2)) ^ (-(1 / P.p)))
        (strainQuadForm P (Function.update u k (u k)) v) := by
    rwa [Function.update_eq_self]
  refine (hout'.comp (u k) (hasDerivAt_strainQuadForm_u P u v k)).congr_deriv ?_
  fin_cases k <;> simp [stiffnessFactor_def] <;> ring

/-- Coordinate partial derivatives of the stored energy `W(u, v)` with respect to `v_k` recover
`n_k(u, v)` on `{Q(u, v) < 1}`. -/
theorem hasDerivAt_storedEnergy_v (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) (k : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ storedEnergy P u (Function.update v k s))
      (stressFromStrainN P u v k) (v k) := by
  have hout := hasDerivAt_storedPotential P (strainQuadForm_nonneg P u v) hq
  have hout' :
      HasDerivAt
        (fun x : ℝ ↦ (P.γ / 2) * ∫ t in (0 : ℝ)..x, (1 - t ^ (P.p / 2)) ^ (-(1 / P.p)))
        ((P.γ / 2) * (1 - (strainQuadForm P u v) ^ (P.p / 2)) ^ (-(1 / P.p)))
        (strainQuadForm P u (Function.update v k (v k))) := by
    rwa [Function.update_eq_self]
  refine (hout'.comp (v k) (hasDerivAt_strainQuadForm_v P u v k)).congr_deriv ?_
  fin_cases k <;> simp [stiffnessFactor_def] <;> ring

/-! ## Small-Strain Moduli and Leading-Order Stress-Strain Relations -/

/-- Leading-order small-strain contact couple `m` in `u` and `v - [0, 0, 1]`. -/
def linearizedCoupleM (P : RodMaterialConstants) (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![P.γ * P.α ^ 2 * u 0, P.γ * P.α ^ 2 * u 1, P.γ * P.β ^ 2 * u 2 + P.γ * P.ι * (v 2 - 1)]

/-- Definitional formula for `linearizedCoupleM`. -/
theorem linearizedCoupleM_def (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    linearizedCoupleM P u v =
      ![P.γ * P.α ^ 2 * u 0, P.γ * P.α ^ 2 * u 1,
        P.γ * P.β ^ 2 * u 2 + P.γ * P.ι * (v 2 - 1)] := by
  rfl

@[simp]
theorem linearizedCoupleM_zero (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    linearizedCoupleM P u v 0 = P.γ * P.α ^ 2 * u 0 := by rfl

@[simp]
theorem linearizedCoupleM_one (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    linearizedCoupleM P u v 1 = P.γ * P.α ^ 2 * u 1 := by rfl

@[simp]
theorem linearizedCoupleM_two (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    linearizedCoupleM P u v 2 = P.γ * P.β ^ 2 * u 2 + P.γ * P.ι * (v 2 - 1) := by rfl

/-- Leading-order small-strain contact force `n` in `u` and `v - [0, 0, 1]`. -/
def linearizedForceN (P : RodMaterialConstants) (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![P.γ * P.ζ ^ 2 * v 0, P.γ * P.ζ ^ 2 * v 1, P.γ * P.ι * u 2 + P.γ * P.η ^ 2 * (v 2 - 1)]

/-- Definitional formula for `linearizedForceN`. -/
theorem linearizedForceN_def (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    linearizedForceN P u v =
      ![P.γ * P.ζ ^ 2 * v 0, P.γ * P.ζ ^ 2 * v 1,
        P.γ * P.ι * u 2 + P.γ * P.η ^ 2 * (v 2 - 1)] := by
  rfl

@[simp]
theorem linearizedForceN_zero (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    linearizedForceN P u v 0 = P.γ * P.ζ ^ 2 * v 0 := by rfl

@[simp]
theorem linearizedForceN_one (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    linearizedForceN P u v 1 = P.γ * P.ζ ^ 2 * v 1 := by rfl

@[simp]
theorem linearizedForceN_two (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    linearizedForceN P u v 2 = P.γ * P.ι * u 2 + P.γ * P.η ^ 2 * (v 2 - 1) := by rfl

private theorem hasDerivAt_mul_id_const_zero {f : ℝ → ℝ} (hf : ContinuousAt f 0) (c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f t * (t * c)) (f 0 * c) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim : Filter.Tendsto (fun t : ℝ ↦ f t * c) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (f 0 * c)) :=
    (hf.tendsto.mono_left nhdsWithin_le_nhds).mul_const c
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  simp only [zero_add, smul_eq_mul]
  field_simp
  ring

private theorem continuousAt_stiffnessFactor_ray_zero (P : RodMaterialConstants)
    (u dv : Fin 3 → ℝ) :
    ContinuousAt (fun t : ℝ ↦ stiffnessFactor P (t • u) (![0, 0, 1] + t • dv)) 0 := by
  have hq_cont : Continuous fun t : ℝ ↦ strainQuadForm P (t • u) (![0, 0, 1] + t • dv) := by
    have hq_eq :
        (fun t : ℝ ↦ strainQuadForm P (t • u) (![0, 0, 1] + t • dv)) =
          fun t : ℝ ↦
            (P.α ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + P.β ^ 2 * u 2 ^ 2 +
              P.ζ ^ 2 * (dv 0 ^ 2 + dv 1 ^ 2) + P.η ^ 2 * dv 2 ^ 2 +
              2 * P.ι * u 2 * dv 2) * t ^ 2 := by
      ext t; rw [strainQuadForm_def]; simp; ring
    rw [hq_eq]
    exact continuous_const.mul (continuous_pow 2)
  have hq0 : strainQuadForm P ((0 : ℝ) • u) (![0, 0, 1] + (0 : ℝ) • dv) = 0 := by
    simp
  have hp2 : 0 ≤ P.p / 2 := le_of_lt (half_pos P.hp)
  have hbase :
      Continuous fun t : ℝ ↦
        1 - (strainQuadForm P (t • u) (![0, 0, 1] + t • dv)) ^ (P.p / 2) :=
    continuous_const.sub ((Real.continuous_rpow_const hp2).comp hq_cont)
  have hbase0 :
      1 - (strainQuadForm P ((0 : ℝ) • u) (![0, 0, 1] + (0 : ℝ) • dv)) ^ (P.p / 2) = 1 := by
    rw [hq0, zero_rpow (ne_of_gt (half_pos P.hp)), sub_zero]
  have hrpow :
      ContinuousAt
        (fun t : ℝ ↦
          (1 - (strainQuadForm P (t • u) (![0, 0, 1] + t • dv)) ^ (P.p / 2)) ^ (-(1 / P.p))) 0 :=
    hbase.continuousAt.rpow_const (Or.inl (by rw [hbase0]; exact one_ne_zero))
  have hfn :
      (fun t : ℝ ↦ stiffnessFactor P (t • u) (![0, 0, 1] + t • dv)) =
        fun t : ℝ ↦
          P.γ *
            (1 - (strainQuadForm P (t • u) (![0, 0, 1] + t • dv)) ^ (P.p / 2)) ^ (-(1 / P.p)) := by
    ext t; exact stiffnessFactor_def P _ _
  rw [hfn]
  exact continuousAt_const.mul hrpow

private theorem stiffnessFactor_ray_zero (P : RodMaterialConstants) (u dv : Fin 3 → ℝ) :
    stiffnessFactor P ((0 : ℝ) • u) (![0, 0, 1] + (0 : ℝ) • dv) = P.γ := by
  rw [stiffnessFactor_def]
  simp [zero_rpow (ne_of_gt (half_pos P.hp))]

/-- Leading-order directional derivative of `stressFromStrainM` along `(t • u, [0, 0, 1] + t • dv)`
at `t = 0` for all `p > 0`. -/
theorem hasDerivAt_stressFromStrainM_zero (P : RodMaterialConstants) (u dv : Fin 3 → ℝ)
    (k : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ stressFromStrainM P (t • u) (![0, 0, 1] + t • dv) k)
      (linearizedCoupleM P u (![0, 0, 1] + dv) k) 0 := by
  let f : ℝ → ℝ := fun t ↦ stiffnessFactor P (t • u) (![0, 0, 1] + t • dv)
  have hf : ContinuousAt f 0 := continuousAt_stiffnessFactor_ray_zero P u dv
  have hf0 : f 0 = P.γ := stiffnessFactor_ray_zero P u dv
  match k with
  | 0 =>
    refine (hasDerivAt_mul_id_const_zero hf (P.α ^ 2 * u 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · rw [stressFromStrainM_zero]
      simp only [Pi.smul_apply, smul_eq_mul]
      change f t * P.α ^ 2 * (t * u 0) = f t * (t * (P.α ^ 2 * u 0)); ring
    · rw [linearizedCoupleM_zero, hf0]; ring
  | 1 =>
    refine (hasDerivAt_mul_id_const_zero hf (P.α ^ 2 * u 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · rw [stressFromStrainM_one]
      simp only [Pi.smul_apply, smul_eq_mul]
      change f t * P.α ^ 2 * (t * u 1) = f t * (t * (P.α ^ 2 * u 1)); ring
    · rw [linearizedCoupleM_one, hf0]; ring
  | 2 =>
    refine (hasDerivAt_mul_id_const_zero hf (P.β ^ 2 * u 2 + P.ι * dv 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · rw [stressFromStrainM_two]
      have hv2 : ((![0, 0, 1] : Fin 3 → ℝ) + t • dv) 2 = 1 + t * dv 2 := by simp
      have hu2 : (t • u) 2 = t * u 2 := by simp
      rw [hv2, hu2]
      change f t * (P.β ^ 2 * (t * u 2) + P.ι * (1 + t * dv 2 - 1)) =
        f t * (t * (P.β ^ 2 * u 2 + P.ι * dv 2))
      ring
    · rw [linearizedCoupleM_two, hf0]
      have hv2 : ((![0, 0, 1] : Fin 3 → ℝ) + dv) 2 = 1 + dv 2 := by simp
      rw [hv2]; ring

/-- Leading-order directional derivative of `stressFromStrainN` along `(t • u, [0, 0, 1] + t • dv)`
at `t = 0` for all `p > 0`. -/
theorem hasDerivAt_stressFromStrainN_zero (P : RodMaterialConstants) (u dv : Fin 3 → ℝ)
    (k : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ stressFromStrainN P (t • u) (![0, 0, 1] + t • dv) k)
      (linearizedForceN P u (![0, 0, 1] + dv) k) 0 := by
  let f : ℝ → ℝ := fun t ↦ stiffnessFactor P (t • u) (![0, 0, 1] + t • dv)
  have hf : ContinuousAt f 0 := continuousAt_stiffnessFactor_ray_zero P u dv
  have hf0 : f 0 = P.γ := stiffnessFactor_ray_zero P u dv
  match k with
  | 0 =>
    refine (hasDerivAt_mul_id_const_zero hf (P.ζ ^ 2 * dv 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · rw [stressFromStrainN_zero]
      have hv0 : ((![0, 0, 1] : Fin 3 → ℝ) + t • dv) 0 = t * dv 0 := by simp
      rw [hv0]
      change f t * P.ζ ^ 2 * (t * dv 0) = f t * (t * (P.ζ ^ 2 * dv 0)); ring
    · rw [linearizedForceN_zero, hf0]
      have hv0 : ((![0, 0, 1] : Fin 3 → ℝ) + dv) 0 = dv 0 := by simp
      rw [hv0]; ring
  | 1 =>
    refine (hasDerivAt_mul_id_const_zero hf (P.ζ ^ 2 * dv 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · rw [stressFromStrainN_one]
      have hv1 : ((![0, 0, 1] : Fin 3 → ℝ) + t • dv) 1 = t * dv 1 := by simp
      rw [hv1]
      change f t * P.ζ ^ 2 * (t * dv 1) = f t * (t * (P.ζ ^ 2 * dv 1)); ring
    · rw [linearizedForceN_one, hf0]
      have hv1 : ((![0, 0, 1] : Fin 3 → ℝ) + dv) 1 = dv 1 := by simp
      rw [hv1]; ring
  | 2 =>
    refine (hasDerivAt_mul_id_const_zero hf (P.ι * u 2 + P.η ^ 2 * dv 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · rw [stressFromStrainN_two]
      have hv2 : ((![0, 0, 1] : Fin 3 → ℝ) + t • dv) 2 = 1 + t * dv 2 := by simp
      have hu2 : (t • u) 2 = t * u 2 := by simp
      rw [hv2, hu2]
      change f t * (P.ι * (t * u 2) + P.η ^ 2 * (1 + t * dv 2 - 1)) =
        f t * (t * (P.ι * u 2 + P.η ^ 2 * dv 2))
      ring
    · rw [linearizedForceN_two, hf0]
      have hv2 : ((![0, 0, 1] : Fin 3 → ℝ) + dv) 2 = 1 + dv 2 := by simp
      rw [hv2]; ring

/-- Counterexample showing that if `Q*` uses `(1 / ζ ^ 2) * (v₁ ^ 2 + v₂ ^ 2)` in place of
`(1 / ζ ^ 2) * (n₁ ^ 2 + n₂ ^ 2)`, the partial derivative of the complementary energy with respect
to `n 0` at `m = 0, n = ![1, 0, 0]` vanishes instead of recovering `strainFromStressV P m n 0`. -/
theorem exists_printed_stressQuadForm_complementaryEnergy_counterexample :
    ∃ (P : RodMaterialConstants) (m n : Fin 3 → ℝ),
      ∀ v : Fin 3 → ℝ,
        let qPrinted : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun m' n' ↦
          (1 / P.α ^ 2) * (m' 0 ^ 2 + m' 1 ^ 2) + (1 / P.ζ ^ 2) * (v 0 ^ 2 + v 1 ^ 2) +
            (P.η ^ 2 / P.det23) * m' 2 ^ 2 + (P.β ^ 2 / P.det23) * n' 2 ^ 2 -
            (2 * P.ι / P.det23) * m' 2 * n' 2
        HasDerivAt
          (fun s : ℝ ↦
            (1 / 2 : ℝ) *
              ∫ t in (0 : ℝ)..(qPrinted m (Function.update n 0 s)),
                (P.γ ^ P.p + t ^ (P.p / 2)) ^ (-(1 / P.p)))
          0 (n 0) ∧
        (0 : ℝ) ≠ strainFromStressV P m n 0 := by
  let P : RodMaterialConstants :=
    { p := 2, α := 1, β := 1, γ := 1, ζ := 1, η := 2, ι := 0
      hp := by norm_num, hα := by norm_num, hβ := by norm_num
      hγ := by norm_num, hζ := by norm_num, hη := by norm_num, hΔ := by norm_num }
  refine ⟨P, 0, ![1, 0, 0], fun v ↦ ?_⟩
  dsimp only
  refine ⟨?_, ?_⟩
  · have hconst :
        (fun s : ℝ ↦
          (1 / 2 : ℝ) *
            ∫ t in (0 : ℝ)..
              ((1 / P.α ^ 2) * ((0 : Fin 3 → ℝ) 0 ^ 2 + (0 : Fin 3 → ℝ) 1 ^ 2) +
                (1 / P.ζ ^ 2) * (v 0 ^ 2 + v 1 ^ 2) +
                (P.η ^ 2 / P.det23) * (0 : Fin 3 → ℝ) 2 ^ 2 +
                (P.β ^ 2 / P.det23) * Function.update (![1, 0, 0] : Fin 3 → ℝ) 0 s 2 ^ 2 -
                (2 * P.ι / P.det23) * (0 : Fin 3 → ℝ) 2 *
                  Function.update (![1, 0, 0] : Fin 3 → ℝ) 0 s 2),
              (P.γ ^ P.p + t ^ (P.p / 2)) ^ (-(1 / P.p))) =
        fun _ : ℝ ↦
          (1 / 2 : ℝ) *
            ∫ t in (0 : ℝ)..((1 / P.ζ ^ 2) * (v 0 ^ 2 + v 1 ^ 2)),
              (P.γ ^ P.p + t ^ (P.p / 2)) ^ (-(1 / P.p)) := by
      ext s
      congr 2
      simp [Function.update]
    rw [hconst]
    exact hasDerivAt_const _ _
  · have hpos : 0 < strainFromStressV P 0 ![1, 0, 0] 0 := by
      rw [strainFromStressV_zero]
      have hc : 0 < complianceFactor P 0 ![1, 0, 0] := complianceFactor_pos P 0 ![1, 0, 0]
      have hζ : 0 < 1 / P.ζ ^ 2 := div_pos one_pos (sq_pos_of_pos P.hζ)
      simpa using mul_pos hc hζ
    exact ne_of_lt hpos

/-- Counterexample showing that the printed small-strain shear formula `n_μ = γ ζ ^ 2 n_μ` fails
when `γ ζ ^ 2 ≠ 1`, whereas `n_μ = γ ζ ^ 2 v_μ` holds. -/
theorem exists_printed_smallStrain_shear_counterexample :
    ∃ (P : RodMaterialConstants) (dv : Fin 3 → ℝ),
      let n0 := linearizedForceN P 0 (![0, 0, 1] + dv) 0
      HasDerivAt (fun t : ℝ ↦ stressFromStrainN P 0 (![0, 0, 1] + t • dv) 0) n0 0 ∧
        n0 = P.γ * P.ζ ^ 2 * dv 0 ∧
        n0 ≠ P.γ * P.ζ ^ 2 * n0 := by
  let P : RodMaterialConstants :=
    { p := 2, α := 1, β := 1, γ := 2, ζ := 1, η := 2, ι := 0
      hp := by norm_num, hα := by norm_num, hβ := by norm_num
      hγ := by norm_num, hζ := by norm_num, hη := by norm_num, hΔ := by norm_num }
  refine ⟨P, ![1, 0, 0], ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simpa using hasDerivAt_stressFromStrainN_zero P 0 ![1, 0, 0] 0
  · norm_num [P]
  · norm_num [P]

/-! ## One-Dimensional and Three-Dimensional Orientation Preservation -/

/-- Equivalence between `β (β² η² - ι²)⁻¹/² < 1` and `1 + ι² / β² < η²`. -/
theorem extensionalBound_lt_one_iff (P : RodMaterialConstants) :
    P.β * P.det23 ^ (-(1 / 2 : ℝ)) < 1 ↔ 1 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2 := by
  have hβ : 0 < P.β := P.hβ
  have hβ2 : 0 < P.β ^ 2 := sq_pos_of_pos hβ
  have hΔ : 0 < P.det23 := P.det23_pos
  have hb_pos : 0 < P.β * P.det23 ^ (-(1 / 2 : ℝ)) :=
    mul_pos hβ (rpow_pos_of_pos hΔ _)
  have hb_sq : (P.β * P.det23 ^ (-(1 / 2 : ℝ))) ^ 2 = P.β ^ 2 / P.det23 := by
    rw [mul_pow, ← rpow_natCast (P.det23 ^ _), ← rpow_mul (le_of_lt hΔ)]
    have hexp : (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 := by norm_num
    rw [hexp, rpow_neg_one, div_eq_mul_inv]
  have hsq_iff :
      P.β * P.det23 ^ (-(1 / 2 : ℝ)) < 1 ↔ (P.β * P.det23 ^ (-(1 / 2 : ℝ))) ^ 2 < 1 := by
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  rw [hsq_iff, hb_sq, div_lt_one hΔ]
  change P.β ^ 2 < P.β ^ 2 * P.η ^ 2 - P.ι ^ 2 ↔ 1 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2
  rw [show 1 + P.ι ^ 2 / P.β ^ 2 = (P.β ^ 2 + P.ι ^ 2) / P.β ^ 2 by field_simp,
    div_lt_iff₀ hβ2]
  constructor <;> intro h <;> linarith

/-- Under `1 + ι² / β² < η²`, every admissible strain state `Q(u, v) < 1` satisfies `v₃ > 0`. -/
theorem strainQuadForm_lt_one_v2_pos (P : RodMaterialConstants)
    (hη : 1 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) :
    0 < v 2 := by
  have habs := (abs_lt.mp (strainQuadForm_lt_one_v2_sub_one_abs_lt P hq)).1
  have hbd := (extensionalBound_lt_one_iff P).mpr hη
  linarith

/-- Under `1 + ι² / β² < η²`, every strain-limited equilibrium configuration preserves 1D
orientation (`v₃(s) > 0` for all `s ∈ [0, L]`). -/
theorem IsStrainLimitedEquilibrium.isOrientationPreserving {P : RodMaterialConstants}
    {cfg : RodConfiguration} {eq : RodEquilibrium cfg}
    (hconst : IsStrainLimitedEquilibrium P cfg eq)
    (hη : 1 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2) :
    cfg.IsOrientationPreserving := by
  rw [RodConfiguration.isOrientationPreserving_iff]
  intro s hs
  exact strainQuadForm_lt_one_v2_pos P hη (hconst.strainQuadForm_lt_one hs)

/-- Reference cylindrical slender-body domain `{(x¹, x², s) | s ∈ [0, L], (x¹)² + (x²)² ≤ a²}`. -/
def slenderBodyDomain (L a : ℝ) : Set Vec3 :=
  {x | x 2 ∈ Set.Icc 0 L ∧ x 0 ^ 2 + x 1 ^ 2 ≤ a ^ 2}

/-- Definitional formula for `slenderBodyDomain`. -/
theorem slenderBodyDomain_def (L a : ℝ) :
    slenderBodyDomain L a = {x | x 2 ∈ Set.Icc 0 L ∧ x 0 ^ 2 + x 1 ^ 2 ≤ a ^ 2} := by
  rfl

@[simp]
theorem mem_slenderBodyDomain_iff (L a : ℝ) (x : Vec3) :
    x ∈ slenderBodyDomain L a ↔ x 2 ∈ Set.Icc 0 L ∧ x 0 ^ 2 + x 1 ^ 2 ≤ a ^ 2 := by
  rfl

/-- Constrained 3D slender-body deformation `χ(x¹, x², s) = r(s) + x¹ d₁(s) + x² d₂(s)`. -/
noncomputable def slenderDeformation (cfg : RodConfiguration) (x : Vec3) : Vec3 :=
  cfg.r (x 2) + x 0 • cfg.d1 (x 2) + x 1 • cfg.d2 (x 2)

/-- Definitional formula for `slenderDeformation`. -/
theorem slenderDeformation_def (cfg : RodConfiguration) (x : Vec3) :
    slenderDeformation cfg x = cfg.r (x 2) + x 0 • cfg.d1 (x 2) + x 1 • cfg.d2 (x 2) := by
  rfl

@[simp]
theorem slenderDeformation_apply (cfg : RodConfiguration) (x : Vec3) :
    slenderDeformation cfg x = cfg.r (x 2) + x 0 • cfg.d1 (x 2) + x 1 • cfg.d2 (x 2) := by
  rfl

private noncomputable def vec3CoordCLM (i : Fin 3) : Vec3 →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private noncomputable def slenderFDeriv (cfg : RodConfiguration) (x : Vec3) : Vec3 →L[ℝ] Vec3 :=
  (vec3CoordCLM 2).smulRight (deriv cfg.r (x 2)) +
    (x 0 • (vec3CoordCLM 2).smulRight (deriv cfg.d1 (x 2)) +
      (vec3CoordCLM 0).smulRight (cfg.d1 (x 2))) +
    (x 1 • (vec3CoordCLM 2).smulRight (deriv cfg.d2 (x 2)) +
      (vec3CoordCLM 1).smulRight (cfg.d2 (x 2)))

private theorem hasFDerivAt_slenderDeformation (cfg : RodConfiguration) (x : Vec3) :
    HasFDerivAt (slenderDeformation cfg) (slenderFDeriv cfg x) x := by
  have hp : ∀ i : Fin 3, HasFDerivAt (fun y : Vec3 ↦ y i) (vec3CoordCLM i) x := fun i ↦
    (vec3CoordCLM i).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [vec3CoordCLM])
  have hcomp_vec : ∀ {g : ℝ → Vec3}, DifferentiableAt ℝ g (x 2) →
      HasFDerivAt (fun y : Vec3 ↦ g (y 2)) ((vec3CoordCLM 2).smulRight (deriv g (x 2))) x := by
    intro g hg
    refine (hg.hasDerivAt.hasFDerivAt.comp x (hp 2)).congr_fderiv ?_
    ext h i
    simp [vec3CoordCLM]
  have hr := hcomp_vec (cfg.differentiable_r (x 2))
  have hd1 := hcomp_vec (cfg.differentiable_d1 (x 2))
  have hd2 := hcomp_vec (cfg.differentiable_d2 (x 2))
  exact (hr.add ((hp 0).smul hd1)).add ((hp 1).smul hd2)

/-- Global Fréchet differentiability of `slenderDeformation cfg`. -/
theorem differentiable_slenderDeformation (cfg : RodConfiguration) :
    Differentiable ℝ (slenderDeformation cfg) :=
  fun x ↦ (hasFDerivAt_slenderDeformation cfg x).differentiableAt

private theorem det_vec3_rows_eq_inner_cross3 (u v w : Vec3) :
    Matrix.det ![WithLp.ofLp u, WithLp.ofLp v, WithLp.ofLp w] = ⟪w, cross3 u v⟫ := by
  rw [← inner_cross3_eq_det]
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

private theorem inner_cross3_left_eq (a b c : Vec3) :
    ⟪cross3 a b, c⟫ = ⟪a, cross3 b c⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- Three-dimensional Jacobian determinant of `slenderDeformation cfg` for `x 2 ∈ [0, cfg.L]`:
`det ∇χ(x¹, x², s) = v₃(s) - x¹ u₂(s) + x² u₁(s)`. -/
theorem det_fderiv_slenderDeformation (cfg : RodConfiguration) {x : Vec3}
    (hs : x 2 ∈ Set.Icc 0 cfg.L) :
    LinearMap.det ((fderiv ℝ (slenderDeformation cfg) x).toLinearMap) =
      cfg.strainV (x 2) 2 - x 0 * cfg.strainU (x 2) 1 + x 1 * cfg.strainU (x 2) 0 := by
  rw [(hasFDerivAt_slenderDeformation cfg x).fderiv]
  let e : Vec3 ≃ₗ[ℝ] (Fin 3 → ℝ) := (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv
  let f : Vec3 →ₗ[ℝ] Vec3 := (slenderFDeriv cfg x).toLinearMap
  let g : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := (e : Vec3 →ₗ[ℝ] (Fin 3 → ℝ)) ∘ₗ f ∘ₗ
    (e.symm : (Fin 3 → ℝ) →ₗ[ℝ] Vec3)
  let w : Vec3 := deriv cfg.r (x 2) + x 0 • deriv cfg.d1 (x 2) + x 1 • deriv cfg.d2 (x 2)
  have hmat :
      (LinearMap.toMatrix' g)ᵀ =
        ![WithLp.ofLp (cfg.d1 (x 2)), WithLp.ofLp (cfg.d2 (x 2)), WithLp.ofLp w] := by
    ext j i
    rw [Matrix.transpose_apply, LinearMap.toMatrix'_apply]
    match j with
    | 0 => simp [g, e, f, slenderFDeriv, vec3CoordCLM]
    | 1 => simp [g, e, f, slenderFDeriv, vec3CoordCLM]
    | 2 => simp [g, e, f, w, slenderFDeriv, vec3CoordCLM]
  have hdet : LinearMap.det f = ⟪w, cfg.d3 (x 2)⟫ := by
    rw [← LinearMap.det_conj f e, ← LinearMap.det_toMatrix' g, ← Matrix.det_transpose, hmat,
      det_vec3_rows_eq_inner_cross3, RodConfiguration.d3_apply]
  have hd := cfg.frame_isRightHandedOrthonormal hs
  have hf0 : (fun t ↦ cfg.frame t 0) = cfg.d1 := funext fun t ↦ cfg.frame_zero t
  have hf1 : (fun t ↦ cfg.frame t 1) = cfg.d2 := funext fun t ↦ cfg.frame_one t
  have hd1_deriv : deriv cfg.d1 (x 2) = cross3 (cfg.darbouxVec (x 2)) (cfg.frame (x 2) 0) := by
    rw [← hf0, cfg.deriv_frame_eq_cross3 hs 0]
  have hd2_deriv : deriv cfg.d2 (x 2) = cross3 (cfg.darbouxVec (x 2)) (cfg.frame (x 2) 1) := by
    rw [← hf1, cfg.deriv_frame_eq_cross3 hs 1]
  have hcross02 : cross3 (cfg.frame (x 2) 0) (cfg.frame (x 2) 2) = -cfg.frame (x 2) 1 := by
    rw [cross3_anticomm, hd.cross3_two_zero]
  have hw_inner :
      ⟪w, cfg.d3 (x 2)⟫ =
        cfg.strainV (x 2) 2 - x 0 * cfg.strainU (x 2) 1 + x 1 * cfg.strainU (x 2) 0 := by
    have hd3_eq : cfg.d3 (x 2) = cfg.frame (x 2) 2 := by simp
    rw [hd3_eq]
    simp only [w, inner_add_left, real_inner_smul_left, hd1_deriv, hd2_deriv,
      inner_cross3_left_eq, hcross02, hd.cross3_one_two, inner_neg_right,
      RodConfiguration.strainV_apply, RodConfiguration.strainU_apply]
    ring
  exact hdet.trans hw_inner

/-- Exact equivalence between positivity of `det ∇χ` on the slender body of radius `a ≥ 0` and
`a √(u₁(s)² + u₂(s)²) < v₃(s)` for all `s ∈ [0, L]`. -/
theorem slenderDeformation_det_pos_iff (cfg : RodConfiguration) {a : ℝ} (ha : 0 ≤ a) :
    (∀ x ∈ slenderBodyDomain cfg.L a,
      0 < LinearMap.det ((fderiv ℝ (slenderDeformation cfg) x).toLinearMap)) ↔
      ∀ s ∈ Set.Icc 0 cfg.L,
        a * Real.sqrt (cfg.strainU s 0 ^ 2 + cfg.strainU s 1 ^ 2) < cfg.strainV s 2 := by
  constructor
  · intro hdet s hs
    set u0 := cfg.strainU s 0
    set u1 := cfg.strainU s 1
    set R := Real.sqrt (u0 ^ 2 + u1 ^ 2)
    have hsum_nonneg : 0 ≤ u0 ^ 2 + u1 ^ 2 := by positivity
    rcases eq_or_lt_of_le hsum_nonneg with hzero | hpos
    · have hR0 : R = 0 := by simp [R, ← hzero]
      let x : Vec3 := WithLp.toLp 2 ![0, 0, s]
      have hx : x ∈ slenderBodyDomain cfg.L a := by
        rw [mem_slenderBodyDomain_iff]
        exact ⟨hs, by simp [x, sq_nonneg a]⟩
      have hdx := hdet x hx
      rw [det_fderiv_slenderDeformation cfg (show x 2 ∈ Set.Icc 0 cfg.L from hs)] at hdx
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, zero_mul, sub_zero, add_zero] at hdx
      rw [hR0, mul_zero]
      exact hdx
    · have hR_pos : 0 < R := Real.sqrt_pos.mpr hpos
      have hR_ne : R ≠ 0 := ne_of_gt hR_pos
      have hR_sq : R ^ 2 = u0 ^ 2 + u1 ^ 2 := Real.sq_sqrt hsum_nonneg
      let x : Vec3 := WithLp.toLp 2 ![a * u1 / R, -(a * u0 / R), s]
      have hx2 : x 2 = s := rfl
      have hx : x ∈ slenderBodyDomain cfg.L a := by
        rw [mem_slenderBodyDomain_iff]
        refine ⟨hs, ?_⟩
        have hnorm : (a * u1 / R) ^ 2 + (-(a * u0 / R)) ^ 2 = a ^ 2 := by
          calc
            (a * u1 / R) ^ 2 + (-(a * u0 / R)) ^ 2
                = a ^ 2 * (u0 ^ 2 + u1 ^ 2) / R ^ 2 := by ring
            _ = a ^ 2 * R ^ 2 / R ^ 2 := by rw [hR_sq]
            _ = a ^ 2 := by field_simp
        exact le_of_eq hnorm
      have hdx := hdet x hx
      rw [det_fderiv_slenderDeformation cfg (hx2 ▸ hs)] at hdx
      have halg :
          cfg.strainV (x 2) 2 - x 0 * cfg.strainU (x 2) 1 + x 1 * cfg.strainU (x 2) 0 =
            cfg.strainV s 2 - a * R := by
        change cfg.strainV s 2 - (a * u1 / R) * u1 + (-(a * u0 / R)) * u0 =
          cfg.strainV s 2 - a * R
        have hsimp : (a * u1 / R) * u1 + (a * u0 / R) * u0 = a * R := by
          calc
            (a * u1 / R) * u1 + (a * u0 / R) * u0
                = a * (u0 ^ 2 + u1 ^ 2) / R := by ring
            _ = a * R ^ 2 / R := by rw [hR_sq]
            _ = a * R := by field_simp
        linarith
      linarith
  · intro hstr x hx
    rw [mem_slenderBodyDomain_iff] at hx
    rcases hx with ⟨hs, hrad⟩
    rw [det_fderiv_slenderDeformation cfg hs]
    set u0 := cfg.strainU (x 2) 0
    set u1 := cfg.strainU (x 2) 1
    set R := Real.sqrt (u0 ^ 2 + u1 ^ 2)
    have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
    have hR_sq : R ^ 2 = u0 ^ 2 + u1 ^ 2 := Real.sq_sqrt (by positivity)
    have hcs : (x 0 * u1 - x 1 * u0) ^ 2 ≤ (a * R) ^ 2 := by
      have hid :
          (x 0 ^ 2 + x 1 ^ 2) * (u0 ^ 2 + u1 ^ 2) - (x 0 * u1 - x 1 * u0) ^ 2 =
            (x 0 * u0 + x 1 * u1) ^ 2 := by ring
      have h1 : (x 0 * u1 - x 1 * u0) ^ 2 ≤ (x 0 ^ 2 + x 1 ^ 2) * (u0 ^ 2 + u1 ^ 2) := by
        linarith [sq_nonneg (x 0 * u0 + x 1 * u1)]
      have h2 : (x 0 ^ 2 + x 1 ^ 2) * (u0 ^ 2 + u1 ^ 2) ≤ a ^ 2 * R ^ 2 := by
        rw [hR_sq]
        exact mul_le_mul_of_nonneg_right hrad (by positivity)
      linarith [show (a * R) ^ 2 = a ^ 2 * R ^ 2 by ring]
    have hle : x 0 * u1 - x 1 * u0 ≤ a * R := by
      have haR : 0 ≤ a * R := mul_nonneg ha hR_nonneg
      nlinarith [sq_nonneg (x 0 * u1 - x 1 * u0 - a * R)]
    have hlt := hstr (x 2) hs
    linarith

/-- Sufficient cross-section radius bound `0 ≤ a < α (1 - β (β² η² - ι²)⁻¹/²)` ensuring 3D
orientation preservation `det ∇χ > 0` across the entire slender body for any strain-limited
equilibrium configuration. -/
theorem IsStrainLimitedEquilibrium.slenderDeformation_det_pos {P : RodMaterialConstants}
    {cfg : RodConfiguration} {eq : RodEquilibrium cfg}
    (hconst : IsStrainLimitedEquilibrium P cfg eq) {a : ℝ} (ha : 0 ≤ a)
    (ha_lt : a < P.α * (1 - P.β * P.det23 ^ (-(1 / 2 : ℝ))))
    {x : Vec3} (hx : x ∈ slenderBodyDomain cfg.L a) :
    0 < LinearMap.det ((fderiv ℝ (slenderDeformation cfg) x).toLinearMap) := by
  refine (slenderDeformation_det_pos_iff cfg ha).mpr (fun s hs ↦ ?_) x hx
  have hq : strainQuadForm P (cfg.strainU s) (cfg.strainV s) < 1 :=
    hconst.strainQuadForm_lt_one hs
  have hu := strainQuadForm_lt_one_u01_lt P hq
  have hv := (abs_lt.mp (strainQuadForm_lt_one_v2_sub_one_abs_lt P hq)).1
  have h1 :
      a * Real.sqrt (cfg.strainU s 0 ^ 2 + cfg.strainU s 1 ^ 2) ≤ a / P.α := by
    have hmul := mul_le_mul_of_nonneg_left (le_of_lt hu) ha
    simpa [div_eq_mul_inv] using hmul
  have h2 : a / P.α < 1 - P.β * P.det23 ^ (-(1 / 2 : ℝ)) := by
    rw [div_lt_iff₀ P.hα, mul_comm]
    exact ha_lt
  linarith

/-! ## Transverse Symmetry Classification -/

/-- Transverse reflection matrix `diag(1, -1, 1)`. -/
def transverseReflectionE : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1]]

/-- Definitional formula for `transverseReflectionE`. -/
theorem transverseReflectionE_def :
    transverseReflectionE = Matrix.of ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1]] := by
  rfl

@[simp]
theorem mulVec_transverseReflectionE_zero (w : Fin 3 → ℝ) :
    (transverseReflectionE *ᵥ w) 0 = w 0 := by
  simp [transverseReflectionE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp]
theorem mulVec_transverseReflectionE_one (w : Fin 3 → ℝ) :
    (transverseReflectionE *ᵥ w) 1 = -w 1 := by
  simp [transverseReflectionE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp]
theorem mulVec_transverseReflectionE_two (w : Fin 3 → ℝ) :
    (transverseReflectionE *ᵥ w) 2 = w 2 := by
  simp [transverseReflectionE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Transverse rotation matrix about the third director axis through angle `ψ`. -/
noncomputable def transverseRotationR (ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos ψ, Real.sin ψ, 0], ![-Real.sin ψ, Real.cos ψ, 0], ![0, 0, 1]]

/-- Definitional formula for `transverseRotationR`. -/
theorem transverseRotationR_def (ψ : ℝ) :
    transverseRotationR ψ =
      Matrix.of ![![Real.cos ψ, Real.sin ψ, 0], ![-Real.sin ψ, Real.cos ψ, 0], ![0, 0, 1]] := by
  rfl

@[simp]
theorem mulVec_transverseRotationR_zero (ψ : ℝ) (w : Fin 3 → ℝ) :
    (transverseRotationR ψ *ᵥ w) 0 = Real.cos ψ * w 0 + Real.sin ψ * w 1 := by
  simp [transverseRotationR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp]
theorem mulVec_transverseRotationR_one (ψ : ℝ) (w : Fin 3 → ℝ) :
    (transverseRotationR ψ *ᵥ w) 1 = -Real.sin ψ * w 0 + Real.cos ψ * w 1 := by
  simp [transverseRotationR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp]
theorem mulVec_transverseRotationR_two (ψ : ℝ) (w : Fin 3 → ℝ) :
    (transverseRotationR ψ *ᵥ w) 2 = w 2 := by
  simp [transverseRotationR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- A stored energy density `Φ` is transversely hemitropic if `Φ(R_ψ u, R_ψ v) = Φ(u, v)` for all
`ψ ∈ [0, 2π)` and `u, v ∈ ℝ³`. -/
def IsTransverselyHemitropic (Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ ψ ∈ Set.Ico 0 (2 * Real.pi), ∀ u v,
    Φ (transverseRotationR ψ *ᵥ u) (transverseRotationR ψ *ᵥ v) = Φ u v

@[simp]
theorem isTransverselyHemitropic_iff (Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    IsTransverselyHemitropic Φ ↔
      ∀ ψ ∈ Set.Ico 0 (2 * Real.pi), ∀ u v,
        Φ (transverseRotationR ψ *ᵥ u) (transverseRotationR ψ *ᵥ v) = Φ u v := by
  rfl

/-- A stored energy density `Φ` is flip-symmetric if it is transversely hemitropic and satisfies
`Φ(E u, E v) = Φ(u, v)` for all `u, v ∈ ℝ³`. -/
def IsFlipSymmetric (Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : Prop :=
  IsTransverselyHemitropic Φ ∧
    ∀ u v, Φ (transverseReflectionE *ᵥ u) (transverseReflectionE *ᵥ v) = Φ u v

@[simp]
theorem isFlipSymmetric_iff (Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    IsFlipSymmetric Φ ↔
      IsTransverselyHemitropic Φ ∧
        ∀ u v, Φ (transverseReflectionE *ᵥ u) (transverseReflectionE *ᵥ v) = Φ u v := by
  rfl

/-- A stored energy density `Φ` is transversely isotropic if it is transversely hemitropic and
invariant under the axial-polar transverse reflection `(u, v) ↦ (-E u, E v)`. -/
def IsTransverselyIsotropic (Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : Prop :=
  IsTransverselyHemitropic Φ ∧
    ∀ u v, Φ (-(transverseReflectionE *ᵥ u)) (transverseReflectionE *ᵥ v) = Φ u v

@[simp]
theorem isTransverselyIsotropic_iff (Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    IsTransverselyIsotropic Φ ↔
      IsTransverselyHemitropic Φ ∧
        ∀ u v, Φ (-(transverseReflectionE *ᵥ u)) (transverseReflectionE *ᵥ v) = Φ u v := by
  rfl

/-- Rotational invariance of `strainQuadForm` under `transverseRotationR ψ`. -/
theorem strainQuadForm_transverseRotationR (P : RodMaterialConstants) (ψ : ℝ)
    (u v : Fin 3 → ℝ) :
    strainQuadForm P (transverseRotationR ψ *ᵥ u) (transverseRotationR ψ *ᵥ v) =
      strainQuadForm P u v := by
  have hu :
      (Real.cos ψ * u 0 + Real.sin ψ * u 1) ^ 2 + (-Real.sin ψ * u 0 + Real.cos ψ * u 1) ^ 2 =
        u 0 ^ 2 + u 1 ^ 2 := by
    linear_combination (u 0 ^ 2 + u 1 ^ 2) * Real.cos_sq_add_sin_sq ψ
  have hv :
      (Real.cos ψ * v 0 + Real.sin ψ * v 1) ^ 2 + (-Real.sin ψ * v 0 + Real.cos ψ * v 1) ^ 2 =
        v 0 ^ 2 + v 1 ^ 2 := by
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq ψ
  rw [strainQuadForm_def, strainQuadForm_def]
  simp only [mulVec_transverseRotationR_zero, mulVec_transverseRotationR_one,
    mulVec_transverseRotationR_two]
  linear_combination P.α ^ 2 * hu + P.ζ ^ 2 * hv

/-- Flip-reflection invariance of `strainQuadForm` under `transverseReflectionE`. -/
theorem strainQuadForm_transverseReflectionE (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    strainQuadForm P (transverseReflectionE *ᵥ u) (transverseReflectionE *ᵥ v) =
      strainQuadForm P u v := by
  rw [strainQuadForm_def, strainQuadForm_def]
  simp

/-- The stored energy `storedEnergy P` is transversely hemitropic for all parameters `P`. -/
theorem storedEnergy_isTransverselyHemitropic (P : RodMaterialConstants) :
    IsTransverselyHemitropic (storedEnergy P) := by
  intro ψ _ u v
  simp only [storedEnergy_def, strainQuadForm_transverseRotationR]

/-- The stored energy `storedEnergy P` is flip-symmetric for all parameters `P`. -/
theorem storedEnergy_isFlipSymmetric (P : RodMaterialConstants) :
    IsFlipSymmetric (storedEnergy P) :=
  ⟨storedEnergy_isTransverselyHemitropic P, fun u v ↦ by
    simp only [storedEnergy_def, strainQuadForm_transverseReflectionE]⟩

private theorem storedEnergy_eq_iff_strainQuadForm_eq (P : RodMaterialConstants)
    {u₁ v₁ u₂ v₂ : Fin 3 → ℝ}
    (hq₁ : strainQuadForm P u₁ v₁ < 1) (hq₂ : strainQuadForm P u₂ v₂ < 1) :
    storedEnergy P u₁ v₁ = storedEnergy P u₂ v₂ ↔
      strainQuadForm P u₁ v₁ = strainQuadForm P u₂ v₂ := by
  constructor
  · intro hW
    rcases lt_trichotomy (strainQuadForm P u₁ v₁) (strainQuadForm P u₂ v₂) with hlt | heq | hgt
    · exfalso
      have h := storedPotential_lt_of_lt P (strainQuadForm_nonneg P u₁ v₁) hlt hq₂
      rw [← storedEnergy_def, ← storedEnergy_def, hW] at h
      exact lt_irrefl _ h
    · exact heq
    · exfalso
      have h := storedPotential_lt_of_lt P (strainQuadForm_nonneg P u₂ v₂) hgt hq₁
      rw [← storedEnergy_def, ← storedEnergy_def, hW] at h
      exact lt_irrefl _ h
  · intro hQ
    simp only [storedEnergy_def, hQ]

private theorem strainQuadForm_axialPolarReflection (P : RodMaterialConstants)
    (u v : Fin 3 → ℝ) :
    strainQuadForm P (-(transverseReflectionE *ᵥ u)) (transverseReflectionE *ᵥ v) =
      strainQuadForm P u v - 4 * P.ι * u 2 * (v 2 - 1) := by
  rw [strainQuadForm_def, strainQuadForm_def]
  simp
  ring

/-- Transverse isotropy of `storedEnergy P` on the admissible strain domain `{Q < 1}` holds if and
only if the twist-stretch chirality parameter `P.ι` vanishes. -/
theorem storedEnergy_isotropicOnAdmissible_iff (P : RodMaterialConstants) :
    (∀ u v,
      strainQuadForm P u v < 1 →
      strainQuadForm P (-(transverseReflectionE *ᵥ u)) (transverseReflectionE *ᵥ v) < 1 →
      storedEnergy P (-(transverseReflectionE *ᵥ u)) (transverseReflectionE *ᵥ v) =
        storedEnergy P u v) ↔ P.ι = 0 := by
  constructor
  · intro hadm
    let D : ℝ := P.β + P.η + |P.ι| + 1
    have hD_pos : 0 < D := by
      have h1 : 0 ≤ |P.ι| := abs_nonneg P.ι
      linarith [P.hβ, P.hη]
    let ε : ℝ := 1 / D
    have hε_pos : 0 < ε := one_div_pos.mpr hD_pos
    let u : Fin 3 → ℝ := ![0, 0, ε]
    let v : Fin 3 → ℝ := ![0, 0, 1 + ε]
    have hD_sq : P.β ^ 2 + P.η ^ 2 + 2 * |P.ι| < D ^ 2 := by
      have hβ : 0 < P.β := P.hβ
      have hη : 0 < P.η := P.hη
      have hι : 0 ≤ |P.ι| := abs_nonneg P.ι
      dsimp [D]
      nlinarith [sq_nonneg |P.ι|, mul_pos hβ hη, mul_nonneg (le_of_lt hβ) hι,
        mul_nonneg (le_of_lt hη) hι]
    have hε_sq : ε ^ 2 = 1 / D ^ 2 := by
      simp [ε]
    have habs_ι : -|P.ι| ≤ P.ι ∧ P.ι ≤ |P.ι| := abs_le.mp le_rfl
    have hq₁ : strainQuadForm P u v < 1 := by
      have hval : strainQuadForm P u v = (P.β ^ 2 + P.η ^ 2 + 2 * P.ι) * ε ^ 2 := by
        rw [strainQuadForm_def]
        simp only [u, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        ring
      have hle :
          (P.β ^ 2 + P.η ^ 2 + 2 * P.ι) * ε ^ 2 ≤ (P.β ^ 2 + P.η ^ 2 + 2 * |P.ι|) * ε ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [habs_ι.2]) (sq_nonneg ε)
      have hlt : (P.β ^ 2 + P.η ^ 2 + 2 * |P.ι|) * ε ^ 2 < 1 := by
        rw [hε_sq, mul_one_div, div_lt_one (sq_pos_of_pos hD_pos)]
        exact hD_sq
      linarith
    have hq₂ :
        strainQuadForm P (-(transverseReflectionE *ᵥ u)) (transverseReflectionE *ᵥ v) < 1 := by
      have hval :
          strainQuadForm P (-(transverseReflectionE *ᵥ u)) (transverseReflectionE *ᵥ v) =
            (P.β ^ 2 + P.η ^ 2 - 2 * P.ι) * ε ^ 2 := by
        rw [strainQuadForm_axialPolarReflection, strainQuadForm_def]
        simp only [u, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        ring
      have hle :
          (P.β ^ 2 + P.η ^ 2 - 2 * P.ι) * ε ^ 2 ≤ (P.β ^ 2 + P.η ^ 2 + 2 * |P.ι|) * ε ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [habs_ι.1]) (sq_nonneg ε)
      have hlt : (P.β ^ 2 + P.η ^ 2 + 2 * |P.ι|) * ε ^ 2 < 1 := by
        rw [hε_sq, mul_one_div, div_lt_one (sq_pos_of_pos hD_pos)]
        exact hD_sq
      linarith
    have hW := hadm u v hq₁ hq₂
    have hQ := (storedEnergy_eq_iff_strainQuadForm_eq P hq₂ hq₁).mp hW
    rw [strainQuadForm_axialPolarReflection] at hQ
    have h4 : 4 * P.ι * ε ^ 2 = 0 := by
      have hu2 : u 2 = ε := rfl
      have hv2 : v 2 = 1 + ε := rfl
      rw [hu2, hv2] at hQ
      linarith
    have hε2_ne : ε ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hε_pos)
    have h4ι : 4 * P.ι = 0 := (mul_eq_zero.mp h4).resolve_right hε2_ne
    linarith
  · intro hι u v _ _
    simp only [storedEnergy_def, strainQuadForm_axialPolarReflection, hι, mul_zero, zero_mul,
      sub_zero]

/-- Global transverse isotropy of `storedEnergy P` holds if and only if `P.ι = 0`. -/
theorem storedEnergy_isTransverselyIsotropic_iff (P : RodMaterialConstants) :
    IsTransverselyIsotropic (storedEnergy P) ↔ P.ι = 0 := by
  constructor
  · intro hiso
    exact (storedEnergy_isotropicOnAdmissible_iff P).mp fun u v _ _ ↦ hiso.2 u v
  · intro hι
    refine ⟨storedEnergy_isTransverselyHemitropic P, fun u v ↦ ?_⟩
    simp only [storedEnergy_def, strainQuadForm_axialPolarReflection, hι, mul_zero, zero_mul,
      sub_zero]

/-- Counterexample showing that the printed reflection `(u, v) ↦ (E u, -E v)` violates stored
energy invariance on `{Q < 1}` even when `P.ι = 0`. -/
theorem exists_printed_isotropy_counterexample :
    ∃ (P : RodMaterialConstants) (u v : Fin 3 → ℝ),
      P.ι = 0 ∧
        strainQuadForm P u v < 1 ∧
        strainQuadForm P (transverseReflectionE *ᵥ u) (-(transverseReflectionE *ᵥ v)) < 1 ∧
        storedEnergy P (transverseReflectionE *ᵥ u) (-(transverseReflectionE *ᵥ v)) ≠
          storedEnergy P u v := by
  let P : RodMaterialConstants :=
    { p := 2, α := 1, β := 1, γ := 1, ζ := 1, η := 1 / 4, ι := 0
      hp := by norm_num, hα := by norm_num, hβ := by norm_num
      hγ := by norm_num, hζ := by norm_num, hη := by norm_num, hΔ := by norm_num }
  let u : Fin 3 → ℝ := 0
  let v : Fin 3 → ℝ := ![0, 0, 1]
  have hq_orig : strainQuadForm P u v < 1 := by
    simp [u, v]
  have hq_refl_val :
      strainQuadForm P (transverseReflectionE *ᵥ u) (-(transverseReflectionE *ᵥ v)) = 1 / 4 := by
    rw [strainQuadForm_def]
    simp [P, u, v]
    norm_num
  have hq_refl :
      strainQuadForm P (transverseReflectionE *ᵥ u) (-(transverseReflectionE *ᵥ v)) < 1 := by
    rw [hq_refl_val]
    norm_num
  have hW_orig : storedEnergy P u v = 0 := storedEnergy_zero_unit P
  have hW_refl_ne :
      storedEnergy P (transverseReflectionE *ᵥ u) (-(transverseReflectionE *ᵥ v)) ≠ 0 := by
    intro h0
    have hv_eq := ((storedEnergy_eq_zero_iff P hq_refl).mp h0).2
    have hv2 := congr_fun hv_eq 2
    simp [v] at hv2
    norm_num at hv2
  exact ⟨P, u, v, rfl, hq_orig, hq_refl, by rw [hW_orig]; exact hW_refl_ne⟩

end Papers.arxiv_2205_10875
