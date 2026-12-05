module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Alexander N. Pchelintsev, "On a High-Precision Method for Studying Attractors of
Dynamical Systems and Systems of Explosive Type", arXiv:2206.08195 (v1),
https://arxiv.org/abs/2206.08195, https://doi.org/10.3390/math10081207.
Original paper copyright (c) 2022 Alexander N. Pchelintsev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2206_08195.FGBFI
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Piecewise-Smooth Chua System, Switching Planes, and FGBFI Gluing

Formalization of Section 5 in Alexander N. Pchelintsev, "On a High-Precision Method for Studying
Attractors of Dynamical Systems and Systems of Explosive Type" (`arXiv:2206.08195v1`) for the
piecewise-linear Chua system:

1. **Global Lipschitzness and unique global flow**: global Lipschitz constants for `chuaPhi` and
   `chuaField`, yielding the unique globally defined trajectory `chuaSolution` via
   `ODE.globalSolution`, together with flow additivity (`chuaSolution_add`) and local uniqueness
   on closed intervals.
2. **Smooth regions and local `fgbfiSeries` agreement**: `ContDiffOn ℝ ⊤` regularity of
   `chuaField` on `{x | x 0 < -1}`, `{x | -1 < x 0 ∧ x 0 < 1}`, and `{x | 1 < x 0}`,
   `IsQuadraticODESolOn` characterization on the three closed regions, and exact agreement with
   `fgbfiSeries` and `fgbfiPartialSum` truncation bounds on each region.
3. **Switching-plane crossing times and flow gluing**: minimal crossing times
   `chuaMiddleExitTime`, `chuaLeftExitTime`, `chuaRightExitTime` onto `x₁ = ±1`, closed-region
   confinement up to the switching time, exact pre-crossing `fgbfiSeries` representation, and
   exact post-crossing continuation `chuaSolution p x₀ (t₀ + s_pl + r) = chuaSolution p y_pl r`.
4. **Active non-vacuity witness**: Kuznetsov-style parameters `(10, 15, 0, -8/7, -5/7)` starting at
   `vec3 (49 / 50) 1 0` in the middle region cross `x₁ = 1` within a single FGBFI step
   `Δt = 1 / 110 ≤ fgbfiTau (chuaMiddleODE p) x₀ 1`.

## Main declarations

- `Papers.arxiv_2206_08195.lipschitzWith_chuaPhi`,
  `Papers.arxiv_2206_08195.chuaLipschitzConst`,
  `Papers.arxiv_2206_08195.lipschitzWith_chuaField`: global Lipschitz estimates for `chuaPhi`
  and `chuaField`.
- `Papers.arxiv_2206_08195.chuaSolution`: unique global trajectory of the Chua system.
- `Papers.arxiv_2206_08195.contDiffOn_chuaField_left`,
  `Papers.arxiv_2206_08195.contDiffOn_chuaField_middle`,
  `Papers.arxiv_2206_08195.contDiffOn_chuaField_right`: smoothness on the three open regions.
- `Papers.arxiv_2206_08195.chuaSolution_eq_fgbfiSeries_left`,
  `Papers.arxiv_2206_08195.chuaSolution_eq_fgbfiSeries_middle`,
  `Papers.arxiv_2206_08195.chuaSolution_eq_fgbfiSeries_right`: exact `fgbfiSeries` agreement on
  each region.
- `Papers.arxiv_2206_08195.chuaMiddleExitTime`,
  `Papers.arxiv_2206_08195.chuaLeftExitTime`,
  `Papers.arxiv_2206_08195.chuaRightExitTime`,
  `Papers.arxiv_2206_08195.chuaMiddleExitTime_spec`,
  `Papers.arxiv_2206_08195.chuaMiddleExitTime_fgbfiSeries_glue`,
  `Papers.arxiv_2206_08195.chuaLeftExitTime_fgbfiSeries_glue`,
  `Papers.arxiv_2206_08195.chuaRightExitTime_fgbfiSeries_glue`,
  `Papers.arxiv_2206_08195.chuaMiddleExitTime_fgbfiSeries_twoRegime`,
  `Papers.arxiv_2206_08195.exists_fgbfiPartialSum_crossing`: switching-plane crossing times,
  two-regime piecewise flow gluing, and FGBFI partial-sum crossing error bounds.
- `Papers.arxiv_2206_08195.kuznetsovChuaParams`,
  `Papers.arxiv_2206_08195.kuznetsovChuaParams_crossing_witness`: concrete middle-to-right
  crossing witness.

## Source correspondence

- Section 5 (`\label{chua}`, lines 575–587): `lipschitzWith_chuaPhi`,
  `lipschitzWith_chuaField`, `chuaSolution`.
- Section 5 (`\label{pl}`, lines 592–612): `contDiffOn_chuaField_left`,
  `contDiffOn_chuaField_middle`, `contDiffOn_chuaField_right`,
  `chuaSolution_eq_fgbfiSeries_left`, `chuaSolution_eq_fgbfiSeries_middle`,
  `chuaSolution_eq_fgbfiSeries_right`, `chuaMiddleExitTime`, `chuaLeftExitTime`,
  `chuaRightExitTime`, `chuaMiddleExitTime_spec`, `chuaMiddleExitTime_fgbfiSeries_glue`,
  `chuaLeftExitTime_fgbfiSeries_glue`, `chuaRightExitTime_fgbfiSeries_glue`,
  `chuaMiddleExitTime_fgbfiSeries_twoRegime`, `exists_fgbfiPartialSum_crossing`.

## Formalization Notes

None in this module. Passing references to systems with hysteresis in lines 588–592 and 620 are
cited as future/transferred directions without stated definitions or theorems and are out of scope.
-/

@[expose] public section

noncomputable section

open Filter Metric Real Set Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2206_08195

/-! ### 1. Global Lipschitz Bounds and Unique Global Chua Trajectory -/

section GlobalLipschitz

/-- Global Lipschitz property of the Chua diode function `chuaPhi p` with constant
`‖p.m₀ - p.m₁‖₊`. -/
theorem lipschitzWith_chuaPhi (p : ChuaParams) :
    LipschitzWith ‖p.m₀ - p.m₁‖₊ (chuaPhi p) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, chuaPhi_apply, chuaPhi_apply, ← mul_sub]
  have h1 : |x + 1| - |y + 1| ≤ |x - y| := by
    have h := abs_sub_abs_le_abs_sub (x + 1) (y + 1)
    rwa [show x + 1 - (y + 1) = x - y by ring] at h
  have h2 : |y + 1| - |x + 1| ≤ |x - y| := by
    have h := abs_sub_abs_le_abs_sub (y + 1) (x + 1)
    rwa [show y + 1 - (x + 1) = -(x - y) by ring, abs_neg] at h
  have h3 : |x - 1| - |y - 1| ≤ |x - y| := by
    have h := abs_sub_abs_le_abs_sub (x - 1) (y - 1)
    rwa [show x - 1 - (y - 1) = x - y by ring] at h
  have h4 : |y - 1| - |x - 1| ≤ |x - y| := by
    have h := abs_sub_abs_le_abs_sub (y - 1) (x - 1)
    rwa [show y - 1 - (x - 1) = -(x - y) by ring, abs_neg] at h
  have habs_diff : |(|x + 1| - |x - 1|) - (|y + 1| - |y - 1|)| ≤ 2 * |x - y| := by
    rw [show (|x + 1| - |x - 1|) - (|y + 1| - |y - 1|) =
      (|x + 1| - |y + 1|) - (|x - 1| - |y - 1|) by ring]
    rw [abs_le]
    constructor <;> linarith
  rw [abs_mul, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  have hm : (0 : ℝ) ≤ |p.m₀ - p.m₁| / 2 := by positivity
  calc
    |p.m₀ - p.m₁| / 2 * |(|x + 1| - |x - 1|) - (|y + 1| - |y - 1|)|
        ≤ (|p.m₀ - p.m₁| / 2) * (2 * |x - y|) := mul_le_mul_of_nonneg_left habs_diff hm
    _ = ‖p.m₀ - p.m₁‖ * |x - y| := by rw [Real.norm_eq_abs]; ring

/-- Explicit global Lipschitz constant for `chuaField p` on `EuclideanSpace ℝ (Fin 3)`. -/
def chuaLipschitzConst (p : ChuaParams) : ℝ≥0 :=
  Real.toNNReal (|p.ρ| * (1 + |p.m₁ + 1| + |p.m₀ - p.m₁|) + 3 + |p.θ| + |p.χ|)

/-- Defining formula for `chuaLipschitzConst`. -/
theorem chuaLipschitzConst_def (p : ChuaParams) :
    chuaLipschitzConst p =
      Real.toNNReal (|p.ρ| * (1 + |p.m₁ + 1| + |p.m₀ - p.m₁|) + 3 + |p.θ| + |p.χ|) :=
  rfl

private lemma norm_fin3_le_sum_abs (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ≤ |v 0| + |v 1| + |v 2| := by
  have hsq : ‖v‖ ^ 2 ≤ (|v 0| + |v 1| + |v 2|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [← sq_abs (v 0), ← sq_abs (v 1), ← sq_abs (v 2)]
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- Global Lipschitz property of the Chua vector field `chuaField p`. -/
theorem lipschitzWith_chuaField (p : ChuaParams) :
    LipschitzWith (chuaLipschitzConst p) (chuaField p) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsum : ‖chuaField p x - chuaField p y‖ ≤
      |(chuaField p x - chuaField p y) 0| + |(chuaField p x - chuaField p y) 1| +
        |(chuaField p x - chuaField p y) 2| :=
    norm_fin3_le_sum_abs _
  have hd0 : |x 0 - y 0| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  have hd1 : |x 1 - y 1| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
  have hd2 : |x 2 - y 2| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 2
  have hphi : |chuaPhi p (x 0) - chuaPhi p (y 0)| ≤ |p.m₀ - p.m₁| * |x 0 - y 0| := by
    simpa [Real.dist_eq, Real.norm_eq_abs] using (lipschitzWith_chuaPhi p).dist_le_mul (x 0) (y 0)
  have hc0 : |(chuaField p x - chuaField p y) 0| ≤
      |p.ρ| * (1 + |p.m₁ + 1| + |p.m₀ - p.m₁|) * ‖x - y‖ := by
    rw [PiLp.sub_apply, chuaField_apply, chuaField_apply, vec3_zero, vec3_zero]
    have hrew : p.ρ * (x 1 - (p.m₁ + 1) * x 0) - p.ρ * chuaPhi p (x 0) -
        (p.ρ * (y 1 - (p.m₁ + 1) * y 0) - p.ρ * chuaPhi p (y 0)) =
        p.ρ * ((x 1 - y 1) - (p.m₁ + 1) * (x 0 - y 0) - (chuaPhi p (x 0) - chuaPhi p (y 0))) := by
      ring
    rw [hrew, abs_mul]
    have hbr : |(x 1 - y 1) - (p.m₁ + 1) * (x 0 - y 0) - (chuaPhi p (x 0) - chuaPhi p (y 0))| ≤
        (1 + |p.m₁ + 1| + |p.m₀ - p.m₁|) * ‖x - y‖ := by
      have htri1 : |(x 1 - y 1) - (p.m₁ + 1) * (x 0 - y 0) - (chuaPhi p (x 0) - chuaPhi p (y 0))| ≤
          |x 1 - y 1| + |p.m₁ + 1| * |x 0 - y 0| + |chuaPhi p (x 0) - chuaPhi p (y 0)| := by
        have h := abs_sub ((x 1 - y 1) - (p.m₁ + 1) * (x 0 - y 0))
          (chuaPhi p (x 0) - chuaPhi p (y 0))
        have h' := abs_sub (x 1 - y 1) ((p.m₁ + 1) * (x 0 - y 0))
        rw [abs_mul] at h'
        linarith
      have h1 : |p.m₁ + 1| * |x 0 - y 0| ≤ |p.m₁ + 1| * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left hd0 (abs_nonneg _)
      have h2 : |chuaPhi p (x 0) - chuaPhi p (y 0)| ≤ |p.m₀ - p.m₁| * ‖x - y‖ :=
        hphi.trans (mul_le_mul_of_nonneg_left hd0 (abs_nonneg _))
      linarith
    calc
      |p.ρ| * |(x 1 - y 1) - (p.m₁ + 1) * (x 0 - y 0) - (chuaPhi p (x 0) - chuaPhi p (y 0))|
          ≤ |p.ρ| * ((1 + |p.m₁ + 1| + |p.m₀ - p.m₁|) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hbr (abs_nonneg _)
      _ = |p.ρ| * (1 + |p.m₁ + 1| + |p.m₀ - p.m₁|) * ‖x - y‖ := by ring
  have hc1 : |(chuaField p x - chuaField p y) 1| ≤ 3 * ‖x - y‖ := by
    rw [PiLp.sub_apply, chuaField_apply, chuaField_apply, vec3_one, vec3_one]
    have hrew : x 0 - x 1 + x 2 - (y 0 - y 1 + y 2) = (x 0 - y 0) - (x 1 - y 1) + (x 2 - y 2) := by
      ring
    rw [hrew]
    have h1 := abs_add_le ((x 0 - y 0) - (x 1 - y 1)) (x 2 - y 2)
    have h2 := abs_sub (x 0 - y 0) (x 1 - y 1)
    linarith
  have hc2 : |(chuaField p x - chuaField p y) 2| ≤ (|p.θ| + |p.χ|) * ‖x - y‖ := by
    rw [PiLp.sub_apply, chuaField_apply, chuaField_apply, vec3_two, vec3_two]
    have hrew : -(p.θ * x 1 + p.χ * x 2) - -(p.θ * y 1 + p.χ * y 2) =
        -(p.θ * (x 1 - y 1) + p.χ * (x 2 - y 2)) := by ring
    rw [hrew, abs_neg]
    have h1 := abs_add_le (p.θ * (x 1 - y 1)) (p.χ * (x 2 - y 2))
    rw [abs_mul, abs_mul] at h1
    have h2 : |p.θ| * |x 1 - y 1| ≤ |p.θ| * ‖x - y‖ := mul_le_mul_of_nonneg_left hd1 (abs_nonneg _)
    have h3 : |p.χ| * |x 2 - y 2| ≤ |p.χ| * ‖x - y‖ := mul_le_mul_of_nonneg_left hd2 (abs_nonneg _)
    linarith
  have hnonneg : 0 ≤ |p.ρ| * (1 + |p.m₁ + 1| + |p.m₀ - p.m₁|) + 3 + |p.θ| + |p.χ| := by positivity
  rw [chuaLipschitzConst_def, Real.coe_toNNReal _ hnonneg]
  linarith

/-- Unique global solution of the Chua system `X' = chuaField p X` starting at `x₀`. -/
def chuaSolution (p : ChuaParams) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ℝ → EuclideanSpace ℝ (Fin 3) :=
  ODE.globalSolution (chuaField p) (lipschitzWith_chuaField p) x₀

/-- Defining formula for `chuaSolution`. -/
theorem chuaSolution_def (p : ChuaParams) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    chuaSolution p x₀ = ODE.globalSolution (chuaField p) (lipschitzWith_chuaField p) x₀ :=
  rfl

/-- Initial value `chuaSolution p x₀ 0 = x₀`. -/
@[simp]
theorem chuaSolution_zero (p : ChuaParams) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    chuaSolution p x₀ 0 = x₀ :=
  ODE.globalSolution_zero (chuaField p) (lipschitzWith_chuaField p) x₀

/-- Continuity of `chuaSolution p x₀` on `ℝ`. -/
theorem continuous_chuaSolution (p : ChuaParams) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    Continuous (chuaSolution p x₀) :=
  ODE.continuous_globalSolution_apply (chuaField p) (lipschitzWith_chuaField p) x₀

/-- `chuaSolution p x₀` solves the Chua ODE `X' = chuaField p X` at every `t : ℝ`. -/
theorem hasDerivAt_chuaSolution (p : ChuaParams) (x₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (chuaSolution p x₀) (chuaField p (chuaSolution p x₀ t)) t :=
  ODE.hasDerivAt_globalSolution (chuaField p) (lipschitzWith_chuaField p) x₀ t

/-- Global uniqueness: any whole-line solution to `chuaField p` coincides with `chuaSolution`. -/
theorem eq_chuaSolution (p : ChuaParams) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ t, HasDerivAt γ (chuaField p (γ t)) t) :
    γ = chuaSolution p (γ 0) :=
  ODE.eq_globalSolution (chuaField p) (lipschitzWith_chuaField p) hγ

/-- Flow semigroup identity `chuaSolution p x₀ (t + s) = chuaSolution p (chuaSolution p x₀ t) s`. -/
theorem chuaSolution_add (p : ChuaParams) (x₀ : EuclideanSpace ℝ (Fin 3)) (t s : ℝ) :
    chuaSolution p x₀ (t + s) = chuaSolution p (chuaSolution p x₀ t) s :=
  ODE.globalSolution_add (chuaField p) (lipschitzWith_chuaField p) x₀ t s

/-- Local uniqueness on a closed interval `[a, b]` for any `HasDerivWithinAt` solution to
`chuaField p`. -/
theorem eqOn_chuaSolution_of_hasDerivWithinAt (p : ChuaParams)
    {δ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : ℝ}
    (hδ_cont : ContinuousOn δ (Icc a b))
    (hδ : ∀ t ∈ Ico a b, HasDerivWithinAt δ (chuaField p (δ t)) (Ici t) t) :
    EqOn δ (fun t ↦ chuaSolution p (δ a) (t - a)) (Icc a b) := by
  refine ODE_solution_unique (v := fun _ ↦ chuaField p) (fun _ ↦ lipschitzWith_chuaField p)
    hδ_cont hδ ?_ ?_ (by simp)
  · exact (continuous_chuaSolution p (δ a)).continuousOn.comp
      (continuous_id.sub continuous_const).continuousOn (mapsTo_univ _ _)
  · intro t _
    have hd := hasDerivAt_chuaSolution p (δ a) (t - a)
    have hcomp : HasDerivAt (fun r : ℝ ↦ chuaSolution p (δ a) (r - a))
        (chuaField p (chuaSolution p (δ a) (t - a))) t := by
      simpa only [Function.comp_def, one_smul] using hd.scomp t ((hasDerivAt_id' t).sub_const a)
    exact hcomp.hasDerivWithinAt

end GlobalLipschitz

/-! ### 2. Three Smooth Regions and Exact FGBFI Agreement -/

section SmoothRegionsAndFGBFI

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `chuaField p` on the open left region `{x | x 0 < -1}`. -/
theorem contDiffOn_chuaField_left (p : ChuaParams) :
    ContDiffOn ℝ (⊤ : ℕ∞) (chuaField p) {x : EuclideanSpace ℝ (Fin 3) | x 0 < -1} :=
  (chuaLeftODE p).contDiff_eval.contDiffOn.congr fun _ hx ↦
    chuaField_eq_left p (le_of_lt hx)

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `chuaField p` on the open middle strip
`{x | -1 < x 0 ∧ x 0 < 1}`. -/
theorem contDiffOn_chuaField_middle (p : ChuaParams) :
    ContDiffOn ℝ (⊤ : ℕ∞) (chuaField p)
      {x : EuclideanSpace ℝ (Fin 3) | -1 < x 0 ∧ x 0 < 1} :=
  (chuaMiddleODE p).contDiff_eval.contDiffOn.congr fun _ hx ↦
    chuaField_eq_middle p (le_of_lt hx.1) (le_of_lt hx.2)

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `chuaField p` on the open right region `{x | 1 < x 0}`. -/
theorem contDiffOn_chuaField_right (p : ChuaParams) :
    ContDiffOn ℝ (⊤ : ℕ∞) (chuaField p) {x : EuclideanSpace ℝ (Fin 3) | 1 < x 0} :=
  (chuaRightODE p).contDiff_eval.contDiffOn.congr fun _ hx ↦
    chuaField_eq_right p (le_of_lt hx)

/-- Any trajectory segment staying in the closed left region `x 0 ≤ -1` solves
`chuaLeftODE p`. -/
theorem isQuadraticODESolOn_chuaLeftODE_of_mem (p : ChuaParams)
    (x₀ : EuclideanSpace ℝ (Fin 3)) {s : Set ℝ}
    (hs : ∀ t ∈ s, chuaSolution p x₀ t 0 ≤ -1) :
    IsQuadraticODESolOn (chuaLeftODE p) (chuaSolution p x₀) s := by
  rw [isQuadraticODESolOn_iff]
  intro t ht
  rw [← chuaField_eq_left p (hs t ht)]
  exact (hasDerivAt_chuaSolution p x₀ t).hasDerivWithinAt

/-- Any trajectory segment staying in the closed middle region `-1 ≤ x 0 ≤ 1` solves
`chuaMiddleODE p`. -/
theorem isQuadraticODESolOn_chuaMiddleODE_of_mem (p : ChuaParams)
    (x₀ : EuclideanSpace ℝ (Fin 3)) {s : Set ℝ}
    (hs : ∀ t ∈ s, -1 ≤ chuaSolution p x₀ t 0 ∧ chuaSolution p x₀ t 0 ≤ 1) :
    IsQuadraticODESolOn (chuaMiddleODE p) (chuaSolution p x₀) s := by
  rw [isQuadraticODESolOn_iff]
  intro t ht
  rw [← chuaField_eq_middle p (hs t ht).1 (hs t ht).2]
  exact (hasDerivAt_chuaSolution p x₀ t).hasDerivWithinAt

/-- Any trajectory segment staying in the closed right region `1 ≤ x 0` solves
`chuaRightODE p`. -/
theorem isQuadraticODESolOn_chuaRightODE_of_mem (p : ChuaParams)
    (x₀ : EuclideanSpace ℝ (Fin 3)) {s : Set ℝ}
    (hs : ∀ t ∈ s, 1 ≤ chuaSolution p x₀ t 0) :
    IsQuadraticODESolOn (chuaRightODE p) (chuaSolution p x₀) s := by
  rw [isQuadraticODESolOn_iff]
  intro t ht
  rw [← chuaField_eq_right p (hs t ht)]
  exact (hasDerivAt_chuaSolution p x₀ t).hasDerivWithinAt

/-- Exact FGBFI series representation and truncation bound for `chuaSolution` on any interval
contained in `[t₀ - τ, t₀ + τ]` where the trajectory stays in the left region `x₁ ≤ -1`. -/
theorem chuaSolution_eq_fgbfiSeries_left (p : ChuaParams) (x₀ : EuclideanSpace ℝ (Fin 3))
    {t₀ a b δ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hδ : 0 < δ)
    (hsub : Icc a b ⊆ Icc (t₀ - fgbfiTau (chuaLeftODE p) (chuaSolution p x₀ t₀) δ)
      (t₀ + fgbfiTau (chuaLeftODE p) (chuaSolution p x₀ t₀) δ))
    (hs : ∀ t ∈ Icc a b, chuaSolution p x₀ t 0 ≤ -1) :
    EqOn (chuaSolution p x₀)
      (fun t ↦ fgbfiSeries (chuaLeftODE p) (chuaSolution p x₀ t₀) (t - t₀)) (Icc a b) ∧
      ∀ (N : ℕ) {t : ℝ}, t ∈ Icc a b →
        ‖chuaSolution p x₀ t -
            fgbfiPartialSum (chuaLeftODE p) (chuaSolution p x₀ t₀) N (t - t₀)‖ ≤
          (|t - t₀| * fgbfiH2 (chuaLeftODE p) (chuaSolution p x₀ t₀)) ^ (N + 1) /
            (1 - |t - t₀| * fgbfiH2 (chuaLeftODE p) (chuaSolution p x₀ t₀)) := by
  have heq : EqOn (chuaSolution p x₀)
      (fun t ↦ fgbfiSeries (chuaLeftODE p) (chuaSolution p x₀ t₀) (t - t₀)) (Icc a b) :=
    eq_fgbfiSeries_of_isQuadraticODESolOn (chuaLeftODE p) hδ ht₀ hsub
      (isQuadraticODESolOn_chuaLeftODE_of_mem p x₀ hs)
  refine ⟨heq, fun N t ht ↦ ?_⟩
  rw [heq ht]
  have hmem := hsub ht
  have habs : |t - t₀| ≤ fgbfiTau (chuaLeftODE p) (chuaSolution p x₀ t₀) δ :=
    abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hlt : |t - t₀| * fgbfiH2 (chuaLeftODE p) (chuaSolution p x₀ t₀) < 1 :=
    (mul_le_mul_of_nonneg_right habs (fgbfiH2_nonneg _ _)).trans_lt
      (fgbfiTau_mul_fgbfiH2_lt_one _ _ hδ)
  exact norm_fgbfiSeries_sub_partialSum_le (chuaLeftODE p) (chuaSolution p x₀ t₀) N hlt

/-- Exact FGBFI series representation and truncation bound for `chuaSolution` on any interval
contained in `[t₀ - τ, t₀ + τ]` where the trajectory stays in the middle region `-1 ≤ x₁ ≤ 1`. -/
theorem chuaSolution_eq_fgbfiSeries_middle (p : ChuaParams) (x₀ : EuclideanSpace ℝ (Fin 3))
    {t₀ a b δ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hδ : 0 < δ)
    (hsub : Icc a b ⊆ Icc (t₀ - fgbfiTau (chuaMiddleODE p) (chuaSolution p x₀ t₀) δ)
      (t₀ + fgbfiTau (chuaMiddleODE p) (chuaSolution p x₀ t₀) δ))
    (hs : ∀ t ∈ Icc a b, -1 ≤ chuaSolution p x₀ t 0 ∧ chuaSolution p x₀ t 0 ≤ 1) :
    EqOn (chuaSolution p x₀)
      (fun t ↦ fgbfiSeries (chuaMiddleODE p) (chuaSolution p x₀ t₀) (t - t₀)) (Icc a b) ∧
      ∀ (N : ℕ) {t : ℝ}, t ∈ Icc a b →
        ‖chuaSolution p x₀ t -
            fgbfiPartialSum (chuaMiddleODE p) (chuaSolution p x₀ t₀) N (t - t₀)‖ ≤
          (|t - t₀| * fgbfiH2 (chuaMiddleODE p) (chuaSolution p x₀ t₀)) ^ (N + 1) /
            (1 - |t - t₀| * fgbfiH2 (chuaMiddleODE p) (chuaSolution p x₀ t₀)) := by
  have heq : EqOn (chuaSolution p x₀)
      (fun t ↦ fgbfiSeries (chuaMiddleODE p) (chuaSolution p x₀ t₀) (t - t₀)) (Icc a b) :=
    eq_fgbfiSeries_of_isQuadraticODESolOn (chuaMiddleODE p) hδ ht₀ hsub
      (isQuadraticODESolOn_chuaMiddleODE_of_mem p x₀ hs)
  refine ⟨heq, fun N t ht ↦ ?_⟩
  rw [heq ht]
  have hmem := hsub ht
  have habs : |t - t₀| ≤ fgbfiTau (chuaMiddleODE p) (chuaSolution p x₀ t₀) δ :=
    abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hlt : |t - t₀| * fgbfiH2 (chuaMiddleODE p) (chuaSolution p x₀ t₀) < 1 :=
    (mul_le_mul_of_nonneg_right habs (fgbfiH2_nonneg _ _)).trans_lt
      (fgbfiTau_mul_fgbfiH2_lt_one _ _ hδ)
  exact norm_fgbfiSeries_sub_partialSum_le (chuaMiddleODE p) (chuaSolution p x₀ t₀) N hlt

/-- Exact FGBFI series representation and truncation bound for `chuaSolution` on any interval
contained in `[t₀ - τ, t₀ + τ]` where the trajectory stays in the right region `1 ≤ x₁`. -/
theorem chuaSolution_eq_fgbfiSeries_right (p : ChuaParams) (x₀ : EuclideanSpace ℝ (Fin 3))
    {t₀ a b δ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hδ : 0 < δ)
    (hsub : Icc a b ⊆ Icc (t₀ - fgbfiTau (chuaRightODE p) (chuaSolution p x₀ t₀) δ)
      (t₀ + fgbfiTau (chuaRightODE p) (chuaSolution p x₀ t₀) δ))
    (hs : ∀ t ∈ Icc a b, 1 ≤ chuaSolution p x₀ t 0) :
    EqOn (chuaSolution p x₀)
      (fun t ↦ fgbfiSeries (chuaRightODE p) (chuaSolution p x₀ t₀) (t - t₀)) (Icc a b) ∧
      ∀ (N : ℕ) {t : ℝ}, t ∈ Icc a b →
        ‖chuaSolution p x₀ t -
            fgbfiPartialSum (chuaRightODE p) (chuaSolution p x₀ t₀) N (t - t₀)‖ ≤
          (|t - t₀| * fgbfiH2 (chuaRightODE p) (chuaSolution p x₀ t₀)) ^ (N + 1) /
            (1 - |t - t₀| * fgbfiH2 (chuaRightODE p) (chuaSolution p x₀ t₀)) := by
  have heq : EqOn (chuaSolution p x₀)
      (fun t ↦ fgbfiSeries (chuaRightODE p) (chuaSolution p x₀ t₀) (t - t₀)) (Icc a b) :=
    eq_fgbfiSeries_of_isQuadraticODESolOn (chuaRightODE p) hδ ht₀ hsub
      (isQuadraticODESolOn_chuaRightODE_of_mem p x₀ hs)
  refine ⟨heq, fun N t ht ↦ ?_⟩
  rw [heq ht]
  have hmem := hsub ht
  have habs : |t - t₀| ≤ fgbfiTau (chuaRightODE p) (chuaSolution p x₀ t₀) δ :=
    abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hlt : |t - t₀| * fgbfiH2 (chuaRightODE p) (chuaSolution p x₀ t₀) < 1 :=
    (mul_le_mul_of_nonneg_right habs (fgbfiH2_nonneg _ _)).trans_lt
      (fgbfiTau_mul_fgbfiH2_lt_one _ _ hδ)
  exact norm_fgbfiSeries_sub_partialSum_le (chuaRightODE p) (chuaSolution p x₀ t₀) N hlt

end SmoothRegionsAndFGBFI

/-! ### 3. Switching-Plane Crossing Times and Flow Gluing -/

section SwitchingPlanes

private lemma first_crossing_spec {g : ℝ → ℝ} {Δt c : ℝ} (hΔt : 0 ≤ Δt)
    (hg : ContinuousOn g (Icc 0 Δt)) (hg0 : g 0 ≤ c) (hgΔ : c < g Δt) :
    let s := sInf {r ∈ Icc 0 Δt | c ≤ g r}
    s ∈ Icc 0 Δt ∧ s < Δt ∧ g s = c ∧ (g 0 < c → 0 < s) ∧ ∀ r ∈ Icc 0 s, g r ≤ c := by
  let S : Set ℝ := {r ∈ Icc 0 Δt | c ≤ g r}
  have hS_closed : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_ne : S.Nonempty := ⟨Δt, ⟨hΔt, le_rfl⟩, hgΔ.le⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hr ↦ hr.1.1⟩
  let s : ℝ := sInf S
  have hs_mem : s ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hs_lt : s < Δt := by
    have h0Δ : 0 < Δt := lt_of_le_of_ne hΔt fun hEq ↦ by
      have h0 : g 0 = g Δt := congrArg g hEq
      linarith
    have htend : Tendsto g (𝓝[<] Δt) (𝓝 (g Δt)) :=
      (hg Δt ⟨hΔt, le_rfl⟩).mono_left (nhdsWithin_le_of_mem
        (mem_of_superset (Ioo_mem_nhdsLT h0Δ) fun r hr ↦ ⟨hr.1.le, hr.2.le⟩))
    obtain ⟨r, hr_Ioo, hgr⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsLT h0Δ) (htend.eventually (Ioi_mem_nhds hgΔ))).exists
    have hrS : r ∈ S := ⟨⟨hr_Ioo.1.le, hr_Ioo.2.le⟩, hgr.le⟩
    exact lt_of_le_of_lt (csInf_le hS_bdd hrS) hr_Ioo.2
  have hbefore : ∀ r ∈ Ico 0 s, g r < c := by
    intro r hr
    by_contra hge
    push Not at hge
    have hrS : r ∈ S := ⟨⟨hr.1, hr.2.le.trans hs_mem.1.2⟩, hge⟩
    exact (not_le_of_gt hr.2) (csInf_le hS_bdd hrS)
  have hpos_of_lt : g 0 < c → 0 < s := fun h0 ↦
    lt_of_le_of_ne hs_mem.1.1 fun h0s ↦ by
      have : g 0 = g s := congrArg g h0s
      linarith [hs_mem.2]
  have hs_eq : g s = c := by
    by_cases hs0 : s = 0
    · linarith [hs0 ▸ hg0, hs_mem.2]
    · have hs_pos : 0 < s := lt_of_le_of_ne hs_mem.1.1 (Ne.symm hs0)
      have htend : Tendsto g (𝓝[<] s) (𝓝 (g s)) :=
        (hg s hs_mem.1).mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hs_pos)
          fun r hr ↦ ⟨hr.1.le, hr.2.le.trans hs_mem.1.2⟩))
      have hle : g s ≤ c := le_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsLT hs_pos)
        fun r hr ↦ (hbefore r ⟨hr.1.le, hr.2⟩).le)
      exact le_antisymm hle hs_mem.2
  refine ⟨hs_mem.1, hs_lt, hs_eq, hpos_of_lt, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · exact hs_eq.le
  · exact (hbefore r ⟨hr.1, hlt⟩).le

/-- First exit time `s_pl ∈ [0, Δt)` from the middle region `|x 0| ≤ 1` onto the switching planes
`x₁ = ±1`. -/
def chuaMiddleExitTime (p : ChuaParams) (x₀ : EuclideanSpace ℝ (Fin 3)) (t₀ Δt : ℝ) : ℝ :=
  sInf {s ∈ Icc 0 Δt | 1 ≤ |chuaSolution p x₀ (t₀ + s) 0|}

/-- Defining formula for `chuaMiddleExitTime`. -/
theorem chuaMiddleExitTime_def (p : ChuaParams) (x₀ : EuclideanSpace ℝ (Fin 3)) (t₀ Δt : ℝ) :
    chuaMiddleExitTime p x₀ t₀ Δt =
      sInf {s ∈ Icc 0 Δt | 1 ≤ |chuaSolution p x₀ (t₀ + s) 0|} :=
  rfl

/-- First exit time `s_pl ∈ [0, Δt)` from the left region `x 0 ≤ -1` onto the switching plane
`x₁ = -1`. -/
def chuaLeftExitTime (p : ChuaParams) (x₀ : EuclideanSpace ℝ (Fin 3)) (t₀ Δt : ℝ) : ℝ :=
  sInf {s ∈ Icc 0 Δt | -1 ≤ chuaSolution p x₀ (t₀ + s) 0}

/-- Defining formula for `chuaLeftExitTime`. -/
theorem chuaLeftExitTime_def (p : ChuaParams) (x₀ : EuclideanSpace ℝ (Fin 3)) (t₀ Δt : ℝ) :
    chuaLeftExitTime p x₀ t₀ Δt =
      sInf {s ∈ Icc 0 Δt | -1 ≤ chuaSolution p x₀ (t₀ + s) 0} :=
  rfl

/-- First exit time `s_pl ∈ [0, Δt)` from the right region `1 ≤ x 0` onto the switching plane
`x₁ = 1`. -/
def chuaRightExitTime (p : ChuaParams) (x₀ : EuclideanSpace ℝ (Fin 3)) (t₀ Δt : ℝ) : ℝ :=
  sInf {s ∈ Icc 0 Δt | -1 ≤ -chuaSolution p x₀ (t₀ + s) 0}

/-- Defining formula for `chuaRightExitTime`. -/
theorem chuaRightExitTime_def (p : ChuaParams) (x₀ : EuclideanSpace ℝ (Fin 3)) (t₀ Δt : ℝ) :
    chuaRightExitTime p x₀ t₀ Δt =
      sInf {s ∈ Icc 0 Δt | -1 ≤ -chuaSolution p x₀ (t₀ + s) 0} :=
  rfl

private lemma continuous_chuaCoord0 (p : ChuaParams) (x₀ : EuclideanSpace ℝ (Fin 3)) (t₀ : ℝ) :
    Continuous (fun s : ℝ ↦ chuaSolution p x₀ (t₀ + s) 0) :=
  (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp
    ((continuous_chuaSolution p x₀).comp (continuous_const.add continuous_id))

/-- Switching-plane characterization for `chuaMiddleExitTime`: when
`|chuaSolution p x₀ t₀ 0| ≤ 1` and `1 < |chuaSolution p x₀ (t₀ + Δt) 0|` (`0 ≤ Δt`),
`s_pl = chuaMiddleExitTime p x₀ t₀ Δt` satisfies `s_pl ∈ [0, Δt)` (`0 < s_pl` if
`|x(t₀) 0| < 1`), `|x(t₀ + s_pl) 0| = 1`, confinement `|x(t) 0| ≤ 1` on `[t₀, t₀ + s_pl]`, and
`IsQuadraticODESolOn (chuaMiddleODE p)` on `[t₀, t₀ + s_pl]`. -/
theorem chuaMiddleExitTime_spec (p : ChuaParams) (x₀ : EuclideanSpace ℝ (Fin 3)) {t₀ Δt : ℝ}
    (hΔt : 0 ≤ Δt) (hin : |chuaSolution p x₀ t₀ 0| ≤ 1)
    (hout : 1 < |chuaSolution p x₀ (t₀ + Δt) 0|) :
    let s := chuaMiddleExitTime p x₀ t₀ Δt
    s ∈ Icc 0 Δt ∧ s < Δt ∧ |chuaSolution p x₀ (t₀ + s) 0| = 1 ∧
      (|chuaSolution p x₀ t₀ 0| < 1 → 0 < s) ∧
      (∀ t ∈ Icc t₀ (t₀ + s), -1 ≤ chuaSolution p x₀ t 0 ∧ chuaSolution p x₀ t 0 ≤ 1) ∧
      IsQuadraticODESolOn (chuaMiddleODE p) (chuaSolution p x₀) (Icc t₀ (t₀ + s)) := by
  have hg : ContinuousOn (fun r : ℝ ↦ |chuaSolution p x₀ (t₀ + r) 0|) (Icc 0 Δt) :=
    (continuous_chuaCoord0 p x₀ t₀).abs.continuousOn
  have hin0 : |chuaSolution p x₀ (t₀ + 0) 0| ≤ 1 := by simpa only [add_zero] using hin
  obtain ⟨hs_mem, hs_lt, hs_eq, hs_pos, hstay_r⟩ := first_crossing_spec hΔt hg hin0 hout
  have hstay : ∀ t ∈ Icc t₀ (t₀ + chuaMiddleExitTime p x₀ t₀ Δt),
      -1 ≤ chuaSolution p x₀ t 0 ∧ chuaSolution p x₀ t 0 ≤ 1 := fun t ht ↦ by
    have hr : t - t₀ ∈ Icc 0 (chuaMiddleExitTime p x₀ t₀ Δt) :=
      ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩
    have habs := hstay_r (t - t₀) hr
    rw [add_sub_cancel] at habs
    exact abs_le.mp habs
  refine ⟨hs_mem, hs_lt, hs_eq, fun hlt ↦ hs_pos (by simpa only [add_zero] using hlt), hstay,
    isQuadraticODESolOn_chuaMiddleODE_of_mem p x₀ hstay⟩

/-- Exact FGBFI series representation up to the switching plane `t₀ + s_pl` and flow gluing
`chuaSolution p x₀ (t₀ + s_pl + r) = chuaSolution p (chuaSolution p x₀ (t₀ + s_pl)) r` when
`chuaMiddleExitTime p x₀ t₀ Δt ≤ fgbfiTau (chuaMiddleODE p) (chuaSolution p x₀ t₀) δ`. -/
theorem chuaMiddleExitTime_fgbfiSeries_glue (p : ChuaParams) (x₀ : EuclideanSpace ℝ (Fin 3))
    {t₀ Δt δ : ℝ} (hΔt : 0 ≤ Δt) (hδ : 0 < δ) (hin : |chuaSolution p x₀ t₀ 0| ≤ 1)
    (hout : 1 < |chuaSolution p x₀ (t₀ + Δt) 0|)
    (hle : chuaMiddleExitTime p x₀ t₀ Δt ≤ fgbfiTau (chuaMiddleODE p) (chuaSolution p x₀ t₀) δ) :
    let s := chuaMiddleExitTime p x₀ t₀ Δt
    let x_pl := fgbfiSeries (chuaMiddleODE p) (chuaSolution p x₀ t₀) s
    EqOn (chuaSolution p x₀)
      (fun t ↦ fgbfiSeries (chuaMiddleODE p) (chuaSolution p x₀ t₀) (t - t₀))
      (Icc t₀ (t₀ + s)) ∧
      |x_pl 0| = 1 ∧
      ∀ r : ℝ, chuaSolution p x₀ (t₀ + s + r) = chuaSolution p x_pl r := by
  obtain ⟨hs_mem, -, hs_eq, -, hstay, -⟩ := chuaMiddleExitTime_spec p x₀ hΔt hin hout
  set s := chuaMiddleExitTime p x₀ t₀ Δt
  have hsub : Icc t₀ (t₀ + s) ⊆
      Icc (t₀ - fgbfiTau (chuaMiddleODE p) (chuaSolution p x₀ t₀) δ)
        (t₀ + fgbfiTau (chuaMiddleODE p) (chuaSolution p x₀ t₀) δ) := fun t ht ↦
    ⟨by linarith [ht.1, fgbfiTau_pos (chuaMiddleODE p) (chuaSolution p x₀ t₀) hδ],
     by linarith [ht.2, hle]⟩
  have heq := (chuaSolution_eq_fgbfiSeries_middle p x₀
    ⟨le_rfl, le_add_of_nonneg_right hs_mem.1⟩ hδ hsub hstay).1
  have hxpl : chuaSolution p x₀ (t₀ + s) =
      fgbfiSeries (chuaMiddleODE p) (chuaSolution p x₀ t₀) s := by
    have h := heq ⟨le_add_of_nonneg_right hs_mem.1, le_rfl⟩
    simpa only [add_sub_cancel_left] using h
  refine ⟨heq, ?_, fun r ↦ ?_⟩
  · rw [← hxpl]
    exact hs_eq
  · rw [← hxpl, chuaSolution_add]

/-- Switching-plane characterization for `chuaLeftExitTime`: when `chuaSolution p x₀ t₀ 0 ≤ -1`
and `-1 < chuaSolution p x₀ (t₀ + Δt) 0` (`0 ≤ Δt`), `s_pl = chuaLeftExitTime p x₀ t₀ Δt`
satisfies `s_pl ∈ [0, Δt)`, `x(t₀ + s_pl) 0 = -1`, `x(t) 0 ≤ -1` on `[t₀, t₀ + s_pl]`, and
`IsQuadraticODESolOn (chuaLeftODE p)` on `[t₀, t₀ + s_pl]`. -/
theorem chuaLeftExitTime_spec (p : ChuaParams) (x₀ : EuclideanSpace ℝ (Fin 3)) {t₀ Δt : ℝ}
    (hΔt : 0 ≤ Δt) (hin : chuaSolution p x₀ t₀ 0 ≤ -1)
    (hout : -1 < chuaSolution p x₀ (t₀ + Δt) 0) :
    let s := chuaLeftExitTime p x₀ t₀ Δt
    s ∈ Icc 0 Δt ∧ s < Δt ∧ chuaSolution p x₀ (t₀ + s) 0 = -1 ∧
      (chuaSolution p x₀ t₀ 0 < -1 → 0 < s) ∧
      (∀ t ∈ Icc t₀ (t₀ + s), chuaSolution p x₀ t 0 ≤ -1) ∧
      IsQuadraticODESolOn (chuaLeftODE p) (chuaSolution p x₀) (Icc t₀ (t₀ + s)) := by
  have hg : ContinuousOn (fun r : ℝ ↦ chuaSolution p x₀ (t₀ + r) 0) (Icc 0 Δt) :=
    (continuous_chuaCoord0 p x₀ t₀).continuousOn
  have hin0 : chuaSolution p x₀ (t₀ + 0) 0 ≤ -1 := by simpa only [add_zero] using hin
  obtain ⟨hs_mem, hs_lt, hs_eq, hs_pos, hstay_r⟩ := first_crossing_spec hΔt hg hin0 hout
  have hstay : ∀ t ∈ Icc t₀ (t₀ + chuaLeftExitTime p x₀ t₀ Δt), chuaSolution p x₀ t 0 ≤ -1 :=
    fun t ht ↦ by
      have hr : t - t₀ ∈ Icc 0 (chuaLeftExitTime p x₀ t₀ Δt) :=
        ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩
      have hle := hstay_r (t - t₀) hr
      rwa [add_sub_cancel] at hle
  refine ⟨hs_mem, hs_lt, hs_eq, fun hlt ↦ hs_pos (by simpa only [add_zero] using hlt), hstay,
    isQuadraticODESolOn_chuaLeftODE_of_mem p x₀ hstay⟩

/-- Switching-plane characterization for `chuaRightExitTime`: when `1 ≤ chuaSolution p x₀ t₀ 0`
and `chuaSolution p x₀ (t₀ + Δt) 0 < 1` (`0 ≤ Δt`), `s_pl = chuaRightExitTime p x₀ t₀ Δt`
satisfies `s_pl ∈ [0, Δt)`, `x(t₀ + s_pl) 0 = 1`, `1 ≤ x(t) 0` on `[t₀, t₀ + s_pl]`, and
`IsQuadraticODESolOn (chuaRightODE p)` on `[t₀, t₀ + s_pl]`. -/
theorem chuaRightExitTime_spec (p : ChuaParams) (x₀ : EuclideanSpace ℝ (Fin 3)) {t₀ Δt : ℝ}
    (hΔt : 0 ≤ Δt) (hin : 1 ≤ chuaSolution p x₀ t₀ 0)
    (hout : chuaSolution p x₀ (t₀ + Δt) 0 < 1) :
    let s := chuaRightExitTime p x₀ t₀ Δt
    s ∈ Icc 0 Δt ∧ s < Δt ∧ chuaSolution p x₀ (t₀ + s) 0 = 1 ∧
      (1 < chuaSolution p x₀ t₀ 0 → 0 < s) ∧
      (∀ t ∈ Icc t₀ (t₀ + s), 1 ≤ chuaSolution p x₀ t 0) ∧
      IsQuadraticODESolOn (chuaRightODE p) (chuaSolution p x₀) (Icc t₀ (t₀ + s)) := by
  have hg : ContinuousOn (fun r : ℝ ↦ -chuaSolution p x₀ (t₀ + r) 0) (Icc 0 Δt) :=
    (continuous_chuaCoord0 p x₀ t₀).neg.continuousOn
  have hin0 : -chuaSolution p x₀ (t₀ + 0) 0 ≤ -1 := by
    simpa only [add_zero] using neg_le_neg hin
  obtain ⟨hs_mem, hs_lt, hs_eq, hs_pos, hstay_r⟩ :=
    first_crossing_spec hΔt hg hin0 (neg_lt_neg hout)
  have hstay : ∀ t ∈ Icc t₀ (t₀ + chuaRightExitTime p x₀ t₀ Δt), 1 ≤ chuaSolution p x₀ t 0 :=
    fun t ht ↦ by
      have hr : t - t₀ ∈ Icc 0 (chuaRightExitTime p x₀ t₀ Δt) :=
        ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩
      have hle := hstay_r (t - t₀) hr
      rw [add_sub_cancel] at hle
      linarith
  have hs_eq' : chuaSolution p x₀ (t₀ + chuaRightExitTime p x₀ t₀ Δt) 0 = 1 := by
    change -chuaSolution p x₀ (t₀ + chuaRightExitTime p x₀ t₀ Δt) 0 = -1 at hs_eq
    linarith
  refine ⟨hs_mem, hs_lt, hs_eq', fun hlt ↦ hs_pos (by simpa only [add_zero] using neg_lt_neg hlt),
    hstay, isQuadraticODESolOn_chuaRightODE_of_mem p x₀ hstay⟩

/-- Exact FGBFI series representation up to the left switching plane `x₁ = -1` and flow gluing
`chuaSolution p x₀ (t₀ + s_pl + r) = chuaSolution p x_pl r` when
`chuaLeftExitTime p x₀ t₀ Δt ≤ fgbfiTau (chuaLeftODE p) (chuaSolution p x₀ t₀) δ`. -/
theorem chuaLeftExitTime_fgbfiSeries_glue (p : ChuaParams) (x₀ : EuclideanSpace ℝ (Fin 3))
    {t₀ Δt δ : ℝ} (hΔt : 0 ≤ Δt) (hδ : 0 < δ) (hin : chuaSolution p x₀ t₀ 0 ≤ -1)
    (hout : -1 < chuaSolution p x₀ (t₀ + Δt) 0)
    (hle : chuaLeftExitTime p x₀ t₀ Δt ≤ fgbfiTau (chuaLeftODE p) (chuaSolution p x₀ t₀) δ) :
    let s := chuaLeftExitTime p x₀ t₀ Δt
    let x_pl := fgbfiSeries (chuaLeftODE p) (chuaSolution p x₀ t₀) s
    EqOn (chuaSolution p x₀)
      (fun t ↦ fgbfiSeries (chuaLeftODE p) (chuaSolution p x₀ t₀) (t - t₀))
      (Icc t₀ (t₀ + s)) ∧
      x_pl 0 = -1 ∧
      ∀ r : ℝ, chuaSolution p x₀ (t₀ + s + r) = chuaSolution p x_pl r := by
  obtain ⟨hs_mem, -, hs_eq, -, hstay, -⟩ := chuaLeftExitTime_spec p x₀ hΔt hin hout
  set s := chuaLeftExitTime p x₀ t₀ Δt
  have hsub : Icc t₀ (t₀ + s) ⊆
      Icc (t₀ - fgbfiTau (chuaLeftODE p) (chuaSolution p x₀ t₀) δ)
        (t₀ + fgbfiTau (chuaLeftODE p) (chuaSolution p x₀ t₀) δ) := fun t ht ↦
    ⟨by linarith [ht.1, fgbfiTau_pos (chuaLeftODE p) (chuaSolution p x₀ t₀) hδ],
     by linarith [ht.2, hle]⟩
  have heq := (chuaSolution_eq_fgbfiSeries_left p x₀
    ⟨le_rfl, le_add_of_nonneg_right hs_mem.1⟩ hδ hsub hstay).1
  have hxpl : chuaSolution p x₀ (t₀ + s) =
      fgbfiSeries (chuaLeftODE p) (chuaSolution p x₀ t₀) s := by
    have h := heq ⟨le_add_of_nonneg_right hs_mem.1, le_rfl⟩
    simpa only [add_sub_cancel_left] using h
  refine ⟨heq, ?_, fun r ↦ ?_⟩
  · rw [← hxpl]
    exact hs_eq
  · rw [← hxpl, chuaSolution_add]

/-- Exact FGBFI series representation up to the right switching plane `x₁ = 1` and flow gluing
`chuaSolution p x₀ (t₀ + s_pl + r) = chuaSolution p x_pl r` when
`chuaRightExitTime p x₀ t₀ Δt ≤ fgbfiTau (chuaRightODE p) (chuaSolution p x₀ t₀) δ`. -/
theorem chuaRightExitTime_fgbfiSeries_glue (p : ChuaParams) (x₀ : EuclideanSpace ℝ (Fin 3))
    {t₀ Δt δ : ℝ} (hΔt : 0 ≤ Δt) (hδ : 0 < δ) (hin : 1 ≤ chuaSolution p x₀ t₀ 0)
    (hout : chuaSolution p x₀ (t₀ + Δt) 0 < 1)
    (hle : chuaRightExitTime p x₀ t₀ Δt ≤ fgbfiTau (chuaRightODE p) (chuaSolution p x₀ t₀) δ) :
    let s := chuaRightExitTime p x₀ t₀ Δt
    let x_pl := fgbfiSeries (chuaRightODE p) (chuaSolution p x₀ t₀) s
    EqOn (chuaSolution p x₀)
      (fun t ↦ fgbfiSeries (chuaRightODE p) (chuaSolution p x₀ t₀) (t - t₀))
      (Icc t₀ (t₀ + s)) ∧
      x_pl 0 = 1 ∧
      ∀ r : ℝ, chuaSolution p x₀ (t₀ + s + r) = chuaSolution p x_pl r := by
  obtain ⟨hs_mem, -, hs_eq, -, hstay, -⟩ := chuaRightExitTime_spec p x₀ hΔt hin hout
  set s := chuaRightExitTime p x₀ t₀ Δt
  have hsub : Icc t₀ (t₀ + s) ⊆
      Icc (t₀ - fgbfiTau (chuaRightODE p) (chuaSolution p x₀ t₀) δ)
        (t₀ + fgbfiTau (chuaRightODE p) (chuaSolution p x₀ t₀) δ) := fun t ht ↦
    ⟨by linarith [ht.1, fgbfiTau_pos (chuaRightODE p) (chuaSolution p x₀ t₀) hδ],
     by linarith [ht.2, hle]⟩
  have heq := (chuaSolution_eq_fgbfiSeries_right p x₀
    ⟨le_rfl, le_add_of_nonneg_right hs_mem.1⟩ hδ hsub hstay).1
  have hxpl : chuaSolution p x₀ (t₀ + s) =
      fgbfiSeries (chuaRightODE p) (chuaSolution p x₀ t₀) s := by
    have h := heq ⟨le_add_of_nonneg_right hs_mem.1, le_rfl⟩
    simpa only [add_sub_cancel_left] using h
  refine ⟨heq, ?_, fun r ↦ ?_⟩
  · rw [← hxpl]
    exact hs_eq
  · rw [← hxpl, chuaSolution_add]

/-- Two-regime FGBFI switching from `chuaMiddleODE` across `x₁ = ±1` into `chuaRightODE` (at
`x₁ = 1`) or `chuaLeftODE` (at `x₁ = -1`). -/
theorem chuaMiddleExitTime_fgbfiSeries_twoRegime (p : ChuaParams) (x₀ : EuclideanSpace ℝ (Fin 3))
    {t₀ Δt δ r : ℝ} (hΔt : 0 ≤ Δt) (hδ : 0 < δ) (hr : 0 ≤ r)
    (hin : |chuaSolution p x₀ t₀ 0| ≤ 1)
    (hout : 1 < |chuaSolution p x₀ (t₀ + Δt) 0|)
    (hle : chuaMiddleExitTime p x₀ t₀ Δt ≤ fgbfiTau (chuaMiddleODE p) (chuaSolution p x₀ t₀) δ) :
    let s := chuaMiddleExitTime p x₀ t₀ Δt
    let x_pl := fgbfiSeries (chuaMiddleODE p) (chuaSolution p x₀ t₀) s
    (x_pl 0 = 1 →
      r ≤ fgbfiTau (chuaRightODE p) x_pl δ →
      (∀ u ∈ Icc 0 r, 1 ≤ chuaSolution p x_pl u 0) →
      chuaSolution p x₀ (t₀ + s + r) = fgbfiSeries (chuaRightODE p) x_pl r) ∧
    (x_pl 0 = -1 →
      r ≤ fgbfiTau (chuaLeftODE p) x_pl δ →
      (∀ u ∈ Icc 0 r, chuaSolution p x_pl u 0 ≤ -1) →
      chuaSolution p x₀ (t₀ + s + r) = fgbfiSeries (chuaLeftODE p) x_pl r) := by
  obtain ⟨-, -, hglue⟩ := chuaMiddleExitTime_fgbfiSeries_glue p x₀ hΔt hδ hin hout hle
  set s := chuaMiddleExitTime p x₀ t₀ Δt
  set x_pl := fgbfiSeries (chuaMiddleODE p) (chuaSolution p x₀ t₀) s
  refine ⟨fun _ hr_tau hstayR ↦ ?_, fun _ hr_tau hstayL ↦ ?_⟩
  · rw [hglue r]
    have hsub : Icc 0 r ⊆
        Icc (0 - fgbfiTau (chuaRightODE p) (chuaSolution p x_pl 0) δ)
          (0 + fgbfiTau (chuaRightODE p) (chuaSolution p x_pl 0) δ) := fun u hu ↦ by
      rw [chuaSolution_zero]
      exact ⟨by linarith [hu.1, fgbfiTau_pos (chuaRightODE p) x_pl hδ],
        by linarith [hu.2, hr_tau]⟩
    have heq := (chuaSolution_eq_fgbfiSeries_right p x_pl ⟨le_rfl, hr⟩ hδ hsub hstayR).1
      ⟨hr, le_rfl⟩
    simpa only [chuaSolution_zero, sub_zero] using heq
  · rw [hglue r]
    have hsub : Icc 0 r ⊆
        Icc (0 - fgbfiTau (chuaLeftODE p) (chuaSolution p x_pl 0) δ)
          (0 + fgbfiTau (chuaLeftODE p) (chuaSolution p x_pl 0) δ) := fun u hu ↦ by
      rw [chuaSolution_zero]
      exact ⟨by linarith [hu.1, fgbfiTau_pos (chuaLeftODE p) x_pl hδ],
        by linarith [hu.2, hr_tau]⟩
    have heq := (chuaSolution_eq_fgbfiSeries_left p x_pl ⟨le_rfl, hr⟩ hδ hsub hstayL).1
      ⟨hr, le_rfl⟩
    simpa only [chuaSolution_zero, sub_zero] using heq

/-- First crossing time `t_pl ∈ [0, Δt)` of the `N`-th FGBFI partial-sum polynomial across
`x₁ = ±1` and geometric remainder bound against `chuaSolution p x₀ t_pl`. -/
theorem exists_fgbfiPartialSum_crossing (p : ChuaParams) (x₀ : EuclideanSpace ℝ (Fin 3))
    (N : ℕ) {Δt δ : ℝ} (hΔt : 0 ≤ Δt) (hδ : 0 < δ)
    (hstep : Δt ≤ fgbfiTau (chuaMiddleODE p) x₀ δ)
    (hin : |fgbfiPartialSum (chuaMiddleODE p) x₀ N 0 0| ≤ 1)
    (hout : 1 < |fgbfiPartialSum (chuaMiddleODE p) x₀ N Δt 0|) :
    ∃ t_pl ∈ Ico 0 Δt,
      |fgbfiPartialSum (chuaMiddleODE p) x₀ N t_pl 0| = 1 ∧
      ((∀ t ∈ Icc 0 t_pl, -1 ≤ chuaSolution p x₀ t 0 ∧ chuaSolution p x₀ t 0 ≤ 1) →
        ‖fgbfiPartialSum (chuaMiddleODE p) x₀ N t_pl - chuaSolution p x₀ t_pl‖ ≤
          (t_pl * fgbfiH2 (chuaMiddleODE p) x₀) ^ (N + 1) /
            (1 - t_pl * fgbfiH2 (chuaMiddleODE p) x₀)) := by
  have hcont_ps : Continuous (fun t : ℝ ↦ fgbfiPartialSum (chuaMiddleODE p) x₀ N t) := by
    rw [fgbfiPartialSum_def]
    fun_prop
  have hg : ContinuousOn (fun t : ℝ ↦ |fgbfiPartialSum (chuaMiddleODE p) x₀ N t 0|) (Icc 0 Δt) :=
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp hcont_ps).abs.continuousOn
  obtain ⟨ht_mem, ht_lt, ht_eq, -, -⟩ := first_crossing_spec hΔt hg hin hout
  refine ⟨_, ⟨ht_mem.1, ht_lt⟩, ht_eq, fun hstay ↦ ?_⟩
  set t_pl := sInf {r ∈ Icc 0 Δt | 1 ≤ |fgbfiPartialSum (chuaMiddleODE p) x₀ N r 0|}
  have hsub : Icc 0 t_pl ⊆
      Icc (0 - fgbfiTau (chuaMiddleODE p) (chuaSolution p x₀ 0) δ)
        (0 + fgbfiTau (chuaMiddleODE p) (chuaSolution p x₀ 0) δ) := fun t ht ↦ by
    rw [chuaSolution_zero]
    exact ⟨by linarith [ht.1, fgbfiTau_pos (chuaMiddleODE p) x₀ hδ],
      by linarith [ht.2, ht_mem.2, hstep]⟩
  have herr := (chuaSolution_eq_fgbfiSeries_middle p x₀
    ⟨le_rfl, ht_mem.1⟩ hδ hsub hstay).2 N ⟨ht_mem.1, le_rfl⟩
  rw [chuaSolution_zero, sub_zero, abs_of_nonneg ht_mem.1, norm_sub_rev] at herr
  exact herr

end SwitchingPlanes

/-! ### 4. Concrete Non-Vacuity Witness (Kuznetsov Parameters Crossing `x₁ = 1`) -/

section Witness

/-- Standard Chua parameter tuple `(ρ, θ, χ, m₀, m₁) = (10, 15, 0, -8/7, -5/7)`. -/
def kuznetsovChuaParams : ChuaParams where
  ρ := 10
  θ := 15
  χ := 0
  m₀ := -8 / 7
  m₁ := -5 / 7

private lemma kuznetsovChuaParams_local_bounds {x₀ y : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ = vec3 (49 / 50) 1 0) (hy : ‖y - x₀‖ ≤ 1 / 2) :
    5 ≤ chuaField kuznetsovChuaParams y 0 ∧ ‖chuaField kuznetsovChuaParams y‖ ≤ 54 := by
  subst hx₀
  have h0 : |y 0 - 49 / 50| ≤ 1 / 2 := by
    have h := (PiLp.norm_apply_le (y - vec3 (49 / 50) 1 0) 0).trans hy
    simpa [Real.norm_eq_abs] using h
  have h1 : |y 1 - 1| ≤ 1 / 2 := by
    have h := (PiLp.norm_apply_le (y - vec3 (49 / 50) 1 0) 1).trans hy
    simpa [Real.norm_eq_abs] using h
  have h2 : |y 2 - 0| ≤ 1 / 2 := by
    have h := (PiLp.norm_apply_le (y - vec3 (49 / 50) 1 0) 2).trans hy
    simpa [Real.norm_eq_abs] using h
  obtain ⟨hy0_lo, hy0_hi⟩ := abs_le.mp h0
  obtain ⟨hy1_lo, hy1_hi⟩ := abs_le.mp h1
  obtain ⟨hy2_lo, hy2_hi⟩ := abs_le.mp h2
  have hc0_eq : chuaField kuznetsovChuaParams y 0 =
      10 * (y 1 - (2 / 7) * y 0) - 10 * chuaPhi kuznetsovChuaParams (y 0) := by
    rw [chuaField_apply, vec3_zero]
    simp only [kuznetsovChuaParams]
    ring
  have hphi_val : 5 ≤ chuaField kuznetsovChuaParams y 0 ∧
      |chuaField kuznetsovChuaParams y 0| ≤ 25 := by
    rcases le_or_gt (y 0) 1 with hy0_le | hy0_gt
    · have hphi : chuaPhi kuznetsovChuaParams (y 0) = (-3 / 7) * y 0 := by
        rw [chuaPhi_of_mem_Icc kuznetsovChuaParams (by linarith) hy0_le]
        simp only [kuznetsovChuaParams]
        ring
      rw [hc0_eq, hphi]
      constructor
      · linarith
      · rw [abs_le]
        constructor <;> linarith
    · have hphi : chuaPhi kuznetsovChuaParams (y 0) = -3 / 7 := by
        rw [chuaPhi_of_one_le kuznetsovChuaParams hy0_gt.le]
        simp only [kuznetsovChuaParams]
        ring
      rw [hc0_eq, hphi]
      constructor
      · linarith
      · rw [abs_le]
        constructor <;> linarith
  have hc1 : |chuaField kuznetsovChuaParams y 1| ≤ 4 := by
    rw [chuaField_apply, vec3_one, abs_le]
    constructor <;> linarith
  have hc2 : |chuaField kuznetsovChuaParams y 2| ≤ 25 := by
    rw [chuaField_apply, vec3_two]
    simp only [kuznetsovChuaParams, zero_mul, add_zero, abs_neg, abs_mul]
    have h15 : |(15 : ℝ)| = 15 := abs_of_pos (by norm_num)
    have hy1_abs : |y 1| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  have hnorm : ‖chuaField kuznetsovChuaParams y‖ ≤
      |chuaField kuznetsovChuaParams y 0| + |chuaField kuznetsovChuaParams y 1| +
        |chuaField kuznetsovChuaParams y 2| :=
    norm_fin3_le_sum_abs _
  exact ⟨hphi_val.1, by linarith⟩

private lemma kuznetsovChuaParams_middle_tau_gt :
    1 / 110 < fgbfiTau (chuaMiddleODE kuznetsovChuaParams) (vec3 (49 / 50) 1 0) 1 := by
  let S := chuaMiddleODE kuznetsovChuaParams
  let x₀ := vec3 (49 / 50) 1 0
  have hmu0 : S.mu = 0 := by
    rw [QuadraticODE.mu_def]
    have hq0 : ∀ p : Fin 3, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S.q p)‖₊ = 0 := fun p ↦ by
      simp [S, chuaMiddleODE_q]
    simp [hq0]
  have hb0 : ‖S.b0‖ = 0 := by
    simp [S, chuaMiddleODE_b0]
  have hb1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ ≤ 21 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have heval : Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1 x = S.eval x := by
      rw [Matrix.toEuclideanCLM_apply, S.eval_eq, chuaMiddleODE_b0, zero_add]
      have hphi : S.phi x = 0 := by
        ext p
        rw [S.phi_apply_coord, chuaMiddleODE_q]
        simp
      rw [hphi, add_zero]
    rw [heval, chuaMiddleODE_eval]
    have hsq : ‖vec3 (kuznetsovChuaParams.ρ * (x 1 - (kuznetsovChuaParams.m₀ + 1) * x 0))
        (x 0 - x 1 + x 2) (-(kuznetsovChuaParams.θ * x 1 + kuznetsovChuaParams.χ * x 2))‖ ^ 2 ≤
        (21 * ‖x‖) ^ 2 := by
      rw [norm_sq_vec3]
      have hxsq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
      simp only [kuznetsovChuaParams, zero_mul, add_zero]
      nlinarith [sq_nonneg (x 0 - 10 * x 1), sq_nonneg (x 0 + x 1),
        sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2), sq_nonneg (x 0), sq_nonneg (x 1),
        sq_nonneg (x 2)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) (norm_nonneg x)) hsq
  have hx_lo : 1 < ‖x₀‖ := by
    have hsq : (1 : ℝ) ^ 2 < ‖x₀‖ ^ 2 := by
      dsimp only [x₀]
      rw [norm_sq_vec3]
      norm_num
    nlinarith [norm_nonneg x₀]
  have hx_hi : ‖x₀‖ ≤ 3 / 2 := by
    have hsq : ‖x₀‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      dsimp only [x₀]
      rw [norm_sq_vec3]
      norm_num
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
  have hh2 : fgbfiH2 S x₀ ≤ 63 / 2 := by
    rw [fgbfiH2_of_one_lt S hx_lo, hb0, hmu0]
    nlinarith [norm_nonneg x₀]
  rw [fgbfiTau_apply]
  rw [show (1 / 110 : ℝ) < 1 / (fgbfiH2 S x₀ + 1) ↔ fgbfiH2 S x₀ + 1 < 110 by
    exact one_div_lt_one_div (by norm_num) (by linarith [fgbfiH2_nonneg S x₀])]
  linarith

/-- Active non-vacuity witness: for `kuznetsovChuaParams` `(10, 15, 0, -8/7, -5/7)` starting at
`x₀ = vec3 (49 / 50) 1 0` in the middle strip `(-1, 1)`, the trajectory crosses `x₁ = 1` before
`Δt = 1 / 110 < fgbfiTau (chuaMiddleODE p) x₀ 1`, with exact `fgbfiSeries` representation up to
the crossing time `s_pl` and exact post-crossing continuation. -/
theorem kuznetsovChuaParams_crossing_witness :
    let p := kuznetsovChuaParams
    let x₀ := vec3 (49 / 50) 1 0
    let Δt : ℝ := 1 / 110
    let s_pl := chuaMiddleExitTime p x₀ 0 Δt
    (-1) < x₀ 0 ∧ x₀ 0 < 1 ∧ 1 < chuaSolution p x₀ Δt 0 ∧
      0 < s_pl ∧ s_pl < Δt ∧ Δt < fgbfiTau (chuaMiddleODE p) x₀ 1 ∧
      chuaSolution p x₀ s_pl 0 = 1 ∧
      EqOn (chuaSolution p x₀) (fgbfiSeries (chuaMiddleODE p) x₀) (Icc 0 s_pl) ∧
      (∀ r : ℝ,
        chuaSolution p x₀ (s_pl + r) =
          chuaSolution p (fgbfiSeries (chuaMiddleODE p) x₀ s_pl) r) := by
  intro p x₀ Δt s_pl
  let γ := chuaSolution p x₀
  have hstay_ball : ∀ t ∈ Icc 0 Δt, ‖γ t - x₀‖ ≤ 1 / 2 := by
    intro t ht
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {s ∈ Icc 0 t | 1 / 2 ≤ ‖γ s - x₀‖}
    have hcont_norm : ContinuousOn (fun s ↦ ‖γ s - x₀‖) (Icc 0 t) :=
      ((continuous_chuaSolution p x₀).sub continuous_const).norm.continuousOn
    have hS_closed : IsClosed S :=
      hcont_norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_ne : S.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, hnot.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let s₀ : ℝ := sInf S
    have hs₀_mem : s₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_mem.1.1 fun hEq ↦ by
      have h0 : ‖γ 0 - x₀‖ = 0 := by simp [γ, x₀]
      have hs0_val : ‖γ s₀ - x₀‖ = ‖γ 0 - x₀‖ := congrArg (fun u ↦ ‖γ u - x₀‖) hEq.symm
      linarith [hs₀_mem.2, h0]
    have hball_sub : ∀ u ∈ Icc 0 s₀, ‖γ u - x₀‖ ≤ 1 / 2 := by
      intro u hu
      rcases eq_or_lt_of_le hu.2 with rfl | hult
      · have hbefore : ∀ r ∈ Ico 0 s₀, ‖γ r - x₀‖ < 1 / 2 := fun r hr ↦ by
          by_contra hge
          push Not at hge
          exact (not_le_of_gt hr.2) (csInf_le hS_bdd ⟨⟨hr.1, hr.2.le.trans hs₀_mem.1.2⟩, hge⟩)
        have htend : Tendsto (fun r ↦ ‖γ r - x₀‖) (𝓝[<] s₀) (𝓝 ‖γ s₀ - x₀‖) :=
          ((continuous_chuaSolution p x₀).sub continuous_const).norm.continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
        exact le_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsLT hs₀_pos)
          fun r hr ↦ (hbefore r ⟨hr.1.le, hr.2⟩).le)
      · by_contra hge
        push Not at hge
        exact (not_le_of_gt hult)
          (csInf_le hS_bdd ⟨⟨hu.1, hu.2.trans hs₀_mem.1.2⟩, hge.le⟩)
    have hv_cont : ContinuousOn (fun u ↦ chuaField p (γ u)) (uIcc 0 s₀) :=
      ((lipschitzWith_chuaField p).continuous.comp (continuous_chuaSolution p x₀)).continuousOn
    have hftc : γ s₀ - x₀ = ∫ u in (0 : ℝ)..s₀, chuaField p (γ u) := by
      simpa [γ, chuaSolution_zero] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hasDerivAt_chuaSolution p x₀ u)
          hv_cont.intervalIntegrable).symm
    have hnorm_le : ‖γ s₀ - x₀‖ ≤ ∫ u in (0 : ℝ)..s₀, (54 : ℝ) := by
      rw [hftc]
      refine (intervalIntegral.norm_integral_le_integral_norm hs₀_pos.le).trans ?_
      refine intervalIntegral.integral_mono_on hs₀_pos.le hv_cont.norm.intervalIntegrable
        intervalIntegrable_const fun u hu ↦ ?_
      exact (kuznetsovChuaParams_local_bounds rfl (hball_sub u hu)).2
    have hint_54 : ∫ _u in (0 : ℝ)..s₀, (54 : ℝ) = 54 * s₀ := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
    have hs₀_le_Δt : s₀ ≤ Δt := hs₀_mem.1.2.trans ht.2
    have h54 : 54 * s₀ ≤ 54 / 110 := by
      dsimp only [Δt] at hs₀_le_Δt
      linarith
    linarith [hs₀_mem.2, hnorm_le, hint_54, h54]
  have hderiv0 : ∀ u ∈ Icc 0 Δt, (5 : ℝ) ≤ chuaField p (γ u) 0 := fun u hu ↦
    (kuznetsovChuaParams_local_bounds rfl (hstay_ball u hu)).1
  have hftc0 : γ Δt 0 - γ 0 0 = ∫ u in (0 : ℝ)..Δt, chuaField p (γ u) 0 := by
    have hv0_cont : ContinuousOn (fun u ↦ chuaField p (γ u) 0) (uIcc 0 Δt) :=
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp
        ((lipschitzWith_chuaField p).continuous.comp (continuous_chuaSolution p x₀))).continuousOn
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hasDerivAt_coord (hasDerivAt_chuaSolution p x₀ u) 0)
      hv0_cont.intervalIntegrable).symm
  have hlow0 : ∫ u in (0 : ℝ)..Δt, (5 : ℝ) ≤ ∫ u in (0 : ℝ)..Δt, chuaField p (γ u) 0 := by
    have hv0_cont : ContinuousOn (fun u ↦ chuaField p (γ u) 0) (uIcc 0 Δt) :=
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp
        ((lipschitzWith_chuaField p).continuous.comp (continuous_chuaSolution p x₀))).continuousOn
    exact intervalIntegral.integral_mono_on (by norm_num [Δt])
      intervalIntegrable_const hv0_cont.intervalIntegrable hderiv0
  have hint5 : ∫ _u in (0 : ℝ)..Δt, (5 : ℝ) = 5 / 110 := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    dsimp only [Δt]
    ring
  have hγΔ : 1 < γ Δt 0 := by
    have hγ0_val : γ 0 0 = 49 / 50 := by simp [γ, x₀]
    linarith
  have hin0 : |chuaSolution p x₀ 0 0| ≤ 1 := by simp [x₀]; norm_num
  have hlt0 : |chuaSolution p x₀ 0 0| < 1 := by simp [x₀]; norm_num
  have hout0 : 1 < |chuaSolution p x₀ (0 + Δt) 0| := by
    rw [zero_add]
    exact hγΔ.trans_le (le_abs_self _)
  obtain ⟨hs_mem, hs_lt, hs_eq, hs_pos, hstay_mid, -⟩ :=
    chuaMiddleExitTime_spec p x₀ (t₀ := 0) (by norm_num [Δt]) hin0 hout0
  have hs_pos' : 0 < s_pl := hs_pos hlt0
  have htau : Δt < fgbfiTau (chuaMiddleODE p) x₀ 1 := kuznetsovChuaParams_middle_tau_gt
  have hle_tau : s_pl ≤ fgbfiTau (chuaMiddleODE p) (chuaSolution p x₀ 0) 1 := by
    rw [chuaSolution_zero]
    exact hs_lt.le.trans htau.le
  obtain ⟨hglue_eq, -, hglue_add⟩ :=
    chuaMiddleExitTime_fgbfiSeries_glue p x₀ (t₀ := 0) (by norm_num [Δt]) zero_lt_one hin0 hout0
      hle_tau
  have hs_eq_one : γ s_pl 0 = 1 := by
    have hmem_s : s_pl ∈ Icc 0 (0 + s_pl) := ⟨hs_mem.1, by linarith⟩
    have hmid := hstay_mid s_pl hmem_s
    have habs : |γ s_pl 0| = 1 := by simpa [γ, zero_add] using hs_eq
    rcases abs_eq zero_le_one |>.mp habs with hpos1 | hneg1
    · exact hpos1
    · exfalso
      have hderiv_s : ∀ u ∈ Icc 0 s_pl, (5 : ℝ) ≤ chuaField p (γ u) 0 := fun u hu ↦
        hderiv0 u ⟨hu.1, hu.2.trans hs_mem.2⟩
      have hftc_s : γ s_pl 0 - γ 0 0 = ∫ u in (0 : ℝ)..s_pl, chuaField p (γ u) 0 := by
        have hv0_cont : ContinuousOn (fun u ↦ chuaField p (γ u) 0) (uIcc 0 s_pl) :=
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp
            ((lipschitzWith_chuaField p).continuous.comp
              (continuous_chuaSolution p x₀))).continuousOn
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u _ ↦ hasDerivAt_coord (hasDerivAt_chuaSolution p x₀ u) 0)
          hv0_cont.intervalIntegrable).symm
      have hlow_s : 0 ≤ ∫ u in (0 : ℝ)..s_pl, chuaField p (γ u) 0 :=
        intervalIntegral.integral_nonneg hs_mem.1 fun u hu ↦ by linarith [hderiv_s u hu]
      have hγ0_val : γ 0 0 = 49 / 50 := by simp [γ, x₀]
      linarith
  refine ⟨by simp [x₀]; norm_num, by simp [x₀]; norm_num, hγΔ, hs_pos', hs_lt, htau, hs_eq_one,
    ?_, ?_⟩
  · intro t ht
    have hmem : t ∈ Icc 0 (0 + s_pl) := ⟨ht.1, by linarith [ht.2]⟩
    simpa [chuaSolution_zero, sub_zero] using hglue_eq hmem
  · intro r
    simpa [chuaSolution_zero, zero_add] using hglue_add r

end Witness

end Papers.arxiv_2206_08195

end
