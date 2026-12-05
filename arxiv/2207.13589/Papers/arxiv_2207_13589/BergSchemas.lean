module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Censi, Emilio Frazzoli, Jonathan Lorand, and Gioele Zardini,
"Categorification of Negative Information using Enrichment",
arXiv:2207.13589 (EPTCS 380, 2023, pp. 22-40, doi:10.4204/EPTCS.380.2),
https://arxiv.org/abs/2207.13589.
Original paper copyright (c) 2022-2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2207_13589.BergNategories

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Norphism Lower-Bound Schemas and Sloped-Mountain Witnesses on `Berg`

This module formalizes the four norphism lower-bound schemas on $\mathbf{Berg}_{h,\sigma}$:

1. Non-negativity of path lengths (`0`).
2. Ambient Euclidean distance in `ℝ³` (`dist a.obj.pos b.obj.pos`).
3. Intrinsic geodesic distance on the embedded mountain surface (`mountainDist`).
4. Steepness-altitude bounds (uphill and downhill, together with impossibility regimes and the
   sign counterexample for raw division by `σL < 0`).

It also provides concrete non-vacuous witnesses on the `C¹` sloped mountain `h(x, y) = x / 2`.

## Main declarations

- `Papers.arxiv_2207_13589.Berg.MountainCurve`, `Papers.arxiv_2207_13589.Berg.mountainDist`,
  `Papers.arxiv_2207_13589.Berg.isValidLowerBound_zero`,
  `Papers.arxiv_2207_13589.Berg.dist_pos_le_length`,
  `Papers.arxiv_2207_13589.Berg.isValidLowerBound_edist_pos`,
  `Papers.arxiv_2207_13589.Berg.mountainDist_le_length`,
  `Papers.arxiv_2207_13589.Berg.isValidLowerBound_mountainDist`,
  `Papers.arxiv_2207_13589.Berg.edist_pos_le_mountainDist`.
- `Papers.arxiv_2207_13589.Berg.altitude_upper_bound`,
  `Papers.arxiv_2207_13589.Berg.isValidLowerBound_altitude_upper`,
  `Papers.arxiv_2207_13589.Berg.isEmpty_hom_of_altitude_increase_of_nonpos`,
  `Papers.arxiv_2207_13589.Berg.isValidLowerBound_top_of_altitude_increase_of_nonpos`,
  `Papers.arxiv_2207_13589.Berg.altitude_lower_bound`,
  `Papers.arxiv_2207_13589.Berg.isValidLowerBound_altitude_lower`,
  `Papers.arxiv_2207_13589.Berg.isEmpty_hom_of_altitude_decrease_of_nonneg`,
  `Papers.arxiv_2207_13589.Berg.isValidLowerBound_top_of_altitude_decrease_of_nonneg`,
  `Papers.arxiv_2207_13589.Berg.altitude_downhill_div_neg`,
  `Papers.arxiv_2207_13589.Berg.exists_downhill_div_neg_sloped_mountain`.
- `Papers.arxiv_2207_13589.Berg.exists_optimal_path_sloped_mountain`: non-vacuity witness on
  the `C¹` sloped mountain `h(x, y) = x / 2`.

## Source correspondence

All references are to `arXiv:2207.13589`:

- `50-berg-ex.tex`: , ,
  , ,
  .

## Formalization Notes

- In `50-berg-ex.tex` (`arXiv:2207.13589`, line 332), the downhill altitude schema writes
  `|p¹_z - p²_z| / σL` for `p¹_z - p²_z > 0`; when `σL < 0`, this quantity is strictly negative
  rather than in `ℝ≥0 ∪ {+∞}` (`altitude_downhill_div_neg`,
  `exists_downhill_div_neg_sloped_mountain`), whereas `|p¹_z - p²_z| / |σL|` is the sharp
  positive lower bound (`altitude_lower_bound`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2207_13589.Berg

open CategoryTheory MeasureTheory Set
open scoped ContDiff ENNReal Topology

section NorphismSchemas

/-- A `C¹` curve on $\mathbb{M}_h$ parameterized on `[0, duration]` with `0 ≤ duration` joining
position `p₁` to position `p₂`. -/
@[ext]
structure MountainCurve (h : (ℝ × ℝ) → ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) where
  /-- Duration `τ ≥ 0` of the curve. -/
  duration : ℝ
  /-- Nonnegativity of the duration. -/
  duration_nonneg : 0 ≤ duration
  /-- Underlying curve in `ℝ³`. -/
  curve : ℝ → EuclideanSpace ℝ (Fin 3)
  /-- `C¹` regularity on `[0, duration]`. -/
  contDiffOn : ContDiffOn ℝ 1 curve (Icc 0 duration)
  /-- The curve lies on the mountain surface `z = h(x, y)`. -/
  onMountain : ∀ t ∈ Icc 0 duration, (curve t) 2 = h ((curve t) 0, (curve t) 1)
  /-- Initial point equals `p₁`. -/
  start_eq : curve 0 = p₁
  /-- Terminal point equals `p₂`. -/
  end_eq : curve duration = p₂

/-- Euclidean arc length of a `MountainCurve`. -/
noncomputable def MountainCurve.length {h : (ℝ × ℝ) → ℝ}
    {p₁ p₂ : EuclideanSpace ℝ (Fin 3)} (c : MountainCurve h p₁ p₂) : ℝ :=
  ∫ t in (0 : ℝ)..c.duration, ‖derivWithin c.curve (Icc 0 c.duration) t‖

theorem MountainCurve.length_nonneg {h : (ℝ × ℝ) → ℝ}
    {p₁ p₂ : EuclideanSpace ℝ (Fin 3)} (c : MountainCurve h p₁ p₂) : 0 ≤ c.length :=
  intervalIntegral.integral_nonneg c.duration_nonneg fun _ _ ↦ norm_nonneg _

/-- Intrinsic geodesic distance $d_{\mathbb{M}_h}(p_1, p_2)$ on the mountain surface as the
infimum in `ℝ≥0∞` of Euclidean arc lengths of `C¹` curves on $\mathbb{M}_h$ from `p₁` to `p₂`. -/
noncomputable def mountainDist (h : (ℝ × ℝ) → ℝ)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞ :=
  ⨅ c : MountainCurve h p₁ p₂, ENNReal.ofReal c.length

theorem mountainDist_def (h : (ℝ × ℝ) → ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    mountainDist h p₁ p₂ = ⨅ c : MountainCurve h p₁ p₂, ENNReal.ofReal c.length := rfl

private lemma dist_le_curve_length {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {τ : ℝ}
    (hτ : 0 < τ) (hcontDiff : ContDiffOn ℝ 1 γ (Icc 0 τ)) :
    dist (γ 0) (γ τ) ≤ ∫ t in (0 : ℝ)..τ, ‖derivWithin γ (Icc 0 τ) t‖ := by
  have hint : IntervalIntegrable (derivWithin γ (Icc 0 τ)) volume 0 τ :=
    (hcontDiff.continuousOn_derivWithin (uniqueDiffOn_Icc hτ) le_rfl).intervalIntegrable_of_Icc
      hτ.le
  have hderiv : ∀ t ∈ Ioo 0 τ, HasDerivAt γ (derivWithin γ (Icc 0 τ) t) t := fun t ht ↦
    ((hcontDiff.differentiableOn_one t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hftc : ∫ t in (0 : ℝ)..τ, derivWithin γ (Icc 0 τ) t = γ τ - γ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.le hcontDiff.continuousOn hderiv hint
  rw [dist_comm, dist_eq_norm, ← hftc]
  exact intervalIntegral.norm_integral_le_integral_norm hτ.le

theorem mountainDist_self {h : (ℝ × ℝ) → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ Mountain h) : mountainDist h p p = 0 := by
  let c : MountainCurve h p p :=
    { duration := 0, duration_nonneg := le_rfl, curve := fun _ ↦ p,
      contDiffOn := contDiff_const.contDiffOn,
      onMountain := fun _ _ ↦ (mem_mountain_iff h p).mp hp, start_eq := rfl, end_eq := rfl }
  have hle : mountainDist h p p ≤ ENNReal.ofReal c.length := iInf_le _ c
  have hlen : c.length = 0 := by
    have hdur : c.duration = 0 := rfl
    rw [MountainCurve.length, hdur, intervalIntegral.integral_same]
  rw [hlen, ENNReal.ofReal_zero] at hle
  exact le_antisymm hle bot_le

/-- Schema 1: `0 : ℝ≥0∞` is always a valid lower bound on path lengths. -/
theorem isValidLowerBound_zero {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} (a b : Berg h σL σU) :
    IsValidLowerBound (0 : ℝ≥0∞) a b :=
  fun _ ↦ bot_le

/-- Schema 2: the ambient Euclidean distance in `ℝ³` is at most the path length. -/
theorem dist_pos_le_length {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} {a b : Berg h σL σU}
    (f : a ⟶ b) : dist a.obj.pos b.obj.pos ≤ f.length := by
  cases f with
  | trivial h_eq => cases h_eq; simp
  | path p =>
      rw [BergHom.length_path, BergPath.length_def, ← p.const_left 0 le_rfl,
        ← p.const_right p.duration le_rfl]
      exact dist_le_curve_length p.duration_pos p.contDiffOn

/-- Schema 2 in `ℝ≥0∞`: Euclidean distance in `ℝ³` is a valid lower bound. -/
theorem isValidLowerBound_edist_pos {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} (a b : Berg h σL σU) :
    IsValidLowerBound (ENNReal.ofReal (dist a.obj.pos b.obj.pos)) a b :=
  fun f ↦ ENNReal.ofReal_le_ofReal (dist_pos_le_length f)

/-- Schema 3: the intrinsic geodesic distance `mountainDist` is at most every morphism's length. -/
theorem mountainDist_le_length {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} {a b : Berg h σL σU}
    (f : a ⟶ b) : mountainDist h a.obj.pos b.obj.pos ≤ ENNReal.ofReal f.length := by
  cases f with
  | trivial h_eq =>
      cases h_eq
      rw [BergHom.length_trivial, ENNReal.ofReal_zero, mountainDist_self a.obj.pos_mem_mountain]
  | path p =>
      exact iInf_le (fun c : MountainCurve h a.obj.pos b.obj.pos ↦ ENNReal.ofReal c.length)
        { duration := p.duration, duration_nonneg := p.duration_pos.le, curve := p.curve,
          contDiffOn := p.contDiffOn, onMountain := p.onMountain,
          start_eq := p.const_left 0 le_rfl, end_eq := p.const_right p.duration le_rfl }

/-- Schema 3 in norphism form: `mountainDist` is a valid lower bound. -/
theorem isValidLowerBound_mountainDist {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} (a b : Berg h σL σU) :
    IsValidLowerBound (mountainDist h a.obj.pos b.obj.pos) a b :=
  fun f ↦ mountainDist_le_length f

/-- Geodesic mountain distance refines the ambient Euclidean distance in `ℝ³`. -/
theorem edist_pos_le_mountainDist (h : (ℝ × ℝ) → ℝ)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    ENNReal.ofReal (dist p₁ p₂) ≤ mountainDist h p₁ p₂ := by
  refine le_iInf fun c ↦ ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_lt_of_le c.duration_nonneg with h0 | hpos
  · have heq : p₁ = p₂ :=
      c.start_eq.symm.trans ((congrArg c.curve h0).trans c.end_eq)
    have hdist0 : dist p₁ p₂ = 0 := heq ▸ dist_self p₁
    rw [hdist0]
    exact c.length_nonneg
  · have hdist := dist_le_curve_length hpos c.contDiffOn
    rwa [c.start_eq, c.end_eq] at hdist

private lemma horizontal_norm_le_norm (v : EuclideanSpace ℝ (Fin 3)) :
    Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2) ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (v 2)))

private lemma integral_derivWithin_two {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {τ : ℝ}
    (hτ : 0 < τ) (hcontDiff : ContDiffOn ℝ 1 γ (Icc 0 τ)) :
    ∫ t in (0 : ℝ)..τ, derivWithin γ (Icc 0 τ) t 2 = γ τ 2 - γ 0 2 := by
  let π₂ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := EuclideanSpace.proj 2
  have hint_z : IntervalIntegrable (fun t ↦ derivWithin γ (Icc 0 τ) t 2) volume 0 τ :=
    (π₂.continuous.comp_continuousOn
      (hcontDiff.continuousOn_derivWithin (uniqueDiffOn_Icc hτ) le_rfl)).intervalIntegrable_of_Icc
      hτ.le
  have hderiv_z : ∀ t ∈ Ioo 0 τ, HasDerivAt (fun s ↦ γ s 2) (derivWithin γ (Icc 0 τ) t 2) t := by
    intro t ht
    have hγ := ((hcontDiff.differentiableOn_one t
      (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    simpa [Function.comp_def, π₂] using π₂.hasFDerivAt.comp_hasDerivAt t hγ
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.le
    (π₂.continuous.comp_continuousOn hcontDiff.continuousOn) hderiv_z hint_z

private lemma altitude_diff_bounds {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} {a b : BergObj h}
    (p : BergPath h σL σU a b) :
    (0 ≤ σU → b.pos 2 - a.pos 2 ≤ σU * p.length) ∧
    (σU ≤ 0 → b.pos 2 ≤ a.pos 2) ∧
    (σL ≤ 0 → σL * p.length ≤ b.pos 2 - a.pos 2) ∧
    (0 ≤ σL → a.pos 2 ≤ b.pos 2) := by
  let π₂ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := EuclideanSpace.proj 2
  have hcont_deriv := p.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc p.duration_pos) le_rfl
  have hint_z : IntervalIntegrable
      (fun t ↦ derivWithin p.curve (Icc 0 p.duration) t 2) volume 0 p.duration :=
    (π₂.continuous.comp_continuousOn hcont_deriv).intervalIntegrable_of_Icc p.duration_pos.le
  have hint_norm : IntervalIntegrable
      (fun t ↦ ‖derivWithin p.curve (Icc 0 p.duration) t‖) volume 0 p.duration :=
    hcont_deriv.norm.intervalIntegrable_of_Icc p.duration_pos.le
  have hftc : ∫ t in (0 : ℝ)..p.duration, derivWithin p.curve (Icc 0 p.duration) t 2 =
      b.pos 2 - a.pos 2 := by
    rw [integral_derivWithin_two p.duration_pos p.contDiffOn,
      p.const_right p.duration le_rfl, p.const_left 0 le_rfl]
  have h_pt : ∀ t ∈ Icc 0 p.duration,
      σL * Real.sqrt ((derivWithin p.curve (Icc 0 p.duration) t 0) ^ 2 +
        (derivWithin p.curve (Icc 0 p.duration) t 1) ^ 2) ≤
        derivWithin p.curve (Icc 0 p.duration) t 2 ∧
      derivWithin p.curve (Icc 0 p.duration) t 2 ≤
        σU * Real.sqrt ((derivWithin p.curve (Icc 0 p.duration) t 0) ^ 2 +
          (derivWithin p.curve (Icc 0 p.duration) t 1) ^ 2) := fun t ht ↦
    (steepness_mem_Icc_iff (p.horiz_nonzero t ht)).mp (p.steepness_mem t ht)
  refine ⟨fun hσU ↦ ?_, fun hσU ↦ ?_, fun hσL ↦ ?_, fun hσL ↦ ?_⟩
  · have hmono := intervalIntegral.integral_mono_on p.duration_pos.le hint_z
      (hint_norm.const_mul σU) fun t ht ↦
        (h_pt t ht).2.trans (mul_le_mul_of_nonneg_left (horizontal_norm_le_norm _) hσU)
    rwa [hftc, intervalIntegral.integral_const_mul] at hmono
  · have hmono := intervalIntegral.integral_mono_on p.duration_pos.le hint_z
      intervalIntegrable_const fun t ht ↦
        (h_pt t ht).2.trans (mul_nonpos_of_nonpos_of_nonneg hσU (Real.sqrt_nonneg _))
    rw [hftc, intervalIntegral.integral_zero] at hmono
    linarith
  · have hmono := intervalIntegral.integral_mono_on p.duration_pos.le
      (hint_norm.const_mul σL) hint_z fun t ht ↦
        (mul_le_mul_of_nonpos_left (horizontal_norm_le_norm _) hσL).trans (h_pt t ht).1
    rwa [hftc, intervalIntegral.integral_const_mul] at hmono
  · have hmono := intervalIntegral.integral_mono_on p.duration_pos.le
      intervalIntegrable_const hint_z fun t ht ↦
        (mul_nonneg hσL (Real.sqrt_nonneg _)).trans (h_pt t ht).1
    rw [hftc, intervalIntegral.integral_zero] at hmono
    linarith

/-- Schema 4 (uphill): if `0 < σU` and `a.obj.pos 2 < b.obj.pos 2`, then
`|a.obj.pos 2 - b.obj.pos 2| / σU ≤ f.length` for every morphism `f : a ⟶ b`. -/
theorem altitude_upper_bound {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ}
    (hσU : 0 < σU) {a b : Berg h σL σU} (hz : a.obj.pos 2 < b.obj.pos 2) (f : a ⟶ b) :
    |a.obj.pos 2 - b.obj.pos 2| / σU ≤ f.length := by
  cases f with
  | trivial h_eq => cases h_eq; exact absurd hz (lt_irrefl _)
  | path p =>
      have hsub := (altitude_diff_bounds p).1 hσU.le
      have habs : |a.obj.pos 2 - b.obj.pos 2| = b.obj.pos 2 - a.obj.pos 2 := by
        rw [abs_of_neg (sub_neg.mpr hz), neg_sub]
      rw [BergHom.length_path, habs, div_le_iff₀ hσU]
      linarith

/-- Schema 4 (uphill in `ℝ≥0∞`): when `0 < σU` and `a.obj.pos 2 < b.obj.pos 2`,
`|a.obj.pos 2 - b.obj.pos 2| / σU` is a valid lower bound. -/
theorem isValidLowerBound_altitude_upper {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ}
    (hσU : 0 < σU) {a b : Berg h σL σU} (hz : a.obj.pos 2 < b.obj.pos 2) :
    IsValidLowerBound (ENNReal.ofReal (|a.obj.pos 2 - b.obj.pos 2| / σU)) a b :=
  fun f ↦ ENNReal.ofReal_le_ofReal (altitude_upper_bound hσU hz f)

/-- Schema 4 (uphill impossibility): if `σU ≤ 0` and `a.obj.pos 2 < b.obj.pos 2`, then there are
no morphisms `a ⟶ b`. -/
theorem isEmpty_hom_of_altitude_increase_of_nonpos {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ}
    (hσU : σU ≤ 0) {a b : Berg h σL σU} (hz : a.obj.pos 2 < b.obj.pos 2) :
    IsEmpty (a ⟶ b) := by
  refine ⟨fun f ↦ ?_⟩
  cases f with
  | trivial h_eq => cases h_eq; exact absurd hz (lt_irrefl _)
  | path p => exact absurd ((altitude_diff_bounds p).2.1 hσU) (not_le_of_gt hz)

/-- Schema 4 (uphill impossibility in `ℝ≥0∞`): when `σU ≤ 0` and `a.obj.pos 2 < b.obj.pos 2`,
`⊤ : ℝ≥0∞` is a valid lower bound. -/
theorem isValidLowerBound_top_of_altitude_increase_of_nonpos {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ}
    (hσU : σU ≤ 0) {a b : Berg h σL σU} (hz : a.obj.pos 2 < b.obj.pos 2) :
    IsValidLowerBound (⊤ : ℝ≥0∞) a b :=
  fun f ↦ (isEmpty_hom_of_altitude_increase_of_nonpos hσU hz).elim f

/-- Schema 4 (downhill): if `σL < 0` and `b.obj.pos 2 < a.obj.pos 2`, then
`|a.obj.pos 2 - b.obj.pos 2| / |σL| ≤ f.length` for every morphism `f : a ⟶ b`. -/
theorem altitude_lower_bound {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ}
    (hσL : σL < 0) {a b : Berg h σL σU} (hz : b.obj.pos 2 < a.obj.pos 2) (f : a ⟶ b) :
    |a.obj.pos 2 - b.obj.pos 2| / |σL| ≤ f.length := by
  cases f with
  | trivial h_eq => cases h_eq; exact absurd hz (lt_irrefl _)
  | path p =>
      have hsub := (altitude_diff_bounds p).2.2.1 hσL.le
      rw [BergHom.length_path, abs_of_pos (sub_pos.mpr hz),
        div_le_iff₀ (abs_pos.mpr hσL.ne), abs_of_neg hσL]
      linarith

/-- Schema 4 (downhill in `ℝ≥0∞`): when `σL < 0` and `b.obj.pos 2 < a.obj.pos 2`,
`|a.obj.pos 2 - b.obj.pos 2| / |σL|` is a valid lower bound. -/
theorem isValidLowerBound_altitude_lower {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ}
    (hσL : σL < 0) {a b : Berg h σL σU} (hz : b.obj.pos 2 < a.obj.pos 2) :
    IsValidLowerBound (ENNReal.ofReal (|a.obj.pos 2 - b.obj.pos 2| / |σL|)) a b :=
  fun f ↦ ENNReal.ofReal_le_ofReal (altitude_lower_bound hσL hz f)

/-- Schema 4 (downhill impossibility): if `0 ≤ σL` and `b.obj.pos 2 < a.obj.pos 2`, then there are
no morphisms `a ⟶ b`. -/
theorem isEmpty_hom_of_altitude_decrease_of_nonneg {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ}
    (hσL : 0 ≤ σL) {a b : Berg h σL σU} (hz : b.obj.pos 2 < a.obj.pos 2) :
    IsEmpty (a ⟶ b) := by
  refine ⟨fun f ↦ ?_⟩
  cases f with
  | trivial h_eq => cases h_eq; exact absurd hz (lt_irrefl _)
  | path p => exact absurd ((altitude_diff_bounds p).2.2.2 hσL) (not_le_of_gt hz)

/-- Schema 4 (downhill impossibility in `ℝ≥0∞`): when `0 ≤ σL` and `b.obj.pos 2 < a.obj.pos 2`,
`⊤ : ℝ≥0∞` is a valid lower bound. -/
theorem isValidLowerBound_top_of_altitude_decrease_of_nonneg {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ}
    (hσL : 0 ≤ σL) {a b : Berg h σL σU} (hz : b.obj.pos 2 < a.obj.pos 2) :
    IsValidLowerBound (⊤ : ℝ≥0∞) a b :=
  fun f ↦ (isEmpty_hom_of_altitude_decrease_of_nonneg hσL hz).elim f

/-- When `σL < 0` and `b.obj.pos 2 < a.obj.pos 2`, the raw ratio `|a.obj.pos 2 - b.obj.pos 2| / σL`
is strictly negative, so it does not belong to `ℝ≥0 ∪ {+∞}` (whereas division by `|σL| = -σL` yields
the positive lower bound `altitude_lower_bound`). -/
theorem altitude_downhill_div_neg {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ}
    (hσL : σL < 0) {a b : Berg h σL σU} (hz : b.obj.pos 2 < a.obj.pos 2) :
    |a.obj.pos 2 - b.obj.pos 2| / σL < 0 :=
  div_neg_of_pos_of_neg (abs_pos.mpr (sub_ne_zero.mpr hz.ne')) hσL

end NorphismSchemas

section Witnesses

/-- Concrete `C¹` downhill counterexample on the sloped mountain `h(x, y) = -(1 / 2) * x` with
`σ = [-1, 1]`, showing that `|a.pos_z - b.pos_z| / σL = -1 < 0` even while a genuine downhill
path exists from `a` to `b`. -/
theorem exists_downhill_div_neg_sloped_mountain :
    ContDiff ℝ 1 (fun xy : ℝ × ℝ ↦ (-1 / 2 : ℝ) * xy.1) ∧
    ∃ (a b : Berg (fun xy : ℝ × ℝ ↦ (-1 / 2 : ℝ) * xy.1) (-1) 1) (_ : a ⟶ b),
      b.obj.pos 2 < a.obj.pos 2 ∧
      |a.obj.pos 2 - b.obj.pos 2| / (-1 : ℝ) < 0 := by
  refine ⟨contDiff_linearElevation (-1 / 2), ?_⟩
  have hcL : (-1 : ℝ) ≤ -1 / 2 := by norm_num
  have hcU : (-1 / 2 : ℝ) ≤ 1 := by norm_num
  let p := linearXPath hcL hcU (x₀ := 0) (τ := 2) (by norm_num)
  let a : Berg (fun xy : ℝ × ℝ ↦ (-1 / 2 : ℝ) * xy.1) (-1) 1 := ⟨linearObj (-1 / 2) 0⟩
  let b : Berg (fun xy : ℝ × ℝ ↦ (-1 / 2 : ℝ) * xy.1) (-1) 1 := ⟨linearObj (-1 / 2) (0 + 2)⟩
  have hz : b.obj.pos 2 < a.obj.pos 2 := by
    change (-1 / 2 : ℝ) * (0 + 2) < (-1 / 2 : ℝ) * 0
    norm_num
  exact ⟨a, b, BergHom.path p, hz, altitude_downhill_div_neg (by norm_num) hz⟩

/-- Non-vacuity witness on a non-flat `C¹` sloped mountain `h(x, y) = x / 2` with `σ = [-1, 1]`,
exhibiting an uphill path whose length achieves the Euclidean distance in `ℝ³` and hence is
optimal (`IsOptimalPath`). -/
theorem exists_optimal_path_sloped_mountain :
    ContDiff ℝ 1 (fun xy : ℝ × ℝ ↦ (1 / 2 : ℝ) * xy.1) ∧
    ∃ (a b : Berg (fun xy : ℝ × ℝ ↦ (1 / 2 : ℝ) * xy.1) (-1) 1) (f : a ⟶ b),
      a.obj.pos 2 < b.obj.pos 2 ∧ IsOptimalPath f ∧ f.length = Real.sqrt 5 := by
  refine ⟨contDiff_linearElevation (1 / 2), ?_⟩
  have hcL : (-1 : ℝ) ≤ 1 / 2 := by norm_num
  have hcU : (1 / 2 : ℝ) ≤ 1 := by norm_num
  let p := linearXPath hcL hcU (x₀ := 0) (τ := 2) (by norm_num)
  have hplen : p.length = Real.sqrt 5 := by
    have hsq : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [linearXPath_length hcL hcU (x₀ := 0) (τ := 2) (by norm_num), hsq,
      ← Real.sqrt_mul (by norm_num)]
    norm_num
  let a : Berg (fun xy : ℝ × ℝ ↦ (1 / 2 : ℝ) * xy.1) (-1) 1 := ⟨linearObj (1 / 2) 0⟩
  let b : Berg (fun xy : ℝ × ℝ ↦ (1 / 2 : ℝ) * xy.1) (-1) 1 := ⟨linearObj (1 / 2) (0 + 2)⟩
  refine ⟨a, b, BergHom.path p, ?_, ?_, hplen⟩
  · have ha : a.obj.pos 2 = (1 / 2 : ℝ) * 0 := rfl
    have hb : b.obj.pos 2 = (1 / 2 : ℝ) * (0 + 2) := rfl
    rw [ha, hb]; norm_num
  · intro g
    have hdist_eq : dist a.obj.pos b.obj.pos = Real.sqrt 5 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
      change Real.sqrt (dist (0 : ℝ) (0 + 2) ^ 2 + dist (0 : ℝ) 0 ^ 2 +
        dist ((1 / 2 : ℝ) * 0) ((1 / 2 : ℝ) * (0 + 2)) ^ 2) = Real.sqrt 5
      norm_num
    rw [BergHom.length_path, hplen, ← hdist_eq]
    exact dist_pos_le_length g

end Witnesses

end Papers.arxiv_2207_13589.Berg
