module

/- Source paper attribution (adapted work):
Title: Caustics of light rays and Euler's angle of inclination
Authors: Sergiy Koshkin and Ivan Rocha
Source: arXiv:2206.09510 (v1) (https://arxiv.org/abs/2206.09510; published 2022-06-19;
  PUMP Journal of Undergraduate Research, 3 (2020) 205-225)
Copyright: Copyright © 2020, 2022 Sergiy Koshkin and Ivan Rocha (retained under CC BY 4.0)
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
Warranty disclaimer: Provided as-is without warranties of any kind (see CC BY 4.0 Section 5).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source preprint.
Non-endorsement: The authors and licensors do not endorse this adapted work or its maintainers. -/

public import Papers.arxiv_2206_09510.ConormalCaustics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Vertical Mirrors and `y`-Monotonicity Criterion

Formalization of Definition 8 (Section 4, ll. 342–344) and the forward `y`-monotonicity
implication used in Corollary 5 (ll. 377–383) of Sergiy Koshkin and Ivan Rocha,
*Caustics of light rays and Euler's angle of inclination* (`arXiv:2206.09510v1`), on
`EuclideanSpace ℝ (Fin 2)` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2206_09510.IsVerticalCurveOn`, `isVerticalCurveOn_def`, `isVerticalCurveOn_iff`,
  `IsVerticalCurveOn.mono`, `isVerticalCurveOn_of_injOn_y`,
  `isVerticalCurveOn_of_strictMonoOn_y`, `isVerticalCurveOn_of_strictAntiOn_y`.
- `Papers.arxiv_2206_09510.hasDerivWithinAt_x_of_isInclinationParamOn`,
  `Papers.arxiv_2206_09510.hasDerivWithinAt_y_of_isInclinationParamOn`,
  `Papers.arxiv_2206_09510.strictMonoOn_y_of_pos_deriv`,
  `Papers.arxiv_2206_09510.strictAntiOn_y_of_neg_deriv`,
  `Papers.arxiv_2206_09510.isVerticalCurveOn_of_pos_y_deriv`,
  `Papers.arxiv_2206_09510.isVerticalCurveOn_of_neg_y_deriv`.
- `Papers.arxiv_2206_09510.monotoneOn_or_antitoneOn_y_of_isVerticalCurveOn`: a `C¹` vertical
  inclination-parametrized curve on `Set.Ioo a b` has monotone `y`-coordinate on `Set.Ioo a b`.
-/

public section

open Filter Topology
open scoped Real

namespace Papers.arxiv_2206_09510

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

section VerticalMirrors

/-- A plane curve `r : ℝ → ℝ²` is vertical on `S : Set ℝ` if its `x`-coordinate is a function
of its `y`-coordinate along `S`, i.e. `∃ f : ℝ → ℝ, ∀ θ ∈ S, r θ 0 = f (r θ 1)`. -/
def IsVerticalCurveOn (S : Set ℝ) (r : ℝ → ℝ²) : Prop :=
  ∃ f : ℝ → ℝ, ∀ θ ∈ S, r θ 0 = f (r θ 1)

/-- Definitional unfolding of `Papers.arxiv_2206_09510.IsVerticalCurveOn`. -/
theorem isVerticalCurveOn_def (S : Set ℝ) (r : ℝ → ℝ²) :
    IsVerticalCurveOn S r = (∃ f : ℝ → ℝ, ∀ θ ∈ S, r θ 0 = f (r θ 1)) := by
  rfl

/-- Equivalence unfolding of `Papers.arxiv_2206_09510.IsVerticalCurveOn`. -/
@[simp, grind =]
theorem isVerticalCurveOn_iff {S : Set ℝ} {r : ℝ → ℝ²} :
    IsVerticalCurveOn S r ↔ ∃ f : ℝ → ℝ, ∀ θ ∈ S, r θ 0 = f (r θ 1) := by
  rfl

/-- Monotonicity of `IsVerticalCurveOn` under set inclusion. -/
theorem IsVerticalCurveOn.mono {S T : Set ℝ} {r : ℝ → ℝ²} (h : IsVerticalCurveOn T r)
    (hST : S ⊆ T) : IsVerticalCurveOn S r := by
  rcases isVerticalCurveOn_iff.mp h with ⟨f, hf⟩
  exact isVerticalCurveOn_iff.mpr ⟨f, fun θ hθ ↦ hf θ (hST hθ)⟩

/-- Injectivity of the `y`-coordinate on `S` implies that `r` is a vertical curve on `S`. -/
theorem isVerticalCurveOn_of_injOn_y {S : Set ℝ} {r : ℝ → ℝ²}
    (hinj : Set.InjOn (fun θ ↦ r θ 1) S) : IsVerticalCurveOn S r := by
  classical
  refine isVerticalCurveOn_iff.mpr ⟨fun y ↦ if h : ∃ θ ∈ S, r θ 1 = y then r h.choose 0 else 0,
    fun θ hθ ↦ ?_⟩
  dsimp only
  split_ifs with h
  · rw [← hinj hθ h.choose_spec.1 h.choose_spec.2.symm]
  · exact absurd ⟨θ, hθ, rfl⟩ h

/-- Strict monotonicity of the `y`-coordinate on `S` implies `IsVerticalCurveOn S r`. -/
theorem isVerticalCurveOn_of_strictMonoOn_y {S : Set ℝ} {r : ℝ → ℝ²}
    (hmono : StrictMonoOn (fun θ ↦ r θ 1) S) : IsVerticalCurveOn S r :=
  isVerticalCurveOn_of_injOn_y hmono.injOn

/-- Strict antitonicity of the `y`-coordinate on `S` implies `IsVerticalCurveOn S r`. -/
theorem isVerticalCurveOn_of_strictAntiOn_y {S : Set ℝ} {r : ℝ → ℝ²}
    (hanti : StrictAntiOn (fun θ ↦ r θ 1) S) : IsVerticalCurveOn S r :=
  isVerticalCurveOn_of_injOn_y hanti.injOn

private lemma hasDerivWithinAt_coord {r : ℝ → ℝ²} {v : ℝ²} {S : Set ℝ} {θ : ℝ}
    (hr : HasDerivWithinAt r v S θ) (i : Fin 2) :
    HasDerivWithinAt (fun t ↦ r t i) (v i) S θ := by
  have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt θ hr
  convert h using 1
  · rfl
  · simp

/-- Derivative within `S` of the `x`-coordinate `t ↦ r t 0` along an inclination parametrization
on `S`. -/
theorem hasDerivWithinAt_x_of_isInclinationParamOn {S : Set ℝ} {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParamOn S r R) {θ : ℝ} (hθ : θ ∈ S) :
    HasDerivWithinAt (fun t ↦ r t 0) (R θ * Real.cos θ) S θ := by
  convert hasDerivWithinAt_coord (isInclinationParamOn_iff.mp hr θ hθ) 0 using 1
  simp

/-- Derivative within `S` of the `y`-coordinate `t ↦ r t 1` along an inclination parametrization
on `S`. -/
theorem hasDerivWithinAt_y_of_isInclinationParamOn {S : Set ℝ} {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParamOn S r R) {θ : ℝ} (hθ : θ ∈ S) :
    HasDerivWithinAt (fun t ↦ r t 1) (R θ * Real.sin θ) S θ := by
  convert hasDerivWithinAt_coord (isInclinationParamOn_iff.mp hr θ hθ) 1 using 1
  simp

/-- If `r` is inclination-parametrized by `R` on `Set.Ioo a b` and `0 < R θ * sin θ` throughout
`Set.Ioo a b`, then `θ ↦ r θ 1` is strictly increasing on `Set.Ioo a b`. -/
theorem strictMonoOn_y_of_pos_deriv {a b : ℝ} {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParamOn (Set.Ioo a b) r R)
    (hpos : ∀ θ ∈ Set.Ioo a b, 0 < R θ * Real.sin θ) :
    StrictMonoOn (fun θ ↦ r θ 1) (Set.Ioo a b) := by
  have hderiv : ∀ θ ∈ Set.Ioo a b, HasDerivWithinAt (fun t ↦ r t 1) (R θ * Real.sin θ)
      (Set.Ioo a b) θ :=
    fun θ hθ ↦ hasDerivWithinAt_y_of_isInclinationParamOn hr hθ
  have hcont : ContinuousOn (fun t ↦ r t 1) (Set.Ioo a b) :=
    fun θ hθ ↦ (hderiv θ hθ).continuousWithinAt
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo a b) hcont
    (by simpa [interior_Ioo] using hderiv) (by simpa [interior_Ioo] using hpos)

/-- If `r` is inclination-parametrized by `R` on `Set.Ioo a b` and `R θ * sin θ < 0` throughout
`Set.Ioo a b`, then `θ ↦ r θ 1` is strictly decreasing on `Set.Ioo a b`. -/
theorem strictAntiOn_y_of_neg_deriv {a b : ℝ} {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParamOn (Set.Ioo a b) r R)
    (hneg : ∀ θ ∈ Set.Ioo a b, R θ * Real.sin θ < 0) :
    StrictAntiOn (fun θ ↦ r θ 1) (Set.Ioo a b) := by
  have hderiv : ∀ θ ∈ Set.Ioo a b, HasDerivWithinAt (fun t ↦ r t 1) (R θ * Real.sin θ)
      (Set.Ioo a b) θ :=
    fun θ hθ ↦ hasDerivWithinAt_y_of_isInclinationParamOn hr hθ
  have hcont : ContinuousOn (fun t ↦ r t 1) (Set.Ioo a b) :=
    fun θ hθ ↦ (hderiv θ hθ).continuousWithinAt
  exact strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo a b) hcont
    (by simpa [interior_Ioo] using hderiv) (by simpa [interior_Ioo] using hneg)

/-- An inclination-parametrized curve on `Set.Ioo a b` with `0 < R θ * sin θ` is vertical. -/
theorem isVerticalCurveOn_of_pos_y_deriv {a b : ℝ} {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParamOn (Set.Ioo a b) r R)
    (hpos : ∀ θ ∈ Set.Ioo a b, 0 < R θ * Real.sin θ) :
    IsVerticalCurveOn (Set.Ioo a b) r :=
  isVerticalCurveOn_of_strictMonoOn_y (strictMonoOn_y_of_pos_deriv hr hpos)

/-- An inclination-parametrized curve on `Set.Ioo a b` with `R θ * sin θ < 0` is vertical. -/
theorem isVerticalCurveOn_of_neg_y_deriv {a b : ℝ} {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParamOn (Set.Ioo a b) r R)
    (hneg : ∀ θ ∈ Set.Ioo a b, R θ * Real.sin θ < 0) :
    IsVerticalCurveOn (Set.Ioo a b) r :=
  isVerticalCurveOn_of_strictAntiOn_y (strictAntiOn_y_of_neg_deriv hr hneg)

end VerticalMirrors

section VerticalMonotonicity

private lemma exists_regularValue_Ioo {u v p q : ℝ} {g g' : ℝ → ℝ}
    (huv : u < v) (hpq : p < q)
    (hg : ∀ t ∈ Set.Icc u v, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Set.Icc u v)) :
    ∃ y₀ ∈ Set.Ioo p q, ∀ t ∈ Set.Icc u v, g t = y₀ → g' t ≠ 0 := by
  classical
  set ε : ℝ := (q - p) / (4 * (v - u + 1))
  have hε : 0 < ε := by
    have hvu : 0 < v - u := sub_pos.mpr huv
    have hqp : 0 < q - p := sub_pos.mpr hpq
    positivity
  have huc : UniformContinuousOn g' (Set.Icc u v) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg'
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((v - u) / δ)
  set N : ℕ := max N₀ 1
  have hN_ge : (1 : ℕ) ≤ N := le_max_right _ _
  have hN_pos : (0 : ℝ) < N := by positivity
  have hh_lt : (v - u) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : (v - u) / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_left _ _))
    have h2 : v - u < (N : ℝ) * δ := by rwa [div_lt_iff₀ hδ] at h1
    linarith
  set h : ℝ := (v - u) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr huv) hN_pos
  let pt : ℕ → ℝ := fun k ↦ u + (k : ℝ) * h
  have hptN : pt N = v := by
    dsimp [pt, h]
    field_simp [hN_pos.ne']
    ring
  let S : Finset ℕ := (Finset.range N).filter fun k ↦ ∃ t ∈ Set.Icc (pt k) (pt (k + 1)), g' t = 0
  let cval : ℕ → ℝ := fun k ↦
    if hk : k ∈ S then g (Classical.choose (Finset.mem_filter.mp hk).2) else 0
  have hcover : ∀ t ∈ Set.Icc u v, g' t = 0 →
      g t ∈ ⋃ k ∈ S, Set.Icc (cval k - ε * h) (cval k + ε * h) := by
    intro t ht hgt
    have hk_ex : ∃ k ∈ Finset.range N, t ∈ Set.Icc (pt k) (pt (k + 1)) := by
      by_cases htv : t = v
      · refine ⟨N - 1, Finset.mem_range.mpr (Nat.sub_lt (by omega) one_pos), ?_⟩
        rw [Nat.sub_add_cancel hN_ge, hptN, htv]
        refine ⟨?_, le_rfl⟩
        dsimp [pt]
        have : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
        nlinarith [hh_pos]
      · have ht_lt : t < v := lt_of_le_of_ne ht.2 htv
        have hq_nonneg : 0 ≤ (t - u) / h := div_nonneg (sub_nonneg.mpr ht.1) hh_pos.le
        have hq_lt : (t - u) / h < (N : ℝ) := by
          rw [div_lt_iff₀ hh_pos]
          calc t - u < v - u := by linarith
            _ = (N : ℝ) * h := by dsimp [h]; field_simp [hN_pos.ne']
        set k : ℕ := ⌊(t - u) / h⌋₊
        have hk_lt : k < N := (Nat.floor_lt hq_nonneg).mpr hq_lt
        refine ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
        have hlo : (k : ℝ) ≤ (t - u) / h := Nat.floor_le hq_nonneg
        have hhi : (t - u) / h < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [le_div_iff₀ hh_pos] at hlo
        rw [div_lt_iff₀ hh_pos] at hhi
        constructor <;> dsimp [pt] <;> [linarith; (push_cast; linarith)]
    obtain ⟨k, hk_range, htk⟩ := hk_ex
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨hk_range, ⟨t, htk, hgt⟩⟩
    set tk : ℝ := Classical.choose (Finset.mem_filter.mp hkS).2
    have htk_mem : tk ∈ Set.Icc (pt k) (pt (k + 1)) :=
      (Classical.choose_spec (Finset.mem_filter.mp hkS).2).1
    have htk_zero : g' tk = 0 :=
      (Classical.choose_spec (Finset.mem_filter.mp hkS).2).2
    have hsub_Icc : Set.Icc (pt k) (pt (k + 1)) ⊆ Set.Icc u v := by
      intro s hs
      have hk_le : (k + 1 : ℕ) ≤ N := Nat.succ_le_of_lt (Finset.mem_range.mp hk_range)
      have hlo : u ≤ pt k := by dsimp [pt]; nlinarith [hh_pos, Nat.cast_nonneg (α := ℝ) k]
      have hhi : pt (k + 1) ≤ v := by
        rw [← hptN]; dsimp [pt]
        have : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk_le
        push_cast at this ⊢; nlinarith [hh_pos]
      exact ⟨hlo.trans hs.1, hs.2.trans hhi⟩
    have hcval : cval k = g tk := by simp [cval, hkS, tk]
    have hbound : ∀ s ∈ Set.Icc (pt k) (pt (k + 1)), ‖g' s‖ ≤ ε := fun s hs ↦ by
      have hdist : dist s tk < δ := by
        rw [Real.dist_eq, abs_lt]
        have hpt_diff : pt (k + 1) - pt k = h := by dsimp [pt]; push_cast; ring
        constructor <;> linarith [hs.1, hs.2, htk_mem.1, htk_mem.2, hpt_diff, hh_lt]
      have hdiff := hδ_unif s (hsub_Icc hs) tk (hsub_Icc htk_mem) hdist
      rw [Real.dist_eq, htk_zero, sub_zero] at hdiff
      exact hdiff.le
    have hmv := (convex_Icc (pt k) (pt (k + 1))).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hg s (hsub_Icc hs)).hasDerivWithinAt) hbound htk_mem htk
    have hdiff_le : |t - tk| ≤ h := by
      rw [abs_le]
      have hpt_diff : pt (k + 1) - pt k = h := by dsimp [pt]; push_cast; ring
      constructor <;> linarith [htk.1, htk.2, htk_mem.1, htk_mem.2, hpt_diff]
    have hgd : |g t - g tk| ≤ ε * h := by
      rw [Real.norm_eq_abs] at hmv
      exact hmv.trans (mul_le_mul_of_nonneg_left hdiff_le hε.le)
    rw [abs_le] at hgd
    refine Set.mem_iUnion₂.mpr ⟨k, hkS, ?_⟩
    rw [hcval]
    exact ⟨by linarith, by linarith⟩
  by_contra hno
  push Not at hno
  have hsub : Set.Ioo p q ⊆ ⋃ k ∈ S, Set.Icc (cval k - ε * h) (cval k + ε * h) := fun y hy ↦ by
    obtain ⟨t, ht, hgt, hg't⟩ := hno y hy
    exact hcover t ht hg't |> fun hmem ↦ hgt ▸ hmem
  have hvol := (MeasureTheory.measure_mono hsub).trans
    (MeasureTheory.measure_biUnion_finset_le (μ := MeasureTheory.volume) S
      fun k ↦ Set.Icc (cval k - ε * h) (cval k + ε * h))
  rw [Real.volume_Ioo] at hvol
  simp only [Real.volume_Icc] at hvol
  have hsum_le : ∑ k ∈ S, ENNReal.ofReal (cval k + ε * h - (cval k - ε * h)) ≤
      ENNReal.ofReal ((N : ℝ) * (2 * ε * h)) := by
    have hterm : ∀ k ∈ S, ENNReal.ofReal (cval k + ε * h - (cval k - ε * h)) =
        ENNReal.ofReal (2 * ε * h) := fun k _ ↦ by congr 1; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hcard : (S.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hreal : q - p ≤ (N : ℝ) * (2 * ε * h) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hvol.trans hsum_le)
  have hprod : (N : ℝ) * (2 * ε * h) = 2 * ε * (v - u) := by
    dsimp [h]; field_simp [hN_pos.ne']
  have hlt : 2 * ε * (v - u) < q - p := by
    dsimp [ε]
    have h1 : (v - u) / (v - u + 1) < 1 := by
      rw [div_lt_one (by linarith [sub_pos.mpr huv])]
      linarith
    calc 2 * ((q - p) / (4 * (v - u + 1))) * (v - u)
        = (q - p) / 2 * ((v - u) / (v - u + 1)) := by
            have hvu0 : v - u + 1 ≠ 0 := by linarith [sub_pos.mpr huv]
            field_simp [hvu0]; norm_num
      _ < (q - p) / 2 * 1 := by gcongr
      _ < q - p := by linarith
  linarith

private lemma exists_opposite_deriv_at_same_y_of_pos_neg {u v : ℝ} {g g' : ℝ → ℝ}
    (huv : u < v) (hg : ∀ t ∈ Set.Icc u v, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Set.Icc u v)) (hgu : 0 < g' u) (hgv : g' v < 0) :
    ∃ t₁ ∈ Set.Ioo u v, ∃ t₂ ∈ Set.Ioo u v, g t₁ = g t₂ ∧ 0 < g' t₁ ∧ g' t₂ < 0 := by
  have hcont : ContinuousOn g (Set.Icc u v) := fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt
  obtain ⟨tmax, htmax_mem, htmax_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨u, Set.left_mem_Icc.mpr huv.le⟩ hcont
  have hgt_u : g u < g tmax := by
    have htend := (hg u (Set.left_mem_Icc.mpr huv.le)).tendsto_slope_zero_right
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * (g (u + t) - g u) :=
      htend.eventually (Ioi_mem_nhds hgu)
    have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), u + t ∈ Set.Icc u v := by
      have hadd : Tendsto (fun t : ℝ ↦ u + t) (𝓝 0) (𝓝 u) := by
        simpa using (tendsto_const_nhds (x := u)).add (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
      filter_upwards [nhdsWithin_le_nhds (hadd.eventually (Iio_mem_nhds huv)),
        self_mem_nhdsWithin] with t hlt ht_pos
      exact ⟨by linarith [Set.mem_Ioi.mp ht_pos], hlt.le⟩
    obtain ⟨t, ⟨ht_slope, ht_mem⟩, ht_pos⟩ := ((hev.and hmem).and self_mem_nhdsWithin).exists
    have hpos_diff : 0 < g (u + t) - g u :=
      (mul_pos_iff_of_pos_left (inv_pos.mpr ht_pos)).mp ht_slope
    have hle : g (u + t) ≤ g tmax := htmax_max ht_mem
    linarith
  have hgt_v : g v < g tmax := by
    have htend := (hg v (Set.right_mem_Icc.mpr huv.le)).tendsto_slope_zero_left
    have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), t⁻¹ * (g (v + t) - g v) < 0 :=
      htend.eventually (Iio_mem_nhds hgv)
    have hmem : ∀ᶠ t in 𝓝[<] (0 : ℝ), v + t ∈ Set.Icc u v := by
      have hadd : Tendsto (fun t : ℝ ↦ v + t) (𝓝 0) (𝓝 v) := by
        simpa using (tendsto_const_nhds (x := v)).add (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
      filter_upwards [nhdsWithin_le_nhds (hadd.eventually (Ioi_mem_nhds huv)),
        self_mem_nhdsWithin] with t hgt ht_neg
      exact ⟨hgt.le, by linarith [Set.mem_Iio.mp ht_neg]⟩
    obtain ⟨t, ⟨ht_slope, ht_mem⟩, ht_neg⟩ := ((hev.and hmem).and self_mem_nhdsWithin).exists
    have hpos_diff : 0 < g (v + t) - g v := by nlinarith [inv_lt_zero.mpr ht_neg, ht_slope]
    have hle : g (v + t) ≤ g tmax := htmax_max ht_mem
    linarith
  have htmax_ne_u : tmax ≠ u := fun h ↦ by rw [h] at hgt_u; exact lt_irrefl _ hgt_u
  have htmax_ne_v : tmax ≠ v := fun h ↦ by rw [h] at hgt_v; exact lt_irrefl _ hgt_v
  have htmax_Ioo : tmax ∈ Set.Ioo u v :=
    ⟨lt_of_le_of_ne htmax_mem.1 htmax_ne_u.symm, lt_of_le_of_ne htmax_mem.2 htmax_ne_v⟩
  set p : ℝ := max (g u) (g v)
  set q : ℝ := g tmax
  have hpq : p < q := max_lt hgt_u hgt_v
  obtain ⟨y₀, hy₀, hreg⟩ := exists_regularValue_Ioo huv hpq hg hg'
  have hy₀_lo_u : g u < y₀ := lt_of_le_of_lt (le_max_left _ _) hy₀.1
  have hy₀_lo_v : g v < y₀ := lt_of_le_of_lt (le_max_right _ _) hy₀.1
  have hy₀_hi : y₀ < g tmax := hy₀.2
  have hsub1 : Set.Icc u tmax ⊆ Set.Icc u v := Set.Icc_subset_Icc_right htmax_mem.2
  have hsub2 : Set.Icc tmax v ⊆ Set.Icc u v := Set.Icc_subset_Icc_left htmax_mem.1
  let S₁ : Set ℝ := {t ∈ Set.Icc u tmax | y₀ ≤ g t}
  have hS₁_ne : S₁.Nonempty := ⟨tmax, Set.right_mem_Icc.mpr htmax_Ioo.1.le, hy₀_hi.le⟩
  have hS₁_bdd : BddBelow S₁ := ⟨u, fun _ ht ↦ ht.1.1⟩
  have hS₁_closed : IsClosed S₁ := (hcont.mono hsub1).preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_Ici
  set t₁ : ℝ := sInf S₁
  have ht₁_mem : t₁ ∈ S₁ := hS₁_closed.csInf_mem hS₁_ne hS₁_bdd
  have ht₁_ne_u : t₁ ≠ u := fun heq ↦ by have := ht₁_mem.2; rw [heq] at this; linarith
  have hu_lt_t₁ : u < t₁ := lt_of_le_of_ne ht₁_mem.1.1 ht₁_ne_u.symm
  have ht₁_lt_val : ∀ t ∈ Set.Ico u t₁, g t < y₀ := fun t ht ↦ by
    by_contra hge
    push Not at hge
    exact absurd (csInf_le hS₁_bdd ⟨⟨ht.1, ht.2.le.trans ht₁_mem.1.2⟩, hge⟩) ht.2.not_ge
  have hgt₁_eq : g t₁ = y₀ := by
    have hle : g t₁ ≤ y₀ := by
      have hcont_t₁ : ContinuousAt g t₁ := (hg t₁ (hsub1 ht₁_mem.1)).continuousAt
      have hev : ∀ᶠ t in 𝓝[<] t₁, g t ≤ y₀ := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hu_lt_t₁), self_mem_nhdsWithin]
          with t hgt hlt
        exact (ht₁_lt_val t ⟨hgt.le, hlt⟩).le
      exact le_of_tendsto hcont_t₁.continuousWithinAt hev
    exact le_antisymm hle ht₁_mem.2
  have ht₁_lt_tmax : t₁ < tmax :=
    lt_of_le_of_ne ht₁_mem.1.2 fun heq ↦ by rw [heq] at hgt₁_eq; linarith
  have ht₁_Ioo : t₁ ∈ Set.Ioo u v := ⟨hu_lt_t₁, ht₁_lt_tmax.trans htmax_Ioo.2⟩
  have ht₁_deriv_nonneg : 0 ≤ g' t₁ := by
    have hsl := (hg t₁ (hsub1 ht₁_mem.1)).tendsto_slope_zero_left
    have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 ≤ t⁻¹ * (g (t₁ + t) - g t₁) := by
      have hadd : Tendsto (fun t : ℝ ↦ t₁ + t) (𝓝 0) (𝓝 t₁) := by
        simpa using (tendsto_const_nhds (x := t₁)).add (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
      filter_upwards [nhdsWithin_le_nhds (hadd.eventually (Ioi_mem_nhds hu_lt_t₁)),
        self_mem_nhdsWithin] with t hgt ht_neg
      have hlt : g (t₁ + t) < g t₁ :=
        hgt₁_eq ▸ ht₁_lt_val (t₁ + t) ⟨hgt.le, by linarith [Set.mem_Iio.mp ht_neg]⟩
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht_neg.le) (sub_nonpos.mpr hlt.le)
    exact ge_of_tendsto hsl hev
  have hg't₁ : 0 < g' t₁ :=
    lt_of_le_of_ne ht₁_deriv_nonneg (hreg t₁ (hsub1 ht₁_mem.1) hgt₁_eq).symm
  let S₂ : Set ℝ := {t ∈ Set.Icc tmax v | g t ≤ y₀}
  have hS₂_ne : S₂.Nonempty := ⟨v, Set.right_mem_Icc.mpr htmax_Ioo.2.le, hy₀_lo_v.le⟩
  have hS₂_bdd : BddBelow S₂ := ⟨tmax, fun _ ht ↦ ht.1.1⟩
  have hS₂_closed : IsClosed S₂ := (hcont.mono hsub2).preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_Iic
  set t₂ : ℝ := sInf S₂
  have ht₂_mem : t₂ ∈ S₂ := hS₂_closed.csInf_mem hS₂_ne hS₂_bdd
  have ht₂_ne_tmax : t₂ ≠ tmax := fun heq ↦ by have := ht₂_mem.2; rw [heq] at this; linarith
  have htmax_lt_t₂ : tmax < t₂ := lt_of_le_of_ne ht₂_mem.1.1 ht₂_ne_tmax.symm
  have ht₂_gt_val : ∀ t ∈ Set.Ico tmax t₂, y₀ < g t := fun t ht ↦ by
    by_contra hle
    push Not at hle
    exact absurd (csInf_le hS₂_bdd ⟨⟨ht.1, ht.2.le.trans ht₂_mem.1.2⟩, hle⟩) ht.2.not_ge
  have hgt₂_eq : g t₂ = y₀ := by
    have hge : y₀ ≤ g t₂ := by
      have hcont_t₂ : ContinuousAt g t₂ := (hg t₂ (hsub2 ht₂_mem.1)).continuousAt
      have hev : ∀ᶠ t in 𝓝[<] t₂, y₀ ≤ g t := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds htmax_lt_t₂), self_mem_nhdsWithin]
          with t hgt hlt
        exact (ht₂_gt_val t ⟨hgt.le, hlt⟩).le
      exact ge_of_tendsto hcont_t₂.continuousWithinAt hev
    exact le_antisymm ht₂_mem.2 hge
  have ht₂_lt_v : t₂ < v :=
    lt_of_le_of_ne ht₂_mem.1.2 fun heq ↦ by rw [heq] at hgt₂_eq; linarith
  have ht₂_Ioo : t₂ ∈ Set.Ioo u v := ⟨htmax_Ioo.1.trans htmax_lt_t₂, ht₂_lt_v⟩
  have ht₂_deriv_nonpos : g' t₂ ≤ 0 := by
    have hsl := (hg t₂ (hsub2 ht₂_mem.1)).tendsto_slope_zero_left
    have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), t⁻¹ * (g (t₂ + t) - g t₂) ≤ 0 := by
      have hadd : Tendsto (fun t : ℝ ↦ t₂ + t) (𝓝 0) (𝓝 t₂) := by
        simpa using (tendsto_const_nhds (x := t₂)).add (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
      filter_upwards [nhdsWithin_le_nhds (hadd.eventually (Ioi_mem_nhds htmax_lt_t₂)),
        self_mem_nhdsWithin] with t hgt ht_neg
      have hlt : g t₂ < g (t₂ + t) :=
        hgt₂_eq ▸ ht₂_gt_val (t₂ + t) ⟨hgt.le, by linarith [Set.mem_Iio.mp ht_neg]⟩
      exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht_neg.le) (sub_nonneg.mpr hlt.le)
    exact le_of_tendsto hsl hev
  have hg't₂ : g' t₂ < 0 :=
    lt_of_le_of_ne ht₂_deriv_nonpos (hreg t₂ (hsub2 ht₂_mem.1) hgt₂_eq)
  exact ⟨t₁, ht₁_Ioo, t₂, ht₂_Ioo, hgt₁_eq.trans hgt₂_eq.symm, hg't₁, hg't₂⟩

/-- A `C¹` vertical curve on an open interval `Set.Ioo a b` parametrized by inclination has
monotone `y`-coordinate on `Set.Ioo a b`. -/
theorem monotoneOn_or_antitoneOn_y_of_isVerticalCurveOn
    {a b : ℝ} {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParamOn (Set.Ioo a b) r R)
    (hR : ContinuousOn R (Set.Ioo a b))
    (hvert : IsVerticalCurveOn (Set.Ioo a b) r) :
    MonotoneOn (fun θ ↦ r θ 1) (Set.Ioo a b) ∨
      AntitoneOn (fun θ ↦ r θ 1) (Set.Ioo a b) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hnot_mono, hnot_anti⟩
  let x : ℝ → ℝ := fun θ ↦ r θ 0
  let y : ℝ → ℝ := fun θ ↦ r θ 1
  let x' : ℝ → ℝ := fun θ ↦ R θ * Real.cos θ
  let y' : ℝ → ℝ := fun θ ↦ R θ * Real.sin θ
  have hx : ∀ θ ∈ Set.Ioo a b, HasDerivAt x (x' θ) θ := fun θ hθ ↦
    (hasDerivWithinAt_x_of_isInclinationParamOn hr hθ).hasDerivAt (isOpen_Ioo.mem_nhds hθ)
  have hy : ∀ θ ∈ Set.Ioo a b, HasDerivAt y (y' θ) θ := fun θ hθ ↦
    (hasDerivWithinAt_y_of_isInclinationParamOn hr hθ).hasDerivAt (isOpen_Ioo.mem_nhds hθ)
  have hy'_cont : ContinuousOn y' (Set.Ioo a b) :=
    hR.mul Real.continuous_sin.continuousOn
  have hex1 : ∃ c₁ ∈ Set.Ioo a b, y' c₁ < 0 := by
    simp only [MonotoneOn] at hnot_mono
    push Not at hnot_mono
    obtain ⟨p₁, hp₁, q₁, hq₁, hpq, hy_gt⟩ := hnot_mono
    have hpq_lt : p₁ < q₁ :=
      lt_of_le_of_ne hpq fun heq ↦ by rw [heq] at hy_gt; exact lt_irrefl _ hy_gt
    have hsub : Set.Icc p₁ q₁ ⊆ Set.Ioo a b :=
      fun t ht ↦ ⟨lt_of_lt_of_le hp₁.1 ht.1, lt_of_le_of_lt ht.2 hq₁.2⟩
    obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_hasDerivAt_eq_slope y y' hpq_lt
      (fun t ht ↦ (hy t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hy t (hsub (Set.Ioo_subset_Icc_self ht)))
    refine ⟨c₁, hsub (Set.Ioo_subset_Icc_self hc₁), ?_⟩
    rw [hc₁_eq]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hy_gt) (sub_pos.mpr hpq_lt)
  have hex2 : ∃ c₂ ∈ Set.Ioo a b, 0 < y' c₂ := by
    simp only [AntitoneOn] at hnot_anti
    push Not at hnot_anti
    obtain ⟨p₂, hp₂, q₂, hq₂, hpq, hy_lt⟩ := hnot_anti
    have hpq_lt : p₂ < q₂ :=
      lt_of_le_of_ne hpq fun heq ↦ by rw [heq] at hy_lt; exact lt_irrefl _ hy_lt
    have hsub : Set.Icc p₂ q₂ ⊆ Set.Ioo a b :=
      fun t ht ↦ ⟨lt_of_lt_of_le hp₂.1 ht.1, lt_of_le_of_lt ht.2 hq₂.2⟩
    obtain ⟨c₂, hc₂, hc₂_eq⟩ := exists_hasDerivAt_eq_slope y y' hpq_lt
      (fun t ht ↦ (hy t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hy t (hsub (Set.Ioo_subset_Icc_self ht)))
    refine ⟨c₂, hsub (Set.Ioo_subset_Icc_self hc₂), ?_⟩
    rw [hc₂_eq]
    exact div_pos (sub_pos.mpr hy_lt) (sub_pos.mpr hpq_lt)
  obtain ⟨c₁, hc₁, hy'c₁⟩ := hex1
  obtain ⟨c₂, hc₂, hy'c₂⟩ := hex2
  obtain ⟨t₁, ht₁, t₂, ht₂, hy_eq, hy't₁, hy't₂⟩ :
      ∃ t₁ ∈ Set.Ioo a b, ∃ t₂ ∈ Set.Ioo a b, y t₁ = y t₂ ∧ 0 < y' t₁ ∧ y' t₂ < 0 := by
    rcases lt_trichotomy c₁ c₂ with hlt | heq | hgt
    · have hsub : Set.Icc c₁ c₂ ⊆ Set.Ioo a b :=
        fun t ht ↦ ⟨lt_of_lt_of_le hc₁.1 ht.1, lt_of_le_of_lt ht.2 hc₂.2⟩
      obtain ⟨s₁, hs₁, s₂, hs₂, hs_eq, hs₁_neg, hs₂_pos⟩ :=
        exists_opposite_deriv_at_same_y_of_pos_neg (g := fun t ↦ -y t) (g' := fun t ↦ -y' t)
          hlt (fun t ht ↦ (hy t (hsub ht)).neg) (hy'_cont.mono hsub).neg
          (neg_pos.mpr hy'c₁) (neg_lt_zero.mpr hy'c₂)
      exact ⟨s₂, hsub (Set.Ioo_subset_Icc_self hs₂), s₁, hsub (Set.Ioo_subset_Icc_self hs₁),
        by linarith, by linarith, by linarith⟩
    · exfalso; rw [heq] at hy'c₁; linarith
    · have hsub : Set.Icc c₂ c₁ ⊆ Set.Ioo a b :=
        fun t ht ↦ ⟨lt_of_lt_of_le hc₂.1 ht.1, lt_of_le_of_lt ht.2 hc₁.2⟩
      obtain ⟨s₁, hs₁, s₂, hs₂, hs_eq, hs₁_pos, hs₂_neg⟩ :=
        exists_opposite_deriv_at_same_y_of_pos_neg (g := y) (g' := y')
          hgt (fun t ht ↦ hy t (hsub ht)) (hy'_cont.mono hsub) hy'c₂ hy'c₁
      exact ⟨s₁, hsub (Set.Ioo_subset_Icc_self hs₁), s₂, hsub (Set.Ioo_subset_Icc_self hs₂),
        hs_eq, hs₁_pos, hs₂_neg⟩
  rcases hvert with ⟨f, hf_vert⟩
  have hnhds2 : ∃ δ₂ > 0, Set.Icc (t₂ - δ₂) (t₂ + δ₂) ⊆ Set.Ioo a b ∧
      ∀ s ∈ Set.Icc (t₂ - δ₂) (t₂ + δ₂), y' s < 0 := by
    have hmem : ∀ᶠ s in 𝓝 t₂, s ∈ Set.Ioo a b ∧ y' s < 0 :=
      Filter.Eventually.and (isOpen_Ioo.mem_nhds ht₂)
        ((hy'_cont.continuousAt (isOpen_Ioo.mem_nhds ht₂)).eventually (Iio_mem_nhds hy't₂))
    obtain ⟨δ₂, hδ₂_pos, hδ₂_ball⟩ := Metric.mem_nhds_iff.mp hmem
    refine ⟨δ₂ / 2, by positivity, ?_, ?_⟩ <;> intro s hs <;>
      have hbt := hδ₂_ball (show s ∈ Metric.ball t₂ δ₂ from Metric.mem_ball.mpr (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]))
    · exact hbt.1
    · exact hbt.2
  obtain ⟨δ₂, hδ₂_pos, hIcc₂_sub, hy'₂_neg⟩ := hnhds2
  have hy_cont₂ : ContinuousOn y (Set.Icc (t₂ - δ₂) (t₂ + δ₂)) :=
    fun s hs ↦ (hy s (hIcc₂_sub hs)).continuousAt.continuousWithinAt
  have hy_anti₂ : StrictAntiOn y (Set.Icc (t₂ - δ₂) (t₂ + δ₂)) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) hy_cont₂
      (fun s hs ↦ (hy s (hIcc₂_sub (interior_subset hs))).hasDerivWithinAt)
      (fun s hs ↦ hy'₂_neg s (interior_subset hs))
  set wlo : ℝ := y (t₂ + δ₂)
  set whi : ℝ := y (t₂ - δ₂)
  have hwlo_lt : wlo < y t₂ :=
    hy_anti₂ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hwhi_gt : y t₂ < whi :=
    hy_anti₂ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  classical
  let θ₂ : ℝ → ℝ := fun w ↦
    if hw : w ∈ Set.Ioo wlo whi then
      Classical.choose (intermediate_value_Icc' (show t₂ - δ₂ ≤ t₂ + δ₂ by linarith)
        hy_cont₂ ⟨hw.1.le, hw.2.le⟩)
    else t₂
  have hθ₂_spec : ∀ w ∈ Set.Ioo wlo whi,
      θ₂ w ∈ Set.Ioo (t₂ - δ₂) (t₂ + δ₂) ∧ y (θ₂ w) = w := by
    intro w hw
    have hex := intermediate_value_Icc' (show t₂ - δ₂ ≤ t₂ + δ₂ by linarith)
      hy_cont₂ ⟨hw.1.le, hw.2.le⟩
    have hmem : Classical.choose hex ∈ Set.Icc (t₂ - δ₂) (t₂ + δ₂) :=
      (Classical.choose_spec hex).1
    have heq : y (Classical.choose hex) = w := (Classical.choose_spec hex).2
    rw [show θ₂ w = Classical.choose hex from dite_eq_left_of_eq_true (eq_true hw)]
    have hne1 : Classical.choose hex ≠ t₂ - δ₂ := fun h ↦ by
      rw [h] at heq; exact absurd heq (ne_of_lt hw.2).symm
    have hne2 : Classical.choose hex ≠ t₂ + δ₂ := fun h ↦ by
      rw [h] at heq; exact absurd heq (ne_of_gt hw.1).symm
    exact ⟨⟨lt_of_le_of_ne hmem.1 hne1.symm, lt_of_le_of_ne hmem.2 hne2⟩, heq⟩
  have hθ₂_anti : StrictAntiOn θ₂ (Set.Ioo wlo whi) := by
    intro w₁ hw₁ w₂ hw₂ hw₁₂
    by_contra hle
    push Not at hle
    have hy1 := (hθ₂_spec w₁ hw₁).2
    have hy2 := (hθ₂_spec w₂ hw₂).2
    have h1 := Set.Ioo_subset_Icc_self (hθ₂_spec w₁ hw₁).1
    have h2 := Set.Ioo_subset_Icc_self (hθ₂_spec w₂ hw₂).1
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, hy1] at hy2; linarith
    · exact absurd (hy_anti₂ h1 h2 hlt) (by rw [hy1, hy2]; exact hw₁₂.not_gt)
  have hθ₂_cont : ∀ w ∈ Set.Ioo wlo whi, ContinuousAt θ₂ w := by
    intro w hw
    rw [Metric.continuousAt_iff]
    intro ε hε
    set s : ℝ := θ₂ w
    have hs_mem : s ∈ Set.Ioo (t₂ - δ₂) (t₂ + δ₂) := (hθ₂_spec w hw).1
    have hs_eq : y s = w := (hθ₂_spec w hw).2
    set ε' : ℝ := min (ε / 2) (min (s - (t₂ - δ₂)) ((t₂ + δ₂) - s))
    have hε'_pos : 0 < ε' := by
      have h1 : 0 < s - (t₂ - δ₂) := sub_pos.mpr hs_mem.1
      have h2 : 0 < (t₂ + δ₂) - s := sub_pos.mpr hs_mem.2
      positivity
    have hε'_lt : ε' < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hs_lo_mem : s - ε' ∈ Set.Icc (t₂ - δ₂) (t₂ + δ₂) := by
      have : ε' ≤ s - (t₂ - δ₂) := (min_le_right _ _).trans (min_le_left _ _)
      constructor <;> linarith [hs_mem.1, hs_mem.2, hε'_pos]
    have hs_hi_mem : s + ε' ∈ Set.Icc (t₂ - δ₂) (t₂ + δ₂) := by
      have : ε' ≤ (t₂ + δ₂) - s := (min_le_right _ _).trans (min_le_right _ _)
      constructor <;> linarith [hs_mem.1, hs_mem.2, hε'_pos]
    have hy_lo_gt : w < y (s - ε') := by
      rw [← hs_eq]
      exact hy_anti₂ hs_lo_mem (Set.Ioo_subset_Icc_self hs_mem) (by linarith)
    have hy_hi_lt : y (s + ε') < w := by
      rw [← hs_eq]
      exact hy_anti₂ (Set.Ioo_subset_Icc_self hs_mem) hs_hi_mem (by linarith)
    set η : ℝ := min (min (y (s - ε') - w) (w - y (s + ε'))) (min (w - wlo) (whi - w))
    have hη_pos : 0 < η := by
      have h1 : 0 < y (s - ε') - w := sub_pos.mpr hy_lo_gt
      have h2 : 0 < w - y (s + ε') := sub_pos.mpr hy_hi_lt
      have h3 : 0 < w - wlo := sub_pos.mpr hw.1
      have h4 : 0 < whi - w := sub_pos.mpr hw.2
      positivity
    refine ⟨η, hη_pos, fun {w'} hw' ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hw' ⊢
    have hw'_Ioo : w' ∈ Set.Ioo wlo whi := by
      have : η ≤ min (w - wlo) (whi - w) := min_le_right _ _
      constructor <;> linarith [min_le_left (w - wlo) (whi - w),
        min_le_right (w - wlo) (whi - w)]
    have hs'_mem := Set.Ioo_subset_Icc_self (hθ₂_spec w' hw'_Ioo).1
    have hs'_eq : y (θ₂ w') = w' := (hθ₂_spec w' hw'_Ioo).2
    have hη₁ : η ≤ y (s - ε') - w := (min_le_left _ _).trans (min_le_left _ _)
    have hη₂ : η ≤ w - y (s + ε') := (min_le_left _ _).trans (min_le_right _ _)
    have hy_lt_lo : y (θ₂ w') < y (s - ε') := by rw [hs'_eq]; linarith
    have hy_gt_hi : y (s + ε') < y (θ₂ w') := by rw [hs'_eq]; linarith
    have hs'_gt : s - ε' < θ₂ w' := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hy_lt_lo; exact lt_irrefl _ hy_lt_lo
      · exact absurd (hy_anti₂ hs'_mem hs_lo_mem hlt) hy_lt_lo.not_gt
    have hs'_lt : θ₂ w' < s + ε' := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hy_gt_hi; exact lt_irrefl _ hy_gt_hi
      · exact absurd (hy_anti₂ hs_hi_mem hs'_mem hlt) hy_gt_hi.not_gt
    constructor <;> linarith
  have hθ₂_deriv : ∀ w ∈ Set.Ioo wlo whi, HasDerivAt θ₂ (y' (θ₂ w))⁻¹ w := by
    intro w hw
    have hs_mem : θ₂ w ∈ Set.Ioo (t₂ - δ₂) (t₂ + δ₂) := (hθ₂_spec w hw).1
    have hs_Ioo : θ₂ w ∈ Set.Ioo a b := hIcc₂_sub (Set.Ioo_subset_Icc_self hs_mem)
    have hne0 : y' (θ₂ w) ≠ 0 := (hy'₂_neg (θ₂ w) (Set.Ioo_subset_Icc_self hs_mem)).ne
    have hrinv : ∀ᶠ w' in 𝓝 w, y (θ₂ w') = w' := by
      filter_upwards [isOpen_Ioo.mem_nhds hw] with w' hw'
      exact (hθ₂_spec w' hw').2
    exact (hy (θ₂ w) hs_Ioo).of_local_left_inverse (hθ₂_cont w hw) hne0 hrinv
  have hnhds1 : ∃ δ₁ > 0, Set.Ioo (t₁ - δ₁) (t₁ + δ₁) ⊆ Set.Ioo a b ∧
      (∀ t ∈ Set.Ioo (t₁ - δ₁) (t₁ + δ₁), 0 < y' t) ∧
      (∀ t ∈ Set.Ioo (t₁ - δ₁) (t₁ + δ₁), y t ∈ Set.Ioo wlo whi) := by
    have hy_t₁_mem : y t₁ ∈ Set.Ioo wlo whi := hy_eq ▸ ⟨hwlo_lt, hwhi_gt⟩
    have hmem : ∀ᶠ t in 𝓝 t₁, t ∈ Set.Ioo a b ∧ 0 < y' t ∧ y t ∈ Set.Ioo wlo whi :=
      Filter.Eventually.and (isOpen_Ioo.mem_nhds ht₁) <|
        ((hy'_cont.continuousAt (isOpen_Ioo.mem_nhds ht₁)).eventually (Ioi_mem_nhds hy't₁)).and
        ((hy t₁ ht₁).continuousAt.eventually (isOpen_Ioo.mem_nhds hy_t₁_mem))
    obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.mem_nhds_iff.mp hmem
    refine ⟨δ₁, hδ₁_pos, ?_, ?_, ?_⟩ <;> intro t ht <;>
      have hbt := hδ₁_ball (show t ∈ Metric.ball t₁ δ₁ from Metric.mem_ball.mpr (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]))
    · exact hbt.1
    · exact hbt.2.1
    · exact hbt.2.2
  obtain ⟨δ₁, hδ₁_pos, hIoo₁_sub, hy'₁_pos, hy₁_Ioo⟩ := hnhds1
  have hy_mono₁ : StrictMonoOn y (Set.Ioo (t₁ - δ₁) (t₁ + δ₁)) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo _ _)
      (fun t ht ↦ (hy t (hIoo₁_sub ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hy t (hIoo₁_sub (interior_subset ht))).hasDerivWithinAt)
      (fun t ht ↦ hy'₁_pos t (interior_subset ht))
  have hsin_zero : ∀ t ∈ Set.Ioo (t₁ - δ₁) (t₁ + δ₁), Real.sin (t - θ₂ (y t)) = 0 := by
    intro t ht
    set w : ℝ := y t
    have hw : w ∈ Set.Ioo wlo whi := hy₁_Ioo t ht
    set s : ℝ := θ₂ w
    have hs_mem : s ∈ Set.Ioo (t₂ - δ₂) (t₂ + δ₂) := (hθ₂_spec w hw).1
    have hs_Ioo : s ∈ Set.Ioo a b := hIcc₂_sub (Set.Ioo_subset_Icc_self hs_mem)
    have hcomp_deriv : HasDerivAt (fun τ ↦ x (θ₂ (y τ)))
        (x' s * ((y' s)⁻¹ * y' t)) t := by
      have hinner : HasDerivAt (fun τ ↦ θ₂ (y τ)) ((y' s)⁻¹ * y' t) t := by
        simpa only [Function.comp_def] using (hθ₂_deriv w hw).comp t (hy t (hIoo₁_sub ht))
      simpa only [Function.comp_def] using (hx s hs_Ioo).comp t hinner
    have hcomp_eq : (fun τ ↦ x (θ₂ (y τ))) =ᶠ[𝓝 t] x := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
      have hwτ : y τ ∈ Set.Ioo wlo whi := hy₁_Ioo τ hτ
      have hsτ_Ioo : θ₂ (y τ) ∈ Set.Ioo a b :=
        hIcc₂_sub (Set.Ioo_subset_Icc_self (hθ₂_spec (y τ) hwτ).1)
      have hysτ : y (θ₂ (y τ)) = y τ := (hθ₂_spec (y τ) hwτ).2
      dsimp only [x]
      rw [hf_vert (θ₂ (y τ)) hsτ_Ioo, hf_vert τ (hIoo₁_sub hτ)]
      exact congrArg f hysτ
    have hcomp_deriv' : HasDerivAt (fun τ ↦ x (θ₂ (y τ))) (x' t) t :=
      (hx t (hIoo₁_sub ht)).congr_of_eventuallyEq hcomp_eq
    have heq_deriv : x' s * ((y' s)⁻¹ * y' t) = x' t :=
      HasDerivAt.unique hcomp_deriv hcomp_deriv'
    have hy's_neg : y' s < 0 := hy'₂_neg s (Set.Ioo_subset_Icc_self hs_mem)
    have hy't_pos : 0 < y' t := hy'₁_pos t ht
    have hRs : R s ≠ 0 := fun h0 ↦ by
      dsimp [y'] at hy's_neg; rw [h0, zero_mul] at hy's_neg; linarith
    have hRt : R t ≠ 0 := fun h0 ↦ by
      dsimp [y'] at hy't_pos; rw [h0, zero_mul] at hy't_pos; linarith
    have hsin_s : Real.sin s ≠ 0 := fun h0 ↦ by
      dsimp [y'] at hy's_neg; rw [h0, mul_zero] at hy's_neg; linarith
    dsimp [x', y'] at heq_deriv
    have hys_ne : R s * Real.sin s ≠ 0 := mul_ne_zero hRs hsin_s
    field_simp [hys_ne, hRt] at heq_deriv
    rw [Real.sin_sub]
    linarith
  let h : ℝ → ℝ := fun t ↦ t - θ₂ (y t)
  have hh_cont : ContinuousOn h (Set.Ioo (t₁ - δ₁) (t₁ + δ₁)) := by
    intro t ht
    have h1 : ContinuousAt (fun τ : ℝ ↦ τ) t := continuousAt_id
    have h2 : ContinuousAt (fun τ : ℝ ↦ θ₂ (y τ)) t :=
      (hθ₂_cont (y t) (hy₁_Ioo t ht)).comp (hy t (hIoo₁_sub ht)).continuousAt
    exact (h1.sub h2).continuousWithinAt
  have hh_mono : StrictMonoOn h (Set.Ioo (t₁ - δ₁) (t₁ + δ₁)) := by
    intro a₁ ha₁ a₂ ha₂ ha₁₂
    have hy_lt : y a₁ < y a₂ := hy_mono₁ ha₁ ha₂ ha₁₂
    have hθ_gt : θ₂ (y a₂) < θ₂ (y a₁) := hθ₂_anti (hy₁_Ioo a₁ ha₁) (hy₁_Ioo a₂ ha₂) hy_lt
    dsimp [h]
    linarith
  set ta : ℝ := t₁ - δ₁ / 2
  set tb : ℝ := t₁ + δ₁ / 2
  have hta_mem : ta ∈ Set.Ioo (t₁ - δ₁) (t₁ + δ₁) := by dsimp [ta]; constructor <;> linarith
  have htb_mem : tb ∈ Set.Ioo (t₁ - δ₁) (t₁ + δ₁) := by dsimp [tb]; constructor <;> linarith
  have htab : ta < tb := by dsimp [ta, tb]; linarith
  have hsub_ab : Set.Icc ta tb ⊆ Set.Ioo (t₁ - δ₁) (t₁ + δ₁) :=
    fun t ht ↦ ⟨lt_of_lt_of_le hta_mem.1 ht.1, lt_of_le_of_lt ht.2 htb_mem.2⟩
  have hha_lt_hb : h ta < h tb := hh_mono hta_mem htb_mem htab
  set z₀ : ℝ := (h ta + h tb) / 2
  have hz₀_mem : z₀ ∈ Set.Ioo (h ta) (h tb) := by dsimp [z₀]; constructor <;> linarith
  have hsin_nhds : Real.sin =ᶠ[𝓝 z₀] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz₀_mem] with z hz
    obtain ⟨t, ht_mem, rfl⟩ := intermediate_value_Icc htab.le (hh_cont.mono hsub_ab)
      ⟨hz.1.le, hz.2.le⟩
    exact hsin_zero t (hsub_ab ht_mem)
  have hcos0 : Real.cos z₀ = 0 :=
    HasDerivAt.unique (Real.hasDerivAt_sin z₀)
      ((hasDerivAt_const z₀ 0).congr_of_eventuallyEq hsin_nhds)
  have hsin0 : Real.sin z₀ = 0 := hsin_nhds.eq_of_nhds
  have hid := Real.sin_sq_add_cos_sq z₀
  rw [hsin0, hcos0] at hid
  norm_num at hid

end VerticalMonotonicity

end Papers.arxiv_2206_09510
