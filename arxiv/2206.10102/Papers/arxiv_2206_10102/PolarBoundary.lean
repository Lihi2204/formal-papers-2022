module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Suzanne Boyd and Alexander J. Mitchell,
"The Boundedness Locus and baby Mandelbrot sets for some generalized McMullen maps",
arXiv:2206.10102 (v3), https://arxiv.org/abs/2206.10102, DOI: 10.1142/S0218127423501079.
Original paper copyright (c) 2022-2023 Suzanne Boyd and Alexander J. Mitchell, licensed under CC
BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2206_10102.PolarSector
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Analysis.Contour.Winding.Number.Basic
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.Conformal.ArgumentPrinciple
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Reparam
import TauCeti.Analysis.Contour.Winding.Number.Homotopy
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.Contour.Winding.Number.Translate

/-!
# Polar Sector Boundaries, Winding Numbers, and Translated Sectors

This module constructs the positively oriented 4-piece piecewise-$C^1$ boundary loop
`polarRectBoundary` on $[0, 1]$ for polar sectors, proves winding number $1$ on the interior and
$0$ on the exterior, and transfers Jordan domain, simple connectivity, and winding-number properties
to translated polar sectors.

## Main declarations

- `Papers.arxiv_2206_10102.polarRectBoundary`: positively oriented 4-piece piecewise-$C^1$
  boundary loop on $[0, 1]$ traversing the bottom ray, outer arc, top ray, and inner arc.
- `Papers.arxiv_2206_10102.windingNumber_polarRectBoundary_eq_one`,
  `Papers.arxiv_2206_10102.windingNumber_polarRectBoundary_eq_zero`: winding numbers inside and
  outside a polar sector, plus translated counterparts.

## Source correspondence

Corresponds to `Boyd_Mitchell_arxiv_June_2023.tex` (`arXiv:2206.10102v3`): boundary loops
$\partial \mathbf{W}_{n,c}$, $\partial \mathbf{W}_{n,a,k}$, and $\partial \mathcal{W}_{n,a}$ in
Proposition 3.10, Theorem 4.7, and Theorem 5.7.
-/

public section

namespace Papers.arxiv_2206_10102

open Complex Filter Metric Set Topology
open scoped Interval

/-! ### Positively oriented polar sector boundary and winding numbers -/

/-- Positively oriented 4-piece piecewise-`C¹` closed loop on `[0, 1]` tracing the boundary of
`polarSector r₁ r₂ θ₁ θ₂`: bottom ray on `[0, 1/4]`, outer arc on `[1/4, 1/2]`, top ray on
`[1/2, 3/4]`, and inner arc on `[3/4, 1]`. -/
noncomputable def polarRectBoundary (r₁ r₂ θ₁ θ₂ : ℝ) (t : ℝ) : ℂ :=
  if t ≤ 1 / 4 then
    polarMap (r₁ + 4 * t * (r₂ - r₁), θ₁)
  else if t ≤ 1 / 2 then
    polarMap (r₂, θ₁ + (4 * t - 1) * (θ₂ - θ₁))
  else if t ≤ 3 / 4 then
    polarMap (r₂ + (4 * t - 2) * (r₁ - r₂), θ₂)
  else
    polarMap (r₁, θ₂ + (4 * t - 3) * (θ₁ - θ₂))

/-- Unfolding identity for `polarRectBoundary`. -/
theorem polarRectBoundary_def (r₁ r₂ θ₁ θ₂ t : ℝ) :
    polarRectBoundary r₁ r₂ θ₁ θ₂ t =
      if t ≤ 1 / 4 then
        polarMap (r₁ + 4 * t * (r₂ - r₁), θ₁)
      else if t ≤ 1 / 2 then
        polarMap (r₂, θ₁ + (4 * t - 1) * (θ₂ - θ₁))
      else if t ≤ 3 / 4 then
        polarMap (r₂ + (4 * t - 2) * (r₁ - r₂), θ₂)
      else
        polarMap (r₁, θ₂ + (4 * t - 3) * (θ₁ - θ₂)) := by
  rfl

@[simp, grind =]
theorem polarRectBoundary_zero (r₁ r₂ θ₁ θ₂ : ℝ) :
    polarRectBoundary r₁ r₂ θ₁ θ₂ 0 = polarMap (r₁, θ₁) := by
  rw [polarRectBoundary_def, ite_eq_left (by norm_num)]
  ring_nf

/-- Evaluation of `polarRectBoundary` at `t = 1 / 4`. -/
theorem polarRectBoundary_quarter (r₁ r₂ θ₁ θ₂ : ℝ) :
    polarRectBoundary r₁ r₂ θ₁ θ₂ (1 / 4) = polarMap (r₂, θ₁) := by
  rw [polarRectBoundary_def, ite_eq_left le_rfl]
  ring_nf

/-- Evaluation of `polarRectBoundary` at `t = 1 / 2`. -/
theorem polarRectBoundary_half (r₁ r₂ θ₁ θ₂ : ℝ) :
    polarRectBoundary r₁ r₂ θ₁ θ₂ (1 / 2) = polarMap (r₂, θ₂) := by
  rw [polarRectBoundary_def, ite_eq_right (by norm_num), ite_eq_left le_rfl]
  ring_nf

@[simp, grind =]
theorem polarRectBoundary_threeQuarter (r₁ r₂ θ₁ θ₂ : ℝ) :
    polarRectBoundary r₁ r₂ θ₁ θ₂ (3 / 4) = polarMap (r₁, θ₂) := by
  rw [polarRectBoundary_def, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_left le_rfl]
  ring_nf

@[simp, grind =]
theorem polarRectBoundary_one (r₁ r₂ θ₁ θ₂ : ℝ) :
    polarRectBoundary r₁ r₂ θ₁ θ₂ 1 = polarMap (r₁, θ₁) := by
  rw [polarRectBoundary_def, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num)]
  ring_nf

/-- `polarRectBoundary` is a closed loop on `[0, 1]`. -/
theorem polarRectBoundary_zero_eq_one (r₁ r₂ θ₁ θ₂ : ℝ) :
    polarRectBoundary r₁ r₂ θ₁ θ₂ 0 = polarRectBoundary r₁ r₂ θ₁ θ₂ 1 := by
  rw [polarRectBoundary_zero, polarRectBoundary_one]

/-- Formula for `polarRectBoundary` on the bottom ray interval `[0, 1/4]`. -/
theorem polarRectBoundary_of_mem_Icc_zero_quarter {r₁ r₂ θ₁ θ₂ t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (1 / 4)) :
    polarRectBoundary r₁ r₂ θ₁ θ₂ t = polarMap (r₁ + 4 * t * (r₂ - r₁), θ₁) := by
  rw [polarRectBoundary_def, ite_eq_left ht.2]

/-- Formula for `polarRectBoundary` on the outer arc interval `[1/4, 1/2]`. -/
theorem polarRectBoundary_of_mem_Icc_quarter_half {r₁ r₂ θ₁ θ₂ t : ℝ}
    (ht : t ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    polarRectBoundary r₁ r₂ θ₁ θ₂ t = polarMap (r₂, θ₁ + (4 * t - 1) * (θ₂ - θ₁)) := by
  rcases ht.1.eq_or_lt with rfl | hlt
  · rw [polarRectBoundary_quarter]
    congr 1; ext <;> [rfl; ring]
  · rw [polarRectBoundary_def, ite_eq_right (not_le.mpr hlt), ite_eq_left ht.2]

/-- Formula for `polarRectBoundary` on the top ray interval `[1/2, 3/4]`. -/
theorem polarRectBoundary_of_mem_Icc_half_threeQuarter {r₁ r₂ θ₁ θ₂ t : ℝ}
    (ht : t ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    polarRectBoundary r₁ r₂ θ₁ θ₂ t = polarMap (r₂ + (4 * t - 2) * (r₁ - r₂), θ₂) := by
  rcases ht.1.eq_or_lt with rfl | hlt
  · rw [polarRectBoundary_half]
    congr 1; ext <;> [ring; rfl]
  · rw [polarRectBoundary_def, ite_eq_right (by linarith), ite_eq_right (not_le.mpr hlt),
      ite_eq_left ht.2]

/-- Formula for `polarRectBoundary` on the inner arc interval `[3/4, 1]`. -/
theorem polarRectBoundary_of_mem_Icc_threeQuarter_one {r₁ r₂ θ₁ θ₂ t : ℝ}
    (ht : t ∈ Icc (3 / 4 : ℝ) 1) :
    polarRectBoundary r₁ r₂ θ₁ θ₂ t = polarMap (r₁, θ₂ + (4 * t - 3) * (θ₁ - θ₂)) := by
  rcases ht.1.eq_or_lt with rfl | hlt
  · rw [polarRectBoundary_threeQuarter]
    congr 1; ext <;> [rfl; ring]
  · rw [polarRectBoundary_def, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (not_le.mpr hlt)]

/-- Joint continuity of `polarRectBoundary` in `(r₁, r₂, θ₁, θ₂, t)`. -/
private lemma continuous_polarRectBoundary_uncurry :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      polarRectBoundary p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have hc1 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      polarMap (p.1 + 4 * p.2.2.2.2 * (p.2.1 - p.1), p.2.2.1)) :=
    continuous_polarMap.comp (by fun_prop)
  have hc2 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      polarMap (p.2.1, p.2.2.1 + (4 * p.2.2.2.2 - 1) * (p.2.2.2.1 - p.2.2.1))) :=
    continuous_polarMap.comp (by fun_prop)
  have hc3 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      polarMap (p.2.1 + (4 * p.2.2.2.2 - 2) * (p.1 - p.2.1), p.2.2.2.1)) :=
    continuous_polarMap.comp (by fun_prop)
  have hc4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      polarMap (p.1, p.2.2.2.1 + (4 * p.2.2.2.2 - 3) * (p.2.2.1 - p.2.2.2.1))) :=
    continuous_polarMap.comp (by fun_prop)
  have hg3 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      if p.2.2.2.2 ≤ 3 / 4 then polarMap (p.2.1 + (4 * p.2.2.2.2 - 2) * (p.1 - p.2.1), p.2.2.2.1)
      else polarMap (p.1, p.2.2.2.1 + (4 * p.2.2.2.2 - 3) * (p.2.2.1 - p.2.2.2.1))) :=
    Continuous.if_le hc3 hc4 (by fun_prop) continuous_const fun p hp ↦ by rw [hp]; ring_nf
  have hg2 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      if p.2.2.2.2 ≤ 1 / 2 then
        polarMap (p.2.1, p.2.2.1 + (4 * p.2.2.2.2 - 1) * (p.2.2.2.1 - p.2.2.1))
      else if p.2.2.2.2 ≤ 3 / 4 then
        polarMap (p.2.1 + (4 * p.2.2.2.2 - 2) * (p.1 - p.2.1), p.2.2.2.1)
      else polarMap (p.1, p.2.2.2.1 + (4 * p.2.2.2.2 - 3) * (p.2.2.1 - p.2.2.2.1))) :=
    Continuous.if_le hc2 hg3 (by fun_prop) continuous_const fun p hp ↦ by
      rw [hp, ite_eq_left (by norm_num)]
      ring_nf
  exact Continuous.if_le hc1 hg2 (by fun_prop) continuous_const fun p hp ↦ by
    rw [hp, ite_eq_left (by norm_num)]
    ring_nf

/-- `polarRectBoundary r₁ r₂ θ₁ θ₂` is piecewise `C¹` on `[0, 1]`. -/
theorem isPiecewiseC1On_polarRectBoundary (r₁ r₂ θ₁ θ₂ : ℝ) :
    TauCeti.IsPiecewiseC1On (polarRectBoundary r₁ r₂ θ₁ θ₂) 0 1 := by
  have h1 : TauCeti.IsPiecewiseC1On (fun t ↦ polarMap (r₁ + 4 * t * (r₂ - r₁), θ₁)) 0 (1 / 4) :=
    .of_contDiffOn (contDiff_polarMap.comp (by fun_prop)).contDiffOn
  have h2 : TauCeti.IsPiecewiseC1On
      (fun t ↦ polarMap (r₂, θ₁ + (4 * t - 1) * (θ₂ - θ₁))) (1 / 4) (1 / 2) :=
    .of_contDiffOn (contDiff_polarMap.comp (by fun_prop)).contDiffOn
  have h3 : TauCeti.IsPiecewiseC1On
      (fun t ↦ polarMap (r₂ + (4 * t - 2) * (r₁ - r₂), θ₂)) (1 / 2) (3 / 4) :=
    .of_contDiffOn (contDiff_polarMap.comp (by fun_prop)).contDiffOn
  have h4 : TauCeti.IsPiecewiseC1On
      (fun t ↦ polarMap (r₁, θ₂ + (4 * t - 3) * (θ₁ - θ₂))) (3 / 4) 1 :=
    .of_contDiffOn (contDiff_polarMap.comp (by fun_prop)).contDiffOn
  have hg3 := h3.if_le h4 (by norm_num) (by norm_num) (by ring_nf)
  have hg2 := h2.if_le hg3 (by norm_num) (by norm_num)
    (by rw [ite_eq_left (by norm_num)]; ring_nf)
  exact h1.if_le hg2 (by norm_num) (by norm_num)
    (by rw [ite_eq_left (by norm_num)]; ring_nf)

/-- Every point of `polarRectBoundary r₁ r₂ θ₁ θ₂` on `[0, 1]` lies on one of the four boundary
sides. -/
theorem polarRectBoundary_mem_sides {r₁ r₂ θ₁ θ₂ t : ℝ} (hr : r₁ ≤ r₂) (hθ : θ₁ ≤ θ₂)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    polarRectBoundary r₁ r₂ θ₁ θ₂ t ∈
      (fun r ↦ polarMap (r, θ₁)) '' Icc r₁ r₂ ∪
        (fun θ ↦ polarMap (r₂, θ)) '' Icc θ₁ θ₂ ∪
        (fun r ↦ polarMap (r, θ₂)) '' Icc r₁ r₂ ∪
        (fun θ ↦ polarMap (r₁, θ)) '' Icc θ₁ θ₂ := by
  by_cases h1 : t ≤ 1 / 4
  · left; left; left
    exact ⟨r₁ + 4 * t * (r₂ - r₁), ⟨by nlinarith [ht.1], by nlinarith⟩,
      (polarRectBoundary_of_mem_Icc_zero_quarter ⟨ht.1, h1⟩).symm⟩
  · by_cases h2 : t ≤ 1 / 2
    · left; left; right
      exact ⟨θ₁ + (4 * t - 1) * (θ₂ - θ₁), ⟨by nlinarith, by nlinarith⟩,
        (polarRectBoundary_of_mem_Icc_quarter_half ⟨by linarith, h2⟩).symm⟩
    · by_cases h3 : t ≤ 3 / 4
      · left; right
        exact ⟨r₂ + (4 * t - 2) * (r₁ - r₂), ⟨by nlinarith, by nlinarith⟩,
          (polarRectBoundary_of_mem_Icc_half_threeQuarter ⟨by linarith, h3⟩).symm⟩
      · right
        exact ⟨θ₂ + (4 * t - 3) * (θ₁ - θ₂), ⟨by nlinarith [ht.2], by nlinarith⟩,
          (polarRectBoundary_of_mem_Icc_threeQuarter_one ⟨by linarith, ht.2⟩).symm⟩

/-- On `[0, 1]`, `polarRectBoundary r₁ r₂ θ₁ θ₂` stays in `closedPolarSector r₁ r₂ θ₁ θ₂`. -/
theorem polarRectBoundary_mem_closedPolarSector {r₁ r₂ θ₁ θ₂ t : ℝ} (hr : r₁ ≤ r₂) (hθ : θ₁ ≤ θ₂)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    polarRectBoundary r₁ r₂ θ₁ θ₂ t ∈ closedPolarSector r₁ r₂ θ₁ θ₂ := by
  rcases polarRectBoundary_mem_sides hr hθ ht with
    ((⟨r, hr', h⟩ | ⟨θ, hθ', h⟩) | ⟨r, hr', h⟩) | ⟨θ, hθ', h⟩
  · exact h ▸ polarMap_mem_closedPolarSector hr' ⟨le_rfl, hθ⟩
  · exact h ▸ polarMap_mem_closedPolarSector ⟨hr, le_rfl⟩ hθ'
  · exact h ▸ polarMap_mem_closedPolarSector hr' ⟨hθ, le_rfl⟩
  · exact h ▸ polarMap_mem_closedPolarSector ⟨le_rfl, hr⟩ hθ'

/-- The trace of `polarRectBoundary r₁ r₂ θ₁ θ₂` over `[0, 1]` equals the union of the four
boundary arcs and rays whenever `r₁ ≤ r₂` and `θ₁ ≤ θ₂`. -/
theorem image_polarRectBoundary_eq_sides {r₁ r₂ θ₁ θ₂ : ℝ} (hr : r₁ ≤ r₂) (hθ : θ₁ ≤ θ₂) :
    polarRectBoundary r₁ r₂ θ₁ θ₂ '' Icc 0 1 =
      (fun r ↦ polarMap (r, θ₁)) '' Icc r₁ r₂ ∪
        (fun θ ↦ polarMap (r₂, θ)) '' Icc θ₁ θ₂ ∪
        (fun r ↦ polarMap (r, θ₂)) '' Icc r₁ r₂ ∪
        (fun θ ↦ polarMap (r₁, θ)) '' Icc θ₁ θ₂ := by
  refine subset_antisymm (by rintro _ ⟨t, ht, rfl⟩; exact polarRectBoundary_mem_sides hr hθ ht) ?_
  rintro _ (((⟨r, hr', rfl⟩ | ⟨θ, hθ', rfl⟩) | ⟨r, hr', rfl⟩) | ⟨θ, hθ', rfl⟩)
  · rcases hr.eq_or_lt with rfl | hlt
    · exact ⟨0, by norm_num, by rw [polarRectBoundary_zero, le_antisymm hr'.2 hr'.1]⟩
    · have hpos : 0 < r₂ - r₁ := sub_pos.mpr hlt
      let t := (r - r₁) / (4 * (r₂ - r₁))
      have ht : t ∈ Icc (0 : ℝ) (1 / 4) :=
        ⟨div_nonneg (sub_nonneg.mpr hr'.1) (by positivity),
          (div_le_iff₀ (by positivity)).mpr (by linarith [hr'.2])⟩
      refine ⟨t, ⟨ht.1, ht.2.trans (by norm_num)⟩, ?_⟩
      rw [polarRectBoundary_of_mem_Icc_zero_quarter ht]
      congr 1; ext; · dsimp [t]; field_simp [hpos.ne']; ring
      · rfl
  · rcases hθ.eq_or_lt with rfl | hlt
    · exact ⟨1 / 4, by norm_num, by rw [polarRectBoundary_quarter, le_antisymm hθ'.2 hθ'.1]⟩
    · have hpos : 0 < θ₂ - θ₁ := sub_pos.mpr hlt
      let t := (1 + (θ - θ₁) / (θ₂ - θ₁)) / 4
      have hq : (θ - θ₁) / (θ₂ - θ₁) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hθ'.1) hpos.le, (div_le_one hpos).mpr (by linarith [hθ'.2])⟩
      have ht : t ∈ Icc (1 / 4 : ℝ) (1 / 2) := ⟨by dsimp [t]; linarith [hq.1],
        by dsimp [t]; linarith [hq.2]⟩
      refine ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [polarRectBoundary_of_mem_Icc_quarter_half ht]
      congr 1; ext; · rfl
      · dsimp [t]; field_simp [hpos.ne']; ring
  · rcases hr.eq_or_lt with rfl | hlt
    · exact ⟨1 / 2, by norm_num, by rw [polarRectBoundary_half, le_antisymm hr'.2 hr'.1]⟩
    · have hpos : 0 < r₂ - r₁ := sub_pos.mpr hlt
      let t := (2 + (r₂ - r) / (r₂ - r₁)) / 4
      have hq : (r₂ - r) / (r₂ - r₁) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hr'.2) hpos.le, (div_le_one hpos).mpr (by linarith [hr'.1])⟩
      have ht : t ∈ Icc (1 / 2 : ℝ) (3 / 4) := ⟨by dsimp [t]; linarith [hq.1],
        by dsimp [t]; linarith [hq.2]⟩
      refine ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [polarRectBoundary_of_mem_Icc_half_threeQuarter ht]
      congr 1; ext; · dsimp [t]; field_simp [hpos.ne']; ring
      · rfl
  · rcases hθ.eq_or_lt with rfl | hlt
    · exact ⟨3 / 4, by norm_num, by rw [polarRectBoundary_threeQuarter, le_antisymm hθ'.2 hθ'.1]⟩
    · have hpos : 0 < θ₂ - θ₁ := sub_pos.mpr hlt
      let t := (3 + (θ₂ - θ) / (θ₂ - θ₁)) / 4
      have hq : (θ₂ - θ) / (θ₂ - θ₁) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hθ'.2) hpos.le, (div_le_one hpos).mpr (by linarith [hθ'.1])⟩
      have ht : t ∈ Icc (3 / 4 : ℝ) 1 := ⟨by dsimp [t]; linarith [hq.1],
        by dsimp [t]; linarith [hq.2]⟩
      refine ⟨t, ⟨by linarith [ht.1], ht.2⟩, ?_⟩
      rw [polarRectBoundary_of_mem_Icc_threeQuarter_one ht]
      congr 1; ext; · rfl
      · dsimp [t]; field_simp [hpos.ne']; ring

/-- The image of `[0, 1]` under `polarRectBoundary r₁ r₂ θ₁ θ₂` is the frontier of
`polarSector r₁ r₂ θ₁ θ₂`. -/
theorem image_polarRectBoundary_eq_frontier_polarSector {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁)
    (hr : r₁ < r₂) (hθ₁ : θ₁ < θ₂) (hθ₂ : θ₂ - θ₁ < 2 * Real.pi) :
    polarRectBoundary r₁ r₂ θ₁ θ₂ '' Icc 0 1 = frontier (polarSector r₁ r₂ θ₁ θ₂) := by
  rw [image_polarRectBoundary_eq_sides hr.le hθ₁.le, frontier_polarSector_eq hr₁ hr hθ₁ hθ₂]

/-- At a simple zero `f w₀ = 0` with `deriv f w₀ ≠ 0`, `analyticOrderNatAt f w₀ = 1`. -/
private lemma analyticOrderNatAt_eq_one_of_deriv_ne_zero {f : ℂ → ℂ} {w₀ : ℂ}
    (hf : AnalyticAt ℂ f w₀) (hf0 : f w₀ = 0) (hderiv : deriv f w₀ ≠ 0) :
    analyticOrderNatAt f w₀ = 1 := by
  have hord : analyticOrderAt f w₀ = (1 : ℕ) := by
    rw [hf.analyticOrderAt_eq_natCast]
    refine ⟨dslope f w₀, hf.dslope w₀, ?_, Filter.Eventually.of_forall fun w ↦ ?_⟩
    · rwa [dslope_same]
    · simpa [hf0] using (sub_smul_dslope f w₀ w).symm
  simp [analyticOrderNatAt, hord]

/-- Straight-line homotopy on `[0, 1]` between `exp ∘ rectBoundary z₁ z₂ ∘ (4 * ·)` and
`polarRectBoundary r₁ r₂ θ₁ θ₂` stays in `frontier (polarSector r₁ r₂ θ₁ θ₂)`. -/
private lemma seg_exp_rectBoundary_mem_frontier {r₁ r₂ θ₁ θ₂ u t : ℝ} (hr₁ : 0 < r₁)
    (hr : r₁ < r₂) (hθ₁ : θ₁ < θ₂) (hθ₂ : θ₂ - θ₁ < 2 * Real.pi)
    (hu : u ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    let z₁ : ℂ := (Real.log r₁ : ℂ) + (θ₁ : ℂ) * Complex.I
    let z₂ : ℂ := (Real.log r₂ : ℂ) + (θ₂ : ℂ) * Complex.I
    (1 - u) • Complex.exp (Complex.rectBoundary z₁ z₂ (4 * t)) +
        u • polarRectBoundary r₁ r₂ θ₁ θ₂ t ∈
      frontier (polarSector r₁ r₂ θ₁ θ₂) := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hlog : Real.log r₁ < Real.log r₂ := Real.log_lt_log hr₁ hr
  intro z₁ z₂
  rw [frontier_polarSector_eq hr₁ hr hθ₁ hθ₂]
  by_cases h1 : t ≤ 1 / 4
  · left; left; left
    have hs : 4 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
    have hexp_eq : Complex.exp (Complex.rectBoundary z₁ z₂ (4 * t)) =
        polarMap (Real.exp (Real.log r₁ + 4 * t * (Real.log r₂ - Real.log r₁)), θ₁) := by
      rw [Complex.rectBoundary_of_mem_Icc_zero_one hs, polarMap_eq_exp (Real.exp_pos _),
        Real.log_exp]; simp [z₁, z₂]
    have hR₁ : Real.exp (Real.log r₁ + 4 * t * (Real.log r₂ - Real.log r₁)) ∈ Icc r₁ r₂ :=
      ⟨(Real.log_le_iff_le_exp hr₁).mp (by nlinarith [hs.1, hlog.le]),
        (Real.le_log_iff_exp_le hr₂).mp (by nlinarith [hs.2, hlog.le])⟩
    have hR₂ : r₁ + 4 * t * (r₂ - r₁) ∈ Icc r₁ r₂ :=
      ⟨by nlinarith [ht.1, hr.le], by nlinarith [hr.le]⟩
    refine ⟨(1 - u) * Real.exp (Real.log r₁ + 4 * t * (Real.log r₂ - Real.log r₁)) +
      u * (r₁ + 4 * t * (r₂ - r₁)),
      ⟨by nlinarith [hu.1, hu.2, hR₁.1, hR₂.1], by nlinarith [hu.1, hu.2, hR₁.2, hR₂.2]⟩, ?_⟩
    rw [hexp_eq, polarRectBoundary_of_mem_Icc_zero_quarter ⟨ht.1, h1⟩]
    simp only [polarMap_def, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_one]; ring
  · by_cases h2 : t ≤ 1 / 2
    · left; left; right
      have hs : 4 * t ∈ Icc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
      have hexp_eq : Complex.exp (Complex.rectBoundary z₁ z₂ (4 * t)) =
          polarMap (r₂, θ₁ + (4 * t - 1) * (θ₂ - θ₁)) := by
        rw [Complex.rectBoundary_of_mem_Icc_one_two hs, polarMap_eq_exp hr₂]; simp [z₁, z₂]
      refine ⟨θ₁ + (4 * t - 1) * (θ₂ - θ₁), ⟨by nlinarith [hθ₁.le], by nlinarith [hθ₁.le]⟩, ?_⟩
      rw [hexp_eq, polarRectBoundary_of_mem_Icc_quarter_half ⟨by linarith, h2⟩]
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    · by_cases h3 : t ≤ 3 / 4
      · left; right
        have hs : 4 * t ∈ Icc (2 : ℝ) 3 := ⟨by linarith, by linarith⟩
        have hexp_eq : Complex.exp (Complex.rectBoundary z₁ z₂ (4 * t)) =
            polarMap (Real.exp (Real.log r₂ + (4 * t - 2) * (Real.log r₁ - Real.log r₂)), θ₂) := by
          rw [Complex.rectBoundary_of_mem_Icc_two_three hs, polarMap_eq_exp (Real.exp_pos _),
            Real.log_exp]; simp [z₁, z₂]
        have hR₁ :
            Real.exp (Real.log r₂ + (4 * t - 2) * (Real.log r₁ - Real.log r₂)) ∈ Icc r₁ r₂ :=
          ⟨(Real.log_le_iff_le_exp hr₁).mp (by nlinarith [hs.2, hlog.le]),
            (Real.le_log_iff_exp_le hr₂).mp (by nlinarith [hs.1, hlog.le])⟩
        have hR₂ : r₂ + (4 * t - 2) * (r₁ - r₂) ∈ Icc r₁ r₂ :=
          ⟨by nlinarith [hr.le], by nlinarith [hr.le]⟩
        refine ⟨(1 - u) * Real.exp (Real.log r₂ + (4 * t - 2) * (Real.log r₁ - Real.log r₂)) +
          u * (r₂ + (4 * t - 2) * (r₁ - r₂)),
          ⟨by nlinarith [hu.1, hu.2, hR₁.1, hR₂.1], by nlinarith [hu.1, hu.2, hR₁.2, hR₂.2]⟩, ?_⟩
        rw [hexp_eq, polarRectBoundary_of_mem_Icc_half_threeQuarter ⟨by linarith, h3⟩]
        simp only [polarMap_def, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul,
          Complex.ofReal_sub, Complex.ofReal_one]; ring
      · right
        have hs : 4 * t ∈ Icc (3 : ℝ) 4 := ⟨by linarith, by linarith [ht.2]⟩
        have hexp_eq : Complex.exp (Complex.rectBoundary z₁ z₂ (4 * t)) =
            polarMap (r₁, θ₂ + (4 * t - 3) * (θ₁ - θ₂)) := by
          rw [Complex.rectBoundary_of_mem_Icc_three_four hs, polarMap_eq_exp hr₁]; simp [z₁, z₂]
        refine ⟨θ₂ + (4 * t - 3) * (θ₁ - θ₂),
          ⟨by nlinarith [ht.2, hθ₁.le], by nlinarith [hθ₁.le]⟩, ?_⟩
        rw [hexp_eq, polarRectBoundary_of_mem_Icc_threeQuarter_one ⟨by linarith, ht.2⟩]
        simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring

/-- **Winding number inside a polar sector.** For `0 < r₁ < r₂` and `0 < θ₂ - θ₁ < 2π`, the
positively oriented boundary `polarRectBoundary r₁ r₂ θ₁ θ₂` has winding number `1` around every
point `z` of `polarSector r₁ r₂ θ₁ θ₂`. -/
theorem windingNumber_polarRectBoundary_eq_one {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁)
    (hr : r₁ < r₂) (hθ₁ : θ₁ < θ₂) (hθ₂ : θ₂ - θ₁ < 2 * Real.pi) {z : ℂ}
    (hz : z ∈ polarSector r₁ r₂ θ₁ θ₂) :
    TauCeti.Contour.windingNumber (polarRectBoundary r₁ r₂ θ₁ θ₂) 0 1 z = 1 := by
  obtain ⟨w₀, hw₀, rfl⟩ := (polarSector_eq_image_exp hr₁ hr ▸ hz :
    z ∈ Complex.exp '' logOpenRect r₁ r₂ θ₁ θ₂)
  let z₁ : ℂ := (Real.log r₁ : ℂ) + (θ₁ : ℂ) * Complex.I
  let z₂ : ℂ := (Real.log r₂ : ℂ) + (θ₂ : ℂ) * Complex.I
  let δ : ℝ := (2 * Real.pi - (θ₂ - θ₁)) / 2
  have hδ : 0 < δ := by positivity
  let U : Set ℂ := univ ×ℂ Ioo (θ₁ - δ) (θ₂ + δ)
  have hUo : IsOpen U := isOpen_univ.reProdIm isOpen_Ioo
  have hinjU : InjOn Complex.exp U := by
    refine (injOn_exp_strip (θ₁ - δ)).mono fun w hw ↦ ?_
    have hw1 : θ₁ - δ < w.im := hw.2.1
    have hw2 : w.im < θ₂ + δ := hw.2.2
    exact ⟨trivial, hw1.le, by linarith [show δ = (2 * Real.pi - (θ₂ - θ₁)) / 2 from rfl]⟩
  have hRU : Complex.Rectangle z₁ z₂ ⊆ U := by
    intro w hw
    simp only [Complex.Rectangle, z₁, z₂, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
      uIcc_of_le hθ₁.le, Complex.mem_reProdIm, mem_Icc] at hw
    exact ⟨trivial, by linarith [hw.2.1], by linarith [hw.2.2]⟩
  have hw₀R : w₀ ∈ Ioo z₁.re z₂.re ×ℂ Ioo z₁.im z₂.im := by
    simpa [z₁, z₂, logOpenRect_def] using hw₀
  have hw₀_im : θ₁ < w₀.im ∧ w₀.im < θ₂ := by
    have hw₀' := hw₀
    rw [logOpenRect_def, Complex.mem_reProdIm] at hw₀'
    exact hw₀'.2
  have hw₀U : w₀ ∈ U := ⟨trivial, by linarith [hw₀_im.1], by linarith [hw₀_im.2]⟩
  let f : ℂ → ℂ := fun w ↦ Complex.exp w - Complex.exp w₀
  have hf_an : AnalyticOnNhd ℂ f U := fun w _ ↦
    (Complex.differentiable_exp.analyticAt w).sub analyticAt_const
  have hf_zeros : ∀ w ∈ U, f w = 0 → w ∈ ({w₀} : Finset ℂ) := by
    intro w hwU hfw
    exact Finset.mem_singleton.mpr (hinjU hwU hw₀U (sub_eq_zero.mp hfw))
  have hw₀_not_fr : w₀ ∉ frontier (Complex.Rectangle z₁ z₂) := by
    have hint : w₀ ∈ interior (Complex.Rectangle z₁ z₂) := by
      rwa [Complex.interior_rectangle (hw₀R.1.1.trans hw₀R.1.2).le (hw₀R.2.1.trans hw₀R.2.2).le]
    exact disjoint_left.mp disjoint_interior_frontier hint
  have hγoff : ∀ t ∈ [[(0 : ℝ), 4]], f (Complex.rectBoundary z₁ z₂ t) ≠ 0 := by
    intro t _ h0
    have heq := hinjU (hRU (Complex.rectBoundary_mem_rectangle t)) hw₀U (sub_eq_zero.mp h0)
    exact hw₀_not_fr (heq ▸ Complex.rectBoundary_mem_frontier t)
  have hap := TauCeti.argumentPrinciple_windingNumber_of_analyticOnNhd hUo hf_an hf_zeros
    (Complex.isPiecewiseC1On_rectBoundary z₁ z₂)
    (fun t _ ↦ hRU (Complex.rectBoundary_mem_rectangle t)) (by simp) hγoff
    (TauCeti.Contour.isNullHomologous_rectBoundary hRU)
  have hord : analyticOrderNatAt f w₀ = 1 := by
    refine analyticOrderNatAt_eq_one_of_deriv_ne_zero
      ((Complex.differentiable_exp.analyticAt w₀).sub analyticAt_const) (sub_self _) ?_
    rw [deriv_sub_const, Complex.deriv_exp]
    exact Complex.exp_ne_zero w₀
  rw [Finset.sum_singleton, TauCeti.Contour.windingNumber_rectBoundary_eq_one hw₀R, hord] at hap
  let η : ℝ → ℂ := Complex.exp ∘ Complex.rectBoundary z₁ z₂
  have hη_pw : TauCeti.IsPiecewiseC1On η 0 4 :=
    Complex.contDiff_exp.contDiffOn.comp_isPiecewiseC1On
      (Complex.isPiecewiseC1On_rectBoundary z₁ z₂) (mapsTo_univ _ _)
  have hη_wind : TauCeti.Contour.windingNumber η 0 4 (Complex.exp w₀) = 1 := by
    have htr := TauCeti.Contour.windingNumber_translate (γ := η) (a := 0) (b := 4)
      (z₀ := Complex.exp w₀) (-Complex.exp w₀)
    rw [add_neg_cancel] at htr
    rw [← htr]
    simpa [η, f, Function.comp_def, sub_eq_add_neg] using hap
  have hη_avoid : Complex.exp w₀ ∉ η '' uIcc 0 4 := by
    rintro ⟨t, ht, heq⟩
    exact hγoff t ht (sub_eq_zero.mpr heq)
  have hlin_eq : η ∘ AffineMap.lineMap (0 : ℝ) 4 = fun t ↦ η (4 * t) := by
    funext t
    simp [AffineMap.lineMap_apply_module', mul_comm]
  have hη4_wind : TauCeti.Contour.windingNumber (fun t ↦ η (4 * t)) 0 1 (Complex.exp w₀) = 1 := by
    rw [← hlin_eq, hη_pw.absolutelyContinuousOnInterval.windingNumber_comp_lineMap hη_avoid]
    exact hη_wind
  have hη4_pw : TauCeti.IsPiecewiseC1On (fun t ↦ η (4 * t)) 0 1 := by
    have haff : ContDiffOn ℝ 1 (fun t : ℝ ↦ 4 * t) (uIcc 0 1) := (by fun_prop)
    obtain ⟨p, hp, hC1⟩ := hη_pw.exists_breakpoints
    refine .of_breakpoints (hη_pw.continuousOn.comp haff.continuousOn fun t ht ↦ ?_)
      (p.image (· / 4)) ?_ fun c d hcd hdisj ↦ ?_
    · rw [uIcc_of_le zero_le_one] at ht
      rw [uIcc_of_le (by norm_num)]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro x hx
      simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hy' := hp hy
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one]
      rw [min_eq_left (by norm_num : (0 : ℝ) ≤ 4), max_eq_right (by norm_num)] at hy'
      exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
    · rw [uIcc_of_le zero_le_one] at hcd
      have hsub4 : Icc (4 * c) (4 * d) ⊆ uIcc 0 4 := by
        rw [uIcc_of_le (by norm_num)]
        intro s hs
        have hle : c ≤ d := by linarith [hs.1, hs.2]
        have hc0 := (hcd ⟨le_rfl, hle⟩).1
        have hd1 := (hcd ⟨hle, le_rfl⟩).2
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hdisj4 : Disjoint (↑p : Set ℝ) (Ioo (4 * c) (4 * d)) := by
        rw [disjoint_left] at hdisj ⊢
        intro y hyp hy
        exact hdisj (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hyp))
          ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact (hC1 (4 * c) (4 * d) hsub4 hdisj4).comp (by fun_prop)
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hnot_fr : Complex.exp w₀ ∉ frontier (polarSector r₁ r₂ θ₁ θ₂) := by
    have hz_open : Complex.exp w₀ ∈ polarSector r₁ r₂ θ₁ θ₂ := by
      rw [polarSector_eq_image_exp hr₁ hr]
      exact ⟨w₀, hw₀, rfl⟩
    rw [(isOpen_polarSector hr₁ hθ₂).frontier_eq]
    exact fun h ↦ h.2 hz_open
  let H : ℝ → ℝ → ℂ := fun u t ↦
    (1 - u) • η (4 * t) + u • polarRectBoundary r₁ r₂ θ₁ θ₂ t
  have hhom := TauCeti.Contour.windingNumber_eq_of_continuousOn_uncurry
    (S := Icc (0 : ℝ) 1) (H := H) (a := 0) (b := 1) (w := Complex.exp w₀)
    isPreconnected_Icc ?_ (fun u _ ↦ ?_) (fun u _ ↦ ?_) (fun u hu t ht ↦ ?_)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  · have hH0 : H 0 = fun t ↦ η (4 * t) := by funext t; simp [H]
    have hH1 : H 1 = polarRectBoundary r₁ r₂ θ₁ θ₂ := by funext t; simp [H]
    rw [hH0, hH1] at hhom
    exact hhom.symm.trans hη4_wind
  · rw [uIcc_of_le zero_le_one]
    have hcη : ContinuousOn (fun p : ℝ × ℝ ↦ η (4 * p.2)) (Icc 0 1 ×ˢ Icc 0 1) :=
      hη4_pw.continuousOn.comp continuous_snd.continuousOn fun p hp ↦ by
        rw [uIcc_of_le zero_le_one]; exact hp.2
    have hcp : ContinuousOn (fun p : ℝ × ℝ ↦ polarRectBoundary r₁ r₂ θ₁ θ₂ p.2)
        (Icc 0 1 ×ˢ Icc 0 1) :=
      (isPiecewiseC1On_polarRectBoundary r₁ r₂ θ₁ θ₂).continuousOn.comp
        continuous_snd.continuousOn fun p hp ↦ by rw [uIcc_of_le zero_le_one]; exact hp.2
    exact ((continuous_const.sub continuous_fst).continuousOn.smul hcη).add
      (continuous_fst.continuousOn.smul hcp)
  · exact (hη4_pw.const_smul (1 - u)).add
      ((isPiecewiseC1On_polarRectBoundary r₁ r₂ θ₁ θ₂).const_smul u)
  · simp [H, η]
  · rw [uIcc_of_le zero_le_one] at ht
    intro h_eq
    exact hnot_fr (h_eq ▸ seg_exp_rectBoundary_mem_frontier hr₁ hr hθ₁ hθ₂ hu ht)

/-- **Winding number outside a closed polar sector.** When `r₁ ≤ r₂` and `θ₁ ≤ θ₂`, the boundary
`polarRectBoundary r₁ r₂ θ₁ θ₂` has winding number `0` around every point outside
`closedPolarSector r₁ r₂ θ₁ θ₂`. -/
theorem windingNumber_polarRectBoundary_eq_zero {r₁ r₂ θ₁ θ₂ : ℝ} (hr : r₁ ≤ r₂)
    (hθ : θ₁ ≤ θ₂) {z : ℂ} (hz : z ∉ closedPolarSector r₁ r₂ θ₁ θ₂) :
    TauCeti.Contour.windingNumber (polarRectBoundary r₁ r₂ θ₁ θ₂) 0 1 z = 0 := by
  let H : ℝ → ℝ → ℂ := fun u t ↦
    polarRectBoundary r₁ (r₁ + u * (r₂ - r₁)) θ₁ (θ₁ + u * (θ₂ - θ₁)) t
  have hhom := TauCeti.Contour.windingNumber_eq_of_continuousOn_uncurry
    (S := Icc (0 : ℝ) 1) (H := H) (a := 0) (b := 1) (w := z)
    isPreconnected_Icc ?_ (fun u _ ↦ isPiecewiseC1On_polarRectBoundary _ _ _ _)
    (fun u _ ↦ polarRectBoundary_zero_eq_one _ _ _ _) (fun u hu t ht ↦ ?_)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  · have hH0 : ∀ t, H 0 t = polarMap (r₁, θ₁) := by
      intro t
      simp only [H, zero_mul, add_zero, polarRectBoundary_def, sub_self, mul_zero]
      split_ifs <;> rfl
    have hH1 : H 1 = polarRectBoundary r₁ r₂ θ₁ θ₂ := by
      funext t
      simp [H]
    rw [show H 0 = fun _ ↦ polarMap (r₁, θ₁) from funext hH0, hH1,
      TauCeti.Contour.windingNumber_const] at hhom
    exact hhom.symm
  · exact (continuous_polarRectBoundary_uncurry.comp
      (Continuous.prodMk continuous_const
        (Continuous.prodMk (by fun_prop)
          (Continuous.prodMk continuous_const
            (Continuous.prodMk (by fun_prop) continuous_snd))))).continuousOn
  · rw [uIcc_of_le zero_le_one] at ht
    intro h_eq
    refine hz (h_eq ▸ ?_)
    have hmem := polarRectBoundary_mem_closedPolarSector
      (r₁ := r₁) (r₂ := r₁ + u * (r₂ - r₁)) (θ₁ := θ₁) (θ₂ := θ₁ + u * (θ₂ - θ₁))
      (by nlinarith [hu.1]) (by nlinarith [hu.1]) ht
    rw [closedPolarSector_def] at hmem ⊢
    exact image_mono (Set.prod_mono
      (Icc_subset_Icc le_rfl (by nlinarith [hu.2]))
      (Icc_subset_Icc le_rfl (by nlinarith [hu.2]))) hmem

/-- `polarRectBoundary r₁ r₂ θ₁ θ₂` is null-homologous in every ambient set containing
`closedPolarSector r₁ r₂ θ₁ θ₂`. -/
theorem isNullHomologous_polarRectBoundary {r₁ r₂ θ₁ θ₂ : ℝ} (hr : r₁ ≤ r₂) (hθ : θ₁ ≤ θ₂)
    {U : Set ℂ} (hU : closedPolarSector r₁ r₂ θ₁ θ₂ ⊆ U) :
    TauCeti.Contour.IsNullHomologous (polarRectBoundary r₁ r₂ θ₁ θ₂) 0 1 U :=
  TauCeti.Contour.isNullHomologous_iff.mpr fun _ hz ↦
    windingNumber_polarRectBoundary_eq_zero hr hθ fun h ↦ hz (hU h)

/-! ### Translated polar sectors and translated sector boundaries -/

theorem mem_translate_polarSector_iff {r₁ r₂ θ₁ θ₂ : ℝ} {s z : ℂ} :
    z ∈ (fun w ↦ w + s) '' polarSector r₁ r₂ θ₁ θ₂ ↔ z - s ∈ polarSector r₁ r₂ θ₁ θ₂ :=
  ⟨fun ⟨_, hw, h⟩ ↦ by simpa [← h] using hw, fun hz ↦ ⟨z - s, hz, sub_add_cancel z s⟩⟩

theorem mem_translate_closedPolarSector_iff {r₁ r₂ θ₁ θ₂ : ℝ} {s z : ℂ} :
    z ∈ (fun w ↦ w + s) '' closedPolarSector r₁ r₂ θ₁ θ₂ ↔
      z - s ∈ closedPolarSector r₁ r₂ θ₁ θ₂ :=
  ⟨fun ⟨_, hw, h⟩ ↦ by simpa [← h] using hw, fun hz ↦ ⟨z - s, hz, sub_add_cancel z s⟩⟩

/-- A translated open polar sector with `0 < r₁` and `θ₂ - θ₁ < 2π` is open. -/
theorem isOpen_translate_polarSector {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁)
    (hθ : θ₂ - θ₁ < 2 * Real.pi) (s : ℂ) :
    IsOpen ((fun z ↦ z + s) '' polarSector r₁ r₂ θ₁ θ₂) :=
  (isOpenMap_add_right s) _ (isOpen_polarSector hr₁ hθ)

/-- A translated closed polar sector is compact. -/
theorem isCompact_translate_closedPolarSector {r₁ r₂ θ₁ θ₂ : ℝ} (s : ℂ) :
    IsCompact ((fun z ↦ z + s) '' closedPolarSector r₁ r₂ θ₁ θ₂) :=
  isCompact_closedPolarSector.image (continuous_add_const s)

/-- A translated open polar sector is bounded. -/
theorem isBounded_translate_polarSector {r₁ r₂ θ₁ θ₂ : ℝ} (s : ℂ) :
    Bornology.IsBounded ((fun z ↦ z + s) '' polarSector r₁ r₂ θ₁ θ₂) :=
  (isCompact_translate_closedPolarSector s).isBounded.subset
    (image_mono polarSector_subset_closedPolarSector)

/-- Closure of a translated open polar sector. -/
theorem closure_translate_polarSector_eq {r₁ r₂ θ₁ θ₂ : ℝ} (hr : r₁ < r₂) (hθ : θ₁ < θ₂)
    (s : ℂ) :
    closure ((fun z ↦ z + s) '' polarSector r₁ r₂ θ₁ θ₂) =
      (fun z ↦ z + s) '' closedPolarSector r₁ r₂ θ₁ θ₂ := by
  have h := ((Homeomorph.addRight s).image_closure (polarSector r₁ r₂ θ₁ θ₂)).symm
  rw [closure_polarSector_eq_closedPolarSector hr hθ] at h; exact h

/-- Interior of a translated closed polar sector. -/
theorem interior_translate_closedPolarSector_eq {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁)
    (hr : r₁ < r₂) (hθ₁ : θ₁ < θ₂) (hθ₂ : θ₂ - θ₁ < 2 * Real.pi) (s : ℂ) :
    interior ((fun z ↦ z + s) '' closedPolarSector r₁ r₂ θ₁ θ₂) =
      (fun z ↦ z + s) '' polarSector r₁ r₂ θ₁ θ₂ := by
  have h := ((Homeomorph.addRight s).image_interior (closedPolarSector r₁ r₂ θ₁ θ₂)).symm
  rw [interior_closedPolarSector_eq_polarSector hr₁ hr hθ₁ hθ₂] at h; exact h

/-- Frontier of a translated open polar sector. -/
theorem frontier_translate_polarSector_eq {r₁ r₂ θ₁ θ₂ : ℝ} (s : ℂ) :
    frontier ((fun z ↦ z + s) '' polarSector r₁ r₂ θ₁ θ₂) =
      (fun z ↦ z + s) '' frontier (polarSector r₁ r₂ θ₁ θ₂) :=
  ((Homeomorph.addRight s).image_frontier (polarSector r₁ r₂ θ₁ θ₂)).symm

/-- A translated nondegenerate polar sector is a Jordan domain in `ℂ`. -/
theorem isJordanDomain_translate_polarSector {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hθ₁ : θ₁ < θ₂) (hθ₂ : θ₂ - θ₁ < 2 * Real.pi) (s : ℂ) :
    TauCeti.IsJordanDomain ((fun z ↦ z + s) '' polarSector r₁ r₂ θ₁ θ₂) := by
  have hJ := isJordanDomain_polarSector hr₁ hr hθ₁ hθ₂
  refine ⟨isOpen_translate_polarSector hr₁ hθ₂ s,
    hJ.isConnected.image _ (continuous_add_const s).continuousOn,
    isBounded_translate_polarSector s, ?_⟩
  rw [frontier_translate_polarSector_eq]
  exact hJ.isJordanCurve_frontier.image_homeomorph (Homeomorph.addRight s)

/-- A translated nondegenerate polar sector is simply connected. -/
theorem isSimplyConnected_translate_polarSector {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁)
    (hr : r₁ < r₂) (hθ₁ : θ₁ < θ₂) (hθ₂ : θ₂ - θ₁ < 2 * Real.pi) (s : ℂ) :
    IsSimplyConnected ((fun z ↦ z + s) '' polarSector r₁ r₂ θ₁ θ₂) :=
  (isJordanDomain_translate_polarSector hr₁ hr hθ₁ hθ₂ s).isSimplyConnected

/-- A translated polar sector boundary curve is piecewise `C¹` on `[0, 1]`. -/
theorem isPiecewiseC1On_polarRectBoundary_add (r₁ r₂ θ₁ θ₂ : ℝ) (s : ℂ) :
    TauCeti.IsPiecewiseC1On (fun t ↦ polarRectBoundary r₁ r₂ θ₁ θ₂ t + s) 0 1 :=
  (isPiecewiseC1On_polarRectBoundary r₁ r₂ θ₁ θ₂).add (.of_contDiffOn contDiffOn_const)

/-- A translated polar sector boundary curve is closed on `[0, 1]`. -/
theorem polarRectBoundary_add_zero_eq_one (r₁ r₂ θ₁ θ₂ : ℝ) (s : ℂ) :
    polarRectBoundary r₁ r₂ θ₁ θ₂ 0 + s = polarRectBoundary r₁ r₂ θ₁ θ₂ 1 + s := by
  rw [polarRectBoundary_zero_eq_one]

/-- The image of `[0, 1]` under the translated polar sector boundary equals the frontier of the
translated polar sector. -/
theorem image_polarRectBoundary_add_eq_frontier {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁)
    (hr : r₁ < r₂) (hθ₁ : θ₁ < θ₂) (hθ₂ : θ₂ - θ₁ < 2 * Real.pi) (s : ℂ) :
    (fun t ↦ polarRectBoundary r₁ r₂ θ₁ θ₂ t + s) '' Icc 0 1 =
      frontier ((fun z ↦ z + s) '' polarSector r₁ r₂ θ₁ θ₂) := by
  rw [frontier_translate_polarSector_eq, ← image_polarRectBoundary_eq_frontier_polarSector
    hr₁ hr hθ₁ hθ₂, ← image_comp]
  rfl

/-- Winding number `1` for the translated polar sector boundary around interior points. -/
theorem windingNumber_polarRectBoundary_add_eq_one {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁)
    (hr : r₁ < r₂) (hθ₁ : θ₁ < θ₂) (hθ₂ : θ₂ - θ₁ < 2 * Real.pi) {s z : ℂ}
    (hz : z ∈ (fun w ↦ w + s) '' polarSector r₁ r₂ θ₁ θ₂) :
    TauCeti.Contour.windingNumber (fun t ↦ polarRectBoundary r₁ r₂ θ₁ θ₂ t + s) 0 1 z = 1 := by
  have htr := TauCeti.Contour.windingNumber_translate
    (γ := polarRectBoundary r₁ r₂ θ₁ θ₂) (a := 0) (b := 1) (z₀ := z - s) s
  rw [sub_add_cancel] at htr
  rw [htr]
  exact windingNumber_polarRectBoundary_eq_one hr₁ hr hθ₁ hθ₂ (mem_translate_polarSector_iff.mp hz)

/-- Winding number `0` for the translated polar sector boundary outside the translated closed
sector. -/
theorem windingNumber_polarRectBoundary_add_eq_zero {r₁ r₂ θ₁ θ₂ : ℝ} (hr : r₁ ≤ r₂)
    (hθ : θ₁ ≤ θ₂) {s z : ℂ} (hz : z ∉ (fun w ↦ w + s) '' closedPolarSector r₁ r₂ θ₁ θ₂) :
    TauCeti.Contour.windingNumber (fun t ↦ polarRectBoundary r₁ r₂ θ₁ θ₂ t + s) 0 1 z = 0 := by
  have htr := TauCeti.Contour.windingNumber_translate
    (γ := polarRectBoundary r₁ r₂ θ₁ θ₂) (a := 0) (b := 1) (z₀ := z - s) s
  rw [sub_add_cancel] at htr
  rw [htr]
  exact windingNumber_polarRectBoundary_eq_zero hr hθ fun h ↦
    hz (mem_translate_closedPolarSector_iff.mpr h)

/-- Null-homology of the translated polar sector boundary in any ambient set containing the
translated closed sector. -/
theorem isNullHomologous_polarRectBoundary_add {r₁ r₂ θ₁ θ₂ : ℝ} (hr : r₁ ≤ r₂) (hθ : θ₁ ≤ θ₂)
    (s : ℂ) {U : Set ℂ} (hU : (fun w ↦ w + s) '' closedPolarSector r₁ r₂ θ₁ θ₂ ⊆ U) :
    TauCeti.Contour.IsNullHomologous (fun t ↦ polarRectBoundary r₁ r₂ θ₁ θ₂ t + s) 0 1 U :=
  ((isNullHomologous_polarRectBoundary hr hθ subset_rfl).translate s).mono hU


end Papers.arxiv_2206_10102

end
