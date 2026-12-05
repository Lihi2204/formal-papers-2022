module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Freedman, Michael Starbird,
   "Shrinking Without Doing Much At All", arXiv:2209.07630 (v2),
   https://arxiv.org/abs/2209.07630, DOI: https://doi.org/10.2140/agt.2025.25.2099. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.PSeries

/-!
# Concentric Tangent Circles and Bullseye Arc Geometry

This module formalizes Lemma 2 (planar circle-tangent divergence) and the northwest-quadrant
bullseye circle-arc geometry from Michael Freedman and Michael Starbird, *Shrinking Without Doing
Much At All* (`Shrinking_Without_Doing_Much.tex`,
`arXiv:2209.07630v2`).

1. **Unbounded radii of concentric tangent circles**: for concentric circles in
   `EuclideanSpace ℝ (Fin 2)` centered at `c` whose consecutive radii satisfy the orthogonal
   tangent-step relation of length `ε i > 0` with `∑ (ε i)² = ∞`, the sequence of radii is
   unbounded above (`unbounded_radii_of_tangent_circles`, `exists_radius_ge_of_tangent_circles`),
   together with concrete Euclidean tangent steps (`exists_tangent_step_on_sphere`) and the
   recursive Pythagorean radius sequence (`pythagoreanRadius`,
   `exists_radius_gt_of_pythagorean_steps`).
2. **Truncated and shifted square-divergent step sequences**: capping and positively scaling a
   tail of a positive square-divergent sequence preserves non-summability of squares
   (`not_summable_sq_min_shift`), accompanied by the canonical vanishing witness
   `ε i = 1 / √(i + 1)` (`not_summable_sq_inv_sqrt_succ`) and the concrete non-vacuity witness
   for `unbounded_radii_of_tangent_circles` (`tangent_circles_inv_sqrt_witness`).
3. **Northwest-quadrant bullseye arc step geometry**: purely algebraic parameterization of the
   distant slope-`-1` bullseye center `(u - R, v + R)` over a middle-third point `(u, v)` inside an
   interval `(c₀, d₀)` of width `< B`, proving width preservation `< B`, bounded step components,
   exact Pythagorean radius progression on both `±` tangent branches, arc-invariant preservation
   prior to exiting `{x ≤ u, v ≤ y}`, and finite exit depth (`bullseyeOffset`, `bullseyeCap`,
   `InBullseyeArc`, `bullseyeStep`, `inBullseyeArc_init`, `width_le_of_inBullseyeArc`,
   `bullseyeStep_properties`, `exists_bullseye_exit_depth`).

## Main declarations

- `unbounded_radii_of_tangent_circles`, `exists_radius_ge_of_tangent_circles`: concentric circles in
  `EuclideanSpace ℝ (Fin 2)` linked by orthogonal tangent segments of square-divergent lengths have
  unbounded radii.
- `exists_tangent_step_on_sphere`, `pythagoreanRadius`, `exists_radius_gt_of_pythagorean_steps`:
  existence of orthogonal tangent vectors on Euclidean circles and unboundedness of iterated
  Pythagorean radii.
- `not_summable_sq_min_shift`, `not_summable_sq_inv_sqrt_succ`: persistence of square-divergence
  under positive scaling, index shifting, and positive truncation, together with the `1 / √(i + 1)`
  benchmark sequence.
- `tangent_circles_inv_sqrt_witness`: concrete non-vacuity witness instantiating
  `unbounded_radii_of_tangent_circles` on center `0` with `ε i = 1 / √(i + 1)` and initial radius
  `1`.
- `bullseyeOffset`, `bullseyeCap`, `InBullseyeArc`, `bullseyeStep`: center offset, step cap,
  northwest-quadrant exterior-circle invariant, and bidirectional tangent displacements.
- `bullseyeCap_pos`, `bullseyeCap_le_max`, `inBullseyeArc_init`, `width_le_of_inBullseyeArc`,
  `bullseyeStep_properties`, `exists_bullseye_exit_depth`: initialization, interval-width bound,
  one-step tangent invariants, and finite exit depth for the bullseye tree.
- `bullseye_middle_third_exit_witness`: concrete joint non-vacuity witness on `[0, 1]` with middle
  third `[1 / 3, 2 / 3]` and `ε i = 1 / √(i + 1)`.

## Source correspondence

`Shrinking_Without_Doing_Much.tex` and
`Inserts/Fig9.tex`:

- Lemma 2 (lines 280--309): `unbounded_radii_of_tangent_circles`,
  `exists_radius_ge_of_tangent_circles`, `exists_tangent_step_on_sphere`, `pythagoreanRadius`,
  `exists_radius_gt_of_pythagorean_steps`, `tangent_circles_inv_sqrt_witness`.
- Figure 9 and NW-quadrant bullseye construction in the proof of Theorem 1
  (lines 264--311, `Inserts/Fig9.tex`): `not_summable_sq_min_shift`, `bullseyeOffset`,
  `bullseyeCap`,
  `InBullseyeArc`, `bullseyeStep`, `inBullseyeArc_init`, `width_le_of_inBullseyeArc`,
  `bullseyeStep_properties`, `exists_bullseye_exit_depth`.
-/

@[expose] public section

namespace Papers.arxiv_2209_07630

/-! ### Concentric Tangent Circles and Iterated Pythagorean Radii -/

section TangentCircles

private lemma radius_nonneg_and_sq_eq_of_tangent_step
    (c : EuclideanSpace ℝ (Fin 2)) {r₀ r₁ s : ℝ}
    {p v : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Metric.sphere c r₀)
    (horth : inner ℝ (p - c) v = 0)
    (hv : ‖v‖ = s)
    (hpv : p + v ∈ Metric.sphere c r₁) :
    0 ≤ r₀ ∧ 0 ≤ r₁ ∧ r₁ ^ 2 = r₀ ^ 2 + s ^ 2 := by
  rw [mem_sphere_iff_norm] at hp hpv
  have hr₀ : 0 ≤ r₀ := hp ▸ norm_nonneg (p - c)
  have hr₁ : 0 ≤ r₁ := hpv ▸ norm_nonneg (p + v - c)
  have hadd : p + v - c = (p - c) + v := add_sub_right_comm p v c
  have hsq : r₁ ^ 2 = r₀ ^ 2 + s ^ 2 := by
    calc
      r₁ ^ 2 = ‖(p - c) + v‖ ^ 2 := by rw [← hpv, hadd]
      _ = (‖p - c‖ + ‖v‖) ^ 2 - 2 * ‖p - c‖ * ‖v‖ + 2 * inner ℝ (p - c) v := by
        have h := norm_add_sq_real (p - c) v
        linarith
      _ = r₀ ^ 2 + s ^ 2 := by
        rw [hp, hv, horth]
        ring
  exact ⟨hr₀, hr₁, hsq⟩

/-- If `(r i)` are the radii of concentric circles in `ℝ²` centered at `c` such that from each
circle of radius `r i` a tangent vector of positive length `ε i` reaches the circle of radius
`r (i + 1)`, and `∑ (ε i)²` diverges, then the set of radii is not bounded above. -/
theorem unbounded_radii_of_tangent_circles
    (c : EuclideanSpace ℝ (Fin 2))
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i)
    (hε_div : ¬ Summable (fun i ↦ (ε i) ^ 2))
    {r : ℕ → ℝ}
    (htan : ∀ i, ∃ p ∈ Metric.sphere c (r i), ∃ v : EuclideanSpace ℝ (Fin 2),
      inner ℝ (p - c) v = 0 ∧ ‖v‖ = ε i ∧ p + v ∈ Metric.sphere c (r (i + 1))) :
    ¬ BddAbove (Set.range r) := by
  rintro ⟨B, hB⟩
  let M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right B 1)
  have hr_le : ∀ i, r i ≤ M := fun i ↦
    le_trans (hB (Set.mem_range_self i)) (le_max_left B 1)
  have hstep : ∀ i, 0 ≤ r i ∧ (ε i) ^ 2 ≤ 2 * M * (r (i + 1) - r i) := by
    intro i
    rcases htan i with ⟨p, hp, v, horth, hv, hpv⟩
    obtain ⟨hr₀, hr₁, hsq⟩ := radius_nonneg_and_sq_eq_of_tangent_step c hp horth hv hpv
    have hε_sq_pos : 0 < (ε i) ^ 2 := pow_pos (hε_pos i) 2
    have hdiff_nonneg : 0 ≤ r (i + 1) - r i := by nlinarith
    have hsum_le : r (i + 1) + r i ≤ 2 * M := by linarith [hr_le i, hr_le (i + 1)]
    refine ⟨hr₀, ?_⟩
    calc
      (ε i) ^ 2 = (r (i + 1) + r i) * (r (i + 1) - r i) := by linarith
      _ ≤ (2 * M) * (r (i + 1) - r i) :=
        mul_le_mul_of_nonneg_right hsum_le hdiff_nonneg
  apply hε_div
  refine summable_of_sum_range_le (c := 2 * M ^ 2)
    (fun i ↦ (pow_pos (hε_pos i) 2).le) (fun n ↦ ?_)
  calc
    ∑ i ∈ Finset.range n, (ε i) ^ 2
      ≤ ∑ i ∈ Finset.range n, 2 * M * (r (i + 1) - r i) :=
        Finset.sum_le_sum fun i _ ↦ (hstep i).2
    _ = 2 * M * ∑ i ∈ Finset.range n, (r (i + 1) - r i) := by
        rw [Finset.mul_sum]
    _ = 2 * M * (r n - r 0) := by
        rw [Finset.sum_range_sub (fun i ↦ r i) n]
    _ ≤ 2 * M ^ 2 := by
        have hr0 : 0 ≤ r 0 := (hstep 0).1
        have hrn : r n ≤ M := hr_le n
        nlinarith

/-- Under the hypotheses of concentric tangent circles with square-divergent tangent lengths,
the radii exceed any prescribed real bound `M`. -/
theorem exists_radius_ge_of_tangent_circles
    (c : EuclideanSpace ℝ (Fin 2))
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i)
    (hε_div : ¬ Summable (fun i ↦ (ε i) ^ 2))
    {r : ℕ → ℝ}
    (htan : ∀ i, ∃ p ∈ Metric.sphere c (r i), ∃ v : EuclideanSpace ℝ (Fin 2),
      inner ℝ (p - c) v = 0 ∧ ‖v‖ = ε i ∧ p + v ∈ Metric.sphere c (r (i + 1))) :
    ∀ M : ℝ, ∃ k : ℕ, M ≤ r k := by
  intro M
  by_contra! hlt
  exact unbounded_radii_of_tangent_circles c hε_pos hε_div htan
    ⟨M, by rintro _ ⟨k, rfl⟩; exact (hlt k).le⟩

/-- On any circle of nonnegative radius `r₀` centered at `c` in `ℝ²`, for any positive step length
`s > 0`, there exist a point `p` on the circle and a tangent vector `v` of norm `s` orthogonal to
`p - c` such that `p + v` lies on the concentric circle of radius `√(r₀² + s²)`. -/
theorem exists_tangent_step_on_sphere
    (c : EuclideanSpace ℝ (Fin 2)) {r₀ s : ℝ} (hr₀ : 0 ≤ r₀) (hs : 0 < s) :
    ∃ p ∈ Metric.sphere c r₀, ∃ v : EuclideanSpace ℝ (Fin 2),
      inner ℝ (p - c) v = 0 ∧ ‖v‖ = s ∧
        p + v ∈ Metric.sphere c (Real.sqrt (r₀ ^ 2 + s ^ 2)) := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r₀, 0]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, s]
  have hu_inner : inner ℝ u u = r₀ ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [u, sq]
  have hv_inner : inner ℝ v v = s ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [v, sq]
  have huv_orth : inner ℝ u v = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [u, v]
  have hu_norm : ‖u‖ = r₀ := by
    rw [norm_eq_sqrt_real_inner, hu_inner, Real.sqrt_sq hr₀]
  have hv_norm : ‖v‖ = s := by
    rw [norm_eq_sqrt_real_inner, hv_inner, Real.sqrt_sq hs.le]
  have huv_norm : ‖u + v‖ = Real.sqrt (r₀ ^ 2 + s ^ 2) := by
    have hsq : ‖u + v‖ ^ 2 = r₀ ^ 2 + s ^ 2 := by
      have h := norm_add_sq_real u v
      rw [hu_norm, hv_norm, huv_orth] at h
      linarith
    rw [← Real.sqrt_sq (norm_nonneg (u + v)), hsq]
  refine ⟨c + u, ?_, v, ?_, hv_norm, ?_⟩
  · rw [mem_sphere_iff_norm, add_sub_cancel_left]
    exact hu_norm
  · rw [add_sub_cancel_left]
    exact huv_orth
  · rw [mem_sphere_iff_norm, show c + u + v - c = u + v by abel]
    exact huv_norm

/-- Recursive radius sequence generated from initial radius `r₀` by orthogonal tangent steps of
lengths `s k`, updating via `r_{k+1} = √(r_k² + s_k²)`. -/
noncomputable def pythagoreanRadius (r₀ : ℝ) (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => r₀
  | k + 1 => Real.sqrt ((pythagoreanRadius r₀ s k) ^ 2 + (s k) ^ 2)

@[simp, grind =]
theorem pythagoreanRadius_zero (r₀ : ℝ) (s : ℕ → ℝ) :
    pythagoreanRadius r₀ s 0 = r₀ :=
  rfl

@[simp, grind =]
theorem pythagoreanRadius_succ (r₀ : ℝ) (s : ℕ → ℝ) (k : ℕ) :
    pythagoreanRadius r₀ s (k + 1) = Real.sqrt ((pythagoreanRadius r₀ s k) ^ 2 + (s k) ^ 2) :=
  rfl

/-- Squared step recurrence for `pythagoreanRadius`:
`(pythagoreanRadius r₀ s (k + 1))² = (pythagoreanRadius r₀ s k)² + (s k)²`. -/
theorem pythagoreanRadius_sq_succ (r₀ : ℝ) (s : ℕ → ℝ) (k : ℕ) :
    (pythagoreanRadius r₀ s (k + 1)) ^ 2 = (pythagoreanRadius r₀ s k) ^ 2 + (s k) ^ 2 := by
  rw [pythagoreanRadius_succ, Real.sq_sqrt (by positivity)]

/-- Nonnegativity of `pythagoreanRadius r₀ s k` for all `k` whenever `0 ≤ r₀`. -/
theorem pythagoreanRadius_nonneg {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (s : ℕ → ℝ) :
    ∀ k : ℕ, 0 ≤ pythagoreanRadius r₀ s k
  | 0 => hr₀
  | k + 1 => by
    rw [pythagoreanRadius_succ]
    exact Real.sqrt_nonneg _

/-- If `0 ≤ r₀`, every step length `s k` is strictly positive, and `∑ (s k)²` diverges, then
`pythagoreanRadius r₀ s` strictly exceeds any real bound `M`. -/
theorem exists_radius_gt_of_pythagorean_steps
    {r₀ : ℝ} {s : ℕ → ℝ} (hr₀ : 0 ≤ r₀)
    (hs_pos : ∀ k, 0 < s k)
    (hs_div : ¬ Summable (fun k ↦ (s k) ^ 2)) :
    ∀ M : ℝ, ∃ K : ℕ, M < pythagoreanRadius r₀ s K := by
  have htan : ∀ k, ∃ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (pythagoreanRadius r₀ s k),
      ∃ v : EuclideanSpace ℝ (Fin 2),
        inner ℝ (p - 0) v = 0 ∧ ‖v‖ = s k ∧
          p + v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (pythagoreanRadius r₀ s (k + 1)) :=
    fun k ↦ by
      rw [pythagoreanRadius_succ]
      exact exists_tangent_step_on_sphere 0 (pythagoreanRadius_nonneg hr₀ s k) (hs_pos k)
  have hunb := unbounded_radii_of_tangent_circles 0 hs_pos hs_div htan
  intro M
  by_contra! hle
  exact hunb ⟨M, by rintro _ ⟨K, rfl⟩; exact hle K⟩

end TangentCircles

/-! ### Truncated and Shifted Square-Divergent Sequences -/

section DivergentSeries

/-- Shifting by `n₀`, scaling by `κ > 0`, and capping at `δ > 0` preserves divergence of the sum
of squares of a positive sequence `ε`. -/
theorem not_summable_sq_min_shift
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i)
    (hε_div : ¬ Summable (fun i ↦ (ε i) ^ 2))
    {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (n₀ : ℕ) :
    ¬ Summable (fun k : ℕ ↦ (min δ (κ * ε (n₀ + k))) ^ 2) := by
  intro hsum
  have hmin_nonneg : ∀ k : ℕ, 0 ≤ min δ (κ * ε (n₀ + k)) := fun k ↦
    le_min hδ.le (mul_pos hκ (hε_pos (n₀ + k))).le
  have htend_sq : Filter.Tendsto (fun k : ℕ ↦ (min δ (κ * ε (n₀ + k))) ^ 2)
      Filter.atTop (nhds 0) := hsum.tendsto_atTop_zero
  have htend : Filter.Tendsto (fun k : ℕ ↦ min δ (κ * ε (n₀ + k)))
      Filter.atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (hmin_nonneg k)
  have hev : ∀ᶠ k : ℕ in Filter.atTop, min δ (κ * ε (n₀ + k)) < δ :=
    htend.eventually (gt_mem_nhds hδ)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨K₀, hK₀⟩
  have hshift : Summable (fun j : ℕ ↦ (min δ (κ * ε (n₀ + (j + K₀)))) ^ 2) :=
    (summable_nat_add_iff K₀).mpr hsum
  have htail_scaled : Summable (fun j : ℕ ↦ κ ^ 2 * (ε (j + (n₀ + K₀))) ^ 2) := by
    refine hshift.congr fun j ↦ ?_
    have hlt : min δ (κ * ε (n₀ + (j + K₀))) < δ := hK₀ (j + K₀) (Nat.le_add_left K₀ j)
    have hmin_eq : min δ (κ * ε (n₀ + (j + K₀))) = κ * ε (n₀ + (j + K₀)) :=
      min_eq_right_of_lt (lt_of_not_ge fun hge ↦ hlt.ne (min_eq_left hge))
    rw [hmin_eq, show n₀ + (j + K₀) = j + (n₀ + K₀) by omega]
    ring
  have htail : Summable (fun j : ℕ ↦ (ε (j + (n₀ + K₀))) ^ 2) := by
    have hmul := htail_scaled.mul_left ((κ ^ 2)⁻¹)
    refine hmul.congr fun j ↦ ?_
    have hκ_ne : κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ.ne'
    exact inv_mul_cancel_left₀ hκ_ne _
  exact hε_div ((summable_nat_add_iff (n₀ + K₀)).mp htail)

/-- The benchmark sequence `ε i = 1 / √(i + 1)` tends to `0` while `∑ (ε i)²` diverges. -/
theorem not_summable_sq_inv_sqrt_succ :
    ¬ Summable (fun i : ℕ ↦ (1 / Real.sqrt ((i : ℝ) + 1)) ^ 2) ∧
      Filter.Tendsto (fun i : ℕ ↦ 1 / Real.sqrt ((i : ℝ) + 1)) Filter.atTop (nhds 0) := by
  refine ⟨?_, ?_⟩
  · intro hsum
    have hcongr : Summable (fun i : ℕ ↦ (((i + 1 : ℕ) : ℝ))⁻¹) := by
      refine hsum.congr fun i ↦ ?_
      have hpos : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
      rw [div_pow, one_pow, Real.sq_sqrt hpos, one_div, Nat.cast_add, Nat.cast_one]
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hcongr)
  · have hatTop : Filter.Tendsto (fun i : ℕ ↦ (i : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
    have hsqrt : Filter.Tendsto (fun i : ℕ ↦ Real.sqrt ((i : ℝ) + 1))
        Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp hatTop
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsqrt

/-- Non-vacuity witness instantiating `unbounded_radii_of_tangent_circles` on the concentric
circles centered at `0 : EuclideanSpace ℝ (Fin 2)` with initial radius `1` and tangent step
lengths `ε i = 1 / √(i + 1)`. -/
theorem tangent_circles_inv_sqrt_witness :
    ∃ r : ℕ → ℝ, r 0 = 1 ∧
      (∀ i, ∃ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (r i),
        ∃ v : EuclideanSpace ℝ (Fin 2),
          inner ℝ (p - 0) v = 0 ∧ ‖v‖ = 1 / Real.sqrt ((i : ℝ) + 1) ∧
            p + v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (r (i + 1))) ∧
      ¬ BddAbove (Set.range r) := by
  let ε : ℕ → ℝ := fun i ↦ 1 / Real.sqrt ((i : ℝ) + 1)
  have hε_pos : ∀ i : ℕ, 0 < ε i := fun i ↦ by
    dsimp [ε]
    positivity
  have hε_div : ¬ Summable (fun i ↦ (ε i) ^ 2) := not_summable_sq_inv_sqrt_succ.1
  let r : ℕ → ℝ := pythagoreanRadius 1 ε
  have htan : ∀ i, ∃ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (r i),
      ∃ v : EuclideanSpace ℝ (Fin 2),
        inner ℝ (p - 0) v = 0 ∧ ‖v‖ = ε i ∧
          p + v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (r (i + 1)) := fun i ↦ by
    dsimp only [r]
    rw [pythagoreanRadius_succ]
    exact exists_tangent_step_on_sphere 0 (pythagoreanRadius_nonneg zero_le_one ε i) (hε_pos i)
  exact ⟨r, pythagoreanRadius_zero 1 ε, htan,
    unbounded_radii_of_tangent_circles 0 hε_pos hε_div htan⟩

end DivergentSeries

/-! ### Northwest-Quadrant Bullseye Circle-Arc Step Geometry -/

section BullseyeGeometry

/-- Distance offset `R` along the slope-`-1` ray `t ↦ (u - t, v + t)` placing the bullseye circle
center `(u - R, v + R)` far enough in the northwest quadrant over `(u, v)` that every point on or
outside the initial circle through `(c₀, d₀)` in `[u - R, u] × [v, v + R]` has interval width
bounded away from `B` and stays strictly more than unit distance inside the outer box walls. -/
noncomputable def bullseyeOffset (c₀ d₀ u v B δ_max : ℝ) : ℝ :=
  max (2 * ((u - c₀) + (d₀ - v)) + 2 * B + 2 * δ_max + 2)
    (((u - c₀) + (d₀ - v)) + (B - (d₀ - c₀)) +
      (2 * (u - c₀) * (d₀ - v) + 1) / (B - (d₀ - c₀)))

/-- Definitional unfolding of `bullseyeOffset`. -/
theorem bullseyeOffset_def (c₀ d₀ u v B δ_max : ℝ) :
    bullseyeOffset c₀ d₀ u v B δ_max =
      max (2 * ((u - c₀) + (d₀ - v)) + 2 * B + 2 * δ_max + 2)
        (((u - c₀) + (d₀ - v)) + (B - (d₀ - c₀)) +
          (2 * (u - c₀) * (d₀ - v) + 1) / (B - (d₀ - c₀))) :=
  rfl

/-- Maximum admissible tangent step length for the northwest-quadrant bullseye procedure. -/
noncomputable def bullseyeCap (c₀ d₀ u v B δ_max : ℝ) : ℝ :=
  min δ_max (min ((v - u) / 4) (min ((B - (d₀ - c₀)) / 4) (1 / 2)))

/-- Definitional unfolding of `bullseyeCap`. -/
theorem bullseyeCap_def (c₀ d₀ u v B δ_max : ℝ) :
    bullseyeCap c₀ d₀ u v B δ_max =
      min δ_max (min ((v - u) / 4) (min ((B - (d₀ - c₀)) / 4) (1 / 2))) :=
  rfl

/-- Northwest-quadrant bullseye region: `(x, y)` lies in `[u - R, u] × [v, v + R]` and outside or
on the circle centered at `(u - R, v + R)` passing through `(c₀, d₀)`. -/
def InBullseyeArc (c₀ d₀ u v B δ_max x y : ℝ) : Prop :=
  let R := bullseyeOffset c₀ d₀ u v B δ_max
  let x₀ := u - R
  let y₀ := v + R
  u - R ≤ x ∧ x ≤ u ∧ v ≤ y ∧ y ≤ v + R ∧
    (c₀ - x₀) ^ 2 + (d₀ - y₀) ^ 2 ≤ (x - x₀) ^ 2 + (y - y₀) ^ 2

@[simp, grind =]
theorem inBullseyeArc_iff (c₀ d₀ u v B δ_max x y : ℝ) :
    InBullseyeArc c₀ d₀ u v B δ_max x y ↔
      u - bullseyeOffset c₀ d₀ u v B δ_max ≤ x ∧
        x ≤ u ∧
        v ≤ y ∧
        y ≤ v + bullseyeOffset c₀ d₀ u v B δ_max ∧
        (c₀ - (u - bullseyeOffset c₀ d₀ u v B δ_max)) ^ 2 +
            (d₀ - (v + bullseyeOffset c₀ d₀ u v B δ_max)) ^ 2 ≤
          (x - (u - bullseyeOffset c₀ d₀ u v B δ_max)) ^ 2 +
            (y - (v + bullseyeOffset c₀ d₀ u v B δ_max)) ^ 2 :=
  Iff.rfl

/-- Orthogonal tangent displacement vector `(δL, δR)` of Euclidean length `|step|` at `(x, y)` with
respect to the circle centered at `(x₀, y₀)`. -/
noncomputable def bullseyeStep (x₀ y₀ x y step : ℝ) : ℝ × ℝ :=
  let r := Real.sqrt ((x - x₀) ^ 2 + (y - y₀) ^ 2)
  (step * (-(y - y₀) / r), step * ((x - x₀) / r))

/-- Definitional unfolding of `bullseyeStep`. -/
theorem bullseyeStep_def (x₀ y₀ x y step : ℝ) :
    bullseyeStep x₀ y₀ x y step =
      (step * (-(y - y₀) / Real.sqrt ((x - x₀) ^ 2 + (y - y₀) ^ 2)),
        step * ((x - x₀) / Real.sqrt ((x - x₀) ^ 2 + (y - y₀) ^ 2))) :=
  rfl

@[simp, grind =]
theorem bullseyeStep_fst (x₀ y₀ x y step : ℝ) :
    (bullseyeStep x₀ y₀ x y step).1 =
      step * (-(y - y₀) / Real.sqrt ((x - x₀) ^ 2 + (y - y₀) ^ 2)) :=
  rfl

@[simp, grind =]
theorem bullseyeStep_snd (x₀ y₀ x y step : ℝ) :
    (bullseyeStep x₀ y₀ x y step).2 =
      step * ((x - x₀) / Real.sqrt ((x - x₀) ^ 2 + (y - y₀) ^ 2)) :=
  rfl

/-- Strict positivity of `bullseyeCap` when `u < v`, `d₀ - c₀ < B`, and `0 < δ_max`. -/
theorem bullseyeCap_pos {c₀ d₀ u v B δ_max : ℝ}
    (huv : u < v) (hB : d₀ - c₀ < B) (hδ : 0 < δ_max) :
    0 < bullseyeCap c₀ d₀ u v B δ_max := by
  rw [bullseyeCap_def]
  refine lt_min hδ (lt_min ?_ (lt_min ?_ (by norm_num)))
  · linarith
  · linarith

/-- The bullseye step cap never exceeds `δ_max`. -/
@[simp]
theorem bullseyeCap_le_max (c₀ d₀ u v B δ_max : ℝ) :
    bullseyeCap c₀ d₀ u v B δ_max ≤ δ_max :=
  min_le_left _ _

/-- The starting interval point `(c₀, d₀)` belongs to `InBullseyeArc`. -/
theorem inBullseyeArc_init {c₀ d₀ u v B δ_max : ℝ}
    (hc : c₀ < u) (huv : u < v) (hvd : v < d₀) (hB : d₀ - c₀ < B) (hδ : 0 < δ_max) :
    InBullseyeArc c₀ d₀ u v B δ_max c₀ d₀ := by
  rw [inBullseyeArc_iff]
  have hB_pos : 0 < B := by linarith
  have hR : 2 * ((u - c₀) + (d₀ - v)) + 2 * B + 2 * δ_max + 2 ≤
      bullseyeOffset c₀ d₀ u v B δ_max := le_max_left _ _
  refine ⟨by linarith, hc.le, hvd.le, by linarith, le_rfl⟩

private lemma bullseye_arc_algebra
    {R A C A₀ C₀ Δ : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hRA : 0 ≤ R - A) (hRC : 0 ≤ R - C)
    (hA₀ : 0 < A₀) (hC₀ : 0 < C₀) (hΔ : 0 < Δ)
    (hR_left : 2 * (A₀ + C₀) + 2 < R)
    (hR_right : (A₀ + C₀) + Δ + (2 * A₀ * C₀ + 1) / Δ ≤ R)
    (hrad : (R - A₀) ^ 2 + (R - C₀) ^ 2 ≤ (R - A) ^ 2 + (R - C) ^ 2) :
    A + C ≤ (A₀ + C₀) + Δ / 2 ∧ 1 < R - A ∧ 1 < R - C := by
  have hR2 : 2 < R := by linarith
  have hR_sub : 2 < R - 2 * (A₀ + C₀) := by linarith
  have hprod : 4 < R * (R - 2 * (A₀ + C₀)) := by
    have h1 : (2 : ℝ) * 2 < R * (R - 2 * (A₀ + C₀)) :=
      mul_lt_mul'' hR2 hR_sub (by norm_num) (by norm_num)
    linarith
  have hR_gt : R ^ 2 + 1 < (R - A₀) ^ 2 + (R - C₀) ^ 2 := by
    have hid : (R - A₀) ^ 2 + (R - C₀) ^ 2 =
        R ^ 2 + R * (R - 2 * (A₀ + C₀)) + A₀ ^ 2 + C₀ ^ 2 := by ring
    have hsq_pos : 0 ≤ A₀ ^ 2 + C₀ ^ 2 := by positivity
    linarith
  have hx_margin : 1 < R - A := by
    by_contra! hle
    have hsqA : (R - A) ^ 2 ≤ 1 := by
      have hmul := mul_le_mul hle hle hRA zero_le_one
      linarith
    have hRC_le : R - C ≤ R := by linarith
    have hsqC : (R - C) ^ 2 ≤ R ^ 2 := by
      have hmul := mul_le_mul hRC_le hRC_le hRC (by linarith)
      linarith
    linarith
  have hy_margin : 1 < R - C := by
    by_contra! hle
    have hsqC : (R - C) ^ 2 ≤ 1 := by
      have hmul := mul_le_mul hle hle hRC zero_le_one
      linarith
    have hRA_le : R - A ≤ R := by linarith
    have hsqA : (R - A) ^ 2 ≤ R ^ 2 := by
      have hmul := mul_le_mul hRA_le hRA_le hRA (by linarith)
      linarith
    linarith
  have hS_lt_R : A + C < R := by
    by_contra! hge
    have hsum_nonneg : 0 ≤ (R - A) + (R - C) := by linarith
    have hsum_le : (R - A) + (R - C) ≤ R := by linarith
    have hsq_le_sum : (R - A) ^ 2 + (R - C) ^ 2 ≤ ((R - A) + (R - C)) ^ 2 := by
      have hprod_nonneg : 0 ≤ 2 * (R - A) * (R - C) := by positivity
      linarith [show ((R - A) + (R - C)) ^ 2 =
        (R - A) ^ 2 + (R - C) ^ 2 + 2 * (R - A) * (R - C) by ring]
    have hsum_sq_le : ((R - A) + (R - C)) ^ 2 ≤ R ^ 2 := by
      have hmul := mul_le_mul hsum_le hsum_le hsum_nonneg (by linarith)
      linarith
    linarith
  have hwidth : A + C ≤ (A₀ + C₀) + Δ / 2 := by
    by_contra! hw
    have hid_init : (R - A₀) ^ 2 + (R - C₀) ^ 2 =
        R ^ 2 + (R - (A₀ + C₀)) ^ 2 - 2 * A₀ * C₀ := by ring
    have hid_xy : (R - A) ^ 2 + (R - C) ^ 2 =
        R ^ 2 + (R - (A + C)) ^ 2 - 2 * A * C := by ring
    have hAC_nonneg : 0 ≤ 2 * A * C := by positivity
    have hRS_pos : 0 < R - (A + C) := by linarith
    have hRS_lt : R - (A + C) < R - (A₀ + C₀) - Δ / 2 := by linarith
    have hsq_lt : (R - (A + C)) ^ 2 < (R - (A₀ + C₀) - Δ / 2) ^ 2 :=
      pow_lt_pow_left₀ hRS_lt hRS_pos.le (by decide)
    have hquad : Δ * (R - (A₀ + C₀) - Δ / 4) < 2 * A₀ * C₀ := by
      have hexp : (R - (A₀ + C₀) - Δ / 2) ^ 2 =
          (R - (A₀ + C₀)) ^ 2 - Δ * (R - (A₀ + C₀) - Δ / 4) := by ring
      linarith
    have hR_clear : 2 * A₀ * C₀ + 1 < Δ * (R - (A₀ + C₀) - Δ / 4) := by
      have hdiv : (2 * A₀ * C₀ + 1) / Δ < R - (A₀ + C₀) - Δ / 4 := by linarith
      linarith [(div_lt_iff₀ hΔ).mp hdiv]
    linarith
  exact ⟨hwidth, hx_margin, hy_margin⟩

/-- Every point `(x, y)` in `InBullseyeArc` has interval width `y - x ≤ B - (B - (d₀ - c₀)) / 2`
and satisfies `1 < x - (u - R)` and `y - (v + R) < -1`. -/
theorem width_le_of_inBullseyeArc {c₀ d₀ u v B δ_max x y : ℝ}
    (hc : c₀ < u) (huv : u < v) (hvd : v < d₀) (hB : d₀ - c₀ < B) (hδ : 0 < δ_max)
    (hxy : InBullseyeArc c₀ d₀ u v B δ_max x y) :
    y - x ≤ B - (B - (d₀ - c₀)) / 2 ∧
      1 < x - (u - bullseyeOffset c₀ d₀ u v B δ_max) ∧
      y - (v + bullseyeOffset c₀ d₀ u v B δ_max) < -1 := by
  rw [inBullseyeArc_iff] at hxy
  rcases hxy with ⟨hx_lo, hx_hi, hy_lo, hy_hi, hrad⟩
  let R := bullseyeOffset c₀ d₀ u v B δ_max
  have hB_pos : 0 < B := by linarith
  have hR_left_raw : 2 * ((u - c₀) + (d₀ - v)) + 2 * B + 2 * δ_max + 2 ≤ R := le_max_left _ _
  have hR_left : 2 * ((u - c₀) + (d₀ - v)) + 2 < R := by linarith
  have hR_right : ((u - c₀) + (d₀ - v)) + (B - (d₀ - c₀)) +
      (2 * (u - c₀) * (d₀ - v) + 1) / (B - (d₀ - c₀)) ≤ R := le_max_right _ _
  have hrad_alg : (R - (u - c₀)) ^ 2 + (R - (d₀ - v)) ^ 2 ≤
      (R - (u - x)) ^ 2 + (R - (y - v)) ^ 2 := by
    have h1 : (c₀ - (u - R)) ^ 2 = (R - (u - c₀)) ^ 2 := by ring
    have h2 : (d₀ - (v + R)) ^ 2 = (R - (d₀ - v)) ^ 2 := by ring
    have h3 : (x - (u - R)) ^ 2 = (R - (u - x)) ^ 2 := by ring
    have h4 : (y - (v + R)) ^ 2 = (R - (y - v)) ^ 2 := by ring
    change (c₀ - (u - R)) ^ 2 + (d₀ - (v + R)) ^ 2 ≤
      (x - (u - R)) ^ 2 + (y - (v + R)) ^ 2 at hrad
    linarith
  obtain ⟨hAC, hx_m, hy_m⟩ := bullseye_arc_algebra
    (R := R) (A := u - x) (C := y - v) (A₀ := u - c₀) (C₀ := d₀ - v) (Δ := B - (d₀ - c₀))
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
    hR_left hR_right hrad_alg
  refine ⟨by linarith, ?_, ?_⟩
  · change 1 < x - (u - R)
    linarith
  · change y - (v + R) < -1
    linarith

private lemma bullseye_step_algebra
    {x₀ y₀ x y step r : ℝ}
    (hr_ne : r ≠ 0)
    (hr_sq : r ^ 2 = (x - x₀) ^ 2 + (y - y₀) ^ 2) :
    ((x - step * (-(y - y₀) / r)) - x₀) ^ 2 + ((y - step * ((x - x₀) / r)) - y₀) ^ 2 =
        ((x - x₀) ^ 2 + (y - y₀) ^ 2) + step ^ 2 ∧
      ((x + step * (-(y - y₀) / r)) - x₀) ^ 2 + ((y + step * ((x - x₀) / r)) - y₀) ^ 2 =
        ((x - x₀) ^ 2 + (y - y₀) ^ 2) + step ^ 2 := by
  have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
  refine ⟨?_, ?_⟩
  · apply mul_left_cancel₀ hr2_ne
    calc
      r ^ 2 * (((x - step * (-(y - y₀) / r)) - x₀) ^ 2 +
          ((y - step * ((x - x₀) / r)) - y₀) ^ 2)
        = (r * (x - x₀) + step * (y - y₀)) ^ 2 + (r * (y - y₀) - step * (x - x₀)) ^ 2 := by
            field_simp [hr_ne]
            ring
      _ = r ^ 2 * ((x - x₀) ^ 2 + (y - y₀) ^ 2) + step ^ 2 * ((x - x₀) ^ 2 + (y - y₀) ^ 2) := by
            ring
      _ = r ^ 2 * (((x - x₀) ^ 2 + (y - y₀) ^ 2) + step ^ 2) := by
            rw [← hr_sq]
            ring
  · apply mul_left_cancel₀ hr2_ne
    calc
      r ^ 2 * (((x + step * (-(y - y₀) / r)) - x₀) ^ 2 +
          ((y + step * ((x - x₀) / r)) - y₀) ^ 2)
        = (r * (x - x₀) - step * (y - y₀)) ^ 2 + (r * (y - y₀) + step * (x - x₀)) ^ 2 := by
            field_simp [hr_ne]
            ring
      _ = r ^ 2 * ((x - x₀) ^ 2 + (y - y₀) ^ 2) + step ^ 2 * ((x - x₀) ^ 2 + (y - y₀) ^ 2) := by
            ring
      _ = r ^ 2 * (((x - x₀) ^ 2 + (y - y₀) ^ 2) + step ^ 2) := by
            rw [← hr_sq]
            ring

private lemma ratio_pos_and_le_one_of_sq
    {a b r : ℝ} (ha : 1 < a) (hb : b < -1)
    (hr : r = Real.sqrt (a ^ 2 + b ^ 2)) :
    0 < r ∧ r ^ 2 = a ^ 2 + b ^ 2 ∧
      0 < -b / r ∧ -b / r ≤ 1 ∧ 0 < a / r ∧ a / r ≤ 1 := by
  have hsq_pos : 0 < a ^ 2 + b ^ 2 := by
    have ha2 : 0 < a ^ 2 := by positivity
    have hb_neg : 0 < -b := by linarith
    have hb2 : 0 < b ^ 2 := by
      have : (-b) ^ 2 = b ^ 2 := by ring
      linarith [pow_pos hb_neg 2]
    linarith
  have hr_pos : 0 < r := hr ▸ Real.sqrt_pos.mpr hsq_pos
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := by
    rw [hr, Real.sq_sqrt hsq_pos.le]
  have hcos_pos : 0 < -b / r := div_pos (by linarith) hr_pos
  have hsin_pos : 0 < a / r := div_pos (by linarith) hr_pos
  have hcos_le : -b / r ≤ 1 := by
    rw [div_le_one hr_pos]
    by_contra! hgt
    have h1 : r ^ 2 < (-b) ^ 2 := pow_lt_pow_left₀ hgt hr_pos.le (by decide)
    have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
    linarith [show (-b) ^ 2 = b ^ 2 by ring]
  have hsin_le : a / r ≤ 1 := by
    rw [div_le_one hr_pos]
    by_contra! hgt
    have h1 : r ^ 2 < a ^ 2 := pow_lt_pow_left₀ hgt hr_pos.le (by decide)
    have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
    linarith
  exact ⟨hr_pos, hr_sq, hcos_pos, hcos_le, hsin_pos, hsin_le⟩

/-- One-step properties of `bullseyeStep` from `(x, y)` in `InBullseyeArc` for `0 < step ≤ cap`:
both displacement components lie in `(0, step]`, their sum is `< y - x`, both daughter intervals
have positive width `< B`, both daughter points lie on the circle of squared radius `r² + step²`,
and any daughter still satisfying `x' ≤ u` and `v ≤ y'` remains in `InBullseyeArc`. -/
theorem bullseyeStep_properties {c₀ d₀ u v B δ_max x y step : ℝ}
    (hc : c₀ < u) (huv : u < v) (hvd : v < d₀) (hB : d₀ - c₀ < B) (hδ : 0 < δ_max)
    (hxy : InBullseyeArc c₀ d₀ u v B δ_max x y)
    (hstep_pos : 0 < step)
    (hstep_le : step ≤ bullseyeCap c₀ d₀ u v B δ_max) :
    let R := bullseyeOffset c₀ d₀ u v B δ_max
    let x₀ := u - R
    let y₀ := v + R
    let δL := (bullseyeStep x₀ y₀ x y step).1
    let δR := (bullseyeStep x₀ y₀ x y step).2
    (0 < δL ∧ δL ≤ step ∧ 0 < δR ∧ δR ≤ step ∧ δL + δR < y - x) ∧
      (0 < (y - δR) - (x - δL) ∧ (y - δR) - (x - δL) < B) ∧
      (0 < (y + δR) - (x + δL) ∧ (y + δR) - (x + δL) < B) ∧
      (((x - δL) - x₀) ^ 2 + ((y - δR) - y₀) ^ 2 = ((x - x₀) ^ 2 + (y - y₀) ^ 2) + step ^ 2) ∧
      (((x + δL) - x₀) ^ 2 + ((y + δR) - y₀) ^ 2 = ((x - x₀) ^ 2 + (y - y₀) ^ 2) + step ^ 2) ∧
      (x - δL ≤ u ∧ v ≤ y - δR → InBullseyeArc c₀ d₀ u v B δ_max (x - δL) (y - δR)) ∧
      (x + δL ≤ u ∧ v ≤ y + δR → InBullseyeArc c₀ d₀ u v B δ_max (x + δL) (y + δR)) := by
  obtain ⟨hwidth, hx_gt_one, hy_lt_neg_one⟩ := width_le_of_inBullseyeArc hc huv hvd hB hδ hxy
  rw [inBullseyeArc_iff] at hxy
  rcases hxy with ⟨hx_lo, hx_hi, hy_lo, hy_hi, hrad⟩
  intro R x₀ y₀ δL δR
  let r := Real.sqrt ((x - x₀) ^ 2 + (y - y₀) ^ 2)
  obtain ⟨hr_pos, hr_sq, hcos_pos, hcos_le, hsin_pos, hsin_le⟩ :=
    ratio_pos_and_le_one_of_sq (a := x - x₀) (b := y - y₀) (r := r)
      hx_gt_one hy_lt_neg_one rfl
  have hδL_eq : δL = step * (-(y - y₀) / r) := rfl
  have hδR_eq : δR = step * ((x - x₀) / r) := rfl
  have hδL_pos : 0 < δL := hδL_eq ▸ mul_pos hstep_pos hcos_pos
  have hδR_pos : 0 < δR := hδR_eq ▸ mul_pos hstep_pos hsin_pos
  have hδL_le : δL ≤ step := hδL_eq ▸ mul_le_of_le_one_right hstep_pos.le hcos_le
  have hδR_le : δR ≤ step := hδR_eq ▸ mul_le_of_le_one_right hstep_pos.le hsin_le
  have hstep_vu : step ≤ (v - u) / 4 :=
    le_trans hstep_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hstep_B : step ≤ (B - (d₀ - c₀)) / 4 :=
    le_trans hstep_le
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hstep_half : step ≤ 1 / 2 :=
    le_trans hstep_le
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  obtain ⟨hsq_sub, hsq_add⟩ := bullseye_step_algebra hr_pos.ne' hr_sq (step := step)
  change ((x - δL) - x₀) ^ 2 + ((y - δR) - y₀) ^ 2 =
    ((x - x₀) ^ 2 + (y - y₀) ^ 2) + step ^ 2 at hsq_sub
  change ((x + δL) - x₀) ^ 2 + ((y + δR) - y₀) ^ 2 =
    ((x - x₀) ^ 2 + (y - y₀) ^ 2) + step ^ 2 at hsq_add
  have hstep2_nonneg : 0 ≤ step ^ 2 := sq_nonneg step
  change (c₀ - x₀) ^ 2 + (d₀ - y₀) ^ 2 ≤ (x - x₀) ^ 2 + (y - y₀) ^ 2 at hrad
  change x₀ ≤ x at hx_lo
  change y ≤ y₀ at hy_hi
  change 1 < x - x₀ at hx_gt_one
  change y - y₀ < -1 at hy_lt_neg_one
  refine ⟨⟨hδL_pos, hδL_le, hδR_pos, hδR_le, by linarith⟩,
    ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩,
    hsq_sub, hsq_add, ?_, ?_⟩
  · rintro ⟨hx_u, hy_v⟩
    rw [inBullseyeArc_iff]
    change x₀ ≤ x - δL ∧ x - δL ≤ u ∧ v ≤ y - δR ∧ y - δR ≤ y₀ ∧
      (c₀ - x₀) ^ 2 + (d₀ - y₀) ^ 2 ≤ ((x - δL) - x₀) ^ 2 + ((y - δR) - y₀) ^ 2
    exact ⟨by linarith, hx_u, hy_v, by linarith, by linarith⟩
  · rintro ⟨hx_u, hy_v⟩
    rw [inBullseyeArc_iff]
    change x₀ ≤ x + δL ∧ x + δL ≤ u ∧ v ≤ y + δR ∧ y + δR ≤ y₀ ∧
      (c₀ - x₀) ^ 2 + (d₀ - y₀) ^ 2 ≤ ((x + δL) - x₀) ^ 2 + ((y + δR) - y₀) ^ 2
    exact ⟨by linarith, hx_u, hy_v, by linarith, by linarith⟩

/-- For any positive square-divergent displacement budget `ε` and starting stage `n₀`, the initial
bullseye radius `r₀` is strictly positive and there exists a finite depth `K` at which the circle
of radius `pythagoreanRadius r₀ s K` is completely disjoint from `InBullseyeArc`. -/
theorem exists_bullseye_exit_depth {c₀ d₀ u v B δ_max : ℝ}
    (hc : c₀ < u) (huv : u < v) (hvd : v < d₀) (hB : d₀ - c₀ < B) (hδ : 0 < δ_max)
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i)
    (hε_div : ¬ Summable (fun i ↦ (ε i) ^ 2)) (n₀ : ℕ) :
    let R := bullseyeOffset c₀ d₀ u v B δ_max
    let x₀ := u - R
    let y₀ := v + R
    let cap := bullseyeCap c₀ d₀ u v B δ_max
    let r₀ := Real.sqrt ((c₀ - x₀) ^ 2 + (d₀ - y₀) ^ 2)
    let s := fun k ↦ min cap (ε (n₀ + k) / 2)
    0 < r₀ ∧ ∃ K : ℕ, ∀ x y : ℝ,
      (x - x₀) ^ 2 + (y - y₀) ^ 2 = (pythagoreanRadius r₀ s K) ^ 2 →
        ¬ InBullseyeArc c₀ d₀ u v B δ_max x y := by
  intro R x₀ y₀ cap r₀ s
  have hinit := inBullseyeArc_init hc huv hvd hB hδ
  obtain ⟨_, hc₀_gt, _⟩ := width_le_of_inBullseyeArc hc huv hvd hB hδ hinit
  change 1 < c₀ - x₀ at hc₀_gt
  have hr₀_sq_pos : 0 < (c₀ - x₀) ^ 2 + (d₀ - y₀) ^ 2 := by
    have h1 : 0 < (c₀ - x₀) ^ 2 := pow_pos (by linarith) 2
    have h2 : 0 ≤ (d₀ - y₀) ^ 2 := sq_nonneg _
    linarith
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hr₀_sq_pos
  have hR_pos : 0 < R := by
    have hx₀_def : c₀ - x₀ = c₀ - (u - R) := rfl
    linarith
  have hcap_pos : 0 < cap := bullseyeCap_pos huv hB hδ
  have hs_pos : ∀ k, 0 < s k := fun k ↦ lt_min hcap_pos (half_pos (hε_pos (n₀ + k)))
  have hs_div : ¬ Summable (fun k ↦ (s k) ^ 2) := by
    have hdiv := not_summable_sq_min_shift hε_pos hε_div hcap_pos (by norm_num : (0 : ℝ) < 1 / 2) n₀
    refine fun hsum ↦ hdiv (hsum.congr fun k ↦ ?_)
    change (min cap (ε (n₀ + k) / 2)) ^ 2 = (min cap ((1 / 2) * ε (n₀ + k))) ^ 2
    rw [show ε (n₀ + k) / 2 = (1 / 2) * ε (n₀ + k) by ring]
  obtain ⟨K, hK⟩ := exists_radius_gt_of_pythagorean_steps hr₀_pos.le hs_pos hs_div (2 * R)
  have hrad_sq : 4 * R ^ 2 < (pythagoreanRadius r₀ s K) ^ 2 := by
    have h2R_pos : 0 ≤ 2 * R := by linarith
    have hlt := pow_lt_pow_left₀ hK h2R_pos (by decide : 2 ≠ 0)
    linarith [show (2 * R) ^ 2 = 4 * R ^ 2 by ring]
  refine ⟨hr₀_pos, K, fun x y hcircle harc ↦ ?_⟩
  rw [inBullseyeArc_iff] at harc
  rcases harc with ⟨hx_lo, hx_hi, hy_lo, hy_hi, _⟩
  change x₀ ≤ x at hx_lo
  change y ≤ y₀ at hy_hi
  have hx_le_R : x - x₀ ≤ R := by
    change x - (u - R) ≤ R
    linarith
  have hx_nonneg : 0 ≤ x - x₀ := by linarith
  have hx_sq : (x - x₀) ^ 2 ≤ R ^ 2 := by
    have hmul := mul_le_mul hx_le_R hx_le_R hx_nonneg hR_pos.le
    linarith [show (x - x₀) * (x - x₀) = (x - x₀) ^ 2 by ring, show R * R = R ^ 2 by ring]
  have hy_le_R : y₀ - y ≤ R := by
    change (v + R) - y ≤ R
    linarith
  have hy_nonneg : 0 ≤ y₀ - y := by linarith
  have hy_sq : (y - y₀) ^ 2 ≤ R ^ 2 := by
    have hmul := mul_le_mul hy_le_R hy_le_R hy_nonneg hR_pos.le
    linarith [show (y₀ - y) * (y₀ - y) = (y - y₀) ^ 2 by ring, show R * R = R ^ 2 by ring]
  linarith

/-- Joint intended-domain witness instantiating the northwest-quadrant bullseye exit theorem on the
unit interval `[0, 1]`, its middle third `[1 / 3, 2 / 3]`, length bound `11 / 10`, displacement cap
`1 / 10`, and canonical square-divergent sequence `ε i = 1 / √(i + 1)`. -/
theorem bullseye_middle_third_exit_witness :
    let ε : ℕ → ℝ := fun i ↦ 1 / Real.sqrt ((i : ℝ) + 1)
    let R := bullseyeOffset 0 1 (1 / 3) (2 / 3) (11 / 10) (1 / 10)
    let x₀ := (1 / 3 : ℝ) - R
    let y₀ := (2 / 3 : ℝ) + R
    let cap := bullseyeCap 0 1 (1 / 3) (2 / 3) (11 / 10) (1 / 10)
    let r₀ := Real.sqrt ((0 - x₀) ^ 2 + (1 - y₀) ^ 2)
    let s := fun k ↦ min cap (ε k / 2)
    InBullseyeArc 0 1 (1 / 3) (2 / 3) (11 / 10) (1 / 10) 0 1 ∧
      0 < r₀ ∧
      ∃ K : ℕ, ∀ x y : ℝ,
        (x - x₀) ^ 2 + (y - y₀) ^ 2 = (pythagoreanRadius r₀ s K) ^ 2 →
          ¬ InBullseyeArc 0 1 (1 / 3) (2 / 3) (11 / 10) (1 / 10) x y := by
  intro ε R x₀ y₀ cap r₀ s
  have hc : (0 : ℝ) < 1 / 3 := by norm_num
  have huv : (1 / 3 : ℝ) < 2 / 3 := by norm_num
  have hvd : (2 / 3 : ℝ) < 1 := by norm_num
  have hB : (1 : ℝ) - 0 < 11 / 10 := by norm_num
  have hδ : (0 : ℝ) < 1 / 10 := by norm_num
  have hε_pos : ∀ i : ℕ, 0 < ε i := fun i ↦ by
    dsimp [ε]
    positivity
  have hε_div : ¬ Summable (fun i ↦ (ε i) ^ 2) := not_summable_sq_inv_sqrt_succ.1
  have hinit := inBullseyeArc_init hc huv hvd hB hδ
  obtain ⟨hr₀, K, hK⟩ := exists_bullseye_exit_depth hc huv hvd hB hδ hε_pos hε_div 0
  have hs_eq : (fun k ↦ min cap (ε (0 + k) / 2)) = s :=
    funext fun k ↦ by rw [zero_add]
  rw [hs_eq] at hK
  exact ⟨hinit, hr₀, K, hK⟩

end BullseyeGeometry

end Papers.arxiv_2209_07630
