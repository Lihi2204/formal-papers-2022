/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Chau, Ben Weinkove, "Instantaneous
   convexity breaking for the quasi-static droplet model", arXiv:2210.12281v1,
   https://arxiv.org/abs/2210.12281. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FreeBoundary.SmoothDomain
public import Papers.arxiv_2210_12281.TriangleBase

/-!
# Smooth Convex Rounded Triangle Family

Formalizes the smooth convex corner-rounding construction for Chau and Weinkove, *Instantaneous
convexity breaking for the quasi-static droplet model* (`arXiv:2210.12281v1`,
`main.tex`, Section 3, lines 246–276), building on
`Papers.arxiv_2210_12281.TriangleBase`:

* **Smooth convex rounded triangle family**: constructs `roundedTriangleFn a r` and
  `roundedTriangle a r` from `smoothHinge`, proving `IsSmoothConnectedDomain`,
  `IsC2AlphaDomain`, convexity, containment inside `equilateralTriangle a` and `{p | 0 < p 1}`,
  flat bottom boundary membership, inner half-ball inclusion, nestedness, convergence
  `∫_{roundedTriangle a r} triangleTorsionPoly a → 1` as `r → 0⁺`, and `O(r)` boundary bounds.

## Main declarations

* `Papers.arxiv_2210_12281.roundedTriangleFn`, `Papers.arxiv_2210_12281.roundedTriangle`,
  `Papers.arxiv_2210_12281.isSmoothConnectedDomain_roundedTriangle`,
  `Papers.arxiv_2210_12281.isC2AlphaDomain_roundedTriangle`,
  `Papers.arxiv_2210_12281.convex_roundedTriangle`,
  `Papers.arxiv_2210_12281.roundedTriangle_subset_equilateralTriangle`,
  `Papers.arxiv_2210_12281.roundedTriangle_subset_upperHalf`,
  `Papers.arxiv_2210_12281.bottom_mem_frontier_roundedTriangle`,
  `Papers.arxiv_2210_12281.halfBall_subset_roundedTriangle`,
  `Papers.arxiv_2210_12281.roundedTriangle_subset_of_le`,
  `Papers.arxiv_2210_12281.equilateralTriangle_sdiff_roundedTriangle_subset`,
  `Papers.arxiv_2210_12281.tendsto_integral_triangleTorsionPoly_roundedTriangle`,
  `Papers.arxiv_2210_12281.exists_bound_triangleTorsionPoly_frontier_roundedTriangle`.

## Source correspondence

* `main.tex`, Section 3 (Lemma 3.1, lines 246–276).

## Formalization notes

* See `Papers.arxiv_2210_12281.TriangleBase` and `README.md`
  (`## Formalization Notes`) regarding the triangle inequality in line 215 of
  `main.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_12281

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace NNReal RealInnerProductSpace

private lemma coord_proj_continuous (i : Fin 2) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i

private lemma coord_proj_contDiff (i : Fin 2) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i
  have h : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) = L := rfl
  rw [h]
  exact L.contDiff

/-! ### Part 4: Smooth Convex Rounded Triangle Family -/

section RoundedTriangle

/-- Smooth convex defining function `roundedTriangleFn a r` for the `r`-rounded equilateral
triangle. -/
def roundedTriangleFn (a r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  smoothHinge (2 * (-p 1) / r + 1) +
    smoothHinge ((Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1) +
    smoothHinge ((-Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1) -
    smoothHinge 1

/-- Definitional unfolding of `roundedTriangleFn`. -/
theorem roundedTriangleFn_def (a r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    roundedTriangleFn a r p =
      smoothHinge (2 * (-p 1) / r + 1) +
        smoothHinge ((Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1) +
        smoothHinge ((-Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1) -
        smoothHinge 1 := by
  rw [roundedTriangleFn]

/-- The open smooth convex `r`-rounded equilateral triangle `{p | roundedTriangleFn a r p < 0}`. -/
def roundedTriangle (a r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | roundedTriangleFn a r p < 0}

/-- Definitional unfolding of `roundedTriangle`. -/
theorem roundedTriangle_def (a r : ℝ) :
    roundedTriangle a r = {p | roundedTriangleFn a r p < 0} := by
  rw [roundedTriangle]

/-- Membership characterization for `roundedTriangle`. -/
@[simp, grind =]
theorem mem_roundedTriangle_iff {a r : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ roundedTriangle a r ↔ roundedTriangleFn a r p < 0 := by
  rw [roundedTriangle_def]; rfl

/-- `roundedTriangleFn a r` is infinitely smooth on `ℝ²`. -/
theorem contDiff_roundedTriangleFn (a r : ℝ) : ContDiff ℝ ∞ (roundedTriangleFn a r) := by
  have hfun : roundedTriangleFn a r = fun p ↦
      smoothHinge (2 * (-p 1) / r + 1) +
        smoothHinge ((Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1) +
        smoothHinge ((-Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1) -
        smoothHinge 1 := funext (roundedTriangleFn_def a r)
  rw [hfun]
  have hp0 := coord_proj_contDiff 0
  have hp1 := coord_proj_contDiff 1
  have h0 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ 2 * (-p 1) / r + 1) :=
    ((contDiff_const.mul hp1.neg).div_const r).add contDiff_const
  have h1 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1) :=
    ((((contDiff_const.mul hp0).add hp1).sub contDiff_const).div_const r).add contDiff_const
  have h2 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (-Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1) :=
    ((((contDiff_const.mul hp0).add hp1).sub contDiff_const).div_const r).add contDiff_const
  exact (((contDiff_smoothHinge.comp h0).add (contDiff_smoothHinge.comp h1)).add
    (contDiff_smoothHinge.comp h2)).sub contDiff_const

private lemma convexOn_comp_affine_hinge (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ∀ p q : EuclideanSpace ℝ (Fin 2), ∀ u v : ℝ, u + v = 1 →
      f (u • p + v • q) = u * f p + v * f q) :
    ConvexOn ℝ Set.univ (fun p ↦ smoothHinge (f p)) :=
  ⟨convex_univ, fun p _ q _ u v hu hv huv ↦ by
    change smoothHinge (f (u • p + v • q)) ≤ u * smoothHinge (f p) + v * smoothHinge (f q)
    rw [hf p q u v huv]
    simpa [smul_eq_mul] using convexOn_smoothHinge.2 trivial trivial hu hv huv⟩

/-- `roundedTriangleFn a r` is convex on `ℝ²`. -/
theorem convexOn_roundedTriangleFn (a r : ℝ) :
    ConvexOn ℝ Set.univ (roundedTriangleFn a r) := by
  have hc0 : ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ smoothHinge (2 * (-p 1) / r + 1)) :=
    convexOn_comp_affine_hinge _ fun p q u v huv ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc 2 * -(u * p 1 + v * q 1) / r + 1 = 2 * -(u * p 1 + v * q 1) / r + (u + v) := by
            rw [huv]
        _ = u * (2 * (-p 1) / r + 1) + v * (2 * (-q 1) / r + 1) := by ring
  have hc1 : ConvexOn ℝ Set.univ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      smoothHinge ((Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1)) :=
    convexOn_comp_affine_hinge _ fun p q u v huv ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc (Real.sqrt 3 * (u * p 0 + v * q 0) + (u * p 1 + v * q 1) - a * Real.sqrt 3) / r + 1
          = (Real.sqrt 3 * (u * p 0 + v * q 0) + (u * p 1 + v * q 1) -
              (u + v) * (a * Real.sqrt 3)) / r + (u + v) := by rw [huv, one_mul]
        _ = u * ((Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1) +
              v * ((Real.sqrt 3 * q 0 + q 1 - a * Real.sqrt 3) / r + 1) := by ring
  have hc2 : ConvexOn ℝ Set.univ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      smoothHinge ((-Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1)) :=
    convexOn_comp_affine_hinge _ fun p q u v huv ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc (-Real.sqrt 3 * (u * p 0 + v * q 0) + (u * p 1 + v * q 1) - a * Real.sqrt 3) / r + 1
          = (-Real.sqrt 3 * (u * p 0 + v * q 0) + (u * p 1 + v * q 1) -
              (u + v) * (a * Real.sqrt 3)) / r + (u + v) := by rw [huv, one_mul]
        _ = u * ((-Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1) +
              v * ((-Real.sqrt 3 * q 0 + q 1 - a * Real.sqrt 3) / r + 1) := by ring
  have hsum : ConvexOn ℝ Set.univ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      smoothHinge (2 * (-p 1) / r + 1) +
        smoothHinge ((Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1) +
        smoothHinge ((-Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1) +
        (-smoothHinge 1)) :=
    ((hc0.add hc1).add hc2).add (convexOn_const (-smoothHinge 1) convex_univ)
  have heq : roundedTriangleFn a r = fun p : EuclideanSpace ℝ (Fin 2) ↦
      smoothHinge (2 * (-p 1) / r + 1) +
        smoothHinge ((Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1) +
        smoothHinge ((-Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1) +
        (-smoothHinge 1) := by
    ext p; rw [roundedTriangleFn_def]; ring
  rw [heq]
  exact hsum

/-- `roundedTriangle a r` is convex for all `a, r : ℝ`. -/
theorem convex_roundedTriangle (a r : ℝ) : Convex ℝ (roundedTriangle a r) := by
  have heq : roundedTriangle a r = {p ∈ Set.univ | roundedTriangleFn a r p < 0} := by
    ext p; simp [mem_roundedTriangle_iff]
  rw [heq]
  exact (convexOn_roundedTriangleFn a r).convex_lt 0

/-- `roundedTriangle a r` is contained in `equilateralTriangle a` whenever `0 < r`. -/
theorem roundedTriangle_subset_equilateralTriangle {a r : ℝ} (hr : 0 < r) :
    roundedTriangle a r ⊆ equilateralTriangle a := by
  intro p hp
  rw [mem_roundedTriangle_iff, roundedTriangleFn_def] at hp
  have hn0 := smoothHinge_nonneg (2 * (-p 1) / r + 1)
  have hn1 := smoothHinge_nonneg ((Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1)
  have hn2 := smoothHinge_nonneg ((-Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1)
  have hlt0 : smoothHinge (2 * (-p 1) / r + 1) < smoothHinge 1 := by linarith
  have hlt1 : smoothHinge ((Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1) < smoothHinge 1 :=
    by linarith
  have hlt2 :
      smoothHinge ((-Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1) < smoothHinge 1 := by
    linarith
  have ha0 : 2 * (-p 1) / r < 0 := by
    have : 2 * (-p 1) / r + 1 < 1 := by
      by_contra h; exact (monotone_smoothHinge (not_lt.mp h)).not_gt hlt0
    linarith
  have ha1 : (Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r < 0 := by
    have : (Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1 < 1 := by
      by_contra h; exact (monotone_smoothHinge (not_lt.mp h)).not_gt hlt1
    linarith
  have ha2 : (-Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r < 0 := by
    have : (-Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1 < 1 := by
      by_contra h; exact (monotone_smoothHinge (not_lt.mp h)).not_gt hlt2
    linarith
  have hp1 : 0 < p 1 := by
    have := (div_lt_iff₀ hr).mp ha0
    linarith
  have hp_r : Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3 < 0 := by
    have := (div_lt_iff₀ hr).mp ha1
    linarith
  have hp_l : -Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3 < 0 := by
    have := (div_lt_iff₀ hr).mp ha2
    linarith
  refine mem_equilateralTriangle_iff.mpr ⟨hp1, ?_⟩
  rcases abs_choice (p 0) with hpos | hneg
  · rw [hpos]; linarith
  · rw [hneg]; linarith

/-- `roundedTriangle a r` lies in the open upper half-plane `{p | 0 < p 1}` whenever `0 < r`. -/
theorem roundedTriangle_subset_upperHalf {a r : ℝ} (hr : 0 < r) :
    roundedTriangle a r ⊆ {p | 0 < p 1} := fun _ hp ↦
  (mem_equilateralTriangle_iff.mp (roundedTriangle_subset_equilateralTriangle hr hp)).1

private lemma roundedTriangleFn_incenter_neg {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hra : r < a / 4) :
    roundedTriangleFn a r (WithLp.toLp 2 ![0, a * Real.sqrt 3 / 3]) = -smoothHinge 1 := by
  let p_c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, a * Real.sqrt 3 / 3]
  have hsqrt3 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hbound : 3 * r < 2 * (a * Real.sqrt 3) := by nlinarith
  have hdiv : 1 < 2 * (a * Real.sqrt 3) / (3 * r) := (one_lt_div (by positivity)).mpr hbound
  have hu0 : 2 * (-p_c 1) / r + 1 ≤ 0 := by
    have : p_c 1 = a * Real.sqrt 3 / 3 := by simp [p_c]
    rw [this]; linarith [show 2 * -(a * Real.sqrt 3 / 3) / r + 1 =
      -(2 * (a * Real.sqrt 3) / (3 * r)) + 1 by ring]
  have hu1 : (Real.sqrt 3 * p_c 0 + p_c 1 - a * Real.sqrt 3) / r + 1 ≤ 0 := by
    have h0 : p_c 0 = 0 := by simp [p_c]
    have h1 : p_c 1 = a * Real.sqrt 3 / 3 := by simp [p_c]
    rw [h0, h1]; linarith [show (Real.sqrt 3 * 0 + a * Real.sqrt 3 / 3 - a * Real.sqrt 3) / r + 1 =
      -(2 * (a * Real.sqrt 3) / (3 * r)) + 1 by ring]
  have hu2 : (-Real.sqrt 3 * p_c 0 + p_c 1 - a * Real.sqrt 3) / r + 1 ≤ 0 := by
    have h0 : p_c 0 = 0 := by simp [p_c]
    have h1 : p_c 1 = a * Real.sqrt 3 / 3 := by simp [p_c]
    rw [h0, h1]; linarith [show (-Real.sqrt 3 * 0 + a * Real.sqrt 3 / 3 - a * Real.sqrt 3) / r + 1 =
      -(2 * (a * Real.sqrt 3) / (3 * r)) + 1 by ring]
  rw [roundedTriangleFn_def, smoothHinge_eq_zero_of_nonpos hu0, smoothHinge_eq_zero_of_nonpos hu1,
    smoothHinge_eq_zero_of_nonpos hu2]
  ring

/-- `roundedTriangle a r` is a smooth connected bounded domain whenever `0 < a`, `0 < r`, and
`r < a / 4`. -/
theorem isSmoothConnectedDomain_roundedTriangle {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hra : r < a / 4) :
    TauCeti.PDE.IsSmoothConnectedDomain (roundedTriangle a r) := by
  let p_c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, a * Real.sqrt 3 / 3]
  have hpc_neg : roundedTriangleFn a r p_c < 0 := by
    rw [roundedTriangleFn_incenter_neg ha hr hra]; exact neg_lt_zero.mpr smoothHinge_one_pos
  have hbdd : Bornology.IsBounded (roundedTriangle a r) :=
    (isBounded_equilateralTriangle a).subset (roundedTriangle_subset_equilateralTriangle hr)
  have hreg : ∀ p, roundedTriangleFn a r p = 0 → gradient (roundedTriangleFn a r) p ≠ 0 := by
    intro p hp hgrad
    have hdiff : DifferentiableAt ℝ (roundedTriangleFn a r) p :=
      (contDiff_roundedTriangleFn a r).differentiable (by simp) p
    have hdir : HasDerivAt (fun t : ℝ ↦ roundedTriangleFn a r (p + t • (p_c - p)))
        ⟪gradient (roundedTriangleFn a r) p, p_c - p⟫_ℝ 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ p + t • (p_c - p)) (p_c - p) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (p_c - p)).const_add p
      have hfd : HasFDerivAt (roundedTriangleFn a r)
          (InnerProductSpace.toDual ℝ _ (gradient (roundedTriangleFn a r) p))
          (p + (0 : ℝ) • (p_c - p)) := by
        simpa using hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt
      change HasDerivAt (roundedTriangleFn a r ∘ fun t : ℝ ↦ p + t • (p_c - p)) _ 0
      simpa using hfd.comp_hasDerivAt 0 hlin
    have hneg_slope : ∀ t ∈ Ioo (0 : ℝ) 1,
        (roundedTriangleFn a r (p + t • (p_c - p)) - roundedTriangleFn a r p) / t ≤
          roundedTriangleFn a r p_c := fun t ht ↦ by
      have heq : p + t • (p_c - p) = (1 - t) • p + t • p_c := by
        rw [smul_sub, sub_smul, one_smul]; abel
      have hconv := (convexOn_roundedTriangleFn a r).2 (x := p) (y := p_c) trivial trivial
        (by linarith [ht.2]) ht.1.le (sub_add_cancel 1 t)
      rw [← heq, hp] at hconv
      simp only [smul_eq_mul, mul_zero, zero_add] at hconv
      rw [hp, sub_zero, div_le_iff₀ ht.1]
      linarith
    have hlim_le : ⟪gradient (roundedTriangleFn a r) p, p_c - p⟫_ℝ ≤ roundedTriangleFn a r p_c := by
      have hle_ne : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx
      have hslope_tend := (hasDerivAt_iff_tendsto_slope_zero.mp hdir).mono_left hle_ne
      simp only [zero_add] at hslope_tend
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
          t⁻¹ • (roundedTriangleFn a r (p + t • (p_c - p)) -
            roundedTriangleFn a r (p + (0 : ℝ) • (p_c - p))) ≤
            roundedTriangleFn a r p_c := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        simpa [smul_eq_mul, div_eq_inv_mul] using hneg_slope t ht
      exact le_of_tendsto hslope_tend hev
    rw [hgrad, inner_zero_left] at hlim_le
    linarith
  have hsmooth : TauCeti.PDE.IsSmoothBoundedDomain (roundedTriangle a r) := by
    rw [roundedTriangle_def]
    exact TauCeti.PDE.isSmoothBoundedDomain_of_sublevel (roundedTriangle_def a r ▸ hbdd)
      (contDiff_roundedTriangleFn a r) hreg
  have hne : (roundedTriangle a r).Nonempty := ⟨p_c, mem_roundedTriangle_iff.mpr hpc_neg⟩
  exact TauCeti.PDE.isSmoothConnectedDomain_iff.mpr
    ⟨hsmooth, (convex_roundedTriangle a r).isConnected hne⟩

/-- `roundedTriangle a r` is a bounded `C^{2,α}` domain for `0 < a`, `0 < r < a / 4`, and
`α ≤ 1`. -/
theorem isC2AlphaDomain_roundedTriangle {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hra : r < a / 4)
    {α : ℝ≥0} (hα : α ≤ 1) :
    TauCeti.PDE.IsC2AlphaDomain (by decide : 0 < 2) (roundedTriangle a r) α :=
  (isSmoothConnectedDomain_roundedTriangle ha hr hra).toIsC2AlphaDomain le_rfl hα

private lemma mem_frontier_roundedTriangle_of_eq_zero {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hra : r < a / 4) {p : EuclideanSpace ℝ (Fin 2)} (hp : roundedTriangleFn a r p = 0) :
    p ∈ frontier (roundedTriangle a r) := by
  let p_c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, a * Real.sqrt 3 / 3]
  have hpc_neg : roundedTriangleFn a r p_c < 0 := by
    rw [roundedTriangleFn_incenter_neg ha hr hra]; exact neg_lt_zero.mpr smoothHinge_one_pos
  have hopen : IsOpen (roundedTriangle a r) :=
    (isSmoothConnectedDomain_roundedTriangle ha hr hra).isOpen
  have hp_not : p ∉ interior (roundedTriangle a r) := by
    rw [hopen.interior_eq, mem_roundedTriangle_iff, hp]
    exact lt_irrefl 0
  refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, hp_not⟩
  let t : ℝ := min (1 / 2) (ε / (2 * (‖p_c - p‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let q : EuclideanSpace ℝ (Fin 2) := (1 - t) • p + t • p_c
  refine ⟨q, mem_roundedTriangle_iff.mpr ?_, ?_⟩
  · have hconv := (convexOn_roundedTriangleFn a r).2 (x := p) (y := p_c) trivial trivial
      (by linarith) ht_pos.le (sub_add_cancel 1 t)
    simp only [q, hp, smul_eq_mul, mul_zero, zero_add] at hconv ⊢
    have : t * roundedTriangleFn a r p_c < 0 := mul_neg_of_pos_of_neg ht_pos hpc_neg
    linarith
  · have hqp : p - q = t • (p - p_c) := by
      rw [show p - q = (1 : ℝ) • p - ((1 - t) • p + t • p_c) by simp [q]]
      rw [sub_add_eq_sub_sub, ← sub_smul, show (1 - (1 - t) : ℝ) = t by ring, smul_sub]
    rw [dist_eq_norm, hqp, norm_smul, Real.norm_of_nonneg ht_pos.le, norm_sub_rev p p_c]
    have ht_le : t ≤ ε / (2 * (‖p_c - p‖ + 1)) := min_le_right _ _
    calc t * ‖p_c - p‖ ≤ ε / (2 * (‖p_c - p‖ + 1)) * ‖p_c - p‖ :=
          mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg (p_c - p)]

/-- For `0 < a` and `0 < r < a / 4`, every bottom point `(x, 0)` with `|x| ≤ a - 2 * r` lies on
`frontier (roundedTriangle a r)`. -/
theorem bottom_mem_frontier_roundedTriangle {a r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hra : r < a / 4)
    (hx : |x| ≤ a - 2 * r) :
    WithLp.toLp 2 ![x, 0] ∈ frontier (roundedTriangle a r) := by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, 0]
  have hsqrt3 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hx_bounds := abs_le.mp hx
  have hu0 : 2 * (-p 1) / r + 1 = 1 := by simp [p]
  have hu1 : (Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1 ≤ 0 := by
    have h0 : p 0 = x := by simp [p]
    have h1 : p 1 = 0 := by simp [p]
    rw [h0, h1]
    have : (Real.sqrt 3 * x + 0 - a * Real.sqrt 3) / r ≤ -2 * Real.sqrt 3 :=
      (div_le_iff₀ hr).mpr (by nlinarith)
    linarith
  have hu2 : (-Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1 ≤ 0 := by
    have h0 : p 0 = x := by simp [p]
    have h1 : p 1 = 0 := by simp [p]
    rw [h0, h1]
    have : (-Real.sqrt 3 * x + 0 - a * Real.sqrt 3) / r ≤ -2 * Real.sqrt 3 :=
      (div_le_iff₀ hr).mpr (by nlinarith)
    linarith
  refine mem_frontier_roundedTriangle_of_eq_zero ha hr hra ?_
  rw [roundedTriangleFn_def, hu0, smoothHinge_eq_zero_of_nonpos hu1,
    smoothHinge_eq_zero_of_nonpos hu2]
  ring

/-- Inner half-ball inclusion: whenever `0 < r` and `|x| + 2 * R ≤ a - 2 * r`, the upper half-ball
`ball (x, 0) R ∩ {p | 0 < p 1}` lies inside `roundedTriangle a r`. -/
theorem halfBall_subset_roundedTriangle {a r x R : ℝ} (hr : 0 < r)
    (hxR : |x| + 2 * R ≤ a - 2 * r) :
    ball (WithLp.toLp 2 ![x, 0]) R ∩ {p | 0 < p 1} ⊆ roundedTriangle a r := by
  intro p ⟨hp_ball, hp_pos⟩
  have hp1 : 0 < p 1 := hp_pos
  have hdist : ‖p - WithLp.toLp 2 ![x, 0]‖ < R := by simpa [mem_ball, dist_eq_norm] using hp_ball
  have hdx : |p 0 - x| < R := by
    have hle := PiLp.norm_apply_le (p - WithLp.toLp 2 ![x, 0]) (0 : Fin 2)
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Real.norm_eq_abs] at hle
    exact hle.trans_lt hdist
  have hdy : |p 1| < R := by
    have hle := PiLp.norm_apply_le (p - WithLp.toLp 2 ![x, 0]) (1 : Fin 2)
    simp only [PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      sub_zero, Real.norm_eq_abs] at hle
    exact hle.trans_lt hdist
  have hp0_abs : |p 0| < |x| + R := by
    calc |p 0| = |(p 0 - x) + x| := by ring_nf
      _ ≤ |p 0 - x| + |x| := abs_add_le _ _
      _ < R + |x| := by linarith
      _ = |x| + R := add_comm _ _
  have hp1_lt : p 1 < R := (abs_lt.mp hdy).2
  have hsqrt3 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hnum1 : Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3 ≤ -2 * Real.sqrt 3 * r := by
    have hp0_le : p 0 ≤ |p 0| := le_abs_self (p 0); nlinarith
  have hnum2 : -Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3 ≤ -2 * Real.sqrt 3 * r := by
    have hp0_ge : -|p 0| ≤ p 0 := neg_abs_le (p 0); nlinarith
  have hu1 : (Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1 ≤ 0 := by
    have : (Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r ≤ -2 * Real.sqrt 3 :=
      (div_le_iff₀ hr).mpr (by nlinarith)
    linarith
  have hu2 : (-Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1 ≤ 0 := by
    have : (-Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r ≤ -2 * Real.sqrt 3 :=
      (div_le_iff₀ hr).mpr (by nlinarith)
    linarith
  have hu0 : 2 * (-p 1) / r + 1 < 1 := by
    have : 2 * (-p 1) / r < 0 := div_neg_of_neg_of_pos (by linarith) hr
    linarith
  have hs0 : smoothHinge (2 * (-p 1) / r + 1) < smoothHinge 1 := by
    rcases le_or_gt (2 * (-p 1) / r + 1) 0 with hle | hgt
    · rw [smoothHinge_eq_zero_of_nonpos hle]; exact smoothHinge_one_pos
    · exact strictMonoOn_smoothHinge hgt.le zero_le_one hu0
  rw [mem_roundedTriangle_iff, roundedTriangleFn_def, smoothHinge_eq_zero_of_nonpos hu1,
    smoothHinge_eq_zero_of_nonpos hu2]
  linarith

/-- Nestedness of the rounded triangle family as `r` decreases: `0 < r₁` and `r₁ ≤ r₂` implies
`roundedTriangle a r₂ ⊆ roundedTriangle a r₁`. -/
theorem roundedTriangle_subset_of_le {a r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hrr : r₁ ≤ r₂) :
    roundedTriangle a r₂ ⊆ roundedTriangle a r₁ := by
  intro p hp
  have hpD := roundedTriangle_subset_equilateralTriangle (hr₁.trans_le hrr) hp
  obtain ⟨hp1, hp2⟩ := mem_equilateralTriangle_iff.mp hpD
  have hneg1 : Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3 ≤ 0 := by
    have := le_abs_self (p 0); have := Real.sqrt_nonneg 3; nlinarith
  have hneg2 : -Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3 ≤ 0 := by
    have := neg_abs_le (p 0); have := Real.sqrt_nonneg 3; nlinarith
  have hdiv_le : ∀ {num : ℝ}, num ≤ 0 → num / r₁ + 1 ≤ num / r₂ + 1 := fun {num} hnum ↦ by
    have h0 : -num / r₂ ≤ -num / r₁ := div_le_div_of_nonneg_left (neg_nonneg.mpr hnum) hr₁ hrr
    have h1 : num / r₁ = -((-num) / r₁) := by ring
    have h2 : num / r₂ = -((-num) / r₂) := by ring
    linarith
  have hfn_le : roundedTriangleFn a r₁ p ≤ roundedTriangleFn a r₂ p := by
    rw [roundedTriangleFn_def, roundedTriangleFn_def]
    have h0 := monotone_smoothHinge (hdiv_le (by linarith : 2 * (-p 1) ≤ 0))
    have h1 := monotone_smoothHinge (hdiv_le hneg1)
    have h2 := monotone_smoothHinge (hdiv_le hneg2)
    linarith
  rw [mem_roundedTriangle_iff] at hp ⊢
  linarith

private lemma mem_ball_bottom_corner {a r s : ℝ} (hr : 0 < r) (hs : s = 1 ∨ s = -1)
    {p : EuclideanSpace ℝ (Fin 2)} (hp1 : 0 < p 1) (hp1_lt : p 1 < r / 2)
    (hnum_lo : -r < Real.sqrt 3 * (s * p 0 - a) + p 1)
    (hnum_hi : Real.sqrt 3 * (s * p 0 - a) + p 1 < 0) :
    p ∈ ball (WithLp.toLp 2 ![s * a, 0]) (2 * r) := by
  have hsqrt3_gt1 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hdx_abs : |s * p 0 - a| < (r + p 1) / Real.sqrt 3 := by
    rw [abs_lt]
    constructor
    · rw [← neg_div, div_lt_iff₀ (by positivity)]; linarith
    · rw [lt_div_iff₀ (by positivity)]; linarith
  have hdx : |s * p 0 - a| < 3 / 2 * r := by
    have hdiv : (r + p 1) / Real.sqrt 3 < 3 / 2 * r := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    exact hdx_abs.trans hdiv
  have h_eq : |p 0 - s * a| = |s * p 0 - a| := by
    rcases hs with rfl | rfl
    · simp
    · rw [show p 0 - (-1) * a = -((-1) * p 0 - a) by ring, abs_neg]
  rw [mem_ball, dist_eq_norm]
  have hnorm_sq : ‖p - WithLp.toLp 2 ![s * a, 0]‖ ^ 2 < (2 * r) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_zero, Real.norm_eq_abs]
    rw [h_eq]
    have hsq0 : |s * p 0 - a| ^ 2 < (3 / 2 * r) ^ 2 :=
      sq_lt_sq' (by linarith [abs_nonneg (s * p 0 - a)]) hdx
    have hsq1 : |p 1| ^ 2 < (r / 2) ^ 2 := by
      rw [abs_of_pos hp1]; exact sq_lt_sq' (by linarith) hp1_lt
    nlinarith
  nlinarith [norm_nonneg (p - WithLp.toLp 2 ![s * a, 0])]

/-- For `0 < r`, the corner region `equilateralTriangle a \ roundedTriangle a r` is covered by the
three balls of radius `2 * r` centered at the vertices `(-a, 0)`, `(a, 0)`, and `(0, a √3)`. -/
theorem equilateralTriangle_sdiff_roundedTriangle_subset {a r : ℝ} (hr : 0 < r) :
    equilateralTriangle a \ roundedTriangle a r ⊆
      ball (WithLp.toLp 2 ![-a, 0]) (2 * r) ∪ ball (WithLp.toLp 2 ![a, 0]) (2 * r) ∪
        ball (WithLp.toLp 2 ![0, a * Real.sqrt 3]) (2 * r) := by
  intro p ⟨hpD, hp_not⟩
  obtain ⟨hp1, hp2⟩ := mem_equilateralTriangle_iff.mp hpD
  rw [mem_roundedTriangle_iff, roundedTriangleFn_def, not_lt] at hp_not
  let u₀ : ℝ := 2 * (-p 1) / r + 1
  let u₁ : ℝ := (Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1
  let u₂ : ℝ := (-Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r + 1
  have hu₀_lt : u₀ < 1 := by
    have : 2 * (-p 1) / r < 0 := div_neg_of_neg_of_pos (by linarith) hr
    linarith
  have hu₁_lt : u₁ < 1 := by
    have hnum : Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3 < 0 := by
      have := mul_le_mul_of_nonneg_left (le_abs_self (p 0)) (Real.sqrt_nonneg 3); linarith
    have : (Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r < 0 := div_neg_of_neg_of_pos hnum hr
    linarith
  have hu₂_lt : u₂ < 1 := by
    have hnum : -Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3 < 0 := by
      have := neg_abs_le (p 0); nlinarith [Real.sqrt_nonneg 3]
    have : (-Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r < 0 := div_neg_of_neg_of_pos hnum hr
    linarith
  have h_one_lt : ∀ {u : ℝ}, u < 1 → smoothHinge u < smoothHinge 1 := fun {u} hu ↦ by
    rcases le_or_gt u 0 with h | h
    · rw [smoothHinge_eq_zero_of_nonpos h]; exact smoothHinge_one_pos
    · exact strictMonoOn_smoothHinge h.le zero_le_one hu
  have hsum : smoothHinge 1 ≤ smoothHinge u₀ + smoothHinge u₁ + smoothHinge u₂ := by linarith
  have h_two_pos : (0 < u₀ ∧ 0 < u₁) ∨ (0 < u₀ ∧ 0 < u₂) ∨ (0 < u₁ ∧ 0 < u₂) := by
    by_contra h
    push Not at h
    rcases le_or_gt u₀ 0 with h0 | h0
    · rcases le_or_gt u₁ 0 with h1 | h1
      · rw [smoothHinge_eq_zero_of_nonpos h0, smoothHinge_eq_zero_of_nonpos h1] at hsum
        linarith [h_one_lt hu₂_lt]
      · rw [smoothHinge_eq_zero_of_nonpos h0, smoothHinge_eq_zero_of_nonpos (h.2.2 h1)] at hsum
        linarith [h_one_lt hu₁_lt]
    · rw [smoothHinge_eq_zero_of_nonpos (h.1 h0), smoothHinge_eq_zero_of_nonpos (h.2.1 h0)] at hsum
      linarith [h_one_lt hu₀_lt]
  have hsqrt3_gt1 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  rcases h_two_pos with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
  · left; right
    have hp1_lt : p 1 < r / 2 := by
      have h1 : -1 < 2 * (-p 1) / r := by dsimp only [u₀] at h0; linarith
      have : -r < 2 * (-p 1) := by linarith [(lt_div_iff₀ hr).mp h1]
      linarith
    have hnum_lo : -r < Real.sqrt 3 * (1 * p 0 - a) + p 1 := by
      have h1 : -1 < (Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r := by
        dsimp only [u₁] at h1; linarith
      have : -r < Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3 := by linarith [(lt_div_iff₀ hr).mp h1]
      linarith
    have hnum_hi : Real.sqrt 3 * (1 * p 0 - a) + p 1 < 0 := by nlinarith [le_abs_self (p 0)]
    simpa using mem_ball_bottom_corner hr (Or.inl rfl) hp1 hp1_lt hnum_lo hnum_hi
  · left; left
    have hp1_lt : p 1 < r / 2 := by
      have h1 : -1 < 2 * (-p 1) / r := by dsimp only [u₀] at h0; linarith
      have : -r < 2 * (-p 1) := by linarith [(lt_div_iff₀ hr).mp h1]
      linarith
    have hnum_lo : -r < Real.sqrt 3 * ((-1) * p 0 - a) + p 1 := by
      have h2 : -1 < (-Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r := by
        dsimp only [u₂] at h2; linarith
      have : -r < -Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3 := by linarith [(lt_div_iff₀ hr).mp h2]
      linarith
    have hnum_hi : Real.sqrt 3 * ((-1) * p 0 - a) + p 1 < 0 := by nlinarith [neg_abs_le (p 0)]
    simpa using mem_ball_bottom_corner hr (Or.inr rfl) hp1 hp1_lt hnum_lo hnum_hi
  · right
    have hnum1 : -r < Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3 := by
      have hdiv : -1 < (Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r := by
        dsimp only [u₁] at h1; linarith
      linarith [(lt_div_iff₀ hr).mp hdiv]
    have hnum2 : -r < -Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3 := by
      have hdiv : -1 < (-Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3) / r := by
        dsimp only [u₂] at h2; linarith
      linarith [(lt_div_iff₀ hr).mp hdiv]
    have hup1 : Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3 < 0 := by
      have := le_abs_self (p 0); nlinarith
    have hup2 : -Real.sqrt 3 * p 0 + p 1 - a * Real.sqrt 3 < 0 := by
      have := neg_abs_le (p 0); nlinarith
    have hdy_abs : |p 1 - a * Real.sqrt 3| < r := by rw [abs_lt]; constructor <;> linarith
    have hdx_abs : |p 0| < r := by
      have hmul : 2 * Real.sqrt 3 * |p 0| < r := by
        rcases abs_choice (p 0) with hpos | hneg
        · rw [hpos]; linarith
        · rw [hneg]; linarith
      nlinarith
    rw [mem_ball, dist_eq_norm]
    have hnorm_sq : ‖p - WithLp.toLp 2 ![0, a * Real.sqrt 3]‖ ^ 2 < (2 * r) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, sub_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs]
      have hsq0 : |p 0| ^ 2 < r ^ 2 := sq_lt_sq' (by linarith [abs_nonneg (p 0)]) hdx_abs
      have hsq1 : |p 1 - a * Real.sqrt 3| ^ 2 < r ^ 2 :=
        sq_lt_sq' (by linarith [abs_nonneg (p 1 - a * Real.sqrt 3)]) hdy_abs
      nlinarith
    nlinarith [norm_nonneg (p - WithLp.toLp 2 ![0, a * Real.sqrt 3])]

/-- For `0 < a`, as `r → 0⁺`, `∫ p in roundedTriangle a r, triangleTorsionPoly a p → 1`. -/
theorem tendsto_integral_triangleTorsionPoly_roundedTriangle {a : ℝ} (ha : 0 < a) :
    Tendsto (fun r ↦ ∫ p in roundedTriangle a r, triangleTorsionPoly a p) (𝓝[>] 0) (𝓝 1) := by
  let D : Set (EuclideanSpace ℝ (Fin 2)) := equilateralTriangle a
  let v : EuclideanSpace ℝ (Fin 2) → ℝ := triangleTorsionPoly a
  have hv_int : IntegrableOn v D := by
    have hc : ContinuousOn v (closure D) := (contDiff_triangleTorsionPoly a).continuous.continuousOn
    exact (hc.integrableOn_compact (isBounded_equilateralTriangle a).isCompact_closure).mono_set
      subset_closure
  have hv_int_eq : ∫ p in D, v p = 1 := integral_triangleTorsionPoly ha
  let c : ℝ := triangleTorsionCoeff a
  let B : ℝ := 3 * c * a ^ 3 * Real.sqrt 3
  have hc_pos : 0 < c := triangleTorsionCoeff_pos ha
  have hB_nonneg : 0 ≤ B := by positivity
  have hv_bound : ∀ p ∈ D, 0 ≤ v p ∧ v p ≤ B := fun p hp ↦ by
    have hpos := triangleTorsionPoly_pos_of_mem ha hp
    obtain ⟨hp1, hp2⟩ := mem_equilateralTriangle_iff.mp hp
    have hp1_lt : p 1 < a * Real.sqrt 3 := by
      have hnonneg : 0 ≤ Real.sqrt 3 * |p 0| := by positivity
      linarith
    have hfac_le : (p 1 - a * Real.sqrt 3) ^ 2 - 3 * p 0 ^ 2 ≤ 3 * a ^ 2 := by
      have h1 : (p 1 - a * Real.sqrt 3) ^ 2 ≤ (a * Real.sqrt 3) ^ 2 :=
        sq_le_sq' (by linarith) (by linarith)
      have h2 : (a * Real.sqrt 3) ^ 2 = 3 * a ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
      nlinarith [sq_nonneg (p 0)]
    refine ⟨hpos.le, ?_⟩
    rw [show v p = c * p 1 * ((p 1 - a * Real.sqrt 3) ^ 2 - 3 * p 0 ^ 2) from
      triangleTorsionPoly_def a p]
    have hpos' : 0 < c * p 1 * ((p 1 - a * Real.sqrt 3) ^ 2 - 3 * p 0 ^ 2) := by
      simpa only [v, triangleTorsionPoly_def] using hpos
    have hcp1_nonneg : 0 ≤ c * p 1 := mul_nonneg hc_pos.le hp1.le
    have hcp1_le : c * p 1 ≤ c * (a * Real.sqrt 3) := mul_le_mul_of_nonneg_left hp1_lt.le hc_pos.le
    have hca_nonneg : 0 ≤ c * (a * Real.sqrt 3) := by positivity
    have hfac_nonneg : 0 ≤ (p 1 - a * Real.sqrt 3) ^ 2 - 3 * p 0 ^ 2 := by
      nlinarith [show 0 < c * p 1 by positivity]
    calc c * p 1 * ((p 1 - a * Real.sqrt 3) ^ 2 - 3 * p 0 ^ 2)
        ≤ c * (a * Real.sqrt 3) * (3 * a ^ 2) :=
          mul_le_mul hcp1_le hfac_le hfac_nonneg hca_nonneg
      _ = B := by dsimp only [B]; ring
  let V₀ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hdiff_bound : ∀ r : ℝ, 0 < r →
      |1 - ∫ p in roundedTriangle a r, v p| ≤ 3 * B * (2 * r) ^ 2 * V₀ := fun r hr ↦ by
    have hsub := roundedTriangle_subset_equilateralTriangle (a := a) hr
    have hm : MeasurableSet (roundedTriangle a r) :=
      (isOpen_lt (contDiff_roundedTriangleFn a r).continuous continuous_const).measurableSet
    have hm_diff : MeasurableSet (D \ roundedTriangle a r) :=
      (isOpen_equilateralTriangle a).measurableSet.diff hm
    have hsdiff := setIntegral_sdiff hm hv_int hsub
    rw [hv_int_eq] at hsdiff
    rw [← hsdiff]
    have hint_diff : IntegrableOn v (D \ roundedTriangle a r) := hv_int.mono_set sdiff_subset
    have hnonneg : 0 ≤ ∫ p in D \ roundedTriangle a r, v p :=
      setIntegral_nonneg hm_diff fun p hp ↦ (hv_bound p hp.1).1
    rw [abs_of_nonneg hnonneg]
    have hle_int : ∫ p in D \ roundedTriangle a r, v p ≤
        ∫ _ in D \ roundedTriangle a r, B := by
      refine setIntegral_mono_on hint_diff ?_ hm_diff fun p hp ↦ (hv_bound p hp.1).2
      exact integrableOn_const
        ((isBounded_equilateralTriangle a).subset sdiff_subset).measure_lt_top.ne
    rw [setIntegral_const, smul_eq_mul] at hle_int
    have hvol_le : volume.real (D \ roundedTriangle a r) ≤ 3 * (2 * r) ^ 2 * V₀ := by
      let b₁ := ball (WithLp.toLp 2 ![-a, 0]) (2 * r)
      let b₂ := ball (WithLp.toLp 2 ![a, 0]) (2 * r)
      let b₃ := ball (WithLp.toLp 2 ![0, a * Real.sqrt 3]) (2 * r)
      have hcov := equilateralTriangle_sdiff_roundedTriangle_subset (a := a) hr
      have hmu : volume (D \ roundedTriangle a r) ≤ volume b₁ + volume b₂ + volume b₃ := by
        calc volume (D \ roundedTriangle a r)
            ≤ volume (b₁ ∪ b₂ ∪ b₃) := measure_mono hcov
          _ ≤ volume (b₁ ∪ b₂) + volume b₃ := measure_union_le _ _
          _ ≤ volume b₁ + volume b₂ + volume b₃ := by gcongr; exact measure_union_le _ _
      have hfin : volume b₁ + volume b₂ + volume b₃ ≠ ⊤ :=
        (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨measure_ball_lt_top,
          measure_ball_lt_top⟩, measure_ball_lt_top⟩).ne
      have hreal : volume.real (D \ roundedTriangle a r) ≤
          volume.real b₁ + volume.real b₂ + volume.real b₃ := by
        rw [measureReal_def, measureReal_def, measureReal_def, measureReal_def]
        have hle := ENNReal.toReal_mono hfin hmu
        rwa [ENNReal.toReal_add (ENNReal.add_lt_top.mpr ⟨measure_ball_lt_top,
          measure_ball_lt_top⟩).ne measure_ball_lt_top.ne,
          ENNReal.toReal_add measure_ball_lt_top.ne measure_ball_lt_top.ne] at hle
      have hball_eq : ∀ q : EuclideanSpace ℝ (Fin 2),
          volume.real (ball q (2 * r)) = (2 * r) ^ 2 * V₀ := fun q ↦ by
        rw [measureReal_def, Measure.addHaar_ball volume q (by positivity),
          finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        rfl
      rw [hball_eq, hball_eq, hball_eq] at hreal
      linarith
    calc ∫ p in D \ roundedTriangle a r, v p
        ≤ volume.real (D \ roundedTriangle a r) * B := hle_int
      _ ≤ (3 * (2 * r) ^ 2 * V₀) * B := mul_le_mul_of_nonneg_right hvol_le hB_nonneg
      _ = 3 * B * (2 * r) ^ 2 * V₀ := by ring
  have htend0 : Tendsto (fun r : ℝ ↦ 3 * B * (2 * r) ^ 2 * V₀) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun r : ℝ ↦ 3 * B * (2 * r) ^ 2 * V₀) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend0
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact hdiff_bound r hr

private lemma torsionPoly_slanted_frontier_bound {a c r x y : ℝ} (hc : 0 < c)
    (hr : 0 < r) (hy0 : 0 ≤ y) (hy_le : y ≤ a * Real.sqrt 3)
    (h1 : 0 ≤ a * Real.sqrt 3 - y - Real.sqrt 3 * x)
    (h2 : 0 ≤ a * Real.sqrt 3 - y + Real.sqrt 3 * x)
    (hsmall : a * Real.sqrt 3 - y - Real.sqrt 3 * x < r ∨
      a * Real.sqrt 3 - y + Real.sqrt 3 * x < r) :
    c * y * ((y - a * Real.sqrt 3) ^ 2 - 3 * x ^ 2) ≤ 6 * c * a ^ 2 * r := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hfac : (y - a * Real.sqrt 3) ^ 2 - 3 * x ^ 2 =
      (a * Real.sqrt 3 - y - Real.sqrt 3 * x) * (a * Real.sqrt 3 - y + Real.sqrt 3 * x) := by
    calc (y - a * Real.sqrt 3) ^ 2 - 3 * x ^ 2
        = (a * Real.sqrt 3 - y) ^ 2 - (Real.sqrt 3 ^ 2) * x ^ 2 := by rw [hsq3]; ring
      _ = _ := by ring
  have hsum_le : a * Real.sqrt 3 - y - Real.sqrt 3 * x + (a * Real.sqrt 3 - y + Real.sqrt 3 * x) ≤
      2 * a * Real.sqrt 3 := by linarith
  have hprod_le : (a * Real.sqrt 3 - y - Real.sqrt 3 * x) *
      (a * Real.sqrt 3 - y + Real.sqrt 3 * x) ≤ r * (2 * a * Real.sqrt 3) := by
    rcases hsmall with hs | hs
    · exact mul_le_mul hs.le (by linarith) h2 hr.le
    · rw [mul_comm]
      exact mul_le_mul hs.le (by linarith) h1 hr.le
  have hcz : c * y ≤ c * (a * Real.sqrt 3) := mul_le_mul_of_nonneg_left hy_le hc.le
  rw [hfac]
  calc c * y * ((a * Real.sqrt 3 - y - Real.sqrt 3 * x) * (a * Real.sqrt 3 - y + Real.sqrt 3 * x))
      ≤ c * (a * Real.sqrt 3) * (r * (2 * a * Real.sqrt 3)) :=
        mul_le_mul hcz hprod_le (mul_nonneg h1 h2) (mul_nonneg hc.le (hy0.trans hy_le))
    _ = 2 * c * a ^ 2 * (Real.sqrt 3 ^ 2) * r := by ring
    _ = 6 * c * a ^ 2 * r := by rw [hsq3]; ring

/-- Along `frontier (roundedTriangle a r)`, `triangleTorsionPoly a` is nonnegative and `O(r)`
uniformly for `r ∈ (0, a / 4)`. -/
theorem exists_bound_triangleTorsionPoly_frontier_roundedTriangle {a : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ r ∈ Ioo 0 (a / 4), ∀ z ∈ frontier (roundedTriangle a r),
      0 ≤ triangleTorsionPoly a z ∧ triangleTorsionPoly a z ≤ C * r := by
  let c : ℝ := triangleTorsionCoeff a
  have hc : 0 < c := triangleTorsionCoeff_pos ha
  refine ⟨6 * c * a ^ 2, by positivity, fun r hr z hz ↦ ?_⟩
  have hr0 : 0 < r := hr.1
  have hz_clD : z ∈ closure (equilateralTriangle a) :=
    closure_mono (roundedTriangle_subset_equilateralTriangle hr0) hz.1
  let Cset : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q | 0 ≤ q 1 ∧ Real.sqrt 3 * |q 0| ≤ a * Real.sqrt 3 - q 1}
  have hC_closed : IsClosed Cset :=
    (isClosed_le continuous_const (coord_proj_continuous 1)).inter
      (isClosed_le (continuous_const.mul (coord_proj_continuous 0).abs)
        (continuous_const.sub (coord_proj_continuous 1)))
  have hz_C : z ∈ Cset := closure_minimal
    (fun _ hq ↦ let ⟨h1, h2⟩ := mem_equilateralTriangle_iff.mp hq; ⟨h1.le, h2.le⟩)
    hC_closed hz_clD
  obtain ⟨hz1_nonneg, hz_tri⟩ := hz_C
  have hz1_le : z 1 ≤ a * Real.sqrt 3 := by
    have : 0 ≤ Real.sqrt 3 * |z 0| := by positivity
    linarith
  have hdiff_nonneg : 0 ≤ (z 1 - a * Real.sqrt 3) ^ 2 - 3 * z 0 ^ 2 := by
    have hsq : (Real.sqrt 3 * |z 0|) ^ 2 ≤ (a * Real.sqrt 3 - z 1) ^ 2 :=
      sq_le_sq' (by linarith [show 0 ≤ Real.sqrt 3 * |z 0| by positivity]) hz_tri
    have h3 : 3 * z 0 ^ 2 = (Real.sqrt 3 * |z 0|) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
    linarith
  refine ⟨by
      rw [triangleTorsionPoly_def]
      exact mul_nonneg (mul_nonneg hc.le hz1_nonneg) hdiff_nonneg,
    ?_⟩
  have hopen : IsOpen (roundedTriangle a r) :=
    isOpen_lt (contDiff_roundedTriangleFn a r).continuous continuous_const
  have hz_not : ¬ roundedTriangleFn a r z < 0 := fun hlt ↦
    hz.2 (by rw [hopen.interior_eq]; exact mem_roundedTriangle_iff.mpr hlt)
  have hz_le : roundedTriangleFn a r z ≤ 0 :=
    closure_minimal (fun _ hq ↦ (mem_roundedTriangle_iff.mp hq).le)
      (isClosed_le (contDiff_roundedTriangleFn a r).continuous continuous_const) hz.1
  have hz_eq : roundedTriangleFn a r z = 0 := le_antisymm hz_le (not_lt.mp hz_not)
  rw [roundedTriangleFn_def] at hz_eq
  let u₀ : ℝ := 2 * (-z 1) / r + 1
  let u₁ : ℝ := (Real.sqrt 3 * z 0 + z 1 - a * Real.sqrt 3) / r + 1
  let u₂ : ℝ := (-Real.sqrt 3 * z 0 + z 1 - a * Real.sqrt 3) / r + 1
  have hsum : smoothHinge u₀ + smoothHinge u₁ + smoothHinge u₂ = smoothHinge 1 := by linarith
  have h_pos_one : 0 < u₀ ∨ 0 < u₁ ∨ 0 < u₂ := by
    by_contra h; push Not at h
    rw [smoothHinge_eq_zero_of_nonpos h.1, smoothHinge_eq_zero_of_nonpos h.2.1,
      smoothHinge_eq_zero_of_nonpos h.2.2] at hsum
    linarith [smoothHinge_one_pos]
  have hpos_f1 : 0 ≤ a * Real.sqrt 3 - z 1 - Real.sqrt 3 * z 0 := by
    have := le_abs_self (z 0); nlinarith [Real.sqrt_nonneg 3]
  have hpos_f2 : 0 ≤ a * Real.sqrt 3 - z 1 + Real.sqrt 3 * z 0 := by
    have := neg_abs_le (z 0); nlinarith [Real.sqrt_nonneg 3]
  rw [triangleTorsionPoly_def]
  rcases h_pos_one with h0 | h1 | h2
  · have hz1_lt : z 1 < r / 2 := by
      have hdiv : -1 < 2 * (-z 1) / r := by dsimp only [u₀] at h0; linarith
      have : -r < 2 * (-z 1) := by linarith [(lt_div_iff₀ hr0).mp hdiv]
      linarith
    have hdiff_le : (z 1 - a * Real.sqrt 3) ^ 2 - 3 * z 0 ^ 2 ≤ 3 * a ^ 2 := by
      have h1 : (z 1 - a * Real.sqrt 3) ^ 2 ≤ (a * Real.sqrt 3) ^ 2 :=
        sq_le_sq' (by linarith) (by linarith)
      have h2 : (a * Real.sqrt 3) ^ 2 = 3 * a ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
      nlinarith [sq_nonneg (z 0)]
    calc c * z 1 * ((z 1 - a * Real.sqrt 3) ^ 2 - 3 * z 0 ^ 2)
        ≤ c * (r / 2) * (3 * a ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hz1_lt.le hc.le) hdiff_le hdiff_nonneg
            (mul_nonneg hc.le (div_nonneg hr0.le (by norm_num)))
      _ = 3 / 2 * c * a ^ 2 * r := by ring
      _ ≤ 6 * c * a ^ 2 * r := by
          have : 0 ≤ c * a ^ 2 * r := mul_nonneg (mul_nonneg hc.le (sq_nonneg a)) hr0.le
          linarith
  · exact torsionPoly_slanted_frontier_bound hc hr0 hz1_nonneg hz1_le hpos_f1 hpos_f2 (Or.inl (by
      have hdiv : -1 < (Real.sqrt 3 * z 0 + z 1 - a * Real.sqrt 3) / r := by
        dsimp only [u₁] at h1; linarith
      have : -r < Real.sqrt 3 * z 0 + z 1 - a * Real.sqrt 3 := by
        linarith [(lt_div_iff₀ hr0).mp hdiv]
      linarith))
  · exact torsionPoly_slanted_frontier_bound hc hr0 hz1_nonneg hz1_le hpos_f1 hpos_f2 (Or.inr (by
      have hdiv : -1 < (-Real.sqrt 3 * z 0 + z 1 - a * Real.sqrt 3) / r := by
        dsimp only [u₂] at h2; linarith
      have : -r < -Real.sqrt 3 * z 0 + z 1 - a * Real.sqrt 3 := by
        linarith [(lt_div_iff₀ hr0).mp hdiv]
      linarith))

end RoundedTriangle

end Papers.arxiv_2210_12281

end
