module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Doust, Michael Leinert, Alan Stoneham,
   "The Banach algebras $AC(\sigma)$ and $BV(\sigma)$", arXiv:2206.00986,
   https://arxiv.org/abs/2206.00986, DOI: https://doi.org/10.1007/s00025-022-01788-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2206_00986.BanachAlgebra
public import Papers.arxiv_2206_00986.ConvexPolygons
public import Papers.arxiv_2206_00986.Subalgebras
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.List.Destutter
import Papers.arxiv_2206_00986.ConstantOnLines
import Papers.arxiv_2206_00986.VariationFactor

/-!
# Planar Bounded Variation on Finite Convex Polygons and Non-Collinear Triangles

Concrete anticlockwise convex polygon constructions (`upperSemicircleVertices`,
`unitSquareVertices`, non-collinear triangles), two-sided perimeter variation bounds and monotone
real-valued equality on convex polygons, the exact half-perimeter variation formula on three
non-collinear points, and collinear sharpness (`arXiv:2206.00986v1`, Section 2.7).

## Main declarations

* `upperSemicircleVertices`, `isAnticlockwiseConvexPolygon_upperSemicircle`,
  `unitSquareVertices`, `isAnticlockwiseConvexPolygon_unitSquare`,
  `isAnticlockwiseConvexPolygon_triangle_or_swap`.
* `polygonChainSum`, `polygonCycleSum`, `ePlanarVar_convexPolygon_lower`,
  `ePlanarVar_convexPolygon_upper`, `PlanarBV.variation_convexPolygon_lower`,
  `PlanarBV.variation_convexPolygon_upper`, `PlanarBV.variation_convexPolygon_bounds`,
  `variation_ofFinite_convexPolygon_bounds`,
  `ePlanarVar_convexPolygon_eq_of_monotone`, `PlanarBV.variation_convexPolygon_eq_of_monotone`,
  `PlanarBV.variation_convexPolygon_eq_of_im_eq_zero_of_monotone`,
  `variation_ofFinite_convexPolygon_eq_of_im_eq_zero_of_monotone`.
* `ePlanarVar_triangle`, `PlanarBV.variation_triangle`, `variation_ofFinite_triangle`.
* `collinearTripleSet`, `collinear_collinearTripleSet`, `collinearTripleFun`,
  `ePlanarVar_collinearTripleFun`, `collinearTripleNormBV`,
  `variation_collinearTripleNormBV`, `variation_collinearTripleNormBV_ne_half_sum`.

## Source correspondence

* `acbv-sigma-arxiv_A.tex` (`arXiv:2206.00986v1`), Section 2.7:
  `conv-bounds-thm`, `convex-bounds`, monotone equality remark, `var-triangles`, and collinear
  sharpness remark.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_00986

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### Barycentric interiors and concrete convex polygons -/

private lemma arg_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < Complex.arg z := by
  refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le) fun h0 ↦ ?_
  have hsin := Complex.sin_arg z
  rw [← h0, Real.sin_zero] at hsin
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr fun h ↦ by subst h; simp at hz
  linarith [div_pos hz hzn]

private lemma mem_interior_convexHull_of_barycentric {S : Set ℂ} {p₁ p₂ p₃ : ℂ}
    (hp₁ : p₁ ∈ convexHull ℝ S) (hp₂ : p₂ ∈ convexHull ℝ S) (hp₃ : p₃ ∈ convexHull ℝ S)
    (hD : orient2d p₁ p₂ p₃ ≠ 0) {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (hw_sum : w₁ + w₂ + w₃ = 1) :
    w₁ • p₁ + w₂ • p₂ + w₃ • p₃ ∈ interior (convexHull ℝ S) := by
  let D : ℝ := orient2d p₁ p₂ p₃
  let lam₁ : ℂ → ℝ := fun z ↦ orient2d p₂ p₃ z / D
  let lam₂ : ℂ → ℝ := fun z ↦ orient2d p₃ p₁ z / D
  let lam₃ : ℂ → ℝ := fun z ↦ orient2d p₁ p₂ z / D
  let U : Set ℂ := {z : ℂ | 0 < lam₁ z ∧ 0 < lam₂ z ∧ 0 < lam₃ z}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const ((continuous_orient2d_right p₂ p₃).div_const D)).inter
      ((isOpen_lt continuous_const ((continuous_orient2d_right p₃ p₁).div_const D)).inter
        (isOpen_lt continuous_const ((continuous_orient2d_right p₁ p₂).div_const D)))
  have hsum : ∀ z : ℂ, lam₁ z + lam₂ z + lam₃ z = 1 := fun z ↦ by
    dsimp only [lam₁, lam₂, lam₃]
    rw [← add_div, ← add_div, div_eq_one_iff_eq hD]
    simp only [orient2d_def, cross2d_def, Complex.sub_re, Complex.sub_im]; ring
  have hcomb : ∀ z : ℂ, lam₁ z • p₁ + lam₂ z • p₂ + lam₃ z • p₃ = z := fun z ↦ by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, lam₁, lam₂, lam₃]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
        ← add_div, ← add_div, div_eq_iff hD]
      simp only [orient2d_def, cross2d_def, Complex.sub_re, Complex.sub_im]; ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, lam₁, lam₂, lam₃]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
        ← add_div, ← add_div, div_eq_iff hD]
      simp only [orient2d_def, cross2d_def, Complex.sub_re, Complex.sub_im]; ring
  have hU_sub : U ⊆ convexHull ℝ S := by
    intro z ⟨hz₁, hz₂, hz₃⟩
    rw [← hcomb z]
    have hconv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
    have h23_pos : 0 < lam₂ z + lam₃ z := add_pos hz₂ hz₃
    have hq := hconv hp₂ hp₃ (div_nonneg hz₂.le h23_pos.le) (div_nonneg hz₃.le h23_pos.le)
      (by rw [← add_div, div_self h23_pos.ne'])
    convert hconv hp₁ hq hz₁.le h23_pos.le (by linarith [hsum z]) using 1
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h23_pos.ne',
      mul_div_cancel₀ _ h23_pos.ne', add_assoc]
  refine mem_interior.mpr ⟨U, hU_sub, hU_open, ?_⟩
  set c : ℂ := w₁ • p₁ + w₂ • p₂ + w₃ • p₃
  have hw₃_eq : w₃ = 1 - w₁ - w₂ := by linarith
  have hc₁₂ : lam₁ c = w₁ ∧ lam₂ c = w₂ := by
    refine ⟨?_, ?_⟩
    all_goals
      dsimp only [lam₁, lam₂]; rw [div_eq_iff hD]
      simp only [c, orient2d_def, cross2d_def, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, hw₃_eq]; ring
  exact ⟨hc₁₂.1 ▸ hw₁, hc₁₂.2 ▸ hw₂, (by linarith [hsum c, hc₁₂.1, hc₁₂.2] : lam₃ c = w₃) ▸ hw₃⟩

private lemma notMem_convexHull_of_linear_lt {s : Set ℂ} {x : ℂ} (L : ℂ →ₗ[ℝ] ℝ)
    (h : ∀ y ∈ s, L y < L x) : x ∉ convexHull ℝ s := fun hx ↦
  lt_irrefl (L x) (convexHull_min (fun y hy ↦ h y hy) (convex_halfSpace_lt L.isLinear (L x)) hx)

private lemma notMem_convexHull_of_norm_eq_of_injective {m : ℕ} {z : Fin m → ℂ} {c : ℂ} {R : ℝ}
    (hinj : Function.Injective z) (hnorm : ∀ i : Fin m, ‖z i - c‖ = R)
    (i : Fin m) : z i ∉ convexHull ℝ (z '' {j | j ≠ i}) := by
  let u : ℂ := z i - c
  refine notMem_convexHull_of_linear_lt (innerSL ℝ u).toLinearMap ?_
  rintro _ ⟨j, hj, rfl⟩
  have hpos : 0 < ‖(z i - c) - (z j - c)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr
    (by rw [sub_sub_sub_cancel_right]; exact sub_ne_zero.mpr (hinj.ne hj.symm)))
  rw [norm_sub_sq_real, hnorm i, hnorm j] at hpos
  have hui : inner ℝ u (z i - c) = R ^ 2 := by
    change inner ℝ (z i - c) (z i - c) = R ^ 2; rw [real_inner_self_eq_norm_sq, hnorm i]
  have h1 : inner ℝ u (z j) = inner ℝ u (z j - c) + inner ℝ u c := by
    rw [← inner_add_right, sub_add_cancel]
  have h2 : inner ℝ u (z i) = inner ℝ u (z i - c) + inner ℝ u c := by
    rw [← inner_add_right, sub_add_cancel]
  change inner ℝ u (z j) < inner ℝ u (z i); linarith

private lemma orient2d_exp_pos {α β γ : ℝ} (hαβ : α < β) (hβγ : β < γ)
    (hspan : γ - α < 2 * Real.pi) :
    0 < orient2d (Complex.exp ((α : ℂ) * Complex.I))
      (Complex.exp ((β : ℂ) * Complex.I)) (Complex.exp ((γ : ℂ) * Complex.I)) := by
  let u : ℝ := (β - α) / 2
  let v : ℝ := (γ - β) / 2
  have hu_pos : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [u]; linarith) (by dsimp [u]; linarith [Real.pi_pos])
  have hv_pos : 0 < Real.sin v :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [v]; linarith) (by dsimp [v]; linarith [Real.pi_pos])
  have huv_pos : 0 < Real.sin (u + v) :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [u, v]; linarith) (by dsimp [u, v]; linarith)
  have hsin_sum : orient2d (Complex.exp ((α : ℂ) * Complex.I))
      (Complex.exp ((β : ℂ) * Complex.I)) (Complex.exp ((γ : ℂ) * Complex.I)) =
      Real.sin (β - α) + Real.sin (γ - β) - Real.sin (γ - α) := by
    rw [orient2d_def, cross2d_def]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
  have hcu : Real.cos u ^ 2 = 1 - Real.sin u ^ 2 := by linarith [Real.cos_sq_add_sin_sq u]
  have hcv : Real.cos v ^ 2 = 1 - Real.sin v ^ 2 := by linarith [Real.cos_sq_add_sin_sq v]
  have hid : Real.sin (2 * u) + Real.sin (2 * v) - Real.sin (2 * (u + v)) =
      4 * Real.sin u * Real.sin v * Real.sin (u + v) := by
    rw [Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul, Real.sin_add, Real.cos_add]
    calc 2 * Real.sin u * Real.cos u + 2 * Real.sin v * Real.cos v -
          2 * (Real.sin u * Real.cos v + Real.cos u * Real.sin v) *
            (Real.cos u * Real.cos v - Real.sin u * Real.sin v)
        = 2 * Real.sin u * Real.cos u * (1 - Real.cos v ^ 2 + Real.sin v ^ 2) +
            2 * Real.sin v * Real.cos v * (1 - Real.cos u ^ 2 + Real.sin u ^ 2) := by ring
      _ = 4 * Real.sin u * Real.sin v *
            (Real.sin u * Real.cos v + Real.cos u * Real.sin v) := by rw [hcu, hcv]; ring
  rw [hsin_sum, show β - α = 2 * u by dsimp [u]; ring, show γ - β = 2 * v by dsimp [v]; ring,
    show γ - α = 2 * (u + v) by dsimp [u, v]; ring, hid]
  positivity

/-- Standard `m`-tuple of vertices in the open upper half of the unit circle,
`z_j = exp(i π (j + 1) / (m + 1))` for `j : Fin m`. -/
def upperSemicircleVertices (m : ℕ) : Fin m → ℂ :=
  fun j ↦ Complex.exp (((Real.pi * (j.val + 1 : ℝ) / (m + 1 : ℝ) : ℝ) : ℂ) * Complex.I)

theorem upperSemicircleVertices_def (m : ℕ) :
    upperSemicircleVertices m =
      fun j : Fin m ↦
        Complex.exp (((Real.pi * (j.val + 1 : ℝ) / (m + 1 : ℝ) : ℝ) : ℂ) * Complex.I) := by rfl

@[simp, grind =]
theorem upperSemicircleVertices_apply (m : ℕ) (j : Fin m) :
    upperSemicircleVertices m j =
      Complex.exp (((Real.pi * (j.val + 1 : ℝ) / (m + 1 : ℝ) : ℝ) : ℂ) * Complex.I) := by rfl

/-- Every point of `upperSemicircleVertices m` lies on `unitCircle`. -/
theorem upperSemicircleVertices_mem_unitCircle (m : ℕ) (j : Fin m) :
    upperSemicircleVertices m j ∈ unitCircle := by
  rw [unitCircle_def, Metric.mem_sphere, dist_zero_right, upperSemicircleVertices_apply]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma arg_lt_of_cross2d_pos {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hcross : 0 < cross2d u v) (hdiff : -Real.pi < Complex.arg v - Complex.arg u) :
    Complex.arg u < Complex.arg v := by
  have hu_polar := (Complex.norm_mul_exp_arg_mul_I u).symm
  have hv_polar := (Complex.norm_mul_exp_arg_mul_I v).symm
  have hsin_pos : 0 < Real.sin (Complex.arg v - Complex.arg u) := by
    have hcalc : cross2d u v = ‖u‖ * ‖v‖ * Real.sin (Complex.arg v - Complex.arg u) := by
      conv_lhs => rw [hu_polar, hv_polar, cross2d_def]
      simp only [Complex.exp_mul_I, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.cos_ofReal_re,
        Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
      rw [Real.sin_sub]; ring
    nlinarith [mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)]
  by_contra hle
  push Not at hle
  have h := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ Complex.arg u - Complex.arg v)
    (by linarith : Complex.arg u - Complex.arg v ≤ Real.pi)
  rw [show Complex.arg v - Complex.arg u = -(Complex.arg u - Complex.arg v) by ring,
    Real.sin_neg] at hsin_pos
  linarith

/-- For `3 ≤ m`, `upperSemicircleVertices m` lists the vertices of a convex polygon in
anticlockwise order. -/
theorem isAnticlockwiseConvexPolygon_upperSemicircle {m : ℕ} (hm : 3 ≤ m) :
    IsAnticlockwiseConvexPolygon (upperSemicircleVertices m) := by
  let z : Fin m → ℂ := upperSemicircleVertices m
  let φ : Fin m → ℝ := fun j ↦ Real.pi * (j.val + 1 : ℝ) / (m + 1 : ℝ)
  have hz_φ : ∀ j : Fin m, z j = Complex.exp ((φ j : ℂ) * Complex.I) :=
    upperSemicircleVertices_apply m
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hφ_strict : StrictMono φ := fun i j hij ↦ by
    have hij' : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) Real.pi_pos) hm_pos
  have hφ_pos : ∀ j : Fin m, 0 < φ j := fun _ ↦
    div_pos (mul_pos Real.pi_pos (by positivity)) hm_pos
  have hφ_lt_pi : ∀ j : Fin m, φ j < Real.pi := fun j ↦ by
    dsimp [φ]; rw [div_lt_iff₀ hm_pos]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.succ_lt_succ j.isLt) Real.pi_pos
  have hinj : Function.Injective z := by
    intro i j hij
    by_contra hne
    have hre : (z i).re = (z j).re := congrArg Complex.re hij
    rw [hz_φ i, hz_φ j, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at hre
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Real.strictAntiOn_cos ⟨(hφ_pos i).le, (hφ_lt_pi i).le⟩
        ⟨(hφ_pos j).le, (hφ_lt_pi j).le⟩ (hφ_strict hlt)).ne' hre
    · exact (Real.strictAntiOn_cos ⟨(hφ_pos j).le, (hφ_lt_pi j).le⟩
        ⟨(hφ_pos i).le, (hφ_lt_pi i).le⟩ (hφ_strict hgt)).ne hre
  have hext : ∀ i : Fin m, z i ∉ convexHull ℝ (z '' {j | j ≠ i}) :=
    notMem_convexHull_of_norm_eq_of_injective (c := 0) (R := 1) hinj
      (fun i ↦ by rw [sub_zero, hz_φ i]; exact Complex.norm_exp_ofReal_mul_I (φ i))
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let i_last : Fin m := ⟨m - 1, by omega⟩
  let c : ℂ := (1 / 4 : ℝ) • z i₀ + (1 / 2 : ℝ) • z i₁ + (1 / 4 : ℝ) • z i_last
  have horient_z : ∀ {p q r : Fin m}, p < q → q < r → 0 < orient2d (z p) (z q) (z r) := by
    intro p q r hpq hqr
    have hspan : φ r - φ p < 2 * Real.pi := by linarith [hφ_pos p, hφ_lt_pi r, Real.pi_pos]
    rw [hz_φ p, hz_φ q, hz_φ r]
    exact orient2d_exp_pos (hφ_strict hpq) (hφ_strict hqr) hspan
  have hc_int : c ∈ interior (convexHull ℝ (Set.range z)) :=
    mem_interior_convexHull_of_barycentric
      (subset_convexHull ℝ (Set.range z) (Set.mem_range_self i₀))
      (subset_convexHull ℝ (Set.range z) (Set.mem_range_self i₁))
      (subset_convexHull ℝ (Set.range z) (Set.mem_range_self i_last))
      (horient_z (show i₀ < i₁ by simp [i₀, i₁, Fin.lt_def])
        (show i₁ < i_last by simp [i₁, i_last, Fin.lt_def]; omega)).ne'
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let α : ℝ := Real.pi / (m + 1 : ℝ)
  have hα_pos : 0 < α := div_pos Real.pi_pos hm_pos
  have hα_le : α ≤ Real.pi / 4 := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
    (by exact_mod_cast (by omega : 4 ≤ m + 1))
  have hφ0 : φ i₀ = α := by simp [φ, α, i₀]
  have hφ1 : φ i₁ = 2 * α := by simp [φ, α, i₁]; ring
  have hφ_last : φ i_last = Real.pi - α := by
    have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
    dsimp [φ, α, i_last]; rw [hm1, div_eq_iff hm_pos.ne']; field_simp; ring
  have hsin_lt : Real.sin α < Real.sin (2 * α) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hc_re : c.re = (1 / 2 : ℝ) * Real.cos (2 * α) := by
    simp only [c, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hz_φ, Complex.exp_ofReal_mul_I_re,
      hφ0, hφ1, hφ_last, Real.cos_pi_sub]; ring
  have hc_im : c.im = (1 / 2 : ℝ) * (Real.sin α + Real.sin (2 * α)) := by
    simp only [c, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, hz_φ, Complex.exp_ofReal_mul_I_im,
      hφ0, hφ1, hφ_last, Real.sin_pi_sub]; ring
  have hz0_re : 0 < (z i₀ - c).re := by
    have hcos_lt : Real.cos (2 * α) < Real.cos α :=
      Real.strictAntiOn_cos ⟨hα_pos.le, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hcos2_nonneg : 0 ≤ Real.cos (2 * α) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    rw [Complex.sub_re, hz_φ i₀, Complex.exp_ofReal_mul_I_re, hφ0, hc_re]; linarith
  have hzlast_re : (z i_last - c).re < 0 := by
    have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hcos2_nonneg : 0 ≤ Real.cos (2 * α) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    rw [Complex.sub_re, hz_φ i_last, Complex.exp_ofReal_mul_I_re, hφ_last, Real.cos_pi_sub, hc_re]
    linarith
  have hmid_im : ∀ j : Fin m, 0 < j.val → j.val < m - 1 → 0 < (z j - c).im := by
    intro j hj0 hjlast
    have h2α_le : 2 * α ≤ φ j := by
      rw [← hφ1]; exact hφ_strict.monotone (show i₁ ≤ j by simp [i₁, Fin.le_def]; omega)
    have hφ_le_supp : φ j ≤ Real.pi - 2 * α := by
      have hsupp : Real.pi - 2 * α = Real.pi * ((m : ℝ) - 1) / (m + 1 : ℝ) := by
        dsimp [α]; rw [eq_div_iff hm_pos.ne']; field_simp; ring
      rw [hsupp]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le) hm_pos.le
      have hj_cast : (j.val : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast (by omega : j.val + 2 ≤ m)
      linarith
    have hsin_ge : Real.sin (2 * α) ≤ Real.sin (φ j) := by
      rcases le_total (φ j) (Real.pi / 2) with hle | hge
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle h2α_le
      · rw [← Real.sin_pi_sub (φ j)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [Complex.sub_im, hz_φ j, Complex.exp_ofReal_mul_I_im, hc_im]; linarith
  let w : Fin m → ℂ := fun j ↦ -Complex.I * (z j - c)
  have hw_re : ∀ j : Fin m, (w j).re = (z j - c).im := fun j ↦ by simp [w]
  have hw_im : ∀ j : Fin m, (w j).im = -(z j - c).re := fun j ↦ by simp [w]
  have hw_ne : ∀ j : Fin m, w j ≠ 0 := by
    intro j h0
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · have hj_eq : j = i₀ := Fin.ext hj0; subst hj_eq
      have h := congrArg Complex.im h0; rw [hw_im, Complex.zero_im] at h; linarith
    · rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt j.isLt) with hjlast | hjlt
      · have hj_eq : j = i_last := Fin.ext hjlast; subst hj_eq
        have h := congrArg Complex.im h0; rw [hw_im, Complex.zero_im] at h; linarith
      · have h := congrArg Complex.re h0
        rw [hw_re, Complex.zero_re] at h; linarith [hmid_im j hjpos hjlt]
  have hw_arg_i0 : Complex.arg (w i₀) ∈ Set.Ioo (-Real.pi) 0 :=
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.mpr (by rw [hw_im]; linarith)⟩
  have hw_arg_last : Complex.arg (w i_last) ∈ Set.Ioo 0 Real.pi := by
    have him : 0 < (w i_last).im := by rw [hw_im]; linarith
    exact ⟨arg_pos_of_im_pos him, lt_of_le_of_ne (Complex.arg_le_pi _) fun hpi ↦ by
      rw [Complex.arg_eq_pi_iff] at hpi; linarith [hpi.2]⟩
  have hw_arg_mid : ∀ j : Fin m, 0 < j.val → j.val < m - 1 →
      Complex.arg (w j) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun j hj0 hjlast ↦
    ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl (by rw [hw_re]; exact hmid_im j hj0 hjlast)),
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [hw_re]; exact hmid_im j hj0 hjlast))⟩
  have hcross_step : ∀ j : Fin (m - 1),
      0 < cross2d (w ⟨j.val, by have := j.isLt; omega⟩)
        (w ⟨j.val + 1, by have := j.isLt; omega⟩) := by
    intro j
    have hj_lt : j.val < m - 1 := j.isLt
    let a : Fin m := ⟨j.val, by omega⟩
    let b : Fin m := ⟨j.val + 1, by omega⟩
    have hsame : cross2d (w a) (w b) =
        (1 / 4 : ℝ) * orient2d (z a) (z b) (z i₀) +
        (1 / 2 : ℝ) * orient2d (z a) (z b) (z i₁) +
        (1 / 4 : ℝ) * orient2d (z a) (z b) (z i_last) := by
      simp only [w, c, orient2d_def, cross2d_def, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hsame]
    have hterm_i0 : 0 ≤ orient2d (z a) (z b) (z i₀) := by
      rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
      · rw [show a = i₀ from Fin.ext hj0, orient2d_self_outer]
      · rw [orient2d_cyc, orient2d_cyc]
        exact (horient_z (show i₀ < a by simp [i₀, a, Fin.lt_def]; omega)
          (show a < b by simp [a, b, Fin.lt_def])).le
    have hterm_i1 : 0 ≤ orient2d (z a) (z b) (z i₁) := by
      rcases lt_trichotomy j.val 1 with hj0 | hj1 | hjgt
      · rw [show b = i₁ from Fin.ext (by dsimp [b, i₁]; omega), orient2d_self_right]
      · rw [show a = i₁ from Fin.ext hj1, orient2d_self_outer]
      · rw [orient2d_cyc, orient2d_cyc]
        exact (horient_z (show i₁ < a by simp [i₁, a, Fin.lt_def]; omega)
          (show a < b by simp [a, b, Fin.lt_def])).le
    have hterm_last : 0 ≤ orient2d (z a) (z b) (z i_last) := by
      rcases eq_or_lt_of_le (show j.val + 1 ≤ m - 1 by omega) with hblast | hblt
      · rw [show b = i_last from Fin.ext hblast, orient2d_self_right]
      · exact (horient_z (show a < b by simp [a, b, Fin.lt_def])
          (show b < i_last by simp [b, i_last, Fin.lt_def]; omega)).le
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · linarith [horient_z (show a < b by simp [a, b, Fin.lt_def])
        (show b < i_last by simp [b, i_last, Fin.lt_def]; omega)]
    · have hp0 : 0 < orient2d (z a) (z b) (z i₀) := by
        rw [orient2d_cyc, orient2d_cyc]
        exact horient_z (show i₀ < a by simp [i₀, a, Fin.lt_def]; omega)
          (show a < b by simp [a, b, Fin.lt_def])
      linarith
  let θ : Fin m → ℝ := fun j ↦ Complex.arg (w j) + Real.pi / 2
  have hθ_step : ∀ j : Fin (m - 1),
      θ ⟨j.val, by have := j.isLt; omega⟩ < θ ⟨j.val + 1, by have := j.isLt; omega⟩ := by
    intro j
    have hj_lt : j.val < m - 1 := j.isLt
    let a : Fin m := ⟨j.val, by omega⟩
    let b : Fin m := ⟨j.val + 1, by omega⟩
    suffices harg : Complex.arg (w a) < Complex.arg (w b) by dsimp [θ]; linarith
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · have ha : a = i₀ := Fin.ext hj0
      have hb_mid := hw_arg_mid b (by dsimp [b]; omega) (by dsimp [b]; omega)
      rw [ha]
      exact arg_lt_of_cross2d_pos (hw_ne i₀) (hw_ne b) (ha ▸ hcross_step j)
        (by linarith [hw_arg_i0.2, hb_mid.1])
    · have ha_mid := hw_arg_mid a hjpos (by dsimp [a]; omega)
      rcases eq_or_lt_of_le (show j.val + 1 ≤ m - 1 by omega) with hblast | hblt
      · have hb : b = i_last := Fin.ext hblast
        rw [hb]
        exact arg_lt_of_cross2d_pos (hw_ne a) (hw_ne i_last) (hb ▸ hcross_step j)
          (by linarith [ha_mid.2, hw_arg_last.1])
      · have hb_mid := hw_arg_mid b (by dsimp [b]; omega) hblt
        exact arg_lt_of_cross2d_pos (hw_ne a) (hw_ne b) (hcross_step j)
          (by linarith [ha_mid.2, hb_mid.1])
  have hθ_mono : StrictMono θ := by
    intro a b hab
    have hab_val : a.val < b.val := hab
    have hb_lt : b.val < m := b.isLt
    have hnat : ∀ d : ℕ, ∀ k : ℕ, (hkd : k + d + 1 < m) →
        θ ⟨k, by omega⟩ < θ ⟨k + d + 1, hkd⟩ := by
      intro d; induction d with
      | zero => intro k _; exact hθ_step ⟨k, by omega⟩
      | succ d ih => intro k _; exact (ih k (by omega)).trans (hθ_step ⟨k + d + 1, by omega⟩)
    rw [show b = ⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact hnat (b.val - a.val - 1) a.val (by omega)
  refine ⟨hm, hinj, hext, c, hc_int, θ, hθ_mono,
    by dsimp [θ]; linarith [hw_arg_last.2, hw_arg_i0.1], fun j ↦ ?_⟩
  have hw_polar := (Complex.norm_mul_exp_arg_mul_I (w j)).symm
  have hexp_pi2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hzj_sub : z j - c = Complex.I * w j := by
    dsimp [w]; rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  calc z j = c + (z j - c) := by abel
    _ = c + Complex.I * ((‖w j‖ : ℂ) * Complex.exp ((Complex.arg (w j) : ℂ) * Complex.I)) := by
          rw [hzj_sub, ← hw_polar]
    _ = c + (‖z j - c‖ : ℂ) * (Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((Complex.arg (w j) : ℂ) * Complex.I)) := by
          rw [show ‖w j‖ = ‖z j - c‖ by simp [w], hexp_pi2]; ring
    _ = c + (‖z j - c‖ : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; dsimp [θ]; push_cast; ring_nf

/-- Standard anticlockwise vertex tuple `![0, 1, 1 + i, i]` of the unit square in `ℂ`. -/
def unitSquareVertices : Fin 4 → ℂ := ![0, 1, 1 + Complex.I, Complex.I]

theorem unitSquareVertices_def :
    unitSquareVertices = ![0, 1, 1 + Complex.I, Complex.I] := by rfl

@[simp]
theorem range_unitSquareVertices :
    Set.range unitSquareVertices = ({0, 1, Complex.I, 1 + Complex.I} : Set ℂ) := by
  ext w
  simp only [unitSquareVertices_def, Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff,
    or_false, Matrix.cons_val_zero, Matrix.cons_val_succ, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- The unit square tuple `![0, 1, 1 + i, i]` lists the vertices of a convex polygon in
anticlockwise order. -/
theorem isAnticlockwiseConvexPolygon_unitSquare :
    IsAnticlockwiseConvexPolygon unitSquareVertices := by
  let z := unitSquareVertices
  let c : ℂ := (1 / 2 : ℝ) + (1 / 2 : ℝ) * Complex.I
  have hinj : Function.Injective z := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [z, unitSquareVertices_def, Complex.ext_iff] at hij ⊢
  have hnorm : ∀ i : Fin 4, ‖z i - c‖ = Real.sqrt 2 / 2 := fun i ↦ (sq_eq_sq₀ (norm_nonneg _)
    (by positivity)).mp <| by
      rw [← Complex.normSq_eq_norm_sq, div_pow, Real.sq_sqrt (by norm_num)]
      fin_cases i <;> simp [z, c, unitSquareVertices_def, Complex.normSq_apply] <;> norm_num
  have hc_int : c ∈ interior (convexHull ℝ (Set.range z)) := by
    let p₃ : ℂ := (1 / 2 : ℝ) • z 2 + (1 / 2 : ℝ) • z 3
    have hp₃ : p₃ ∈ convexHull ℝ (Set.range z) := (convex_convexHull ℝ (Set.range z))
      (subset_convexHull ℝ (Set.range z) (Set.mem_range_self 2))
      (subset_convexHull ℝ (Set.range z) (Set.mem_range_self 3))
      (by norm_num) (by norm_num) (by norm_num)
    have hc_eq : (1 / 4 : ℝ) • z 0 + (1 / 4 : ℝ) • z 1 + (1 / 2 : ℝ) • p₃ = c := by
      apply Complex.ext <;> simp [p₃, z, c, unitSquareVertices_def] <;> norm_num
    rw [← hc_eq]
    exact mem_interior_convexHull_of_barycentric
      (subset_convexHull ℝ (Set.range z) (Set.mem_range_self 0))
      (subset_convexHull ℝ (Set.range z) (Set.mem_range_self 1)) hp₃
      (by simp [p₃, z, unitSquareVertices_def, orient2d_def, cross2d_def])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let θ : Fin 4 → ℝ := ![-(3 * Real.pi / 4), -(Real.pi / 4), Real.pi / 4, 3 * Real.pi / 4]
  refine ⟨by decide, hinj, notMem_convexHull_of_norm_eq_of_injective hinj hnorm, c, hc_int, θ,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [θ] at hij ⊢ <;> linarith [Real.pi_pos],
    by change θ 3 - θ 0 < 2 * Real.pi; simp [θ]; linarith [Real.pi_pos], fun i ↦ ?_⟩
  have hc34 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hs34 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hsq2 : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [show (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = (Real.sqrt 2) ^ 2 / 4 by ring,
      Real.sq_sqrt (by norm_num)]; norm_num
  rw [hnorm i, Complex.exp_ofReal_mul_I]
  fin_cases i <;>
    (dsimp only [z, θ]; simp only [unitSquareVertices_def]; apply Complex.ext <;>
      simp [c, hc34, hs34] <;> linarith [hsq2])

private lemma not_collinear_triple_iff_orient2d_ne_zero {z₁ z₂ z₃ : ℂ} :
    ¬ Collinear ℝ ({z₁, z₂, z₃} : Set ℂ) ↔ orient2d z₁ z₂ z₃ ≠ 0 := by
  rw [collinear_iff_of_mem (show z₁ ∈ ({z₁, z₂, z₃} : Set ℂ) by simp)]
  push Not
  constructor
  · intro h h0
    rcases eq_or_ne z₂ z₁ with h21_eq | h21
    · obtain ⟨p, hp, hp_not⟩ := h (z₃ - z₁)
      rcases Set.mem_insert_iff.mp hp with hp1 | hp23
      · exact hp_not 0 (by rw [hp1]; simp)
      · rcases Set.mem_insert_iff.mp hp23 with hp2 | hp3
        · exact hp_not 0 (by rw [hp2, h21_eq]; simp)
        · exact hp_not 1 (by
            rw [Set.mem_singleton_iff.mp hp3, one_smul, vadd_eq_add, sub_add_cancel])
    · obtain ⟨p, hp, hp_not⟩ := h (z₂ - z₁)
      rcases Set.mem_insert_iff.mp hp with hp1 | hp23
      · exact hp_not 0 (by rw [hp1]; simp)
      · rcases Set.mem_insert_iff.mp hp23 with hp2 | hp3
        · exact hp_not 1 (by rw [hp2, one_smul, vadd_eq_add, sub_add_cancel])
        · rw [Set.mem_singleton_iff.mp hp3] at hp_not
          have h0' : (z₂.re - z₁.re) * (z₃.im - z₁.im) - (z₂.im - z₁.im) * (z₃.re - z₁.re) = 0 := by
            simpa only [orient2d_def, cross2d_def, Complex.sub_re, Complex.sub_im] using h0
          have hsmul : ∀ t : ℝ, (t • (z₂ - z₁) +ᵥ z₁).re = t * (z₂.re - z₁.re) + z₁.re ∧
              (t • (z₂ - z₁) +ᵥ z₁).im = t * (z₂.im - z₁.im) + z₁.im := fun t ↦ by
            simp [vadd_eq_add, Complex.real_smul]
          by_cases hre : z₂.re - z₁.re = 0
          · have him : z₂.im - z₁.im ≠ 0 := fun him ↦ h21 (sub_eq_zero.mp (Complex.ext hre him))
            refine hp_not ((z₃.im - z₁.im) / (z₂.im - z₁.im)) (Complex.ext ?_ ?_) <;>
              simp only [hsmul] <;> (field_simp [him]; linarith)
          · refine hp_not ((z₃.re - z₁.re) / (z₂.re - z₁.re)) (Complex.ext ?_ ?_) <;>
              simp only [hsmul] <;> (field_simp [hre]; linarith)
  · rintro hne v
    by_cases h2 : ∀ r : ℝ, z₂ ≠ r • v +ᵥ z₁
    · exact ⟨z₂, by simp, h2⟩
    · push Not at h2; obtain ⟨r₂, hr₂⟩ := h2
      refine ⟨z₃, by simp, fun r₃ hr₃ ↦ hne ?_⟩
      rw [hr₂, hr₃, orient2d_def, cross2d_def]
      simp only [vadd_eq_add, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring

private lemma isAnticlockwiseConvexPolygon_triangle_of_orient2d_pos {z₁ z₂ z₃ : ℂ}
    (hpos : 0 < orient2d z₁ z₂ z₃) :
    IsAnticlockwiseConvexPolygon ![z₁, z₂, z₃] := by
  let z : Fin 3 → ℂ := ![z₁, z₂, z₃]
  have hinj : Function.Injective z := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals exfalso; dsimp [z] at hij; subst hij
    · rw [orient2d_self_left] at hpos; exact lt_irrefl 0 hpos
    · rw [orient2d_self_outer] at hpos; exact lt_irrefl 0 hpos
    · rw [orient2d_self_left] at hpos; exact lt_irrefl 0 hpos
    · rw [orient2d_self_right] at hpos; exact lt_irrefl 0 hpos
    · rw [orient2d_self_outer] at hpos; exact lt_irrefl 0 hpos
    · rw [orient2d_self_right] at hpos; exact lt_irrefl 0 hpos
  have hext : ∀ i : Fin 3, z i ∉ convexHull ℝ (z '' {j | j ≠ i}) := by
    intro i
    let p : ℂ := z (i + 1); let q : ℂ := z (i + 2)
    let L : ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ (q - p).re * w.im - (q - p).im * w.re
        map_add' := fun x y ↦ by simp; ring
        map_smul' := fun r x ↦ by simp; ring }
    refine notMem_convexHull_of_linear_lt L ?_
    rintro _ ⟨j, hj, rfl⟩
    have hdiff : ∀ w : ℂ, L w - L p = orient2d p q w := fun w ↦ by
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, orient2d_def, cross2d_def,
        Complex.sub_re, Complex.sub_im]; ring
    have hzi : orient2d p q (z i) = orient2d z₁ z₂ z₃ := by
      fin_cases i
      · exact (orient2d_cyc z₁ z₂ z₃).symm
      · exact (orient2d_cyc z₂ z₃ z₁).symm.trans (orient2d_cyc z₁ z₂ z₃).symm
      · rfl
    have hzj : orient2d p q (z j) = 0 := by
      fin_cases i <;> fin_cases j <;> simp at hj <;>
        first | exact orient2d_self_outer _ _ | exact orient2d_self_right _ _
    linarith [hdiff (z i), hdiff (z j)]
  let c : ℂ := (1 / 3 : ℝ) • z₁ + (1 / 3 : ℝ) • z₂ + (1 / 3 : ℝ) • z₃
  have hc_int : c ∈ interior (convexHull ℝ (Set.range z)) :=
    mem_interior_convexHull_of_barycentric
      (subset_convexHull ℝ (Set.range z) (Set.mem_range_self 0))
      (subset_convexHull ℝ (Set.range z) (Set.mem_range_self 1))
      (subset_convexHull ℝ (Set.range z) (Set.mem_range_self 2))
      hpos.ne' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v : Fin 3 → ℂ := fun i ↦ z i - c
  have hcross01 : cross2d (v 0) (v 1) = (1 / 3 : ℝ) * orient2d z₁ z₂ z₃ := by
    change cross2d (z₁ - c) (z₂ - c) = _
    simp only [c, orient2d_def, cross2d_def, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]; ring
  have hcross12 : cross2d (v 1) (v 2) = (1 / 3 : ℝ) * orient2d z₁ z₂ z₃ := by
    change cross2d (z₂ - c) (z₃ - c) = _
    simp only [c, orient2d_def, cross2d_def, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]; ring
  have hv0 : v 0 ≠ 0 := fun h0 ↦ by simp [h0, cross2d_def] at hcross01; linarith
  have hv1 : v 1 ≠ 0 := fun h0 ↦ by simp [h0, cross2d_def] at hcross01; linarith
  have him_div : ∀ {x y : ℂ}, x ≠ 0 → 0 < cross2d x y → 0 < (y / x).im := fun hx hcr ↦ by
    rw [Complex.div_im, show _ - _ = cross2d _ _ / Complex.normSq _ by rw [cross2d_def]; ring]
    exact div_pos hcr (Complex.normSq_pos.mpr hx)
  let δ₁ : ℝ := Complex.arg (v 1 / v 0); let δ₂ : ℝ := Complex.arg (v 2 / v 1)
  have hδ₁_pos : 0 < δ₁ := arg_pos_of_im_pos (him_div hv0 (by linarith))
  have hδ₂_pos : 0 < δ₂ := arg_pos_of_im_pos (him_div hv1 (by linarith))
  have hδ₁_lt : δ₁ < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi _) fun hpi ↦ by
    rw [Complex.arg_eq_pi_iff] at hpi; linarith [him_div hv0 (by linarith : 0 < cross2d _ _), hpi.2]
  have hδ₂_lt : δ₂ < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi _) fun hpi ↦ by
    rw [Complex.arg_eq_pi_iff] at hpi; linarith [him_div hv1 (by linarith : 0 < cross2d _ _), hpi.2]
  let θ₀ : ℝ := Complex.arg (v 0)
  let θ : Fin 3 → ℝ := ![θ₀, θ₀ + δ₁, θ₀ + δ₁ + δ₂]
  have hpolar_step : ∀ {x y : ℂ} {α : ℝ}, x ≠ 0 →
      x = (‖x‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) →
      y = (‖y‖ : ℂ) * Complex.exp (((α + Complex.arg (y / x) : ℝ) : ℂ) * Complex.I) := by
    intro x y α hx hx_eq
    have hq := (Complex.norm_mul_exp_arg_mul_I (y / x)).symm
    have hnx : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
    calc y = (y / x) * x := (div_mul_cancel₀ y hx).symm
      _ = ((‖y / x‖ : ℂ) * Complex.exp ((Complex.arg (y / x) : ℂ) * Complex.I)) *
            ((‖x‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) := by rw [← hq, ← hx_eq]
      _ = ((‖y‖ / ‖x‖ : ℝ) : ℂ) * (‖x‖ : ℂ) * (Complex.exp ((α : ℂ) * Complex.I) *
            Complex.exp ((Complex.arg (y / x) : ℂ) * Complex.I)) := by
            rw [norm_div, Complex.ofReal_div]; ring
      _ = (‖y‖ : ℂ) * Complex.exp (((α + Complex.arg (y / x) : ℝ) : ℂ) * Complex.I) := by
            rw [Complex.ofReal_div, div_mul_cancel₀ _ hnx, ← Complex.exp_add]; push_cast; ring_nf
  have hv0_eq := (Complex.norm_mul_exp_arg_mul_I (v 0)).symm
  have hv1_eq := hpolar_step hv0 hv0_eq (y := v 1)
  have hv2_eq := hpolar_step hv1 hv1_eq (y := v 2)
  refine ⟨le_rfl, hinj, hext, c, hc_int, θ,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [θ] at hij ⊢ <;> linarith,
    by change θ 2 - θ 0 < 2 * Real.pi; simp [θ]; linarith, fun i ↦ ?_⟩
  fin_cases i <;>
    (calc z _ = c + v _ := by dsimp [v]; abel
      _ = _ := by first | (rw [hv0_eq]; rfl) | (rw [hv1_eq]; rfl) | (rw [hv2_eq]; rfl))

/-- Any three non-collinear points `z₁, z₂, z₃ : ℂ` form the vertices of an anticlockwise convex
triangle in one of the two cyclic orderings `![z₁, z₂, z₃]` or `![z₁, z₃, z₂]`. -/
theorem isAnticlockwiseConvexPolygon_triangle_or_swap {z₁ z₂ z₃ : ℂ}
    (hnc : ¬ Collinear ℝ ({z₁, z₂, z₃} : Set ℂ)) :
    IsAnticlockwiseConvexPolygon ![z₁, z₂, z₃] ∨ IsAnticlockwiseConvexPolygon ![z₁, z₃, z₂] := by
  rcases lt_or_gt_of_ne (not_collinear_triple_iff_orient2d_ne_zero.mp hnc) with hneg | hpos
  · exact Or.inr (isAnticlockwiseConvexPolygon_triangle_of_orient2d_pos
      (by rw [orient2d_swap]; linarith))
  · exact Or.inl (isAnticlockwiseConvexPolygon_triangle_of_orient2d_pos hpos)

/-! ### Two-sided variation bounds on convex polygons and monotone real-valued equality -/

/-- Open chain variation `∑_{i=0}^{m-2} ‖f(z_{i+1}) - f(z_i)‖` along an `m`-tuple `z : Fin m → ℂ`.
-/
def polygonChainSum {m : ℕ} (z : Fin m → ℂ) (f : ↥(Set.range z) → ℂ) : ℝ :=
  ∑ i : Fin (m - 1),
    ‖f ⟨z ⟨i.val + 1, by omega⟩, Set.mem_range_self _⟩ -
      f ⟨z ⟨i.val, by omega⟩, Set.mem_range_self _⟩‖

theorem polygonChainSum_def {m : ℕ} (z : Fin m → ℂ) (f : ↥(Set.range z) → ℂ) :
    polygonChainSum z f =
      ∑ i : Fin (m - 1),
        ‖f ⟨z ⟨i.val + 1, by omega⟩, Set.mem_range_self _⟩ -
          f ⟨z ⟨i.val, by omega⟩, Set.mem_range_self _⟩‖ := by rfl

theorem polygonChainSum_nonneg {m : ℕ} (z : Fin m → ℂ) (f : ↥(Set.range z) → ℂ) :
    0 ≤ polygonChainSum z f :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Closed cycle variation `polygonChainSum z f + ‖f(z_{m-1}) - f(z_0)‖` around an `m`-tuple
`z : Fin m → ℂ` (returning `0` when `m = 0`). -/
def polygonCycleSum {m : ℕ} (z : Fin m → ℂ) (f : ↥(Set.range z) → ℂ) : ℝ :=
  if hm : 0 < m then
    polygonChainSum z f +
      ‖f ⟨z ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, Set.mem_range_self _⟩ -
        f ⟨z ⟨0, hm⟩, Set.mem_range_self _⟩‖
  else 0

theorem polygonCycleSum_def {m : ℕ} (z : Fin m → ℂ) (f : ↥(Set.range z) → ℂ) :
    polygonCycleSum z f =
      if hm : 0 < m then
        polygonChainSum z f +
          ‖f ⟨z ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, Set.mem_range_self _⟩ -
            f ⟨z ⟨0, hm⟩, Set.mem_range_self _⟩‖
      else 0 := by rfl

theorem polygonCycleSum_of_pos {m : ℕ} (hm : 0 < m) (z : Fin m → ℂ) (f : ↥(Set.range z) → ℂ) :
    polygonCycleSum z f =
      polygonChainSum z f +
        ‖f ⟨z ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, Set.mem_range_self _⟩ -
          f ⟨z ⟨0, hm⟩, Set.mem_range_self _⟩‖ := by
  rw [polygonCycleSum_def]; split_ifs; rfl

theorem polygonCycleSum_nonneg {m : ℕ} (z : Fin m → ℂ) (f : ↥(Set.range z) → ℂ) :
    0 ≤ polygonCycleSum z f := by
  rw [polygonCycleSum_def]; split_ifs with hm
  · exact add_nonneg (polygonChainSum_nonneg z f) (norm_nonneg _)
  · exact le_rfl

private lemma cvar_eq_sum_fin {σ : Set ℂ} (f : σ → ℂ) (S : List σ) (hS : 1 ≤ S.length) :
    cvar f S = ∑ j : Fin (S.length - 1), ‖f S[j.val + 1] - f S[j.val]‖ := by
  induction S with
  | nil => simp at hS
  | cons x xs ih =>
    rcases xs with _ | ⟨y, rest⟩
    · simp
    · rw [cvar_cons_cons, ih (by simp)]
      let t : Fin (rest.length + 1) → ℝ := fun j ↦
        ‖f ((x :: y :: rest)[j.val + 1]'(Nat.succ_lt_succ j.isLt)) -
          f ((x :: y :: rest)[j.val]'(Nat.lt_succ_of_lt j.isLt))‖
      exact (Fin.sum_univ_succ t).symm

private lemma cvar_cycleList {m : ℕ} (hm : 0 < m) (z : Fin m → ℂ) (f : ↥(Set.range z) → ℂ)
    (N : ℕ) :
    let S : List ↥(Set.range z) :=
      List.ofFn fun j : Fin (N * m + 1) ↦ ⟨z ⟨j.val % m, Nat.mod_lt _ hm⟩, Set.mem_range_self _⟩
    cvar f S = (N : ℝ) * polygonCycleSum z f := by
  intro S
  have hlen : S.length = N * m + 1 := List.length_ofFn
  rw [cvar_eq_sum_fin f S (by omega)]
  have hsum_cast : (∑ j : Fin (S.length - 1), ‖f S[j.val + 1] - f S[j.val]‖) =
      ∑ j : Fin (N * m),
        ‖f ⟨z ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩, Set.mem_range_self _⟩ -
          f ⟨z ⟨j.val % m, Nat.mod_lt _ hm⟩, Set.mem_range_self _⟩‖ :=
    Finset.sum_bij (fun j _ ↦ (⟨j.val, by omega⟩ : Fin (N * m)))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun b _ ↦ ⟨⟨b.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun j _ ↦ by
        simp only [S, List.getElem_ofFn])
  rw [hsum_cast]
  let g : Fin m → ℝ := fun r ↦
    ‖f ⟨z ⟨(r.val + 1) % m, Nat.mod_lt _ hm⟩, Set.mem_range_self _⟩ -
      f ⟨z r, Set.mem_range_self _⟩‖
  have hcycle : ∑ r : Fin m, g r = polygonCycleSum z f := by
    rw [polygonCycleSum_of_pos hm, polygonChainSum_def]
    have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
    let e : Fin (m - 1 + 1) ≃ Fin m := finCongr hm_eq
    rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have he : e i.castSucc = ⟨i.val, by omega⟩ := Fin.ext rfl
      rw [he]; dsimp [g]
      have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
    · have he : e (Fin.last (m - 1)) = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := Fin.ext rfl
      rw [he]; dsimp [g]
      have hmod : (m - 1 + 1) % m = 0 := by rw [hm_eq, Nat.mod_self]
      simp only [hmod]; exact norm_sub_rev _ _
  rw [← hcycle]
  have hprod : (∑ j : Fin (N * m),
      ‖f ⟨z ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩, Set.mem_range_self _⟩ -
        f ⟨z ⟨j.val % m, Nat.mod_lt _ hm⟩, Set.mem_range_self _⟩‖) =
      ∑ p : Fin N × Fin m, g p.2 := by
    refine Fintype.sum_equiv (finProdFinEquiv (m := N) (n := m)).symm _ _ fun j ↦ ?_
    have hfin : ((finProdFinEquiv (m := N) (n := m)).symm j).2 =
        ⟨j.val % m, Nat.mod_lt _ hm⟩ := Fin.ext rfl
    rw [hfin]; dsimp [g]
    have hmod1 : (j.val + 1) % m = (j.val % m + 1) % m := by
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simp only [hmod1]
  rw [hprod, Fintype.sum_prod_type]
  change ∑ _ : Fin N, ∑ r : Fin m, g r = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma vf_cycleList_le {m : ℕ} {z : Fin m → ℂ} (hz : IsAnticlockwiseConvexPolygon z)
    {N : ℕ} (hN : 1 ≤ N) :
    let hm : 0 < m := by have := hz.three_le; omega
    let S : List ↥(Set.range z) :=
      List.ofFn fun j : Fin (N * m + 1) ↦ ⟨z ⟨j.val % m, Nat.mod_lt _ hm⟩, Set.mem_range_self _⟩
    vf (S.map Subtype.val) ≤ 2 * N + 1 := by
  intro hm S
  classical
  obtain ⟨ℓ, hℓ⟩ := exists_vfLine_eq_vf (S.map Subtype.val)
  rw [← hℓ]
  have hlen : 2 ≤ (S.map Subtype.val).length := by have := hz.three_le; simp [S]; nlinarith
  rw [vfLine_eq_card_filter hlen]
  have hmlen : (S.map Subtype.val).length - 1 = N * m := by simp [S]
  let P : Fin m → Prop := fun r ↦
    ℓ.SOppSide (z r) (z ⟨(r.val + 1) % m, Nat.mod_lt _ hm⟩) ∨
      (z r ∉ ℓ ∧ z ⟨(r.val + 1) % m, Nat.mod_lt _ hm⟩ ∈ ℓ)
  have hP_card : (Finset.univ.filter P).card ≤ 2 := convexPolygon_cycle_crossings_le_two hz ℓ
  let J : Finset (Fin ((S.map Subtype.val).length - 1)) :=
    Finset.univ.filter fun j ↦ IsCrossingSegment (S.map Subtype.val) ℓ j.val
  let J₀ : Finset (Fin ((S.map Subtype.val).length - 1)) := {⟨0, by omega⟩}
  let J₁ : Finset (Fin ((S.map Subtype.val).length - 1)) :=
    Finset.univ.filter fun j ↦ P ⟨j.val % m, Nat.mod_lt _ hm⟩
  have hsub : J ⊆ J₀ ∪ J₁ := by
    intro j hj
    rw [Finset.mem_union]
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, isCrossingSegment_iff,
      List.length_map, List.getElem_map] at hj
    obtain ⟨_, hcross⟩ := hj
    have hget0 : S[j.val].1 = z ⟨j.val % m, Nat.mod_lt _ hm⟩ := by simp only [S, List.getElem_ofFn]
    have hget1 : S[j.val + 1].1 = z ⟨((j.val % m) + 1) % m, Nat.mod_lt _ hm⟩ := by
      simp only [S, List.getElem_ofFn]
      congr 1; apply Fin.ext; dsimp
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hget0, hget1] at hcross
    rcases hcross with hop | ⟨hj0, _⟩ | ⟨hn0, hm1⟩
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hop⟩)
    · exact Or.inl (Finset.mem_singleton.mpr (Fin.ext hj0))
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hn0, hm1⟩⟩)
  have hJ₁_card : J₁.card ≤ 2 * N := by
    let e : Fin ((S.map Subtype.val).length - 1) ≃ Fin N × Fin m :=
      (finCongr hmlen).trans (finProdFinEquiv (m := N) (n := m)).symm
    have hcard_eq :
        J₁.card = ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ.filter P)).card := by
      refine Finset.card_bij (fun j _ ↦ e j) (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ e.injective h) (fun p hp ↦ ?_)
      · simp only [J₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hval : (e j).2 = ⟨j.val % m, Nat.mod_lt _ hm⟩ := Fin.ext rfl
        simpa only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and, hval]
          using hj
      · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [J₁, Finset.mem_filter, Finset.mem_univ, true_and]
        have hval : (e.symm p).val % m = p.2.val :=
          congrArg (fun q : Fin N × Fin m ↦ q.2.val) (e.apply_symm_apply p)
        simpa only [show (⟨(e.symm p).val % m, Nat.mod_lt _ hm⟩ : Fin m) = p.2 from Fin.ext hval]
          using hp
    rw [hcard_eq, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    calc N * (Finset.univ.filter P).card ≤ N * 2 := Nat.mul_le_mul_left N hP_card
      _ = 2 * N := Nat.mul_comm N 2
  calc J.card ≤ (J₀ ∪ J₁).card := Finset.card_le_card hsub
    _ ≤ J₀.card + J₁.card := Finset.card_union_le J₀ J₁
    _ ≤ 1 + 2 * N := by simp [J₀]; omega
    _ = 2 * N + 1 := Nat.add_comm 1 (2 * N)

/-- Lower bound of Theorem `conv-bounds-thm` in `ℝ≥0∞`: for any anticlockwise convex polygon
`z : Fin m → ℂ` and `f : Set.range z → ℂ`, `ePlanarVar f ≥ (1 / 2) * polygonCycleSum z f`. -/
theorem ePlanarVar_convexPolygon_lower {m : ℕ} {z : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (f : ↥(Set.range z) → ℂ) :
    ENNReal.ofReal ((1 / 2 : ℝ) * polygonCycleSum z f) ≤ ePlanarVar f := by
  have hm : 0 < m := by have := hz.three_le; omega
  have hfin : ePlanarVar f ≠ ⊤ :=
    (memPlanarBV_iff_lt_top.mp (memPlanarBV_of_finite (Set.finite_range z) f)).2.ne
  rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
  set C : ℝ := polygonCycleSum z f
  have hC : 0 ≤ C := polygonCycleSum_nonneg z f
  by_contra hlt; push Not at hlt
  set δ : ℝ := (1 / 2 : ℝ) * C - (ePlanarVar f).toReal
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hC_pos : 0 < C := by
    by_contra hle; push Not at hle
    linarith [le_antisymm hle hC, ENNReal.toReal_nonneg (a := ePlanarVar f)]
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (C / (4 * δ))
  let N' : ℕ := max N 1
  have hN1 : 1 ≤ N' := le_max_right N 1
  have hN'_gt : C / (4 * δ) < (N' : ℝ) := hN_gt.trans_le (by exact_mod_cast le_max_left N 1)
  let S : List ↥(Set.range z) :=
    List.ofFn fun j : Fin (N' * m + 1) ↦ ⟨z ⟨j.val % m, Nat.mod_lt _ hm⟩, Set.mem_range_self _⟩
  have hS_ne : S ≠ [] := by simp [S]
  have hcvar : cvar f S = (N' : ℝ) * C := cvar_cycleList hm z f N'
  have hvf : vf (S.map Subtype.val) ≤ 2 * N' + 1 := vf_cycleList_le hz hN1
  have hvf_pos : (0 : ℝ) < (vf (S.map Subtype.val) : ℝ) :=
    Nat.cast_pos.mpr (vf_pos_of_ne_nil (by simpa using hS_ne))
  have hbound : cvar f S / (vf (S.map Subtype.val) : ℝ) ≤ (ePlanarVar f).toReal := by
    have hle := ofReal_cvar_div_vf_le_ePlanarVar f hS_ne
    rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hle
    exact hle
  have hdiv_le : (N' : ℝ) * C / (2 * (N' : ℝ) + 1) ≤ (ePlanarVar f).toReal :=
    calc (N' : ℝ) * C / (2 * (N' : ℝ) + 1)
        = cvar f S / (2 * (N' : ℝ) + 1) := by rw [hcvar]
      _ ≤ cvar f S / (vf (S.map Subtype.val) : ℝ) :=
          div_le_div_of_nonneg_left (cvar_nonneg f S) hvf_pos (by exact_mod_cast hvf)
      _ ≤ (ePlanarVar f).toReal := hbound
  have hmul : (N' : ℝ) * C ≤ (ePlanarVar f).toReal * (2 * (N' : ℝ) + 1) :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (N' : ℝ) + 1)).mp hdiv_le
  have hmul_δ : C < 4 * δ * (N' : ℝ) := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * δ)).mp hN'_gt; linarith
  have hδ_eq : (ePlanarVar f).toReal = (1 / 2 : ℝ) * C - δ := by dsimp [δ]; ring
  rw [hδ_eq] at hmul; nlinarith

/-- Lower bound of Theorem `conv-bounds-thm` for `PlanarBV (Set.range z)`. -/
theorem PlanarBV.variation_convexPolygon_lower {m : ℕ} {z : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (g : PlanarBV (Set.range z)) :
    (1 / 2 : ℝ) * polygonCycleSum z g ≤ g.variation := by
  have h := ePlanarVar_convexPolygon_lower hz (g : ↥(Set.range z) → ℂ)
  rw [← g.ofReal_variation, ENNReal.ofReal_le_ofReal_iff g.variation_nonneg] at h
  exact h

private lemma eVariationOn_range_strictAnti {m : ℕ} (hm : 1 ≤ m) {x : Fin m → ℝ}
    (hx : StrictAnti x) (u : ℝ → ℂ) :
    eVariationOn u (Set.range x) =
      ∑ i : Fin (m - 1),
        ENNReal.ofReal ‖u (x ⟨i.val + 1, by omega⟩) - u (x ⟨i.val, by omega⟩)‖ := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hr : Set.range x = {x 0} := by
        ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
        exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi.symm, fun hr ↦ ⟨0, hr.symm⟩⟩
      rw [hr, eVariationOn.subsingleton u Set.subsingleton_singleton]; simp
    | succ k' =>
      let x' : Fin (k' + 1) → ℝ := fun j ↦ x j.castSucc
      have hx' : StrictAnti x' := fun a b hab ↦ hx (Fin.castSucc_lt_castSucc_iff.mpr hab)
      let last : Fin (k' + 2) := Fin.last (k' + 1)
      let prev : Fin (k' + 2) := (Fin.last k').castSucc
      have hunion : Set.range x = {x last, x prev} ∪ Set.range x' := by
        ext r; simp only [Set.mem_range, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ Fin.lastCases (Or.inl (Or.inl rfl)) (fun i ↦ Or.inr ⟨i, rfl⟩) j,
          by rintro ((rfl | rfl) | ⟨i, rfl⟩); exacts [⟨last, rfl⟩, ⟨prev, rfl⟩, ⟨i.castSucc, rfl⟩]⟩
      have hgt : IsGreatest ({x last, x prev} : Set ℝ) (x prev) :=
        ⟨by simp, by rintro r (rfl | rfl); exacts [(hx (show prev < last by
          simp [prev, last, Fin.lt_def])).le, le_rfl]⟩
      have hlt : IsLeast (Set.range x') (x prev) := by
        refine ⟨⟨Fin.last k', rfl⟩, ?_⟩
        rintro _ ⟨i, rfl⟩
        exact hx.antitone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
      rw [hunion, eVariationOn.union u hgt hlt, eVariationOn.pair, ih (Nat.succ_pos k') hx']
      have hedist : edist (u (x last)) (u (x prev)) =
          ENNReal.ofReal ‖u (x ⟨k' + 1, by omega⟩) - u (x ⟨k', by omega⟩)‖ := by
        rw [edist_dist, dist_eq_norm]; rfl
      rw [hedist, add_comm]
      change (∑ i : Fin k', ENNReal.ofReal ‖u (x ⟨i.val + 1, by omega⟩) -
          u (x ⟨i.val, by omega⟩)‖) +
          ENNReal.ofReal ‖u (x ⟨k' + 1, by omega⟩) - u (x ⟨k', by omega⟩)‖ =
        ∑ i : Fin (k' + 1), ENNReal.ofReal ‖u (x ⟨i.val + 1, by omega⟩) -
          u (x ⟨i.val, by omega⟩)‖
      rw [Fin.sum_univ_castSucc]; rfl

/-- Upper bound of Theorem `conv-bounds-thm` in `ℝ≥0∞`: for any anticlockwise convex polygon
`z : Fin m → ℂ` and `f : Set.range z → ℂ`, `ePlanarVar f ≤ polygonChainSum z f`. -/
theorem ePlanarVar_convexPolygon_upper {m : ℕ} {z : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (f : ↥(Set.range z) → ℂ) :
    ePlanarVar f ≤ ENNReal.ofReal (polygonChainSum z f) := by
  classical
  have hm := hz.three_le
  let w : Fin m → ℂ := upperSemicircleVertices m
  have hw : IsAnticlockwiseConvexPolygon w := isAnticlockwiseConvexPolygon_upperSemicircle hm
  let e := convexPolygonVertexEquiv hz hw
  let fhat : ↥(Set.range w) → ℂ := f ∘ e.symm
  have hvar_eq : ePlanarVar f = ePlanarVar fhat :=
    (ePlanarVar_comp_convexPolygonVertexEquiv_symm hz hw f).symm
  let x : Fin m → ℝ := fun j ↦ (w j).re
  have hx_strict : StrictAnti x := by
    intro i j hij
    have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    let φ : Fin m → ℝ := fun k ↦ Real.pi * (k.val + 1 : ℝ) / (m + 1 : ℝ)
    have hφ_pos : ∀ k : Fin m, 0 < φ k := fun _ ↦
      div_pos (mul_pos Real.pi_pos (by positivity)) hm_pos
    have hφ_lt : ∀ k : Fin m, φ k < Real.pi := fun k ↦ by
      dsimp [φ]; rw [div_lt_iff₀ hm_pos]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.succ_lt_succ k.isLt) Real.pi_pos
    have hφ_lt_ij : φ i < φ j :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by exact_mod_cast Nat.succ_lt_succ hij)
        Real.pi_pos) hm_pos
    change (upperSemicircleVertices m j).re < (upperSemicircleVertices m i).re
    rw [upperSemicircleVertices_apply, upperSemicircleVertices_apply,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
    exact Real.strictAntiOn_cos ⟨(hφ_pos i).le, (hφ_lt i).le⟩ ⟨(hφ_pos j).le, (hφ_lt j).le⟩
      hφ_lt_ij
  let g : ℝ → ℂ := fun t ↦
    if h : ∃ j : Fin m, x j = t then f ⟨z h.choose, Set.mem_range_self _⟩ else 0
  have hg_apply : ∀ j : Fin m, g (x j) = f ⟨z j, Set.mem_range_self j⟩ := fun j ↦ by
    have hex : ∃ k : Fin m, x k = x j := ⟨j, rfl⟩
    rw [show g (x j) = f ⟨z hex.choose, Set.mem_range_self _⟩ by simp [g, hex]]
    have hch : hex.choose = j := hx_strict.injective hex.choose_spec
    simp only [hch]
  let u : ↥(realProjSet (Set.range w)) → ℂ := fun p ↦ g p.1.re
  have hfhat_eq : fhat = extRealAxis u := by
    ext y; obtain ⟨j, hj⟩ := y.2
    have hy : y = ⟨w j, Set.mem_range_self j⟩ := Subtype.ext hj.symm
    rw [hy, extRealAxis_apply]
    change f (e.symm ⟨w j, Set.mem_range_self j⟩) = g (((w j).re : ℂ).re)
    rw [convexPolygonVertexEquiv_symm_apply hz hw j, Complex.ofReal_re]
    exact (hg_apply j).symm
  have hre_range : Complex.re '' Set.range w = Set.range x := by
    ext r; simp only [Set.mem_image, Set.mem_range, x]; aesop
  have hu_var : ePlanarVar u = eVariationOn g (Set.range x) := by
    have hsub : realProjSet (Set.range w) = Complex.ofReal '' (Complex.re '' Set.range w) :=
      realProjSet_def _
    have h1 := ePlanarVar_ofReal_image_re_eq_eVariationOn (Complex.re '' Set.range w) g
    have heq : ePlanarVar u =
        ePlanarVar (σ := Complex.ofReal '' (Complex.re '' Set.range w)) (fun p ↦ g p.1.re) :=
      le_antisymm (ePlanarVar_restrict_le hsub.le (fun p ↦ g p.1.re))
        (ePlanarVar_restrict_le hsub.ge u)
    rw [heq, h1, hre_range]
  rw [hvar_eq, hfhat_eq]
  calc ePlanarVar (extRealAxis u)
      ≤ ePlanarVar u := ePlanarVar_extRealAxis_le u
    _ = eVariationOn g (Set.range x) := hu_var
    _ = ∑ i : Fin (m - 1), ENNReal.ofReal ‖g (x ⟨i.val + 1, by omega⟩) -
          g (x ⟨i.val, by omega⟩)‖ := eVariationOn_range_strictAnti (by omega) hx_strict g
    _ = ENNReal.ofReal (polygonChainSum z f) := by
        rw [polygonChainSum_def, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hg_apply, hg_apply]

/-- Upper bound of Theorem `conv-bounds-thm` for `PlanarBV (Set.range z)`. -/
theorem PlanarBV.variation_convexPolygon_upper {m : ℕ} {z : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (g : PlanarBV (Set.range z)) :
    g.variation ≤ polygonChainSum z g := by
  have h := ePlanarVar_convexPolygon_upper hz (g : ↥(Set.range z) → ℂ)
  rw [← g.ofReal_variation, ENNReal.ofReal_le_ofReal_iff (polygonChainSum_nonneg z g)] at h
  exact h

/-- Two-sided perimeter variation bounds on an anticlockwise convex polygon
(Theorem `conv-bounds-thm` / display `convex-bounds`). -/
theorem PlanarBV.variation_convexPolygon_bounds {m : ℕ} {z : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (g : PlanarBV (Set.range z)) :
    (1 / 2 : ℝ) * polygonCycleSum z g ≤ g.variation ∧ g.variation ≤ polygonChainSum z g :=
  ⟨g.variation_convexPolygon_lower hz, g.variation_convexPolygon_upper hz⟩

/-- Two-sided perimeter variation bounds stated directly on `PlanarBV.ofFinite` for any
`f : Set.range z → ℂ`. -/
theorem variation_ofFinite_convexPolygon_bounds {m : ℕ} {z : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (f : ↥(Set.range z) → ℂ) :
    (1 / 2 : ℝ) * polygonCycleSum z f ≤ (PlanarBV.ofFinite (Set.finite_range z) f).variation ∧
      (PlanarBV.ofFinite (Set.finite_range z) f).variation ≤ polygonChainSum z f := by
  simpa only [PlanarBV.coe_ofFinite] using
    (PlanarBV.ofFinite (Set.finite_range z) f).variation_convexPolygon_bounds hz

private lemma monotone_chain_eq_cycle_half {m : ℕ} (hm : 1 ≤ m) {z : Fin m → ℂ}
    {f : ↥(Set.range z) → ℝ}
    (hmono : ∀ i j : Fin m, i ≤ j → f ⟨z i, Set.mem_range_self i⟩ ≤ f ⟨z j, Set.mem_range_self j⟩) :
    polygonChainSum z (Complex.ofReal ∘ f) =
      f ⟨z ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, Set.mem_range_self _⟩ -
        f ⟨z ⟨0, hm⟩, Set.mem_range_self _⟩ ∧
    (1 / 2 : ℝ) * polygonCycleSum z (Complex.ofReal ∘ f) =
      polygonChainSum z (Complex.ofReal ∘ f) := by
  let a : ℕ → ℝ := fun k ↦ if hk : k < m then f ⟨z ⟨k, hk⟩, Set.mem_range_self _⟩ else 0
  have ha_eq : ∀ {k : ℕ} (hk : k < m), a k = f ⟨z ⟨k, hk⟩, Set.mem_range_self _⟩ := fun hk ↦ by
    dsimp [a]; split_ifs; rfl
  have hchain : polygonChainSum z (Complex.ofReal ∘ f) =
      ∑ i : Fin (m - 1), (a (i.val + 1) - a i.val) := by
    rw [polygonChainSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi0 : i.val < m := by omega
    have hi1 : i.val + 1 < m := by omega
    have hle := hmono ⟨i.val, hi0⟩ ⟨i.val + 1, hi1⟩ (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
    rw [ha_eq hi0, ha_eq hi1]
    simp only [Function.comp_apply, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hle)]
  have htel : ∀ n : ℕ, ∑ i : Fin n, (a (i.val + 1) - a i.val) = a n - a 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      change (∑ i : Fin k, (a (i.val + 1) - a i.val)) + (a (k + 1) - a k) = a (k + 1) - a 0
      rw [ih]; ring
  have hchain_eq : polygonChainSum z (Complex.ofReal ∘ f) =
      f ⟨z ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, Set.mem_range_self _⟩ -
        f ⟨z ⟨0, hm⟩, Set.mem_range_self _⟩ := by
    rw [hchain, htel (m - 1), ha_eq (Nat.sub_lt hm zero_lt_one), ha_eq hm]
  refine ⟨hchain_eq, ?_⟩
  rw [polygonCycleSum_of_pos hm, hchain_eq]
  have hle_end := hmono ⟨0, hm⟩ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
    (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
  simp only [Function.comp_apply, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hle_end)]
  ring

/-- Monotone real-valued equality remark (Section 2.7): if `f : Set.range z → ℝ` is monotone along
the anticlockwise vertex order of a convex polygon `z`, then the upper and lower bounds coincide
and `ePlanarVar (Complex.ofReal ∘ f) = ENNReal.ofReal (∑ i, (f(z_{i+1}) - f(z_i)))`. -/
theorem ePlanarVar_convexPolygon_eq_of_monotone {m : ℕ} {z : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (f : ↥(Set.range z) → ℝ)
    (hmono : ∀ i j : Fin m, i ≤ j → f ⟨z i, Set.mem_range_self i⟩ ≤ f ⟨z j, Set.mem_range_self j⟩) :
    ePlanarVar (Complex.ofReal ∘ f) =
      ENNReal.ofReal (∑ i : Fin (m - 1),
        (f ⟨z ⟨i.val + 1, by omega⟩, Set.mem_range_self _⟩ -
          f ⟨z ⟨i.val, by omega⟩, Set.mem_range_self _⟩)) := by
  have hm : 1 ≤ m := by have := hz.three_le; omega
  have hsum_eq : polygonChainSum z (Complex.ofReal ∘ f) =
      ∑ i : Fin (m - 1),
        (f ⟨z ⟨i.val + 1, by omega⟩, Set.mem_range_self _⟩ -
          f ⟨z ⟨i.val, by omega⟩, Set.mem_range_self _⟩) := by
    rw [polygonChainSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hle := hmono ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
      (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
    simp only [Function.comp_apply, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hle)]
  rw [← hsum_eq]
  exact le_antisymm (ePlanarVar_convexPolygon_upper hz (Complex.ofReal ∘ f))
    ((monotone_chain_eq_cycle_half hm hmono).2 ▸ ePlanarVar_convexPolygon_lower hz _)

/-- Monotone real-valued equality for `PlanarBV (Set.range z)`. -/
theorem PlanarBV.variation_convexPolygon_eq_of_monotone {m : ℕ} {z : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (f : ↥(Set.range z) → ℝ)
    (hmono : ∀ i j : Fin m, i ≤ j → f ⟨z i, Set.mem_range_self i⟩ ≤ f ⟨z j, Set.mem_range_self j⟩) :
    (PlanarBV.ofFinite (Set.finite_range z) (Complex.ofReal ∘ f)).variation =
      ∑ i : Fin (m - 1),
        (f ⟨z ⟨i.val + 1, by omega⟩, Set.mem_range_self _⟩ -
          f ⟨z ⟨i.val, by omega⟩, Set.mem_range_self _⟩) := by
  rw [PlanarBV.variation_ofFinite, ePlanarVar_convexPolygon_eq_of_monotone hz f hmono,
    ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hmono _ _ (Fin.le_iff_val_le_val.mpr
    (by dsimp; omega)))

/-- Monotone real-valued equality for a real-valued `g : PlanarBV (Set.range z)` (i.e.
`(g x).im = 0` for all `x` and `i ≤ j → (g z_i).re ≤ (g z_j).re`). -/
theorem PlanarBV.variation_convexPolygon_eq_of_im_eq_zero_of_monotone {m : ℕ} {z : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (g : PlanarBV (Set.range z))
    (him : ∀ x : ↥(Set.range z), (g x).im = 0)
    (hmono : ∀ i j : Fin m, i ≤ j →
      (g ⟨z i, Set.mem_range_self i⟩).re ≤ (g ⟨z j, Set.mem_range_self j⟩).re) :
    g.variation = (1 / 2 : ℝ) * polygonCycleSum z g ∧ g.variation = polygonChainSum z g := by
  have hm : 1 ≤ m := by have := hz.three_le; omega
  have hg_eq : (g : ↥(Set.range z) → ℂ) = Complex.ofReal ∘ fun x ↦ (g x).re := by
    ext x; exact (Complex.ext (by simp) (by simp [him x]))
  have hcoinc : (1 / 2 : ℝ) * polygonCycleSum z g = polygonChainSum z g := by
    rw [hg_eq]; exact (monotone_chain_eq_cycle_half hm hmono).2
  have ⟨hlo, hhi⟩ := g.variation_convexPolygon_bounds hz
  exact ⟨le_antisymm (hhi.trans_eq hcoinc.symm) hlo, le_antisymm hhi (hcoinc ▸ hlo)⟩

/-- Monotone real-valued equality stated directly on `PlanarBV.ofFinite` for real-valued
`f : Set.range z → ℂ`. -/
theorem variation_ofFinite_convexPolygon_eq_of_im_eq_zero_of_monotone {m : ℕ} {z : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (f : ↥(Set.range z) → ℂ)
    (him : ∀ x : ↥(Set.range z), (f x).im = 0)
    (hmono : ∀ i j : Fin m, i ≤ j →
      (f ⟨z i, Set.mem_range_self i⟩).re ≤ (f ⟨z j, Set.mem_range_self j⟩).re) :
    (PlanarBV.ofFinite (Set.finite_range z) f).variation = (1 / 2 : ℝ) * polygonCycleSum z f ∧
      (PlanarBV.ofFinite (Set.finite_range z) f).variation = polygonChainSum z f := by
  simpa only [PlanarBV.coe_ofFinite] using
    (PlanarBV.ofFinite (Set.finite_range z) f).variation_convexPolygon_eq_of_im_eq_zero_of_monotone
      hz (fun x ↦ by simpa only [PlanarBV.ofFinite_apply] using him x)
      (fun i j hij ↦ by simpa only [PlanarBV.ofFinite_apply] using hmono i j hij)

/-! ### Exact half-perimeter variation on non-collinear triangles (`var-triangles`) -/

private lemma cvar_destutter_ne {σ : Set ℂ} [DecidableEq σ] (f : σ → ℂ) (S : List σ) :
    cvar f (S.destutter (· ≠ ·)) = cvar f S := by
  have hhd : ∀ (c : σ) (L : List σ), ∃ cs, List.destutter' (· ≠ ·) c L = c :: cs := by
    intro c L; induction L generalizing c with
    | nil => exact ⟨[], rfl⟩
    | cons d ds ih =>
      simp only [List.destutter']; split_ifs
      · exact ⟨_, rfl⟩
      · exact ih c
  have hgen : ∀ (a : σ) (rest : List σ),
      cvar f (List.destutter' (· ≠ ·) a rest) = cvar f (a :: rest) := by
    intro a rest; induction rest generalizing a with
    | nil => simp [List.destutter']
    | cons b tail ih =>
      simp only [List.destutter']
      by_cases hab : a ≠ b
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hab h]
        obtain ⟨cs, hcs⟩ := hhd b tail
        rw [hcs, cvar_cons_cons, ← hcs, ih b, cvar_cons_cons]
      · push Not at hab; subst hab
        rw [ite_eq_right_iff.mpr fun h ↦ absurd rfl h, ih a, cvar_cons_cons, sub_self, norm_zero,
          zero_add]
  cases S with
  | nil => simp
  | cons a rest => rw [List.destutter_cons']; exact hgen a rest

private lemma map_val_destutter_ne {σ : Set ℂ} [DecidableEq σ] (S : List σ) :
    (S.destutter (· ≠ ·)).map Subtype.val =
      (by classical exact (S.map Subtype.val).destutter (· ≠ ·)) := by
  classical
  have hgen : ∀ (a : σ) (rest : List σ),
      (List.destutter' (· ≠ ·) a rest).map Subtype.val =
        List.destutter' (· ≠ ·) a.1 (rest.map Subtype.val) := by
    intro a rest; induction rest generalizing a with
    | nil => simp [List.destutter']
    | cons b tail ih =>
      simp only [List.destutter', List.map_cons]
      have hiff : a ≠ b ↔ a.1 ≠ b.1 := Subtype.ext_iff.not
      by_cases hab : a ≠ b
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hab h,
          ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mp hab) h, List.map_cons, ih b]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab,
          ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mpr h) hab, ih a]
  cases S with
  | nil => simp
  | cons a rest => rw [List.map_cons, List.destutter_cons', List.destutter_cons']; exact hgen a rest

private lemma midline_separates_vertex {z₁ z₂ z₃ : ℂ} (hne : orient2d z₁ z₂ z₃ ≠ 0) :
    ∃ ℓ : PlanarLine, ℓ.SOppSide z₁ z₂ ∧ ℓ.SOppSide z₁ z₃ := by
  let m₁₂ : ℂ := (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂
  let m₁₃ : ℂ := (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₃
  have hm_ne : m₁₂ ≠ m₁₃ := fun h ↦ hne <| by
    have h23 : z₂ = z₃ := by
      have h0 : ((1 / 2 : ℝ) : ℂ) * z₁ + ((1 / 2 : ℝ) : ℂ) * z₂ =
          ((1 / 2 : ℝ) : ℂ) * z₁ + ((1 / 2 : ℝ) : ℂ) * z₃ := h
      have hsub : ((1 / 2 : ℝ) : ℂ) * (z₂ - z₃) = 0 := by linear_combination h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (by norm_num))
    rw [h23, orient2d_self_right]
  obtain ⟨_, hopp⟩ := throughPair_mem_and_sOppSide hm_ne
  have hor : orient2d m₁₂ m₁₃ z₁ = (1 / 4 : ℝ) * orient2d z₁ z₂ z₃ ∧
      orient2d m₁₂ m₁₃ z₂ = -(1 / 4 : ℝ) * orient2d z₁ z₂ z₃ ∧
      orient2d m₁₂ m₁₃ z₃ = -(1 / 4 : ℝ) * orient2d z₁ z₂ z₃ := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [m₁₂, m₁₃, orient2d_def, cross2d_def, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring)
  refine ⟨PlanarLine.throughPair hm_ne,
    (hopp z₁ z₂).mpr (by rw [hor.1, hor.2.1]; nlinarith [sq_pos_of_ne_zero hne]),
    (hopp z₁ z₃).mpr (by rw [hor.1, hor.2.2]; nlinarith [sq_pos_of_ne_zero hne])⟩

private lemma triangle_algebraic_bound {c₁₂ c₂₃ c₁₃ f₁₂ f₂₃ f₁₃ M : ℝ}
    (hf12 : 0 ≤ f₁₂) (hf23 : 0 ≤ f₂₃) (hf13 : 0 ≤ f₁₃)
    (htri1 : f₁₂ ≤ f₂₃ + f₁₃) (htri2 : f₂₃ ≤ f₁₂ + f₁₃) (htri3 : f₁₃ ≤ f₁₂ + f₂₃)
    (hM1 : c₁₂ + c₂₃ ≤ M) (hM2 : c₁₂ + c₁₃ ≤ M) (hM3 : c₂₃ + c₁₃ ≤ M) :
    2 * (c₁₂ * f₁₂ + c₂₃ * f₂₃ + c₁₃ * f₁₃) ≤ M * (f₁₂ + f₂₃ + f₁₃) := by
  rcases le_total c₁₂ c₂₃ with h12 | h21 <;> rcases le_total c₁₂ c₁₃ with h13 | h31 <;>
    rcases le_total c₂₃ c₁₃ with h23 | h32 <;> nlinarith

/-- Theorem `var-triangles` in `ℝ≥0∞`: for three non-collinear points `z₁, z₂, z₃ : ℂ` and any
`f : ({z₁, z₂, z₃} : Set ℂ) → ℂ`,
`ePlanarVar f = (1 / 2) * (‖f z₁ - f z₂‖ + ‖f z₂ - f z₃‖ + ‖f z₁ - f z₃‖)`. -/
theorem ePlanarVar_triangle {z₁ z₂ z₃ : ℂ} (hnc : ¬ Collinear ℝ ({z₁, z₂, z₃} : Set ℂ))
    (f : ↥({z₁, z₂, z₃} : Set ℂ) → ℂ) :
    ePlanarVar f = ENNReal.ofReal ((1 / 2 : ℝ) *
      (‖f ⟨z₁, by simp⟩ - f ⟨z₂, by simp⟩‖ +
        ‖f ⟨z₂, by simp⟩ - f ⟨z₃, by simp⟩‖ +
        ‖f ⟨z₁, by simp⟩ - f ⟨z₃, by simp⟩‖)) := by
  classical
  have hne : orient2d z₁ z₂ z₃ ≠ 0 := not_collinear_triple_iff_orient2d_ne_zero.mp hnc
  have hz12 : z₁ ≠ z₂ := fun h ↦ hne (h ▸ orient2d_self_left _ _)
  have hz23 : z₂ ≠ z₃ := fun h ↦ hne (h ▸ orient2d_self_right _ _)
  have hz13 : z₁ ≠ z₃ := fun h ↦ hne (h ▸ orient2d_self_outer _ _)
  set f₁₂ : ℝ := ‖f ⟨z₁, by simp⟩ - f ⟨z₂, by simp⟩‖
  set f₂₃ : ℝ := ‖f ⟨z₂, by simp⟩ - f ⟨z₃, by simp⟩‖
  set f₁₃ : ℝ := ‖f ⟨z₁, by simp⟩ - f ⟨z₃, by simp⟩‖
  apply le_antisymm
  · refine ePlanarVar_le_iff.mpr fun S hS ↦ ?_
    let T : List ↥({z₁, z₂, z₃} : Set ℂ) := S.destutter (· ≠ ·)
    have hT_ne : T ≠ [] := fun h ↦ hS ((List.destutter_eq_nil (R := (· ≠ ·))).mp h)
    have hT_chain : T.IsChain (· ≠ ·) := List.isChain_destutter (R := (· ≠ ·)) S
    have hvf_eq : vf (S.map Subtype.val) = vf (T.map Subtype.val) := by
      have hm := map_val_destutter_ne S
      change T.map Subtype.val = _ at hm
      rw [hm, vf_destutter_ne]
    rw [← cvar_destutter_ne f S, hvf_eq]
    change ENNReal.ofReal (cvar f T / (vf (T.map Subtype.val) : ℝ)) ≤ _
    by_cases hlen2 : 2 ≤ T.length
    · have hmlen : 2 ≤ (T.map Subtype.val).length := by simpa using hlen2
      let n : ℕ := T.length - 1
      let P12 : Fin n → Prop := fun j ↦
        (T[j.val].1 = z₁ ∧ T[j.val + 1].1 = z₂) ∨ (T[j.val].1 = z₂ ∧ T[j.val + 1].1 = z₁)
      let P23 : Fin n → Prop := fun j ↦
        (T[j.val].1 = z₂ ∧ T[j.val + 1].1 = z₃) ∨ (T[j.val].1 = z₃ ∧ T[j.val + 1].1 = z₂)
      let P13 : Fin n → Prop := fun j ↦
        (T[j.val].1 = z₁ ∧ T[j.val + 1].1 = z₃) ∨ (T[j.val].1 = z₃ ∧ T[j.val + 1].1 = z₁)
      let C12 := Finset.univ.filter P12
      let C23 := Finset.univ.filter P23
      let C13 := Finset.univ.filter P13
      have hstep_ne : ∀ j : Fin n, T[j.val].1 ≠ T[j.val + 1].1 := fun j ↦
        Subtype.ext_iff.not.mp (List.isChain_iff_getElem.mp hT_chain j.val (by omega))
      have hdisj12_23 : Disjoint C12 C23 := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [C12, C23, P12, P23, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        rcases hj1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        exacts [hz12 (h1.symm.trans h3), hz13 (h1.symm.trans h3),
          hz13 (h2.symm.trans h4), hz23 (h1.symm.trans h3)]
      have hdisj12_13 : Disjoint C12 C13 := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [C12, C13, P12, P13, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        rcases hj1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        exacts [hz23 (h2.symm.trans h4), hz13 (h1.symm.trans h3),
          hz12 (h1.symm.trans h3).symm, hz23 (h1.symm.trans h3)]
      have hdisj23_13 : Disjoint C23 C13 := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [C23, C13, P23, P13, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        rcases hj1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        exacts [hz12 (h3.symm.trans h1), hz23 (h1.symm.trans h3),
          hz13 (h3.symm.trans h1), hz12 (h4.symm.trans h2)]
      have hcover : C12 ∪ C23 ∪ C13 = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_univ, iff_true, C12, C23, C13, P12, P23, P13,
          Finset.mem_filter, true_and]
        have h0 := T[j.val].2; have h1 := T[j.val + 1].2; have hne_j := hstep_ne j
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1
        rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1
        exacts [absurd (h0.trans h1.symm) hne_j, Or.inl (Or.inl (Or.inl ⟨h0, h1⟩)),
          Or.inr (Or.inl ⟨h0, h1⟩), Or.inl (Or.inl (Or.inr ⟨h0, h1⟩)),
          absurd (h0.trans h1.symm) hne_j, Or.inl (Or.inr (Or.inl ⟨h0, h1⟩)),
          Or.inr (Or.inr ⟨h0, h1⟩), Or.inl (Or.inr (Or.inr ⟨h0, h1⟩)),
          absurd (h0.trans h1.symm) hne_j]
      have hcvar_sum : cvar f T = (C12.card : ℝ) * f₁₂ + (C23.card : ℝ) * f₂₃ +
          (C13.card : ℝ) * f₁₃ := by
        rw [cvar_eq_sum_fin f T (by omega)]
        change ∑ j ∈ (Finset.univ : Finset (Fin n)), ‖f T[j.val + 1] - f T[j.val]‖ = _
        rw [← hcover, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj12_13, hdisj23_13⟩),
          Finset.sum_union hdisj12_23]
        have hpart : ∀ (A : Finset (Fin n)) (a b : ↥({z₁, z₂, z₃} : Set ℂ)),
            (∀ j ∈ A, (T[j.val].1 = a.1 ∧ T[j.val + 1].1 = b.1) ∨
              (T[j.val].1 = b.1 ∧ T[j.val + 1].1 = a.1)) →
            ∑ j ∈ A, ‖f T[j.val + 1] - f T[j.val]‖ = (A.card : ℝ) * ‖f a - f b‖ := by
          intro A a b hA; rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rcases hA j hj with ⟨h0, h1⟩ | ⟨h0, h1⟩
          exacts [by rw [Subtype.ext h0, Subtype.ext h1, norm_sub_rev],
            by rw [Subtype.ext h0, Subtype.ext h1]]
        rw [hpart C12 ⟨z₁, by simp⟩ ⟨z₂, by simp⟩ (fun j hj ↦ (Finset.mem_filter.mp hj).2),
          hpart C23 ⟨z₂, by simp⟩ ⟨z₃, by simp⟩ (fun j hj ↦ (Finset.mem_filter.mp hj).2),
          hpart C13 ⟨z₁, by simp⟩ ⟨z₃, by simp⟩ (fun j hj ↦ (Finset.mem_filter.mp hj).2)]
      have hvf_ge_pair : ∀ (A B : Finset (Fin n)), Disjoint A B →
          (∃ ℓ : PlanarLine, ∀ j ∈ A ∪ B, ℓ.SOppSide T[j.val].1 T[j.val + 1].1) →
          A.card + B.card ≤ vf (T.map Subtype.val) := by
        rintro A B hdisj ⟨ℓ, hℓ⟩
        refine le_trans ?_ (vfLine_le_vf (T.map Subtype.val) ℓ)
        rw [vfLine_eq_card_filter hmlen, ← Finset.card_union_of_disjoint hdisj]
        refine Finset.card_le_card_of_injOn
          (fun j ↦ (⟨j.val, by simp [n]⟩ : Fin ((T.map Subtype.val).length - 1)))
          (fun j hj ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              isCrossingSegment_iff, List.length_map, List.getElem_map]
            exact ⟨by omega, Or.inl (hℓ j hj)⟩)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      have hvf1 : C12.card + C13.card ≤ vf (T.map Subtype.val) := by
        obtain ⟨ℓ, h12, h13⟩ := midline_separates_vertex hne
        refine hvf_ge_pair C12 C13 hdisj12_13 ⟨ℓ, fun j hj ↦ ?_⟩
        simp only [Finset.mem_union, C12, C13, P12, P13, Finset.mem_filter, Finset.mem_univ,
          true_and] at hj
        rcases hj with (⟨h0, h1⟩ | ⟨h0, h1⟩) | (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> rw [h0, h1]
        exacts [h12, h12.symm, h13, h13.symm]
      have hvf2 : C12.card + C23.card ≤ vf (T.map Subtype.val) := by
        have hne2 : orient2d z₂ z₃ z₁ ≠ 0 := by rwa [← orient2d_cyc]
        obtain ⟨ℓ, h23, h21⟩ := midline_separates_vertex hne2
        refine hvf_ge_pair C12 C23 hdisj12_23 ⟨ℓ, fun j hj ↦ ?_⟩
        simp only [Finset.mem_union, C12, C23, P12, P23, Finset.mem_filter, Finset.mem_univ,
          true_and] at hj
        rcases hj with (⟨h0, h1⟩ | ⟨h0, h1⟩) | (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> rw [h0, h1]
        exacts [h21.symm, h21, h23, h23.symm]
      have hvf3 : C23.card + C13.card ≤ vf (T.map Subtype.val) := by
        have hne3 : orient2d z₃ z₁ z₂ ≠ 0 := by
          rw [orient2d_cyc, orient2d_cyc]; rwa [← orient2d_cyc]
        obtain ⟨ℓ, h31, h32⟩ := midline_separates_vertex hne3
        refine hvf_ge_pair C23 C13 hdisj23_13 ⟨ℓ, fun j hj ↦ ?_⟩
        simp only [Finset.mem_union, C23, C13, P23, P13, Finset.mem_filter, Finset.mem_univ,
          true_and] at hj
        rcases hj with (⟨h0, h1⟩ | ⟨h0, h1⟩) | (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> rw [h0, h1]
        exacts [h32.symm, h32, h31.symm, h31]
      have htri1 : f₁₂ ≤ f₂₃ + f₁₃ := by
        dsimp [f₁₂, f₂₃, f₁₃]
        rw [norm_sub_rev (f ⟨z₂, by simp⟩), add_comm]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      have htri2 : f₂₃ ≤ f₁₂ + f₁₃ := by
        dsimp [f₁₂, f₂₃, f₁₃]
        rw [norm_sub_rev (f ⟨z₁, by simp⟩)]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      have htri3 : f₁₃ ≤ f₁₂ + f₂₃ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have halg := triangle_algebraic_bound (c₁₂ := (C12.card : ℝ)) (c₂₃ := (C23.card : ℝ))
        (c₁₃ := (C13.card : ℝ)) (M := (vf (T.map Subtype.val) : ℝ))
        (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) htri1 htri2 htri3
        (by exact_mod_cast hvf2) (by exact_mod_cast hvf1) (by exact_mod_cast hvf3)
      have hvf_pos : (0 : ℝ) < (vf (T.map Subtype.val) : ℝ) :=
        Nat.cast_pos.mpr (vf_pos_of_ne_nil (by simpa using hT_ne))
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hcvar_sum, div_le_iff₀ hvf_pos]; linarith
    · have hcvar0 : cvar f T = 0 := by
        rcases T with _ | ⟨x, _ | ⟨y, rest⟩⟩
        exacts [by simp, by simp, by simp at hlen2]
      rw [hcvar0, zero_div, ENNReal.ofReal_zero]; exact bot_le
  · rcases isAnticlockwiseConvexPolygon_triangle_or_swap hnc with htri | htri
    · have hrange : Set.range ![z₁, z₂, z₃] = ({z₁, z₂, z₃} : Set ℂ) := by
        ext w; simp only [Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
          Matrix.cons_val_zero, Matrix.cons_val_succ, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      let f' : ↥(Set.range ![z₁, z₂, z₃]) → ℂ := fun x ↦ f ⟨x.1, hrange.le x.2⟩
      have hcyc : polygonCycleSum ![z₁, z₂, z₃] f' = f₁₂ + f₂₃ + f₁₃ := by
        rw [polygonCycleSum_of_pos (by decide), polygonChainSum_def, Fin.sum_univ_two]
        dsimp [f', f₁₂, f₂₃, f₁₃]
        rw [norm_sub_rev (f ⟨z₂, by simp⟩), norm_sub_rev (f ⟨z₃, by simp⟩),
          norm_sub_rev (f ⟨z₃, by simp⟩)]
      exact (hcyc ▸ ePlanarVar_convexPolygon_lower htri f').trans
        (ePlanarVar_restrict_le hrange.le f)
    · have hrange : Set.range ![z₁, z₃, z₂] = ({z₁, z₂, z₃} : Set ℂ) := by
        ext w; simp only [Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
          Matrix.cons_val_zero, Matrix.cons_val_succ, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      let f' : ↥(Set.range ![z₁, z₃, z₂]) → ℂ := fun x ↦ f ⟨x.1, hrange.le x.2⟩
      have hcyc : polygonCycleSum ![z₁, z₃, z₂] f' = f₁₂ + f₂₃ + f₁₃ := by
        rw [polygonCycleSum_of_pos (by decide), polygonChainSum_def, Fin.sum_univ_two]
        dsimp [f', f₁₂, f₂₃, f₁₃]
        rw [norm_sub_rev (f ⟨z₃, by simp⟩), norm_sub_rev (f ⟨z₂, by simp⟩),
          norm_sub_rev (f ⟨z₂, by simp⟩)]; ring
      exact (hcyc ▸ ePlanarVar_convexPolygon_lower htri f').trans
        (ePlanarVar_restrict_le hrange.le f)

/-- Theorem `var-triangles` for `PlanarBV ({z₁, z₂, z₃} : Set ℂ)`. -/
theorem PlanarBV.variation_triangle {z₁ z₂ z₃ : ℂ} (hnc : ¬ Collinear ℝ ({z₁, z₂, z₃} : Set ℂ))
    (g : PlanarBV ({z₁, z₂, z₃} : Set ℂ)) :
    g.variation = (1 / 2 : ℝ) *
      (‖g ⟨z₁, by simp⟩ - g ⟨z₂, by simp⟩‖ +
        ‖g ⟨z₂, by simp⟩ - g ⟨z₃, by simp⟩‖ +
        ‖g ⟨z₁, by simp⟩ - g ⟨z₃, by simp⟩‖) := by
  rw [PlanarBV.variation_def, ePlanarVar_triangle hnc (g : ↥({z₁, z₂, z₃} : Set ℂ) → ℂ),
    ENNReal.toReal_ofReal (by positivity)]

/-- Theorem `var-triangles` stated directly on `PlanarBV.ofFinite` for any
`f : ({z₁, z₂, z₃} : Set ℂ) → ℂ`. -/
theorem variation_ofFinite_triangle {z₁ z₂ z₃ : ℂ} (hnc : ¬ Collinear ℝ ({z₁, z₂, z₃} : Set ℂ))
    (f : ↥({z₁, z₂, z₃} : Set ℂ) → ℂ) :
    (PlanarBV.ofFinite (Set.toFinite ({z₁, z₂, z₃} : Set ℂ)) f).variation =
      (1 / 2 : ℝ) *
        (‖f ⟨z₁, by simp⟩ - f ⟨z₂, by simp⟩‖ +
          ‖f ⟨z₂, by simp⟩ - f ⟨z₃, by simp⟩‖ +
          ‖f ⟨z₁, by simp⟩ - f ⟨z₃, by simp⟩‖) := by
  simpa only [PlanarBV.ofFinite_apply] using
    (PlanarBV.ofFinite (Set.toFinite ({z₁, z₂, z₃} : Set ℂ)) f).variation_triangle hnc

/-! ### Collinear sharpness counterexample to `var-triangles` -/

/-- Three collinear points `{0, 1, 2}` on the real axis in `ℂ`. -/
def collinearTripleSet : Set ℂ := {0, 1, 2}

theorem collinearTripleSet_def : collinearTripleSet = ({0, 1, 2} : Set ℂ) := by rfl

theorem finite_collinearTripleSet : collinearTripleSet.Finite := by
  rw [collinearTripleSet_def]; exact Set.toFinite _

theorem collinear_collinearTripleSet : Collinear ℝ collinearTripleSet := by
  rw [collinearTripleSet_def, collinear_iff_of_mem (show (0 : ℂ) ∈ ({0, 1, 2} : Set ℂ) by simp)]
  refine ⟨1, fun p hp ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hp with rfl | hp'
  · exact ⟨0, by simp⟩
  · rcases Set.mem_insert_iff.mp hp' with rfl | hp''
    · exact ⟨1, by simp⟩
    · rw [Set.mem_singleton_iff.mp hp'']; exact ⟨2, by norm_num⟩

/-- Function on `collinearTripleSet = {0, 1, 2}` taking values `0 ↦ 0`, `1 ↦ 2`, `2 ↦ 1`, whose
planar variation is `3`, strictly exceeding the triangle half-perimeter formula `2`. -/
def collinearTripleFun : collinearTripleSet → ℂ :=
  fun z ↦ if z.1 = 0 then 0 else if z.1 = 1 then 2 else 1

theorem collinearTripleFun_def :
    collinearTripleFun =
      fun z : collinearTripleSet ↦ if z.1 = 0 then 0 else if z.1 = 1 then 2 else 1 := by rfl

@[simp, grind =] theorem collinearTripleFun_zero :
    collinearTripleFun ⟨0, by simp [collinearTripleSet_def]⟩ = 0 := by
  rw [collinearTripleFun_def]; simp

@[simp, grind =] theorem collinearTripleFun_one :
    collinearTripleFun ⟨1, by simp [collinearTripleSet_def]⟩ = 2 := by
  rw [collinearTripleFun_def]; simp

@[simp, grind =] theorem collinearTripleFun_two :
    collinearTripleFun ⟨2, by simp [collinearTripleSet_def]⟩ = 1 := by
  rw [collinearTripleFun_def]; simp [show (2 : ℂ) ≠ 0 by norm_num, show (2 : ℂ) ≠ 1 by norm_num]

/-- On `collinearTripleSet = {0, 1, 2}`, `collinearTripleFun` has extended planar variation `3`. -/
theorem ePlanarVar_collinearTripleFun : ePlanarVar collinearTripleFun = ENNReal.ofReal 3 := by
  have hcol : collinearTripleSet = Complex.ofReal '' ({0, 1, 2} : Set ℝ) := by
    ext z; simp [collinearTripleSet_def]
  let g : ℝ → ℂ := fun x ↦ if x = 0 then 0 else if x = 1 then 2 else 1
  have hfun : ∀ z : ↥collinearTripleSet, collinearTripleFun z = g z.1.re := fun z ↦ by
    have hz : z.1 = 0 ∨ z.1 = 1 ∨ z.1 = 2 := by simpa [collinearTripleSet_def] using z.2
    rcases hz with h | h | h <;>
      simp [collinearTripleFun_def, g, h, show (2 : ℂ) ≠ 0 by norm_num,
        show (2 : ℂ) ≠ 1 by norm_num, show (2 : ℝ) ≠ 0 by norm_num, show (2 : ℝ) ≠ 1 by norm_num]
  have heq : ePlanarVar collinearTripleFun =
      ePlanarVar (σ := Complex.ofReal '' ({0, 1, 2} : Set ℝ)) (fun z ↦ g z.1.re) := by
    refine le_antisymm ?_ ?_
    · simpa only [show collinearTripleFun = fun z ↦ g z.1.re from funext hfun] using
        ePlanarVar_restrict_le hcol.le (fun z ↦ g z.1.re)
    · simpa only [show (fun z : ↥(Complex.ofReal '' ({0, 1, 2} : Set ℝ)) ↦ g z.1.re) =
          fun z ↦ collinearTripleFun ⟨z.1, hcol.ge z.2⟩ from
          funext fun z ↦ (hfun ⟨z.1, hcol.ge z.2⟩).symm] using
        ePlanarVar_restrict_le hcol.ge collinearTripleFun
  rw [heq, ePlanarVar_ofReal_image_re_eq_eVariationOn ({0, 1, 2} : Set ℝ) g]
  have hunion : ({0, 1, 2} : Set ℝ) = {0, 1} ∪ {1, 2} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]; tauto
  have hgt : IsGreatest ({0, 1} : Set ℝ) 1 := ⟨by simp, by rintro x (rfl | rfl) <;> norm_num⟩
  have hlt : IsLeast ({1, 2} : Set ℝ) 1 := ⟨by simp, by rintro x (rfl | rfl) <;> norm_num⟩
  rw [hunion, eVariationOn.union g hgt hlt, eVariationOn.pair, eVariationOn.pair]
  simp only [g, edist_dist, dist_eq_norm]; norm_num

/-- `PlanarBV` bundle of `collinearTripleFun` on `collinearTripleSet = {0, 1, 2}`. -/
def collinearTripleNormBV : PlanarBV collinearTripleSet :=
  PlanarBV.ofFinite finite_collinearTripleSet collinearTripleFun

theorem collinearTripleNormBV_def :
    collinearTripleNormBV = PlanarBV.ofFinite finite_collinearTripleSet collinearTripleFun := by rfl

@[simp, grind =] theorem collinearTripleNormBV_apply (z : collinearTripleSet) :
    collinearTripleNormBV z = collinearTripleFun z := by
  rw [collinearTripleNormBV_def, PlanarBV.ofFinite_apply]

/-- The variation of `collinearTripleNormBV` on `{0, 1, 2}` is `3`. -/
theorem variation_collinearTripleNormBV : collinearTripleNormBV.variation = 3 := by
  rw [collinearTripleNormBV_def, PlanarBV.variation_ofFinite, ePlanarVar_collinearTripleFun,
    ENNReal.toReal_ofReal (by norm_num)]

/-- Collinear sharpness remark (Section 2.7): on the collinear triple `{0, 1, 2}`, the variation
of `collinearTripleNormBV` (`3`) does not equal the non-collinear triangle half-perimeter formula
(`2`). -/
theorem variation_collinearTripleNormBV_ne_half_sum :
    collinearTripleNormBV.variation ≠
      (1 / 2 : ℝ) *
        (‖collinearTripleNormBV ⟨0, by simp [collinearTripleSet_def]⟩ -
            collinearTripleNormBV ⟨1, by simp [collinearTripleSet_def]⟩‖ +
          ‖collinearTripleNormBV ⟨1, by simp [collinearTripleSet_def]⟩ -
            collinearTripleNormBV ⟨2, by simp [collinearTripleSet_def]⟩‖ +
          ‖collinearTripleNormBV ⟨0, by simp [collinearTripleSet_def]⟩ -
            collinearTripleNormBV ⟨2, by simp [collinearTripleSet_def]⟩‖) := by
  rw [variation_collinearTripleNormBV]
  simp only [collinearTripleNormBV_apply, collinearTripleFun_zero, collinearTripleFun_one,
    collinearTripleFun_two]
  norm_num

end

end Papers.arxiv_2206_00986
