module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosanna Campagna and Costanza Conti,
   "Reproduction Capabilities of Penalized Hyperbolic-polynomial Splines", arXiv:2202.06678 (v1),
   https://arxiv.org/abs/2202.06678. Original paper copyright (c) 2022 Rosanna Campagna and
   Costanza Conti, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2202_06678.CardinalSpline
public import Papers.arxiv_2202_06678.Defs

import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Uniform Hyperbolic-Polynomial B-Spline Bases, Interval Reproduction, and Difference Kernels

This module bridges the global cardinal and dilated convolution splines on `ℝ` with the finite
`(n + 2)`-element uniform hyperbolic-polynomial B-spline (HB-spline) basis on a compact interval
`[a, b]`:

1. **Unified four-dimensional spline segment space (`expSplineSegSpace`)**: combines
   `expPolySpace4 α` for nonzero frequency `α ≠ 0` with `cubicPolySpace` at `α = 0`, establishing
   uniform dimension `4`, translation and affine-scaling invariance, and interval restriction
   injectivity for all real frequencies `α : ℝ`.
2. **Global submodule reproduction on `ℝ`**: lifts generator reproduction identities to arbitrary
   elements of `expPolySpace4 α`, `expSplineSegSpace α`, and `expPolySpace2 (-α)` (pairing the
   latter with `expDiff2Seq h α c = 0`).
3. **Extended uniform knot partition and finite `(n + 2)` HB-spline basis on `[a, b]`
   (`uniformStep`, `uniformKnot`, `hbShiftSpline`, `hbBasis`)**: defines the uniform grid step
   $h = (b - a) / (n - 1)$, extended knots $\xi_\ell = a + (\ell - 1) h$, and shifted HB-spline
   basis $B^\alpha_j$ ($j \in \{0, \dots, n + 1\}$), proving continuity, nonnegativity, exact open
   and closed supports, piecewise membership in `expSplineSegSpace α` on every knot subinterval,
   and finite-sum localization on `[a, b]`.
4. **Interval reproduction and linear independence on `[a, b]` (`hbReprodCoeffs`)**: proves linear
   independence of `{B^\alpha_0, \dots, B^\alpha_{n+1}}` restricted to `[a, b]` and unique
   reproduction of every function in `expSplineSegSpace α` on `[a, b]`.
5. **Difference operator summation-by-parts, kernel correspondence, and boundary-term
   counterexamples**: establishes bi-infinite and truncated summation-by-parts for `expDiff2Fun`,
   proves the exact correspondence between `expDiff2Fin (uniformStep a b n) α c = 0` and
   reproduction of functions in `expPolySpace2 (-α)` on `[a, b]`, and provides concrete
   counterexamples at `(a, b, n, α) = (0, 1, 2, 1)` to both the truncated boundary-omission claim on
   `[a, b]` and annihilation by the reversed-band matrix `displayedPenaltyMatrix`.

## Main declarations

* `expSplineSegSpace`, `expPolySpace4_le_expSplineSegSpace`, `comp_add_mul_mem_expSplineSegSpace`,
  `comp_div_mem_expSplineSegSpace`, `finrank_expSplineSegSpace`,
  `eq_zero_of_mem_expSplineSegSpace_of_eqOn_Icc`, `finrank_map_funLeft_Icc_expSplineSegSpace`
* `exists_tsum_dilatedHBSpline4_eq_and_expDiff2Seq_eq_zero`,
  `exists_tsum_dilatedHBSpline4_eq_of_mem_expPolySpace4`,
  `exists_tsum_dilatedHBSpline4_eq_of_mem_expSplineSegSpace`,
  `exists_tsum_cardinalHBSpline4_eq_of_mem_expSplineSegSpace`
* `uniformStep`, `uniformKnot`, `strictMono_uniformKnot`, `hbShiftSpline`, `hbBasis`,
  `support_hbBasis`, `tsupport_hbBasis`, `exists_mem_expSplineSegSpace_eq_on_Icc_hbBasis`,
  `exists_mem_expPolySpace4_eq_on_Icc_hbBasis`, `tsum_mul_hbShiftSpline_eq_sum_hbBasis_on_Icc`
* `exists_sum_hbBasis_eq_on_Icc_of_mem_expSplineSegSpace`,
  `exists_sum_hbBasis_eq_on_Icc_of_mem_expPolySpace4`, `eq_zero_of_sum_hbBasis_eq_zero_on_Icc`,
  `linearIndependent_hbBasis_restrict_Icc`, `existsUnique_sum_hbBasis_eq_on_Icc`,
  `hbReprodCoeffs`, `hbReprodCoeffs_spec`, `eq_hbReprodCoeffs_of_sum_eq_on_Icc`
* `expDiff2Fun_hbShiftSpline`, `expDiff2Fun_tsum_hbShiftSpline`,
  `sum_mul_expDiff2Fun_hbBasis_eq_on_Icc`, `expDiff2Fin_eq_zero_of_sum_hbBasis_eq_on_Icc`,
  `hpPenaltyMatrix_mulVec_eq_zero_of_sum_hbBasis_eq_on_Icc`,
  `exists_mem_expPolySpace2_neg_of_expDiff2Fin_eq_zero`,
  `sum_mul_expDiff2Fun_hbBasis_not_eq_zero_on_Icc`,
  `displayedPenaltyMatrix_mulVec_hbReprodCoeffs_ne_zero`

## Source correspondence

* Section 1, Eq. `\eqref{def:E4}` (, lines 128--130, 135, 180):
  `expSplineSegSpace`, `uniformStep`, `uniformKnot`, `hbBasis`.
* Section 2,  (lines 206--237):
  `exists_tsum_dilatedHBSpline4_eq_of_mem_expPolySpace4`,
  `exists_tsum_dilatedHBSpline4_eq_of_mem_expSplineSegSpace`,
  `exists_tsum_dilatedHBSpline4_eq_and_expDiff2Seq_eq_zero`.
* Section 3, , Eq. `\eqref{def:E4gen}`
  (, lines 246--268) and Eq. `\eqref{eqRep2}` (, lines
  264--268, 297--318): `exists_sum_hbBasis_eq_on_Icc_of_mem_expSplineSegSpace`,
  `linearIndependent_hbBasis_restrict_Icc`, `sum_mul_expDiff2Fun_hbBasis_eq_on_Icc`,
  `expDiff2Fin_eq_zero_of_sum_hbBasis_eq_on_Icc`,
  `hpPenaltyMatrix_mulVec_eq_zero_of_sum_hbBasis_eq_on_Icc`.

## Formalization Notes

* Truncated difference identity on `[a, b]` (Section 3, Eq. `\eqref{eqRep2}`, lines 265--267, and
  unnumbered displays on lines 298--310): for $x \in [a, a + 2h) \cap [a, b]$, the shifted points
  $x - h$ and $x - 2h$ leave $[a, b]$, where the truncated sum $\sum_{j=0}^{n+1} \hat{a}_j
  B^\alpha_j$ drops the $k = -1, -2$ translates and no longer equals $f \in \mathbb{E}_{2,-\alpha}$.
  Consequently, while the second equality of `\eqref{eqRep2}` holds on `[a, b]`
  (`sum_mul_expDiff2Fun_hbBasis_eq_on_Icc`), the first equality claiming
  $0 = \sum_{j=0}^{n+1} \hat{a}_j \Delta_2^{h,\alpha} B^\alpha_j(x)$ on `[a, b]` fails whenever
  $f \ne 0$ (`sum_mul_expDiff2Fun_hbBasis_not_eq_zero_on_Icc`), because the boundary terms
  $\hat{a}_0 B^\alpha_0(x) + (\hat{a}_1 - 2 e^{-\alpha h} \hat{a}_0) B^\alpha_1(x)$ do not vanish.
  The target conclusion $(\Delta_2^{h,\alpha} \hat{\mathbf{a}})_j = 0$ for $j = 2, \dots, n + 1$
  nevertheless holds unconditionally via bi-infinite reproduction on `ℝ` and linear independence of
  `hbBasis` on `[a, b]` (`expDiff2Fin_eq_zero_of_sum_hbBasis_eq_on_Icc`).
* Reversed-band penalty matrix on HB-spline reproduction coefficients (Section 1, lines 173--179):
  `displayedPenaltyMatrix_mulVec_hbReprodCoeffs_ne_zero` shows that at
  `(a, b, n, α) = (0, 1, 2, 1)`, the literal displayed band matrix does not annihilate the
  HB-spline reproduction vector of $x \mapsto e^{-x}$, whereas `hpPenaltyMatrix` does.
-/

@[expose] public section

namespace Papers.arxiv_2202_06678

/-! ### 1. Unified Four-Dimensional Spline Segment Space -/

/-- Unified four-dimensional spline segment space on `ℝ`: equal to `cubicPolySpace` when `α = 0`
and to `expPolySpace4 α` when `α ≠ 0`. -/
noncomputable def expSplineSegSpace (α : ℝ) : Submodule ℝ (ℝ → ℝ) :=
  if α = 0 then cubicPolySpace else expPolySpace4 α

theorem expSplineSegSpace_def (α : ℝ) :
    expSplineSegSpace α = if α = 0 then cubicPolySpace else expPolySpace4 α := rfl

/-- At zero frequency, `expSplineSegSpace 0` is `cubicPolySpace`. -/
@[simp]
theorem expSplineSegSpace_zero : expSplineSegSpace 0 = cubicPolySpace := by
  rw [expSplineSegSpace_def, ite_eq_left rfl]

/-- For nonzero frequency `α ≠ 0`, `expSplineSegSpace α` coincides with `expPolySpace4 α`. -/
theorem expSplineSegSpace_of_ne_zero {α : ℝ} (hα : α ≠ 0) :
    expSplineSegSpace α = expPolySpace4 α := by
  rw [expSplineSegSpace_def, ite_eq_right hα]

/-- Frequency sign symmetry of `expSplineSegSpace`. -/
@[simp]
theorem expSplineSegSpace_neg (α : ℝ) : expSplineSegSpace (-α) = expSplineSegSpace α := by
  by_cases hα : α = 0
  · subst hα; simp
  · rw [expSplineSegSpace_of_ne_zero (neg_ne_zero.mpr hα), expSplineSegSpace_of_ne_zero hα,
      expPolySpace4_neg]

/-- For every `α : ℝ`, `expPolySpace4 α` is a submodule of `expSplineSegSpace α`. -/
theorem expPolySpace4_le_expSplineSegSpace (α : ℝ) :
    expPolySpace4 α ≤ expSplineSegSpace α := by
  by_cases hα : α = 0
  · subst hα; rw [expSplineSegSpace_zero]; exact expPolySpace4_zero_le_cubicPolySpace
  · rw [expSplineSegSpace_of_ne_zero hα]

/-- Inclusion `expPolySpace2 α ≤ expSplineSegSpace α` for all `α : ℝ`. -/
theorem expPolySpace2_le_expSplineSegSpace (α : ℝ) :
    expPolySpace2 α ≤ expSplineSegSpace α :=
  (expPolySpace2_le_expPolySpace4 α).trans (expPolySpace4_le_expSplineSegSpace α)

/-- Inclusion `expPolySpace2 (-α) ≤ expSplineSegSpace α` for all `α : ℝ`. -/
theorem expPolySpace2_neg_le_expSplineSegSpace (α : ℝ) :
    expPolySpace2 (-α) ≤ expSplineSegSpace α :=
  (expPolySpace2_neg_le_expPolySpace4 α).trans (expPolySpace4_le_expSplineSegSpace α)

/-- Right-translation invariance of `expSplineSegSpace α`. -/
theorem comp_sub_mem_expSplineSegSpace {α : ℝ} {f : ℝ → ℝ} (hf : f ∈ expSplineSegSpace α)
    (τ : ℝ) : (fun x ↦ f (x - τ)) ∈ expSplineSegSpace α := by
  by_cases hα : α = 0
  · subst hα; rw [expSplineSegSpace_zero] at hf ⊢
    exact comp_sub_mem_cubicPolySpace hf τ
  · rw [expSplineSegSpace_of_ne_zero hα] at hf ⊢
    exact comp_sub_mem_expPolySpace4 hf τ

/-- Left-translation invariance of `expSplineSegSpace α`. -/
theorem comp_add_mem_expSplineSegSpace {α : ℝ} {f : ℝ → ℝ} (hf : f ∈ expSplineSegSpace α)
    (τ : ℝ) : (fun x ↦ f (x + τ)) ∈ expSplineSegSpace α := by
  simpa [sub_neg_eq_add] using comp_sub_mem_expSplineSegSpace hf (-τ)

/-- Affine precomposition scales the frequency of `expSplineSegSpace`: if `f ∈ expSplineSegSpace α`,
then `t ↦ f (a + h * t)` belongs to `expSplineSegSpace (α * h)`. -/
theorem comp_add_mul_mem_expSplineSegSpace {α : ℝ} {f : ℝ → ℝ} (hf : f ∈ expSplineSegSpace α)
    (a h : ℝ) : (fun t ↦ f (a + h * t)) ∈ expSplineSegSpace (α * h) := by
  by_cases hα : α = 0
  · subst hα
    rw [expSplineSegSpace_zero] at hf
    rw [zero_mul, expSplineSegSpace_zero]
    rcases mem_cubicPolySpace_iff.mp hf with ⟨c₀, c₁, c₂, c₃, hfc⟩
    refine mem_cubicPolySpace_iff.mpr ⟨c₀ + c₁ * a + c₂ * a ^ 2 + c₃ * a ^ 3,
      (c₁ + 2 * c₂ * a + 3 * c₃ * a ^ 2) * h, (c₂ + 3 * c₃ * a) * h ^ 2, c₃ * h ^ 3, fun t ↦ ?_⟩
    rw [hfc (a + h * t)]; ring
  · by_cases hh : h = 0
    · subst hh
      rw [mul_zero, expSplineSegSpace_zero]
      exact mem_cubicPolySpace_iff.mpr ⟨f a, 0, 0, 0, fun t ↦ by simp⟩
    · rw [expSplineSegSpace_of_ne_zero hα] at hf
      rw [expSplineSegSpace_of_ne_zero (mul_ne_zero hα hh)]
      rcases mem_expPolySpace4_iff.mp hf with ⟨c₀, c₁, d₀, d₁, hfc⟩
      refine mem_expPolySpace4_iff.mpr
        ⟨(c₀ + c₁ * a) * Real.exp (α * a), c₁ * h * Real.exp (α * a),
          (d₀ + d₁ * a) * Real.exp (-α * a), d₁ * h * Real.exp (-α * a), fun t ↦ ?_⟩
      have he1 : Real.exp (α * (a + h * t)) = Real.exp (α * a) * Real.exp ((α * h) * t) := by
        rw [← Real.exp_add]; ring_nf
      have he2 : Real.exp (-α * (a + h * t)) = Real.exp (-α * a) * Real.exp (-(α * h) * t) := by
        rw [← Real.exp_add]; ring_nf
      rw [hfc (a + h * t), he1, he2]; ring

/-- Dilation invariance of `expSplineSegSpace`: for `h ≠ 0` and `f ∈ expSplineSegSpace (α * h)`,
the rescaled function `x ↦ f (x / h)` belongs to `expSplineSegSpace α`. -/
theorem comp_div_mem_expSplineSegSpace {α h : ℝ} (hh : h ≠ 0) {f : ℝ → ℝ}
    (hf : f ∈ expSplineSegSpace (α * h)) : (fun x ↦ f (x / h)) ∈ expSplineSegSpace α := by
  have hmem := comp_add_mul_mem_expSplineSegSpace hf 0 h⁻¹
  rw [mul_assoc, mul_inv_cancel₀ hh, mul_one] at hmem
  simpa only [zero_add, inv_mul_eq_div] using hmem

/-- Finite-dimensionality of `expSplineSegSpace α` over `ℝ` for every `α : ℝ`. -/
instance instFiniteExpSplineSegSpace (α : ℝ) : Module.Finite ℝ (expSplineSegSpace α) := by
  by_cases hα : α = 0
  · subst hα; rw [expSplineSegSpace_zero]; infer_instance
  · rw [expSplineSegSpace_of_ne_zero hα]; infer_instance

/-- Uniform dimension formula `Module.finrank ℝ (expSplineSegSpace α) = 4` for all `α : ℝ`. -/
theorem finrank_expSplineSegSpace (α : ℝ) : Module.finrank ℝ (expSplineSegSpace α) = 4 := by
  by_cases hα : α = 0
  · subst hα; rw [expSplineSegSpace_zero]; exact finrank_cubicPolySpace
  · rw [expSplineSegSpace_of_ne_zero hα]; exact finrank_expPolySpace4_of_ne_zero hα

/-- On any nontrivial closed interval `[a, b]` (`a < b`), a function in `expSplineSegSpace α`
vanishing on `Set.Icc a b` is identically zero on `ℝ`. -/
theorem eq_zero_of_mem_expSplineSegSpace_of_eqOn_Icc {α a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : f ∈ expSplineSegSpace α) (hz : ∀ x ∈ Set.Icc a b, f x = 0) : f = 0 := by
  by_cases hα : α = 0
  · subst hα; rw [expSplineSegSpace_zero] at hf
    exact eq_zero_of_mem_cubicPolySpace_of_eqOn_Icc hab hf hz
  · rw [expSplineSegSpace_of_ne_zero hα] at hf
    exact eq_zero_of_mem_expPolySpace4_of_eqOn_Icc hα hab hf hz

/-- For `a < b` and every `α : ℝ`, the restriction of `expSplineSegSpace α` to `Set.Icc a b` has
dimension `4`. -/
theorem finrank_map_funLeft_Icc_expSplineSegSpace {a b : ℝ} (hab : a < b) (α : ℝ) :
    Module.finrank ℝ
      ((expSplineSegSpace α).map (LinearMap.funLeft ℝ ℝ (Subtype.val : Set.Icc a b → ℝ))) = 4 := by
  by_cases hα : α = 0
  · subst hα; rw [expSplineSegSpace_zero]; exact finrank_map_funLeft_Icc_cubicPolySpace hab
  · rw [expSplineSegSpace_of_ne_zero hα]
    exact finrank_map_funLeft_Icc_expPolySpace4_of_ne_zero hα hab

/-! ### 2. Global Submodule Reproduction on `ℝ` -/

/-- Every function `f ∈ expPolySpace2 (-α)` is reproduced on `ℝ` by integer-step translates of
`dilatedHBSpline4 h (α * h)` (`0 < h`) with a coefficient sequence annihilated by
`expDiff2Seq h α`. -/
theorem exists_tsum_dilatedHBSpline4_eq_and_expDiff2Seq_eq_zero {h α : ℝ} (hh : 0 < h)
    {f : ℝ → ℝ} (hf : f ∈ expPolySpace2 (-α)) :
    ∃ c : ℤ → ℝ, expDiff2Seq h α c = 0 ∧
      ∀ x : ℝ, f x = ∑' k : ℤ, c k * dilatedHBSpline4 h (α * h) (x - h * (k : ℝ)) := by
  rcases mem_expPolySpace2_iff.mp hf with ⟨d₀, d₁, hfd⟩
  let A₀ : ℝ := h / hbConvScale h (-α)
  let B₀ : ℝ := (h ^ 2 * hbConvScale h (-α) - h * hbConvShift h (-α)) / hbConvScale h (-α) ^ 2
  let B₁ : ℝ := h ^ 2 / hbConvScale h (-α)
  let c₀ : ℤ → ℝ := fun k ↦ A₀ * Real.exp (-α * h * (k : ℝ))
  let c₁ : ℤ → ℝ := fun k ↦ (B₀ + B₁ * (k : ℝ)) * Real.exp (-α * h * (k : ℝ))
  let c : ℤ → ℝ := fun k ↦
    ((d₀ * A₀ + d₁ * B₀) + (d₁ * B₁) * (k : ℝ)) * Real.exp (-α * h * (k : ℝ))
  refine ⟨c, expDiff2Seq_eq_zero_iff.mpr ⟨d₀ * A₀ + d₁ * B₀, d₁ * B₁, fun _ ↦ rfl⟩, fun x ↦ ?_⟩
  have hs₀ : Summable (fun k : ℤ ↦ c₀ k * dilatedHBSpline4 h (α * h) (x - h * (k : ℝ))) :=
    summable_mul_dilatedHBSpline4_sub hh (α * h) c₀ x
  have hs₁ : Summable (fun k : ℤ ↦ c₁ k * dilatedHBSpline4 h (α * h) (x - h * (k : ℝ))) :=
    summable_mul_dilatedHBSpline4_sub hh (α * h) c₁ x
  have hcomb : (fun k : ℤ ↦ c k * dilatedHBSpline4 h (α * h) (x - h * (k : ℝ))) =
      fun k : ℤ ↦ d₀ * (c₀ k * dilatedHBSpline4 h (α * h) (x - h * (k : ℝ))) +
        d₁ * (c₁ k * dilatedHBSpline4 h (α * h) (x - h * (k : ℝ))) := by
    ext k; dsimp only [c, c₀, c₁]; ring
  rw [hcomb, (hs₀.mul_left d₀).tsum_add (hs₁.mul_left d₁), tsum_mul_left, tsum_mul_left]
  have ht₀ : (∑' k : ℤ, c₀ k * dilatedHBSpline4 h (α * h) (x - h * (k : ℝ))) =
      Real.exp (-α * x) := tsum_dilatedHBSpline4_exp_neg hh α x
  have ht₁ : (∑' k : ℤ, c₁ k * dilatedHBSpline4 h (α * h) (x - h * (k : ℝ))) =
      x * Real.exp (-α * x) := tsum_dilatedHBSpline4_mul_exp_neg hh α x
  rw [ht₀, ht₁, hfd x]; ring

/-- Every function `f ∈ expPolySpace4 α` is reproduced on `ℝ` by integer-step translates of
`dilatedHBSpline4 h (α * h)` for `0 < h` and any real frequency `α : ℝ`. -/
theorem exists_tsum_dilatedHBSpline4_eq_of_mem_expPolySpace4 {h α : ℝ} (hh : 0 < h)
    {f : ℝ → ℝ} (hf : f ∈ expPolySpace4 α) :
    ∃ c : ℤ → ℝ, ∀ x : ℝ, f x = ∑' k : ℤ, c k * dilatedHBSpline4 h (α * h) (x - h * (k : ℝ)) := by
  rw [expPolySpace4_eq_sup, Submodule.mem_sup] at hf
  rcases hf with ⟨f₁, hf₁, f₂, hf₂, rfl⟩
  have hf₁' : f₁ ∈ expPolySpace2 (-(-α)) := by simpa only [neg_neg] using hf₁
  obtain ⟨c₁, -, hc₁⟩ := exists_tsum_dilatedHBSpline4_eq_and_expDiff2Seq_eq_zero hh hf₁'
  obtain ⟨c₂, -, hc₂⟩ := exists_tsum_dilatedHBSpline4_eq_and_expDiff2Seq_eq_zero hh hf₂
  refine ⟨fun k ↦ c₁ k + c₂ k, fun x ↦ ?_⟩
  have hneg : -α * h = -(α * h) := by ring
  have hc₁x : f₁ x = ∑' k : ℤ, c₁ k * dilatedHBSpline4 h (α * h) (x - h * (k : ℝ)) := by
    simpa only [hneg, dilatedHBSpline4_neg] using hc₁ x
  have hs₁ : Summable (fun k : ℤ ↦ c₁ k * dilatedHBSpline4 h (α * h) (x - h * (k : ℝ))) :=
    summable_mul_dilatedHBSpline4_sub hh (α * h) c₁ x
  have hs₂ : Summable (fun k : ℤ ↦ c₂ k * dilatedHBSpline4 h (α * h) (x - h * (k : ℝ))) :=
    summable_mul_dilatedHBSpline4_sub hh (α * h) c₂ x
  have hadd : (fun k : ℤ ↦ (c₁ k + c₂ k) * dilatedHBSpline4 h (α * h) (x - h * (k : ℝ))) =
      fun k : ℤ ↦ c₁ k * dilatedHBSpline4 h (α * h) (x - h * (k : ℝ)) +
        c₂ k * dilatedHBSpline4 h (α * h) (x - h * (k : ℝ)) := by
    ext k; ring
  rw [Pi.add_apply, hc₁x, hc₂ x, hadd, hs₁.tsum_add hs₂]

/-- Every function `f ∈ expSplineSegSpace α` (covering `cubicPolySpace` at `α = 0` and
`expPolySpace4 α` for `α ≠ 0`) is reproduced on `ℝ` by integer-step translates of
`dilatedHBSpline4 h (α * h)` for `0 < h`. -/
theorem exists_tsum_dilatedHBSpline4_eq_of_mem_expSplineSegSpace {h α : ℝ} (hh : 0 < h)
    {f : ℝ → ℝ} (hf : f ∈ expSplineSegSpace α) :
    ∃ c : ℤ → ℝ, ∀ x : ℝ, f x = ∑' k : ℤ, c k * dilatedHBSpline4 h (α * h) (x - h * (k : ℝ)) := by
  by_cases hα : α = 0
  · subst hα
    rw [expSplineSegSpace_zero, mem_cubicPolySpace_iff] at hf
    rcases hf with ⟨p₀, p₁, p₂, p₃, hfp⟩
    let c : ℤ → ℝ := fun k ↦
      p₀ * cubicReprodCoeff h 0 k + p₁ * cubicReprodCoeff h 1 k +
        p₂ * cubicReprodCoeff h 2 k + p₃ * cubicReprodCoeff h 3 k
    refine ⟨c, fun x ↦ ?_⟩
    rw [zero_mul]
    let g : ℕ → ℤ → ℝ := fun m k ↦ cubicReprodCoeff h m k * dilatedHBSpline4 h 0 (x - h * (k : ℝ))
    have hg : ∀ m : ℕ, Summable (g m) :=
      fun m ↦ summable_mul_dilatedHBSpline4_sub hh 0 (cubicReprodCoeff h m) x
    have hcomb : (fun k : ℤ ↦ c k * dilatedHBSpline4 h 0 (x - h * (k : ℝ))) =
        fun k : ℤ ↦ (p₀ * g 0 k + p₁ * g 1 k) + (p₂ * g 2 k + p₃ * g 3 k) := by
      ext k; dsimp only [c, g]; ring
    rw [hcomb, (((hg 0).mul_left p₀).add ((hg 1).mul_left p₁)).tsum_add
      (((hg 2).mul_left p₂).add ((hg 3).mul_left p₃)),
      ((hg 0).mul_left p₀).tsum_add ((hg 1).mul_left p₁),
      ((hg 2).mul_left p₂).tsum_add ((hg 3).mul_left p₃),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left]
    dsimp only [g]
    rw [tsum_dilatedHBSpline4_zero_pow hh (by norm_num : 0 ≤ 3) x,
      tsum_dilatedHBSpline4_zero_pow hh (by norm_num : 1 ≤ 3) x,
      tsum_dilatedHBSpline4_zero_pow hh (by norm_num : 2 ≤ 3) x,
      tsum_dilatedHBSpline4_zero_pow hh (by norm_num : 3 ≤ 3) x, hfp x]
    ring
  · rw [expSplineSegSpace_of_ne_zero hα] at hf
    exact exists_tsum_dilatedHBSpline4_eq_of_mem_expPolySpace4 hh hf

/-- Cardinal specialization (`h = 1`): every function `f ∈ expSplineSegSpace β` is reproduced on
`ℝ` by integer shifts of `cardinalHBSpline4 β`. -/
theorem exists_tsum_cardinalHBSpline4_eq_of_mem_expSplineSegSpace (β : ℝ) {f : ℝ → ℝ}
    (hf : f ∈ expSplineSegSpace β) :
    ∃ c : ℤ → ℝ, ∀ x : ℝ, f x = ∑' k : ℤ, c k * cardinalHBSpline4 β (x - (k : ℝ)) := by
  obtain ⟨c, hc⟩ := exists_tsum_dilatedHBSpline4_eq_of_mem_expSplineSegSpace zero_lt_one hf
  refine ⟨c, fun x ↦ ?_⟩
  simpa only [mul_one, one_mul, dilatedHBSpline4_def, div_one] using hc x

/-! ### 3. Uniform Extended Knot Partition and Finite `(n + 2)` HB-Spline Basis on `[a, b]` -/

/-- Uniform interior knot spacing $h = (b - a) / (n - 1)$ for a grid of `n` knots on `[a, b]`. -/
noncomputable def uniformStep (a b : ℝ) (n : ℕ) : ℝ :=
  (b - a) / ((n : ℝ) - 1)

theorem uniformStep_def (a b : ℝ) (n : ℕ) :
    uniformStep a b n = (b - a) / ((n : ℝ) - 1) := rfl

/-- For `a < b` and `2 ≤ n`, the uniform step `uniformStep a b n` is strictly positive. -/
theorem uniformStep_pos {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 2 ≤ n) :
    0 < uniformStep a b n := by
  rw [uniformStep_def]
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact div_pos (sub_pos.mpr hab) (by linarith)

/-- For `2 ≤ n`, `a + (n - 1) * uniformStep a b n = b`. -/
theorem add_mul_uniformStep {a b : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    a + ((n : ℝ) - 1) * uniformStep a b n = b := by
  rw [uniformStep_def]
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [mul_div_cancel₀ _ hne]; ring

/-- Extended uniform knot sequence $\xi_\ell = a + (\ell - 1) h$ ($\ell \in \mathbb{Z}$), with
$\xi_1 = a$ and (for $2 \le n$) $\xi_n = b$. -/
noncomputable def uniformKnot (a b : ℝ) (n : ℕ) (ℓ : ℤ) : ℝ :=
  a + ((ℓ : ℝ) - 1) * uniformStep a b n

theorem uniformKnot_def (a b : ℝ) (n : ℕ) (ℓ : ℤ) :
    uniformKnot a b n ℓ = a + ((ℓ : ℝ) - 1) * uniformStep a b n := rfl

@[simp, grind =]
theorem uniformKnot_one (a b : ℝ) (n : ℕ) : uniformKnot a b n 1 = a := by
  simp [uniformKnot_def]

/-- For `2 ≤ n`, the `n`-th knot `uniformKnot a b n n` equals the right endpoint `b`. -/
theorem uniformKnot_natCast {a b : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    uniformKnot a b n (n : ℤ) = b := by
  rw [uniformKnot_def, Int.cast_natCast, add_mul_uniformStep hn]

/-- Left knot extension identity $\xi_\ell = \xi_1 + (\ell - 1) h$. -/
theorem uniformKnot_left_ext (a b : ℝ) (n : ℕ) (ℓ : ℤ) :
    uniformKnot a b n ℓ = uniformKnot a b n 1 + ((ℓ : ℝ) - 1) * uniformStep a b n := by
  rw [uniformKnot_one, uniformKnot_def]

/-- Right knot extension identity $\xi_{n + \ell} = \xi_n + \ell h$. -/
theorem uniformKnot_right_ext (a b : ℝ) (n : ℕ) (ℓ : ℤ) :
    uniformKnot a b n ((n : ℤ) + ℓ) =
      uniformKnot a b n (n : ℤ) + (ℓ : ℝ) * uniformStep a b n := by
  simp only [uniformKnot_def, Int.cast_add, Int.cast_natCast]; ring

/-- For `2 ≤ n`, the shifted right extra knot $\xi_{n + \ell}$ equals $b + \ell h$. -/
theorem uniformKnot_natCast_add {a b : ℝ} {n : ℕ} (hn : 2 ≤ n) (ℓ : ℤ) :
    uniformKnot a b n ((n : ℤ) + ℓ) = b + (ℓ : ℝ) * uniformStep a b n := by
  rw [uniformKnot_right_ext, uniformKnot_natCast hn]

/-- Strict monotonicity of the extended uniform knot sequence for `a < b` and `2 ≤ n`. -/
theorem strictMono_uniformKnot {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 2 ≤ n) :
    StrictMono (uniformKnot a b n) := by
  intro ℓ₁ ℓ₂ hlt
  have hh : 0 < uniformStep a b n := uniformStep_pos hab hn
  have hcast : (ℓ₁ : ℝ) < (ℓ₂ : ℝ) := Int.cast_lt.mpr hlt
  rw [uniformKnot_def, uniformKnot_def]
  nlinarith

/-- Bi-infinite shifted uniform HB-spline family anchored at $\xi_{-2}$:
$k \mapsto B^h_{\boldsymbol{\alpha} h}(\cdot - \xi_{-2} - k h)$. -/
noncomputable def hbShiftSpline (a b : ℝ) (n : ℕ) (α : ℝ) (k : ℤ) (x : ℝ) : ℝ :=
  dilatedHBSpline4 (uniformStep a b n) (α * uniformStep a b n)
    (x - uniformKnot a b n (-2) - (k : ℝ) * uniformStep a b n)

theorem hbShiftSpline_def (a b : ℝ) (n : ℕ) (α : ℝ) (k : ℤ) :
    hbShiftSpline a b n α k = fun x ↦
      dilatedHBSpline4 (uniformStep a b n) (α * uniformStep a b n)
        (x - uniformKnot a b n (-2) - (k : ℝ) * uniformStep a b n) := rfl

@[simp, grind =]
theorem hbShiftSpline_apply (a b : ℝ) (n : ℕ) (α : ℝ) (k : ℤ) (x : ℝ) :
    hbShiftSpline a b n α k x =
      dilatedHBSpline4 (uniformStep a b n) (α * uniformStep a b n)
        (x - uniformKnot a b n (-2) - (k : ℝ) * uniformStep a b n) := rfl

/-- Frequency sign symmetry of `hbShiftSpline`. -/
@[simp]
theorem hbShiftSpline_neg (a b : ℝ) (n : ℕ) (α : ℝ) (k : ℤ) :
    hbShiftSpline a b n (-α) k = hbShiftSpline a b n α k := by
  ext x
  have hneg : -α * uniformStep a b n = -(α * uniformStep a b n) := by ring
  rw [hbShiftSpline_apply, hbShiftSpline_apply, hneg, dilatedHBSpline4_neg]

/-- Cardinal coordinate representation of `hbShiftSpline` for `a < b` and `2 ≤ n`. -/
theorem hbShiftSpline_eq_cardinal {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 2 ≤ n) (α : ℝ)
    (k : ℤ) (x : ℝ) :
    hbShiftSpline a b n α k x =
      cardinalHBSpline4 (α * uniformStep a b n)
        ((x - a) / uniformStep a b n - ((k : ℝ) - 3)) := by
  have hh : uniformStep a b n ≠ 0 := (uniformStep_pos hab hn).ne'
  rw [hbShiftSpline_apply, dilatedHBSpline4_def, uniformKnot_def]
  congr 1
  push_cast
  field_simp [hh]
  ring

/-- Finite `(n + 2)`-element uniform HB-spline basis $\{B^\alpha_0, \dots, B^\alpha_{n+1}\}$
associated with the uniform partition of `[a, b]`. -/
noncomputable def hbBasis (a b : ℝ) (n : ℕ) (α : ℝ) (j : Fin (n + 2)) (x : ℝ) : ℝ :=
  hbShiftSpline a b n α (j : ℤ) x

theorem hbBasis_def (a b : ℝ) (n : ℕ) (α : ℝ) (j : Fin (n + 2)) :
    hbBasis a b n α j = hbShiftSpline a b n α (j : ℤ) := rfl

@[simp, grind =]
theorem hbBasis_apply (a b : ℝ) (n : ℕ) (α : ℝ) (j : Fin (n + 2)) (x : ℝ) :
    hbBasis a b n α j x = hbShiftSpline a b n α (j : ℤ) x := rfl

/-- Frequency sign symmetry of `hbBasis`. -/
@[simp]
theorem hbBasis_neg (a b : ℝ) (n : ℕ) (α : ℝ) (j : Fin (n + 2)) :
    hbBasis a b n (-α) j = hbBasis a b n α j := by
  rw [hbBasis_def, hbBasis_def, hbShiftSpline_neg]

/-- Zeroth basis function $B^\alpha_0(x) = B^h_{\boldsymbol{\alpha} h}(x - \xi_{-2})$. -/
theorem hbBasis_zero_eq (a b : ℝ) (n : ℕ) (α x : ℝ) :
    hbBasis a b n α 0 x =
      dilatedHBSpline4 (uniformStep a b n) (α * uniformStep a b n)
        (x - uniformKnot a b n (-2)) := by
  simp

/-- Shift relation $B^\alpha_j(x) = B^\alpha_0(x - j h)$ for every `j : Fin (n + 2)`. -/
theorem hbBasis_eq_shift_zero (a b : ℝ) (n : ℕ) (α : ℝ) (j : Fin (n + 2)) (x : ℝ) :
    hbBasis a b n α j x = hbBasis a b n α 0 (x - (j : ℝ) * uniformStep a b n) := by
  simp only [hbBasis_apply, hbShiftSpline_apply, Fin.val_zero, CharP.cast_eq_zero, Int.cast_zero,
    zero_mul, sub_zero, Int.cast_natCast]
  congr 1
  ring

/-- Cardinal coordinate representation of `hbBasis` for `a < b` and `2 ≤ n`. -/
theorem hbBasis_eq_cardinal {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 2 ≤ n) (α : ℝ)
    (j : Fin (n + 2)) (x : ℝ) :
    hbBasis a b n α j x =
      cardinalHBSpline4 (α * uniformStep a b n)
        ((x - a) / uniformStep a b n - ((j : ℝ) - 3)) := by
  rw [hbBasis_apply, hbShiftSpline_eq_cardinal hab hn, Int.cast_natCast]

/-- Continuity of each HB-spline basis function `hbBasis a b n α j` on `ℝ`. -/
@[fun_prop]
theorem continuous_hbBasis (a b : ℝ) (n : ℕ) (α : ℝ) (j : Fin (n + 2)) :
    Continuous (hbBasis a b n α j) := by
  by_cases hh : uniformStep a b n = 0
  · have hconst : hbBasis a b n α j = fun _ ↦ cardinalHBSpline4 0 0 := by
      ext x
      rw [hbBasis_apply, hbShiftSpline_apply, dilatedHBSpline4_def, hh, mul_zero, div_zero]
    rw [hconst]
    exact continuous_const
  · have hfun : hbBasis a b n α j = fun x ↦
        dilatedHBSpline4 (uniformStep a b n) (α * uniformStep a b n)
          (x - uniformKnot a b n (-2) - (j : ℝ) * uniformStep a b n) := by
      ext x; simp
    rw [hfun]
    exact (continuous_dilatedHBSpline4 hh _).comp (by fun_prop)

/-- Pointwise nonnegativity of `hbBasis`. -/
theorem hbBasis_nonneg (a b : ℝ) (n : ℕ) (α : ℝ) (j : Fin (n + 2)) (x : ℝ) :
    0 ≤ hbBasis a b n α j x :=
  dilatedHBSpline4_nonneg _ _ _

/-- For `a < b` and `2 ≤ n`, the open support of `hbBasis a b n α j` is the four-subinterval span
$(\xi_{j-2}, \xi_{j+2})$. -/
theorem support_hbBasis {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 2 ≤ n) (α : ℝ)
    (j : Fin (n + 2)) :
    Function.support (hbBasis a b n α j) =
      Set.Ioo (uniformKnot a b n ((j : ℤ) - 2)) (uniformKnot a b n ((j : ℤ) + 2)) := by
  have hh : 0 < uniformStep a b n := uniformStep_pos hab hn
  ext x
  rw [Function.mem_support, hbBasis_apply, hbShiftSpline_apply, ← Function.mem_support,
    support_dilatedHBSpline4 hh, Set.mem_Ioo, Set.mem_Ioo, uniformKnot_def, uniformKnot_def,
    uniformKnot_def]
  push_cast
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- For `a < b` and `2 ≤ n`, the topological support of `hbBasis a b n α j` is
$[\xi_{j-2}, \xi_{j+2}]$. -/
theorem tsupport_hbBasis {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 2 ≤ n) (α : ℝ)
    (j : Fin (n + 2)) :
    tsupport (hbBasis a b n α j) =
      Set.Icc (uniformKnot a b n ((j : ℤ) - 2)) (uniformKnot a b n ((j : ℤ) + 2)) := by
  have hlt : uniformKnot a b n ((j : ℤ) - 2) < uniformKnot a b n ((j : ℤ) + 2) :=
    strictMono_uniformKnot hab hn (by omega)
  rw [tsupport, support_hbBasis hab hn, closure_Ioo hlt.ne]

/-- Piecewise segment structure of `hbBasis`: on every knot subinterval $[\xi_\ell, \xi_{\ell+1}]$
(`a < b`, `2 ≤ n`), `hbBasis a b n α j` agrees with an element of `expSplineSegSpace α`. -/
theorem exists_mem_expSplineSegSpace_eq_on_Icc_hbBasis {a b : ℝ} {n : ℕ}
    (hab : a < b) (hn : 2 ≤ n) (α : ℝ) (j : Fin (n + 2)) (ℓ : ℤ) :
    ∃ g ∈ expSplineSegSpace α,
      ∀ x ∈ Set.Icc (uniformKnot a b n ℓ) (uniformKnot a b n (ℓ + 1)),
        hbBasis a b n α j x = g x := by
  let h : ℝ := uniformStep a b n
  have hh : 0 < h := uniformStep_pos hab hn
  let m : ℤ := ℓ - (j : ℤ) + 2
  have hcard_seg : ∃ P ∈ expSplineSegSpace (α * h),
      ∀ u ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1), cardinalHBSpline4 (α * h) u = P u := by
    by_cases hα : α = 0
    · subst hα
      rw [zero_mul, expSplineSegSpace_zero]
      obtain ⟨p₀, p₁, p₂, p₃, hp⟩ := exists_cardinalHBSpline4_zero_eq_poly_on_Icc_int m
      exact ⟨fun u ↦ p₀ + p₁ * u + p₂ * u ^ 2 + p₃ * u ^ 3,
        mem_cubicPolySpace_iff.mpr ⟨p₀, p₁, p₂, p₃, fun _ ↦ rfl⟩, hp⟩
    · have hβ : α * h ≠ 0 := mul_ne_zero hα hh.ne'
      rw [expSplineSegSpace_of_ne_zero hβ]
      obtain ⟨c₀, c₁, d₀, d₁, hp⟩ := exists_cardinalHBSpline4_eq_on_Icc_int hβ m
      exact ⟨fun u ↦ (c₀ + c₁ * u) * Real.exp ((α * h) * u) +
          (d₀ + d₁ * u) * Real.exp (-(α * h) * u),
        mem_expPolySpace4_iff.mpr ⟨c₀, c₁, d₀, d₁, fun _ ↦ rfl⟩, hp⟩
  rcases hcard_seg with ⟨P, hP_mem, hP_eq⟩
  have hP₁ : (fun y ↦ P (y - ((j : ℝ) - 3))) ∈ expSplineSegSpace (α * h) :=
    comp_sub_mem_expSplineSegSpace hP_mem ((j : ℝ) - 3)
  have hP₂ : (fun z ↦ P (z / h - ((j : ℝ) - 3))) ∈ expSplineSegSpace α :=
    comp_div_mem_expSplineSegSpace hh.ne' hP₁
  refine ⟨fun x ↦ P ((x - a) / h - ((j : ℝ) - 3)),
    comp_sub_mem_expSplineSegSpace hP₂ a, fun x hx ↦ ?_⟩
  rw [hbBasis_eq_cardinal hab hn]
  apply hP_eq
  rw [uniformKnot_def, uniformKnot_def] at hx
  have hlo : (ℓ : ℝ) - 1 ≤ (x - a) / h := (le_div_iff₀ hh).mpr (by dsimp only [h]; linarith [hx.1])
  have hhi : (x - a) / h ≤ (ℓ : ℝ) := (div_le_iff₀ hh).mpr (by
    dsimp only [h]; push_cast at hx; linarith [hx.2])
  refine ⟨?_, ?_⟩ <;> (dsimp only [m]; push_cast; linarith)

/-- For nonzero frequency `α ≠ 0` (`a < b`, `2 ≤ n`), `hbBasis a b n α j` agrees on every knot
subinterval $[\xi_\ell, \xi_{\ell+1}]$ with an element of `expPolySpace4 α`. -/
theorem exists_mem_expPolySpace4_eq_on_Icc_hbBasis {a b : ℝ} {n : ℕ}
    (hab : a < b) (hn : 2 ≤ n) {α : ℝ} (hα : α ≠ 0) (j : Fin (n + 2)) (ℓ : ℤ) :
    ∃ g ∈ expPolySpace4 α,
      ∀ x ∈ Set.Icc (uniformKnot a b n ℓ) (uniformKnot a b n (ℓ + 1)),
        hbBasis a b n α j x = g x := by
  simpa only [expSplineSegSpace_of_ne_zero hα] using
    exists_mem_expSplineSegSpace_eq_on_Icc_hbBasis hab hn α j ℓ

/-- On `[a, b]` (`a < b`, `2 ≤ n`), every negative-index shift `hbShiftSpline a b n α k` (`k < 0`)
vanishes identically. -/
theorem hbShiftSpline_eq_zero_of_lt_zero {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 2 ≤ n)
    (α : ℝ) {k : ℤ} (hk : k < 0) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    hbShiftSpline a b n α k x = 0 := by
  have hh : 0 < uniformStep a b n := uniformStep_pos hab hn
  have hnonneg : 0 ≤ (x - a) / uniformStep a b n := div_nonneg (sub_nonneg.mpr hx.1) hh.le
  have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
  rw [hbShiftSpline_eq_cardinal hab hn]
  exact cardinalHBSpline4_eq_zero_of_four_le (by linarith)

/-- On `[a, b]` (`a < b`, `2 ≤ n`), every shift `hbShiftSpline a b n α k` with `(n : ℤ) + 2 ≤ k`
vanishes identically. -/
theorem hbShiftSpline_eq_zero_of_ge_add_two {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 2 ≤ n)
    (α : ℝ) {k : ℤ} (hk : (n : ℤ) + 2 ≤ k) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    hbShiftSpline a b n α k x = 0 := by
  have hh : 0 < uniformStep a b n := uniformStep_pos hab hn
  have hhi : (x - a) / uniformStep a b n ≤ (n : ℝ) - 1 :=
    (div_le_iff₀ hh).mpr (by linarith [hx.2, add_mul_uniformStep (a := a) (b := b) hn])
  have hk' : (n : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hk
  rw [hbShiftSpline_eq_cardinal hab hn]
  exact cardinalHBSpline4_eq_zero_of_le_zero (by linarith)

/-- Pointwise summability of `k ↦ c k * hbShiftSpline a b n α k x` on `ℝ` (`a < b`, `2 ≤ n`). -/
theorem summable_mul_hbShiftSpline {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 2 ≤ n) (α : ℝ)
    (c : ℤ → ℝ) (x : ℝ) :
    Summable (fun k : ℤ ↦ c k * hbShiftSpline a b n α k x) := by
  have hrew : (fun k : ℤ ↦ c k * hbShiftSpline a b n α k x) =
      fun k : ℤ ↦ c k * dilatedHBSpline4 (uniformStep a b n) (α * uniformStep a b n)
        ((x - uniformKnot a b n (-2)) - uniformStep a b n * (k : ℝ)) := by
    ext k; rw [hbShiftSpline_apply, mul_comm (k : ℝ)]
  rw [hrew]
  exact summable_mul_dilatedHBSpline4_sub (uniformStep_pos hab hn) _ c _

/-- Localization on `[a, b]`: for `a < b`, `2 ≤ n`, any sequence `c : ℤ → ℝ`, and `x ∈ [a, b]`,
the bi-infinite series over `hbShiftSpline` collapses to the finite `(n + 2)`-term sum over
`hbBasis`. -/
theorem tsum_mul_hbShiftSpline_eq_sum_hbBasis_on_Icc {a b : ℝ} {n : ℕ}
    (hab : a < b) (hn : 2 ≤ n) (α : ℝ) (c : ℤ → ℝ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    (∑' k : ℤ, c k * hbShiftSpline a b n α k x) =
      ∑ j : Fin (n + 2), c (j : ℤ) * hbBasis a b n α j x := by
  let emb : Fin (n + 2) ↪ ℤ := ⟨fun j ↦ (j : ℤ), fun i j hij ↦ Fin.ext (Int.ofNat.inj hij)⟩
  rw [tsum_eq_sum (s := Finset.univ.map emb)]
  · rw [Finset.sum_map]
    rfl
  · intro k hk
    rcases lt_or_ge k 0 with hneg | hnonneg
    · rw [hbShiftSpline_eq_zero_of_lt_zero hab hn α hneg hx, mul_zero]
    · have hk_ge : (n : ℤ) + 2 ≤ k := by
        by_contra hlt
        push Not at hlt
        have hnat : k.toNat < n + 2 := by omega
        have hmem : k ∈ Finset.univ.map emb := by
          rw [Finset.mem_map]
          exact ⟨⟨k.toNat, hnat⟩, Finset.mem_univ _, Int.toNat_of_nonneg hnonneg⟩
        exact hk hmem
      rw [hbShiftSpline_eq_zero_of_ge_add_two hab hn α hk_ge hx, mul_zero]

/-! ### 4. Interval Reproduction and Linear Independence of `hbBasis` on `[a, b]` -/

/-- Every function `f ∈ expSplineSegSpace α` is reproduced on `Set.Icc a b` (`a < b`, `2 ≤ n`) by
a linear combination of the `(n + 2)` basis splines `hbBasis a b n α`. -/
theorem exists_sum_hbBasis_eq_on_Icc_of_mem_expSplineSegSpace {a b : ℝ} {n : ℕ}
    (hab : a < b) (hn : 2 ≤ n) (α : ℝ) {f : ℝ → ℝ} (hf : f ∈ expSplineSegSpace α) :
    ∃ c : Fin (n + 2) → ℝ, ∀ x ∈ Set.Icc a b,
      ∑ j : Fin (n + 2), c j * hbBasis a b n α j x = f x := by
  let ξ : ℝ := uniformKnot a b n (-2)
  have hg : (fun y ↦ f (y + ξ)) ∈ expSplineSegSpace α := comp_add_mem_expSplineSegSpace hf ξ
  obtain ⟨d, hd⟩ :=
    exists_tsum_dilatedHBSpline4_eq_of_mem_expSplineSegSpace (uniformStep_pos hab hn) hg
  refine ⟨fun j ↦ d (j : ℤ), fun x hx ↦ ?_⟩
  rw [← tsum_mul_hbShiftSpline_eq_sum_hbBasis_on_Icc hab hn α d hx]
  have hdx := hd (x - ξ)
  rw [sub_add_cancel] at hdx
  rw [hdx]
  congr 1
  ext k
  rw [hbShiftSpline_apply, mul_comm (k : ℝ)]

/-- Every function `f ∈ expPolySpace4 α` is reproduced on `Set.Icc a b` (`a < b`, `2 ≤ n`) by
`hbBasis a b n α`. -/
theorem exists_sum_hbBasis_eq_on_Icc_of_mem_expPolySpace4 {a b : ℝ} {n : ℕ}
    (hab : a < b) (hn : 2 ≤ n) (α : ℝ) {f : ℝ → ℝ} (hf : f ∈ expPolySpace4 α) :
    ∃ c : Fin (n + 2) → ℝ, ∀ x ∈ Set.Icc a b,
      ∑ j : Fin (n + 2), c j * hbBasis a b n α j x = f x :=
  exists_sum_hbBasis_eq_on_Icc_of_mem_expSplineSegSpace hab hn α
    (expPolySpace4_le_expSplineSegSpace α hf)

private lemma linearIndependent_cardinal_four_Icc (β : ℝ) :
    LinearIndependent ℝ
      (fun r : Fin 4 ↦ fun t : Set.Icc (0 : ℝ) 1 ↦ cardinalHBSpline4 β (t.1 - ((r : ℝ) - 3))) := by
  let L : (ℝ → ℝ) →ₗ[ℝ] (Set.Icc (0 : ℝ) 1 → ℝ) := LinearMap.funLeft ℝ ℝ Subtype.val
  let W : Submodule ℝ (Set.Icc (0 : ℝ) 1 → ℝ) := (expSplineSegSpace β).map L
  let v : Fin 4 → Set.Icc (0 : ℝ) 1 → ℝ :=
    fun r t ↦ cardinalHBSpline4 β (t.1 - ((r : ℝ) - 3))
  have hv_eq : ∀ (r : Fin 4) (t : ℝ),
      cardinalHBSpline4 β (t - ((r : ℝ) - 3)) = hbBasis 0 1 2 β r t := by
    intro r t
    have hstep : uniformStep 0 1 2 = 1 := by rw [uniformStep_def]; norm_num
    rw [hbBasis_eq_cardinal zero_lt_one (le_refl 2) β r t, hstep, mul_one, sub_zero, div_one]
  have hspan_le : Submodule.span ℝ (Set.range v) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    obtain ⟨g, hg_mem, hg_eq⟩ :=
      exists_mem_expSplineSegSpace_eq_on_Icc_hbBasis zero_lt_one (le_refl 2) β r 1
    have hknot1 : uniformKnot 0 1 2 1 = 0 := uniformKnot_one 0 1 2
    have hknot2 : uniformKnot 0 1 2 (1 + 1) = 1 := uniformKnot_natCast (a := 0) (b := 1) (le_refl 2)
    refine ⟨g, hg_mem, ?_⟩
    ext t
    exact (hg_eq t.1 (by rw [hknot1, hknot2]; exact t.2)).symm.trans (hv_eq r t.1).symm
  have hW_le : W ≤ Submodule.span ℝ (Set.range v) := by
    rintro _ ⟨f, hf_mem, rfl⟩
    obtain ⟨c, hc⟩ :=
      exists_sum_hbBasis_eq_on_Icc_of_mem_expSplineSegSpace zero_lt_one (le_refl 2) β hf_mem
    have hcomb : L f = ∑ r : Fin 4, c r • v r := by
      ext t
      simp only [L, LinearMap.funLeft_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v,
        hv_eq]
      exact (hc t.1 t.2).symm
    rw [hcomb]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have hspan_eq : Submodule.span ℝ (Set.range v) = W := le_antisymm hspan_le hW_le
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan_eq,
    finrank_map_funLeft_Icc_expSplineSegSpace zero_lt_one β, Fintype.card_fin]

/-- Pointwise linear independence of `hbBasis` on `Set.Icc a b` (`a < b`, `2 ≤ n`): if
`∑ j, c j * hbBasis a b n α j x = 0` for all `x ∈ [a, b]`, then `c = 0`. -/
theorem eq_zero_of_sum_hbBasis_eq_zero_on_Icc {a b : ℝ} {n : ℕ}
    (hab : a < b) (hn : 2 ≤ n) (α : ℝ) {c : Fin (n + 2) → ℝ}
    (hz : ∀ x ∈ Set.Icc a b, ∑ j : Fin (n + 2), c j * hbBasis a b n α j x = 0) :
    c = 0 := by
  let h : ℝ := uniformStep a b n
  have hh : 0 < h := uniformStep_pos hab hn
  let β : ℝ := α * h
  let N : ℕ := n - 1
  have hN_cast : (N : ℝ) = (n : ℝ) - 1 := by
    dsimp only [N]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have ht_zero : ∀ t ∈ Set.Icc (0 : ℝ) (N : ℝ),
      ∑ j : Fin (n + 2), c j * cardinalHBSpline4 β (t - ((j : ℝ) - 3)) = 0 := by
    intro t ht
    let x : ℝ := a + t * h
    have hx : x ∈ Set.Icc a b := by
      refine ⟨by dsimp only [x]; nlinarith [ht.1, hh], ?_⟩
      have hmul : t * h ≤ ((n : ℝ) - 1) * h := by
        rw [← hN_cast]; exact mul_le_mul_of_nonneg_right ht.2 hh.le
      dsimp only [x]
      linarith [hmul, add_mul_uniformStep (a := a) (b := b) hn]
    have hcoord : (x - a) / uniformStep a b n = t := by
      dsimp only [x, h]
      exact (add_sub_cancel_left a (t * uniformStep a b n)).symm ▸
        mul_div_cancel_right₀ t (uniformStep_pos hab hn).ne'
    have hzx := hz x hx
    dsimp only [β, h]
    simpa only [hbBasis_eq_cardinal hab hn, hcoord] using hzx
  have hbase : ∀ r : Fin 4, c (Fin.castLE (by omega : 4 ≤ n + 2) r) = 0 := by
    let emb4 : Fin 4 ↪ Fin (n + 2) := Fin.castLEEmb (by omega : 4 ≤ n + 2)
    have hli := Fintype.linearIndependent_iff.mp (linearIndependent_cardinal_four_Icc β)
    apply hli
    ext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have htN : t.1 ∈ Set.Icc (0 : ℝ) (N : ℝ) :=
      ⟨t.2.1, t.2.2.trans (by exact_mod_cast (by omega : 1 ≤ N))⟩
    refine Eq.trans ?_ (ht_zero t.1 htN)
    change (Finset.univ.map emb4).sum
        (fun j ↦ c j * cardinalHBSpline4 β (t.1 - ((j : ℝ) - 3))) = _
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
    have hj4 : 4 ≤ j.1 := by
      by_contra hlt
      push Not at hlt
      exact hj_not (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, rfl⟩)
    have hj_cast : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj4
    rw [cardinalHBSpline4_eq_zero_of_le_zero (by linarith [t.2.2, hj_cast]), mul_zero]
  have hrec : ∀ k : ℕ, (hk : k < n + 2) → c ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      by_cases hk4 : k < 4
      · exact hbase ⟨k, hk4⟩
      · push Not at hk4
        let m : ℕ := k - 3
        let t : ℝ := (m : ℝ) + 1 / 2
        have hm1 : m + 1 ≤ N := by omega
        have ht_mem : t ∈ Set.Icc (0 : ℝ) (N : ℝ) := by
          have hmN : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hm1
          exact ⟨by dsimp only [t]; positivity, by dsimp only [t]; linarith⟩
        have hsum := ht_zero t ht_mem
        rw [Finset.sum_eq_single ⟨k, hk⟩] at hsum
        · have harg : t - (((⟨k, hk⟩ : Fin (n + 2)) : ℝ) - 3) = 1 / 2 := by
            have hkm : (k : ℝ) = (m : ℝ) + 3 := by exact_mod_cast (by omega : k = m + 3)
            dsimp only [t]; rw [hkm]; ring
          rw [harg] at hsum
          have hpos : 0 < cardinalHBSpline4 β (1 / 2) :=
            (cardinalHBSpline4_pos_iff β (1 / 2)).mpr (by norm_num)
          exact (mul_eq_zero.mp hsum).resolve_right hpos.ne'
        · intro j _ hj_ne
          have hval_ne : j.1 ≠ k := fun heq ↦ hj_ne (Fin.ext heq)
          rcases lt_or_gt_of_ne hval_ne with hlt | hgt
          · rw [ih j.1 hlt j.2, zero_mul]
          · have hjm : (m : ℝ) + 4 ≤ (j : ℝ) := by exact_mod_cast (by omega : m + 4 ≤ j.1)
            have hle : t - ((j : ℝ) - 3) ≤ 0 := by dsimp only [t]; linarith
            rw [cardinalHBSpline4_eq_zero_of_le_zero hle, mul_zero]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
  ext j
  exact hrec j.1 j.2

/-- Linear independence over `ℝ` of the restricted HB-spline basis functions
`j ↦ (x : Set.Icc a b) ↦ hbBasis a b n α j x.1` (`a < b`, `2 ≤ n`). -/
theorem linearIndependent_hbBasis_restrict_Icc {a b : ℝ} {n : ℕ}
    (hab : a < b) (hn : 2 ≤ n) (α : ℝ) :
    LinearIndependent ℝ
      (fun j : Fin (n + 2) ↦ fun x : Set.Icc a b ↦ hbBasis a b n α j x.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hz : ∀ x ∈ Set.Icc a b, ∑ j : Fin (n + 2), c j * hbBasis a b n α j x = 0 := fun x hx ↦ by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      congr_fun hc ⟨x, hx⟩
  exact congr_fun (eq_zero_of_sum_hbBasis_eq_zero_on_Icc hab hn α hz)

/-- Unique reproduction of every `f ∈ expSplineSegSpace α` on `Set.Icc a b` (`a < b`, `2 ≤ n`) by
`hbBasis a b n α`. -/
theorem existsUnique_sum_hbBasis_eq_on_Icc {a b : ℝ} {n : ℕ}
    (hab : a < b) (hn : 2 ≤ n) (α : ℝ) {f : ℝ → ℝ} (hf : f ∈ expSplineSegSpace α) :
    ∃! c : Fin (n + 2) → ℝ, ∀ x ∈ Set.Icc a b,
      ∑ j : Fin (n + 2), c j * hbBasis a b n α j x = f x := by
  obtain ⟨c, hc⟩ := exists_sum_hbBasis_eq_on_Icc_of_mem_expSplineSegSpace hab hn α hf
  refine ⟨c, hc, fun c' hc' ↦ ?_⟩
  have hdiff : ∀ x ∈ Set.Icc a b, ∑ j : Fin (n + 2), (c' - c) j * hbBasis a b n α j x = 0 := by
    intro x hx
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hc' x hx, hc x hx, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_sum_hbBasis_eq_zero_on_Icc hab hn α hdiff)

/-- Canonical HB-spline reproduction coefficient vector on `[a, b]` for `f ∈ expSplineSegSpace α`
(returning `0` outside the valid domain `a < b ∧ 2 ≤ n ∧ f ∈ expSplineSegSpace α`). -/
noncomputable def hbReprodCoeffs (a b : ℝ) (n : ℕ) (α : ℝ) (f : ℝ → ℝ) : Fin (n + 2) → ℝ := by
  classical
  exact if h : a < b ∧ 2 ≤ n ∧ f ∈ expSplineSegSpace α then
    (exists_sum_hbBasis_eq_on_Icc_of_mem_expSplineSegSpace h.1 h.2.1 α h.2.2).choose
  else 0

theorem hbReprodCoeffs_def (a b : ℝ) (n : ℕ) (α : ℝ) (f : ℝ → ℝ) :
    hbReprodCoeffs a b n α f = by
      classical
      exact if h : a < b ∧ 2 ≤ n ∧ f ∈ expSplineSegSpace α then
        (exists_sum_hbBasis_eq_on_Icc_of_mem_expSplineSegSpace h.1 h.2.1 α h.2.2).choose
      else 0 := rfl

/-- Specification of `hbReprodCoeffs`: for `a < b`, `2 ≤ n`, and `f ∈ expSplineSegSpace α`,
`hbReprodCoeffs a b n α f` reproduces `f` everywhere on `Set.Icc a b`. -/
theorem hbReprodCoeffs_spec {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 2 ≤ n) (α : ℝ)
    {f : ℝ → ℝ} (hf : f ∈ expSplineSegSpace α) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    ∑ j : Fin (n + 2), hbReprodCoeffs a b n α f j * hbBasis a b n α j x = f x := by
  classical
  have hcond : a < b ∧ 2 ≤ n ∧ f ∈ expSplineSegSpace α := ⟨hab, hn, hf⟩
  rw [hbReprodCoeffs_def, dite_eq_left hcond]
  exact (exists_sum_hbBasis_eq_on_Icc_of_mem_expSplineSegSpace hab hn α hf).choose_spec x hx

/-- Uniqueness characterization of `hbReprodCoeffs`: any coefficient vector reproducing
`f ∈ expSplineSegSpace α` on `Set.Icc a b` (`a < b`, `2 ≤ n`) equals `hbReprodCoeffs a b n α f`. -/
theorem eq_hbReprodCoeffs_of_sum_eq_on_Icc {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 2 ≤ n)
    (α : ℝ) {f : ℝ → ℝ} (hf : f ∈ expSplineSegSpace α) {c : Fin (n + 2) → ℝ}
    (hc : ∀ x ∈ Set.Icc a b, ∑ j : Fin (n + 2), c j * hbBasis a b n α j x = f x) :
    c = hbReprodCoeffs a b n α f :=
  (existsUnique_sum_hbBasis_eq_on_Icc hab hn α hf).unique hc (hbReprodCoeffs_spec hab hn α hf)

/-! ### 5. Difference Operator Identities, Kernel Correspondence, and Counterexamples -/

/-- Action of `expDiff2Fun (uniformStep a b n) α` on a single shifted HB-spline
`hbShiftSpline a b n α k`. -/
theorem expDiff2Fun_hbShiftSpline (a b : ℝ) (n : ℕ) (α : ℝ) (k : ℤ) (x : ℝ) :
    expDiff2Fun (uniformStep a b n) α (hbShiftSpline a b n α k) x =
      hbShiftSpline a b n α k x -
        2 * Real.exp (-α * uniformStep a b n) * hbShiftSpline a b n α (k + 1) x +
        Real.exp (-2 * α * uniformStep a b n) * hbShiftSpline a b n α (k + 2) x := by
  rw [expDiff2Fun_apply]
  have hs1 : hbShiftSpline a b n α k (x - uniformStep a b n) =
      hbShiftSpline a b n α (k + 1) x := by
    simp only [hbShiftSpline_apply, Int.cast_add, Int.cast_one]
    congr 1; ring
  have hs2 : hbShiftSpline a b n α k (x - 2 * uniformStep a b n) =
      hbShiftSpline a b n α (k + 2) x := by
    simp only [hbShiftSpline_apply, Int.cast_add, Int.cast_ofNat]
    congr 1; ring
  rw [hs1, hs2]

/-- Bi-infinite summation-by-parts on `ℝ`: for `a < b` and `2 ≤ n`, applying `expDiff2Fun` to a
bi-infinite `hbShiftSpline` expansion shifts the difference operator `expDiff2Seq` onto the
coefficient sequence. -/
theorem expDiff2Fun_tsum_hbShiftSpline {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 2 ≤ n)
    (α : ℝ) (c : ℤ → ℝ) (x : ℝ) :
    expDiff2Fun (uniformStep a b n) α (fun t ↦ ∑' k : ℤ, c k * hbShiftSpline a b n α k t) x =
      ∑' k : ℤ, expDiff2Seq (uniformStep a b n) α c k * hbShiftSpline a b n α k x := by
  let h : ℝ := uniformStep a b n
  let B : ℤ → ℝ → ℝ := hbShiftSpline a b n α
  have hs0 : Summable (fun k : ℤ ↦ c k * B k x) := summable_mul_hbShiftSpline hab hn α c x
  have hs1 : Summable (fun k : ℤ ↦ c (k - 1) * B k x) :=
    summable_mul_hbShiftSpline hab hn α (fun k ↦ c (k - 1)) x
  have hs2 : Summable (fun k : ℤ ↦ c (k - 2) * B k x) :=
    summable_mul_hbShiftSpline hab hn α (fun k ↦ c (k - 2)) x
  have hshift1 : (∑' k : ℤ, c k * B k (x - h)) = ∑' k : ℤ, c (k - 1) * B k x := by
    have hstep : (fun k : ℤ ↦ c k * B k (x - h)) = fun k : ℤ ↦ c k * B (k + 1) x := by
      ext k; simp only [B, h, hbShiftSpline_apply, Int.cast_add, Int.cast_one]; congr 2; ring
    rw [hstep, ← (Equiv.subRight (1 : ℤ)).tsum_eq]
    congr 1; ext k; simp [Equiv.subRight_apply]
  have hshift2 : (∑' k : ℤ, c k * B k (x - 2 * h)) = ∑' k : ℤ, c (k - 2) * B k x := by
    have hstep : (fun k : ℤ ↦ c k * B k (x - 2 * h)) = fun k : ℤ ↦ c k * B (k + 2) x := by
      ext k; simp only [B, h, hbShiftSpline_apply, Int.cast_add, Int.cast_ofNat]; congr 2; ring
    rw [hstep, ← (Equiv.subRight (2 : ℤ)).tsum_eq]
    congr 1; ext k; simp [Equiv.subRight_apply]
  rw [expDiff2Fun_apply]
  dsimp only [h, B] at hshift1 hshift2 hs0 hs1 hs2
  rw [hshift1, hshift2, ← tsum_mul_left, ← tsum_mul_left,
    ← hs0.tsum_sub (hs1.mul_left (2 * Real.exp (-α * uniformStep a b n))),
    ← (hs0.sub (hs1.mul_left (2 * Real.exp (-α * uniformStep a b n)))).tsum_add
      (hs2.mul_left (Real.exp (-2 * α * uniformStep a b n)))]
  congr 1
  ext k
  rw [expDiff2Seq_apply]; ring

/-- Truncated summation-by-parts on `Set.Icc a b` (`a < b`, `2 ≤ n`): decomposes
`∑ j, c j * expDiff2Fun h α (hbBasis a b n α j) x` into the interior finite-difference sum plus
the two left-boundary terms at `j = 0` and `j = 1`. -/
theorem sum_mul_expDiff2Fun_hbBasis_eq_on_Icc {a b : ℝ} {n : ℕ}
    (hab : a < b) (hn : 2 ≤ n) (α : ℝ) (c : Fin (n + 2) → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    ∑ j : Fin (n + 2), c j * expDiff2Fun (uniformStep a b n) α (hbBasis a b n α j) x =
      (∑ r : Fin n,
          expDiff2Fin (uniformStep a b n) α c r * hbBasis a b n α r.succ.succ x) +
        c 0 * hbBasis a b n α 0 x +
        (c 1 - 2 * Real.exp (-α * uniformStep a b n) * c 0) * hbBasis a b n α 1 x := by
  let emb : Fin (n + 2) ↪ ℤ := ⟨fun j ↦ (j : ℤ), fun i j hij ↦ Fin.ext (Int.ofNat.inj hij)⟩
  let cExt : ℤ → ℝ := fun k ↦
    if hk : 0 ≤ k ∧ k < (n : ℤ) + 2 then c ⟨k.toNat, by omega⟩ else 0
  have hcExt_nat : ∀ j : Fin (n + 2), cExt (j : ℤ) = c j := by
    intro j
    have hcond : 0 ≤ (j : ℤ) ∧ (j : ℤ) < (n : ℤ) + 2 := ⟨Int.natCast_nonneg j.1, by omega⟩
    dsimp only [cExt]
    rw [dite_eq_left hcond]
    simp only [Int.toNat_natCast, Fin.eta]
  have hcExt_neg : ∀ {k : ℤ}, k < 0 → cExt k = 0 := fun hk ↦ by
    dsimp only [cExt]
    exact dite_eq_right (fun h ↦ hk.not_ge h.1)
  have htsum_eq : ∀ t : ℝ,
      (∑' k : ℤ, cExt k * hbShiftSpline a b n α k t) =
        ∑ j : Fin (n + 2), c j * hbBasis a b n α j t := by
    intro t
    rw [tsum_eq_sum (s := Finset.univ.map emb)]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change cExt (j : ℤ) * hbShiftSpline a b n α (j : ℤ) t = c j * hbBasis a b n α j t
      rw [hcExt_nat j, hbBasis_apply]
    · intro k hk
      have hc0 : cExt k = 0 := by
        by_contra hne
        have hcond : 0 ≤ k ∧ k < (n : ℤ) + 2 := by
          by_contra hnot
          exact hne (by dsimp only [cExt]; exact dite_eq_right hnot)
        exact hk (Finset.mem_map.mpr
          ⟨⟨k.toNat, by omega⟩, Finset.mem_univ _, Int.toNat_of_nonneg hcond.1⟩)
      rw [hc0, zero_mul]
  have hlhs : ∑ j : Fin (n + 2), c j * expDiff2Fun (uniformStep a b n) α (hbBasis a b n α j) x =
      expDiff2Fun (uniformStep a b n) α
        (fun t ↦ ∑' k : ℤ, cExt k * hbShiftSpline a b n α k t) x := by
    have hfun : (fun t ↦ ∑' k : ℤ, cExt k * hbShiftSpline a b n α k t) =
        ∑ j : Fin (n + 2), c j • hbBasis a b n α j := by
      ext t; simp only [htsum_eq t, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun, expDiff2Fun_sum]
    simp only [Finset.sum_apply, expDiff2Fun_smul, Pi.smul_apply, smul_eq_mul]
  rw [hlhs, expDiff2Fun_tsum_hbShiftSpline hab hn α cExt x,
    tsum_mul_hbShiftSpline_eq_sum_hbBasis_on_Icc hab hn α (expDiff2Seq (uniformStep a b n) α cExt)
      hx,
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hj0 : expDiff2Seq (uniformStep a b n) α cExt ((0 : Fin (n + 2)) : ℤ) = c 0 := by
    have hc0 : cExt 0 = c 0 := by simpa only [Fin.val_zero, CharP.cast_eq_zero] using hcExt_nat 0
    simp only [Fin.val_zero, CharP.cast_eq_zero, expDiff2Seq_apply, zero_sub,
      hc0, hcExt_neg (by omega : (-1 : ℤ) < 0), hcExt_neg (by omega : (-2 : ℤ) < 0),
      mul_zero, sub_zero, add_zero]
  have h1_eq : (Fin.succ (0 : Fin (n + 1))) = (1 : Fin (n + 2)) := rfl
  have hj1 : expDiff2Seq (uniformStep a b n) α cExt ((1 : Fin (n + 2)) : ℤ) =
      c 1 - 2 * Real.exp (-α * uniformStep a b n) * c 0 := by
    have hval1 : ((1 : Fin (n + 2)) : ℤ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
    rw [hval1, expDiff2Seq_apply, show (1 : ℤ) - 1 = 0 by omega, show (1 : ℤ) - 2 = -1 by omega,
      hcExt_neg (by omega : (-1 : ℤ) < 0), mul_zero, add_zero]
    have hc1 : cExt 1 = c 1 := by
      rw [← hval1]; exact hcExt_nat 1
    have hc0 : cExt 0 = c 0 := hcExt_nat 0
    rw [hc1, hc0]
  have hrest : ∑ r : Fin n,
      expDiff2Seq (uniformStep a b n) α cExt (r.succ.succ : ℤ) * hbBasis a b n α r.succ.succ x =
      ∑ r : Fin n,
        expDiff2Fin (uniformStep a b n) α c r * hbBasis a b n α r.succ.succ x := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcast : (r.succ.succ : ℤ) = ((r : ℕ) + 2 : ℤ) := by
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
    rw [hcast, expDiff2Seq_natCast_add_two (n := n)]
    have hfn : (fun j : Fin (n + 2) ↦ cExt (j : ℤ)) = c := funext hcExt_nat
    rw [hfn]
  rw [h1_eq, hj0, hj1, hrest]; ring

/-- Forward kernel correspondence on `Set.Icc a b` (`a < b`, `2 ≤ n`): if `c` reproduces a
function `f ∈ expPolySpace2 (-α)` on `Set.Icc a b`, then `expDiff2Fin (uniformStep a b n) α c = 0`.
-/
theorem expDiff2Fin_eq_zero_of_sum_hbBasis_eq_on_Icc {a b : ℝ} {n : ℕ}
    (hab : a < b) (hn : 2 ≤ n) {α : ℝ} {f : ℝ → ℝ} (hf : f ∈ expPolySpace2 (-α))
    {c : Fin (n + 2) → ℝ}
    (hc : ∀ x ∈ Set.Icc a b, ∑ j : Fin (n + 2), c j * hbBasis a b n α j x = f x) :
    expDiff2Fin (uniformStep a b n) α c = 0 := by
  let h : ℝ := uniformStep a b n
  have hh : 0 < h := uniformStep_pos hab hn
  let ξ : ℝ := uniformKnot a b n (-2)
  have hg : (fun y ↦ f (y + ξ)) ∈ expPolySpace2 (-α) := comp_add_mem_expPolySpace2 hf ξ
  obtain ⟨d, hd_ker, hd_rep⟩ := exists_tsum_dilatedHBSpline4_eq_and_expDiff2Seq_eq_zero hh hg
  have hd_on_Icc : ∀ x ∈ Set.Icc a b,
      ∑ j : Fin (n + 2), d (j : ℤ) * hbBasis a b n α j x = f x := by
    intro x hx
    rw [← tsum_mul_hbShiftSpline_eq_sum_hbBasis_on_Icc hab hn α d hx]
    have hdx := hd_rep (x - ξ)
    rw [sub_add_cancel] at hdx
    rw [hdx]
    congr 1; ext k
    rw [hbShiftSpline_apply, mul_comm (k : ℝ)]
  have hfs : f ∈ expSplineSegSpace α := expPolySpace2_neg_le_expSplineSegSpace α hf
  have hceq : c = fun j : Fin (n + 2) ↦ d (j : ℤ) :=
    (existsUnique_sum_hbBasis_eq_on_Icc hab hn α hfs).unique hc hd_on_Icc
  ext r
  rw [hceq, ← expDiff2Seq_natCast_add_two]
  dsimp only [h] at hd_ker
  simp only [hd_ker, Pi.zero_apply]

/-- Matrix form of forward kernel correspondence (`a < b`, `2 ≤ n`): if `c` reproduces a function
`f ∈ expPolySpace2 (-α)` on `Set.Icc a b`, then `hpPenaltyMatrix n (uniformStep a b n) α`
annihilates `c`. -/
theorem hpPenaltyMatrix_mulVec_eq_zero_of_sum_hbBasis_eq_on_Icc {a b : ℝ} {n : ℕ}
    (hab : a < b) (hn : 2 ≤ n) {α : ℝ} {f : ℝ → ℝ} (hf : f ∈ expPolySpace2 (-α))
    {c : Fin (n + 2) → ℝ}
    (hc : ∀ x ∈ Set.Icc a b, ∑ j : Fin (n + 2), c j * hbBasis a b n α j x = f x) :
    Matrix.mulVec (hpPenaltyMatrix n (uniformStep a b n) α) c = 0 := by
  rw [hpPenaltyMatrix_mulVec]
  exact expDiff2Fin_eq_zero_of_sum_hbBasis_eq_on_Icc hab hn hf hc

/-- For `a < b`, `2 ≤ n`, and `f ∈ expPolySpace2 (-α)`, `expDiff2Fin` annihilates
`hbReprodCoeffs a b n α f`. -/
theorem expDiff2Fin_hbReprodCoeffs_eq_zero {a b : ℝ} {n : ℕ}
    (hab : a < b) (hn : 2 ≤ n) {α : ℝ} {f : ℝ → ℝ} (hf : f ∈ expPolySpace2 (-α)) :
    expDiff2Fin (uniformStep a b n) α (hbReprodCoeffs a b n α f) = 0 :=
  expDiff2Fin_eq_zero_of_sum_hbBasis_eq_on_Icc hab hn hf
    (hbReprodCoeffs_spec hab hn α (expPolySpace2_neg_le_expSplineSegSpace α hf))

/-- For `a < b`, `2 ≤ n`, and `f ∈ expPolySpace2 (-α)`, `hpPenaltyMatrix` annihilates
`hbReprodCoeffs a b n α f`. -/
theorem hpPenaltyMatrix_mulVec_hbReprodCoeffs_eq_zero {a b : ℝ} {n : ℕ}
    (hab : a < b) (hn : 2 ≤ n) {α : ℝ} {f : ℝ → ℝ} (hf : f ∈ expPolySpace2 (-α)) :
    Matrix.mulVec (hpPenaltyMatrix n (uniformStep a b n) α) (hbReprodCoeffs a b n α f) = 0 := by
  rw [hpPenaltyMatrix_mulVec]
  exact expDiff2Fin_hbReprodCoeffs_eq_zero hab hn hf

/-- Converse kernel correspondence on `Set.Icc a b` (`a < b`, `2 ≤ n`): every coefficient vector
`c : Fin (n + 2) → ℝ` satisfying `expDiff2Fin (uniformStep a b n) α c = 0` parameterizes a
function in `expPolySpace2 (-α)` on `Set.Icc a b`. -/
theorem exists_mem_expPolySpace2_neg_of_expDiff2Fin_eq_zero {a b : ℝ} {n : ℕ}
    (hab : a < b) (hn : 2 ≤ n) {α : ℝ} {c : Fin (n + 2) → ℝ}
    (hc : expDiff2Fin (uniformStep a b n) α c = 0) :
    ∃ f ∈ expPolySpace2 (-α), ∀ x ∈ Set.Icc a b,
      ∑ j : Fin (n + 2), c j * hbBasis a b n α j x = f x := by
  let h : ℝ := uniformStep a b n
  have hh : 0 < h := uniformStep_pos hab hn
  let S : ℝ := hbConvScale h (-α)
  have hS : S ≠ 0 := (hbConvScale_pos hh (-α)).ne'
  let T : ℝ := hbConvShift h (-α)
  rcases expDiff2Fin_eq_zero_iff.mp hc with ⟨c₀, c₁, hcj⟩
  let d : ℤ → ℝ := fun k ↦ (c₀ + c₁ * (k : ℝ)) * Real.exp (-α * h * (k : ℝ))
  let q₁ : ℝ := c₁ * S / h ^ 2
  let q₀ : ℝ := (c₀ - q₁ * ((h ^ 2 * S - h * T) / S ^ 2)) * (S / h)
  let g : ℝ → ℝ := fun y ↦ (q₀ + q₁ * y) * Real.exp (-α * y)
  have hg_mem : g ∈ expPolySpace2 (-α) := mem_expPolySpace2_iff.mpr ⟨q₀, q₁, fun _ ↦ rfl⟩
  let ξ : ℝ := uniformKnot a b n (-2)
  refine ⟨fun x ↦ g (x - ξ), comp_sub_mem_expPolySpace2 hg_mem ξ, fun x hx ↦ ?_⟩
  have hc_eq_d : ∀ j : Fin (n + 2), c j = d (j : ℤ) := fun j ↦ by
    dsimp only [d, h]; rw [Int.cast_natCast, hcj j]
  simp_rw [hc_eq_d]
  rw [← tsum_mul_hbShiftSpline_eq_sum_hbBasis_on_Icc hab hn α d hx]
  let y : ℝ := x - ξ
  let s₀ : ℤ → ℝ := fun k ↦ (h / S) * Real.exp (-α * h * (k : ℝ))
  let s₁ : ℤ → ℝ := fun k ↦
    ((h ^ 2 * S - h * T) / S ^ 2 + (h ^ 2 / S) * (k : ℝ)) * Real.exp (-α * h * (k : ℝ))
  have hs₀ : Summable (fun k : ℤ ↦ s₀ k * dilatedHBSpline4 h (α * h) (y - h * (k : ℝ))) :=
    summable_mul_dilatedHBSpline4_sub hh (α * h) s₀ y
  have hs₁ : Summable (fun k : ℤ ↦ s₁ k * dilatedHBSpline4 h (α * h) (y - h * (k : ℝ))) :=
    summable_mul_dilatedHBSpline4_sub hh (α * h) s₁ y
  have hd_decomp : (fun k : ℤ ↦ d k * hbShiftSpline a b n α k x) =
      fun k : ℤ ↦ q₀ * (s₀ k * dilatedHBSpline4 h (α * h) (y - h * (k : ℝ))) +
        q₁ * (s₁ k * dilatedHBSpline4 h (α * h) (y - h * (k : ℝ))) := by
    ext k
    rw [hbShiftSpline_apply]
    dsimp only [d, s₀, s₁, q₀, q₁, y, h, ξ]
    have hh_ne : uniformStep a b n ≠ 0 := hh.ne'
    field_simp [hh_ne, hS]
    ring
  rw [hd_decomp, (hs₀.mul_left q₀).tsum_add (hs₁.mul_left q₁), tsum_mul_left, tsum_mul_left]
  have ht₀ : (∑' k : ℤ, s₀ k * dilatedHBSpline4 h (α * h) (y - h * (k : ℝ))) =
      Real.exp (-α * y) := tsum_dilatedHBSpline4_exp_neg hh α y
  have ht₁ : (∑' k : ℤ, s₁ k * dilatedHBSpline4 h (α * h) (y - h * (k : ℝ))) =
      y * Real.exp (-α * y) := tsum_dilatedHBSpline4_mul_exp_neg hh α y
  rw [ht₀, ht₁]
  dsimp only [g, y]; ring

/-- Counterexample to the truncated difference-annihilation claim on `[a, b]`: for
`(a, b, n, α) = (0, 1, 2, 1)` and `â = hbReprodCoeffs 0 1 2 1 (expGen₀ (-1))`, the function
`x ↦ ∑ j : Fin 4, â j * expDiff2Fun (uniformStep 0 1 2) 1 (hbBasis 0 1 2 1 j) x` does not vanish
on `Set.Icc 0 1`. -/
theorem sum_mul_expDiff2Fun_hbBasis_not_eq_zero_on_Icc :
    ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∑ j : Fin 4, hbReprodCoeffs 0 1 2 1 (expGen₀ (-1)) j *
        expDiff2Fun (uniformStep 0 1 2) 1 (hbBasis 0 1 2 1 j) x = 0 := by
  intro hall
  let â : Fin 4 → ℝ := hbReprodCoeffs 0 1 2 1 (expGen₀ (-1))
  let h : ℝ := uniformStep 0 1 2
  have hf_mem2 : expGen₀ (-1) ∈ expPolySpace2 (-(1 : ℝ)) := expGen₀_mem_expPolySpace2 (-1)
  have hf_seg : expGen₀ (-1) ∈ expSplineSegSpace 1 :=
    expPolySpace2_neg_le_expSplineSegSpace 1 hf_mem2
  have hker : expDiff2Fin h 1 â = 0 :=
    expDiff2Fin_hbReprodCoeffs_eq_zero zero_lt_one (le_refl 2) hf_mem2
  let bnd : Fin 4 → ℝ := ![â 0, â 1 - 2 * Real.exp (-1 * h) * â 0, 0, 0]
  have hbnd_zero : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∑ j : Fin 4, bnd j * hbBasis 0 1 2 1 j x = 0 := by
    intro x hx
    have hsbp := sum_mul_expDiff2Fun_hbBasis_eq_on_Icc zero_lt_one (le_refl 2) 1 â hx
    rw [hall x hx] at hsbp
    have hfin0 : ∑ r : Fin 2,
        expDiff2Fin (uniformStep 0 1 2) 1 â r * hbBasis 0 1 2 1 r.succ.succ x = 0 := by
      dsimp only [h] at hker
      simp only [hker, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    rw [hfin0, zero_add] at hsbp
    simp only [Fin.sum_univ_four, bnd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, add_zero]
    exact hsbp.symm
  have hbnd_eq : bnd = 0 :=
    eq_zero_of_sum_hbBasis_eq_zero_on_Icc zero_lt_one (le_refl 2) 1 hbnd_zero
  have ha0 : â 0 = 0 := by simpa [bnd] using congr_fun hbnd_eq 0
  have ha1 : â 1 = 0 := by
    have h1 : â 1 - 2 * Real.exp (-1 * h) * â 0 = 0 := by simpa [bnd] using congr_fun hbnd_eq 1
    rw [ha0, mul_zero, sub_zero] at h1
    exact h1
  have ha2 : â 2 = 0 := by
    have hr0 := congr_fun hker 0
    have hss : (0 : Fin 2).succ.succ = (2 : Fin 4) := rfl
    have hs : Fin.castSucc (0 : Fin 2).succ = (1 : Fin 4) := rfl
    have hcc : Fin.castSucc (Fin.castSucc (0 : Fin 2)) = (0 : Fin 4) := rfl
    simp only [expDiff2Fin_apply, Pi.zero_apply, hss, hs, hcc, ha0, ha1, mul_zero, sub_zero,
      add_zero] at hr0
    exact hr0
  have ha3 : â 3 = 0 := by
    have hr1 := congr_fun hker 1
    have hss : (1 : Fin 2).succ.succ = (3 : Fin 4) := rfl
    have hs : Fin.castSucc (1 : Fin 2).succ = (2 : Fin 4) := rfl
    have hcc : Fin.castSucc (Fin.castSucc (1 : Fin 2)) = (1 : Fin 4) := rfl
    simp only [expDiff2Fin_apply, Pi.zero_apply, hss, hs, hcc, ha1, ha2, mul_zero, sub_zero,
      add_zero] at hr1
    exact hr1
  have hrep0 := hbReprodCoeffs_spec zero_lt_one (le_refl 2) 1 hf_seg 0 ⟨le_rfl, zero_le_one⟩
  change ∑ j : Fin 4, â j * hbBasis 0 1 2 1 j 0 = expGen₀ (-1) 0 at hrep0
  simp only [Fin.sum_univ_four, ha0, ha1, ha2, ha3, zero_mul, add_zero, expGen₀_apply, mul_zero,
    Real.exp_zero] at hrep0
  norm_num at hrep0

/-- Counterexample for the reversed-band matrix at the HB-spline coefficient level: at
`(a, b, n, α) = (0, 1, 2, 1)`, `displayedPenaltyMatrix 2 (uniformStep 0 1 2) 1` does not
annihilate `hbReprodCoeffs 0 1 2 1 (expGen₀ (-1))`. -/
theorem displayedPenaltyMatrix_mulVec_hbReprodCoeffs_ne_zero :
    Matrix.mulVec (displayedPenaltyMatrix 2 (uniformStep 0 1 2) 1)
      (hbReprodCoeffs 0 1 2 1 (expGen₀ (-1))) ≠ 0 := by
  intro hdisp
  rw [displayedPenaltyMatrix_eq_smul_hpPenaltyMatrix_neg, Matrix.smul_mulVec,
    smul_eq_zero_iff_right (Real.exp_ne_zero _), hpPenaltyMatrix_mulVec] at hdisp
  obtain ⟨g, hg_mem, hg_eq⟩ :=
    exists_mem_expPolySpace2_neg_of_expDiff2Fin_eq_zero zero_lt_one (le_refl 2) hdisp
  rw [neg_neg] at hg_mem
  have hf_mem2 : expGen₀ (-1) ∈ expPolySpace2 (-(1 : ℝ)) := expGen₀_mem_expPolySpace2 (-1)
  have hf_seg : expGen₀ (-1) ∈ expSplineSegSpace 1 :=
    expPolySpace2_neg_le_expSplineSegSpace 1 hf_mem2
  have hdiff_mem : g - expGen₀ (-1) ∈ expPolySpace4 1 :=
    Submodule.sub_mem _ (expPolySpace2_le_expPolySpace4 1 hg_mem)
      (expPolySpace2_neg_le_expPolySpace4 1 hf_mem2)
  have hdiff_zero_on : ∀ x ∈ Set.Icc (0 : ℝ) 1, (g - expGen₀ (-1)) x = 0 := by
    intro x hx
    have hg_x := hg_eq x hx
    simp only [hbBasis_neg] at hg_x
    have hf_x := hbReprodCoeffs_spec zero_lt_one (le_refl 2) 1 hf_seg x hx
    rw [Pi.sub_apply, ← hg_x, ← hf_x, sub_self]
  have hsub_eq : g - expGen₀ (-1) = 0 :=
    eq_zero_of_mem_expPolySpace4_of_eqOn_Icc one_ne_zero zero_lt_one hdiff_mem hdiff_zero_on
  have hexp_mem : expGen₀ (-1) ∈ expPolySpace2 1 := by
    rwa [← sub_eq_zero.mp hsub_eq]
  exact expDiff2Fun_expGen₀_ne_zero (h := 1) (α := -1) one_ne_zero (by norm_num)
    (expDiff2Fun_neg_eq_zero_of_mem_expPolySpace2 hexp_mem)

end Papers.arxiv_2202_06678
