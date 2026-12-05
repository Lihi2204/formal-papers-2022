module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Zhang, Jiyuan Zhang, Zhi-zhong Sun,
   "Optimal convergence rate of the explicit Euler method for convection-diffusion equations II:
   high dimensional cases", arXiv:2205.05864v1, https://arxiv.org/abs/2205.05864. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2205_05864.MixedPartial
public import Papers.arxiv_2205_05864.TaylorBounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform Finite-Difference Bounds and Cross-Difference Truncation Estimates

This module proves 1D discrete difference bounds (`deltaXSq_abs_le`, `deltaXCentered_abs_le`)
and the quantitative 2D and 3D cross-difference remainder bounds needed in Sections 2, 4, and 6 of
`arXiv:2205.05864v1`:

* `crossDiff2D_δxSq_δySq_bound`:
  $|\delta_x^2 \delta_y^2 U_{ij}^k - u_{xxyy}(\mathbf{x}_{ij}, t_k)| \le C (h_x^2 + h_y^2)$
* `crossDiff2D_δxSq_Δy_bound`:
  $|\delta_x^2 \Delta_y U_{ij}^k - u_{xxy}(\mathbf{x}_{ij}, t_k)| \le C (h_x^2 + h_y^2)$
* `crossDiff2D_δySq_Δx_bound`:
  $|\delta_y^2 \Delta_x U_{ij}^k - u_{xyy}(\mathbf{x}_{ij}, t_k)| \le C (h_x^2 + h_y^2)$
* `crossDiff2D_Δx_Δy_bound`:
  $|\Delta_x \Delta_y U_{ij}^k - u_{xy}(\mathbf{x}_{ij}, t_k)| \le C (h_x^2 + h_y^2)$
* `crossDiff3D_δxSq_δySq_bound`, `crossDiff3D_δySq_δzSq_bound`,
  `crossDiff3D_δxSq_δzSq_bound`

## Source correspondence

* `Optimal_convergence_rate_high_dimension.tex`, Section 2 (lines 204--215), Section 4
  (lines 461--479), and Section 6 (lines 615--624), `arXiv:2205.05864v1`.
-/

public section

namespace Papers.arxiv_2205_05864

open Set

/-! ### Grid Coordinate and 1D Difference Helpers -/

/-- For an interior grid index `1 ≤ i ≤ m - 1`, `x_i - h`, `x_i`, and `x_i + h` all lie in
`[L, R]`. -/
theorem interior_gridCoord_triple {L R : ℝ} {m : ℕ} (hLR : L ≤ R) {i : ℤ}
    (hi1 : 1 ≤ i) (him : i ≤ (m : ℤ) - 1) :
    gridCoord L R m i - gridStep L R m ∈ Icc L R ∧
      gridCoord L R m i ∈ Icc L R ∧
      gridCoord L R m i + gridStep L R m ∈ Icc L R := by
  have hm1 : (i - 1 : ℤ) = i + (-1 : ℤ) := by ring
  have hp1 : (i + 1 : ℤ) = i + (1 : ℤ) := by ring
  have hL := gridCoord_mem_Icc (m := m) hLR (by omega : 0 ≤ i - 1) (by omega : i - 1 ≤ m)
  have hC := gridCoord_mem_Icc (m := m) hLR (by omega : 0 ≤ i) (by omega : i ≤ m)
  have hR := gridCoord_mem_Icc (m := m) hLR (by omega : 0 ≤ i + 1) (by omega : i + 1 ≤ m)
  rw [show gridCoord L R m i - gridStep L R m = gridCoord L R m (i - 1) by
    rw [hm1, gridCoord_add_int]; simp [sub_eq_add_neg]]
  rw [show gridCoord L R m i + gridStep L R m = gridCoord L R m (i + 1) by
    rw [hp1, gridCoord_add_int]; simp]
  exact ⟨hL, hC, hR⟩

/-- If `f` is `C^2` on `[a, b]` with `|f''| ≤ M₂`, then
`|(f (x + h) - 2 f x + f (x - h)) / h^2| ≤ 2 * M₂` whenever `x - h, x, x + h ∈ [a, b]` and
`h > 0`. -/
theorem deltaXSq_abs_le {f : ℝ → ℝ} {a b x h M₂ : ℝ}
    (hh : 0 < h) (hxm : x - h ∈ Icc a b) (hx : x ∈ Icc a b) (hxp : x + h ∈ Icc a b)
    (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hbound : ∀ s ∈ Icc a b, |iteratedDerivWithin 2 f (Icc a b) s| ≤ M₂) :
    |(f (x + h) - 2 * f x + f (x - h)) / h ^ 2| ≤ 2 * M₂ := by
  have hp := taylor_eval_shift_bound (n := 1) hf hbound hx hxp
  have hm := taylor_eval_shift_bound (n := 1) hf hbound hx hxm
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one,
    add_sub_cancel_left, sub_sub_cancel_left, iteratedDerivWithin_zero,
    iteratedDerivWithin_one, one_mul, mul_one, abs_neg, abs_of_pos hh] at hp hm
  have hcomb : (f (x + h) - 2 * f x + f (x - h)) / h ^ 2 =
      ((f (x + h) - (f x + derivWithin f (Icc a b) x * h)) +
       (f (x - h) - (f x + derivWithin f (Icc a b) x * (-h)))) / h ^ 2 := by
    field_simp
    ring
  rw [hcomb, abs_div, abs_of_pos (sq_pos_of_pos hh), div_le_iff₀ (sq_pos_of_pos hh)]
  calc |f (x + h) - _ + (f (x - h) - _)|
      ≤ |f (x + h) - _| + |f (x - h) - _| := abs_add_le _ _
    _ ≤ M₂ * h ^ 2 / 1 + M₂ * h ^ 2 / 1 := add_le_add hp hm
    _ = 2 * M₂ * h ^ 2 := by ring

/-- If `f` is `C^1` on `[a, b]` with `|f'| ≤ M₁`, then
`|(f (x + h) - f (x - h)) / (2 * h)| ≤ M₁` whenever `x - h, x + h ∈ [a, b]` and `h > 0`. -/
theorem deltaXCentered_abs_le {f : ℝ → ℝ} {a b x h M₁ : ℝ}
    (hh : 0 < h) (hxm : x - h ∈ Icc a b) (hxp : x + h ∈ Icc a b)
    (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hbound : ∀ s ∈ Icc a b, |iteratedDerivWithin 1 f (Icc a b) s| ≤ M₁) :
    |(f (x + h) - f (x - h)) / (2 * h)| ≤ M₁ := by
  have hab : x - h < x + h := by linarith
  have hdiff : DifferentiableOn ℝ f (Icc a b) := hf.differentiableOn one_ne_zero
  have hc : ContinuousOn f (Icc (x - h) (x + h)) :=
    hdiff.continuousOn.mono (Icc_subset_Icc hxm.1 hxp.2)
  have hd : ∀ z ∈ Ioo (x - h) (x + h),
      HasDerivAt f (iteratedDerivWithin 1 f (Icc a b) z) z := by
    intro z hz
    have hz_in : z ∈ Icc a b := ⟨hxm.1.trans hz.1.le, hz.2.le.trans hxp.2⟩
    rw [iteratedDerivWithin_one]
    exact (hdiff z hz_in).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt hxm.1 hz.1) (lt_of_lt_of_le hz.2 hxp.2))
  obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope f (iteratedDerivWithin 1 f (Icc a b))
    hab hc hd
  have hξ_in : ξ ∈ Icc a b := ⟨hxm.1.trans hξ.1.le, hξ.2.le.trans hxp.2⟩
  have hsub : x + h - (x - h) = 2 * h := by ring
  rw [hsub] at hmv
  rw [← hmv]
  exact hbound ξ hξ_in

/-! ### 1D Linear-Combination Iterated Derivative Helpers -/

private lemma contDiffOn_evenSecondDiff {a b h : ℝ} (F : ℝ → ℝ → ℝ) {k : ℕ}
    (hF : ∀ y ∈ ({-h, (0 : ℝ), h} : Set ℝ), ContDiffOn ℝ k (fun x ↦ F x y) (Icc a b)) :
    ContDiffOn ℝ k (fun x ↦ (F x h - 2 * F x 0 + F x (-h)) / h ^ 2) (Icc a b) := by
  have hp := hF h (by simp)
  have h0 := hF 0 (by simp)
  have hm := hF (-h) (by simp)
  exact ((hp.sub (contDiffOn_const.mul h0)).add hm).div_const (h ^ 2)

private lemma contDiffOn_centeredFirstDiff {a b h : ℝ} (F : ℝ → ℝ → ℝ) {k : ℕ}
    (hF : ∀ y ∈ ({-h, h} : Set ℝ), ContDiffOn ℝ k (fun x ↦ F x y) (Icc a b)) :
    ContDiffOn ℝ k (fun x ↦ (F x h - F x (-h)) / (2 * h)) (Icc a b) :=
  ((hF h (by simp)).sub (hF (-h) (by simp))).div_const (2 * h)

private lemma iteratedDerivWithin_evenSecondDiff {a b h : ℝ} (hab : a < b) (F : ℝ → ℝ → ℝ)
    {k : ℕ}
    (hF : ∀ y ∈ ({-h, (0 : ℝ), h} : Set ℝ), ContDiffOn ℝ k (fun x ↦ F x y) (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) :
    iteratedDerivWithin k (fun s ↦ (F s h - 2 * F s 0 + F s (-h)) / h ^ 2) (Icc a b) x =
      (iteratedDerivWithin k (fun s ↦ F s h) (Icc a b) x -
        2 * iteratedDerivWithin k (fun s ↦ F s 0) (Icc a b) x +
        iteratedDerivWithin k (fun s ↦ F s (-h)) (Icc a b) x) / h ^ 2 := by
  have hu := uniqueDiffOn_Icc hab
  have hp := hF h (by simp) x hx
  have h0 := hF 0 (by simp) x hx
  have hm := hF (-h) (by simp) x hx
  have h2 : ContDiffWithinAt ℝ k (fun s ↦ (2 : ℝ) * F s 0) (Icc a b) x :=
    (contDiffWithinAt_const (c := (2 : ℝ))).mul h0
  have hnum : ContDiffWithinAt ℝ k (fun s ↦ F s h - 2 * F s 0) (Icc a b) x := hp.sub h2
  rw [show (fun s ↦ (F s h - 2 * F s 0 + F s (-h)) / h ^ 2) =
      (fun s ↦ (h ^ 2)⁻¹ * (F s h - 2 * F s 0 + F s (-h))) by ext s; ring]
  rw [iteratedDerivWithin_const_mul_field]
  rw [show (fun s ↦ F s h - 2 * F s 0 + F s (-h)) =
      (fun s ↦ F s h - 2 * F s 0) + (fun s ↦ F s (-h)) from rfl]
  rw [iteratedDerivWithin_add hx hu hnum hm]
  rw [show (fun s ↦ F s h - 2 * F s 0) = (fun s ↦ F s h) - (fun s ↦ (2 : ℝ) * F s 0) from rfl]
  rw [iteratedDerivWithin_sub hx hu hp h2]
  rw [iteratedDerivWithin_const_mul_field]
  ring

private lemma iteratedDerivWithin_centeredFirstDiff {a b h : ℝ} (hab : a < b) (F : ℝ → ℝ → ℝ)
    {k : ℕ} (hF : ∀ y ∈ ({-h, h} : Set ℝ), ContDiffOn ℝ k (fun x ↦ F x y) (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) :
    iteratedDerivWithin k (fun s ↦ (F s h - F s (-h)) / (2 * h)) (Icc a b) x =
      (iteratedDerivWithin k (fun s ↦ F s h) (Icc a b) x -
        iteratedDerivWithin k (fun s ↦ F s (-h)) (Icc a b) x) / (2 * h) := by
  have hu := uniqueDiffOn_Icc hab
  have hp := hF h (by simp) x hx
  have hm := hF (-h) (by simp) x hx
  rw [show (fun s ↦ (F s h - F s (-h)) / (2 * h)) =
      (fun s ↦ (2 * h)⁻¹ * (F s h - F s (-h))) by ext s; ring]
  rw [iteratedDerivWithin_const_mul_field]
  rw [show (fun s ↦ F s h - F s (-h)) = (fun s ↦ F s h) - (fun s ↦ F s (-h)) from rfl]
  rw [iteratedDerivWithin_sub hx hu hp hm]
  ring

/-! ### Abstract Cross-Difference Truncation Cores on `[L₁, R₁] × [L₂, R₂]` -/

/-- Abstract truncation bound for $\delta_x^2 \delta_y^2 W(x, y) - W_{xxyy}(x, y)$ on
$[L_1, R_1] \times [L_2, R_2]$. -/
theorem crossDiff_δxSq_δySq_core {L₁ R₁ L₂ R₂ : ℝ} (W : ℝ → ℝ → ℝ)
    (h₁ : L₁ < R₁) (_h₂ : L₂ < R₂) {x y hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy)
    (hxm : x - hx ∈ Icc L₁ R₁) (hx0 : x ∈ Icc L₁ R₁) (hxp : x + hx ∈ Icc L₁ R₁)
    (hym : y - hy ∈ Icc L₂ R₂) (hy0 : y ∈ Icc L₂ R₂) (hyp : y + hy ∈ Icc L₂ R₂)
    (hxSlice : ∀ r ∈ Icc L₂ R₂, ContDiffOn ℝ 4 (fun s ↦ W s r) (Icc L₁ R₁))
    (hySlice2 : ∀ s ∈ Icc L₁ R₁,
      ContDiffOn ℝ 4 (fun r ↦ iteratedDerivWithin 2 (fun t ↦ W t r) (Icc L₁ R₁) s)
        (Icc L₂ R₂))
    {M₄₂ M₂₄ : ℝ}
    (hDx4_yCont : ∀ s ∈ Icc L₁ R₁,
      ContDiffOn ℝ 2 (fun r ↦ iteratedDerivWithin 4 (fun t ↦ W t r) (Icc L₁ R₁) s)
        (Icc L₂ R₂))
    (hB₄₂ : ∀ s ∈ Icc L₁ R₁, ∀ r ∈ Icc L₂ R₂,
      |iteratedDerivWithin 2
        (fun q ↦ iteratedDerivWithin 4 (fun t ↦ W t q) (Icc L₁ R₁) s) (Icc L₂ R₂) r| ≤ M₄₂)
    (hB₂₄ : ∀ r ∈ Icc L₂ R₂,
      |iteratedDerivWithin 4
        (fun q ↦ iteratedDerivWithin 2 (fun t ↦ W t q) (Icc L₁ R₁) x) (Icc L₂ R₂) r| ≤ M₂₄) :
    |((W (x + hx) (y + hy) - 2 * W (x + hx) y + W (x + hx) (y - hy)) -
      2 * (W x (y + hy) - 2 * W x y + W x (y - hy)) +
      (W (x - hx) (y + hy) - 2 * W (x - hx) y + W (x - hx) (y - hy))) /
        (hx ^ 2 * hy ^ 2) -
      iteratedDerivWithin 2
        (fun r ↦ iteratedDerivWithin 2 (fun t ↦ W t r) (Icc L₁ R₁) x) (Icc L₂ R₂) y|
      ≤ (2 / 3 : ℝ) * M₄₂ * hx ^ 2 + (M₂₄ / 3) * hy ^ 2 := by
  let Fy : ℝ → ℝ → ℝ := fun s δ ↦ W s (y + δ)
  let G : ℝ → ℝ := fun s ↦ (Fy s hy - 2 * Fy s 0 + Fy s (-hy)) / hy ^ 2
  have hFy_cd : ∀ δ ∈ ({-hy, (0 : ℝ), hy} : Set ℝ),
      ContDiffOn ℝ 4 (fun s ↦ Fy s δ) (Icc L₁ R₁) := by
    intro δ hδ
    rcases hδ with hδ | hδ | hδ
    · rw [hδ]; simpa [Fy, sub_eq_add_neg] using hxSlice (y - hy) hym
    · rw [hδ]; simpa [Fy] using hxSlice y hy0
    · rw [Set.mem_singleton_iff.mp hδ]; simpa [Fy] using hxSlice (y + hy) hyp
  have hG_cd : ContDiffOn ℝ 4 G (Icc L₁ R₁) := contDiffOn_evenSecondDiff (k := 4) Fy hFy_cd
  have hG_bound : ∀ s ∈ Icc L₁ R₁, |iteratedDerivWithin 4 G (Icc L₁ R₁) s| ≤ 2 * M₄₂ := by
    intro s hs
    have h4 : iteratedDerivWithin 4 G (Icc L₁ R₁) s =
        (iteratedDerivWithin 4 (fun t ↦ Fy t hy) (Icc L₁ R₁) s -
          2 * iteratedDerivWithin 4 (fun t ↦ Fy t 0) (Icc L₁ R₁) s +
          iteratedDerivWithin 4 (fun t ↦ Fy t (-hy)) (Icc L₁ R₁) s) / hy ^ 2 :=
      iteratedDerivWithin_evenSecondDiff h₁ Fy hFy_cd hs
    rw [h4]
    simpa [Fy, sub_eq_add_neg] using deltaXSq_abs_le hhy hym hy0 hyp (hDx4_yCont s hs) (hB₄₂ s hs)
  have hstep1 := centeredSecondDiff_order2_bound hhx hxm hx0 hxp hG_cd hG_bound
  have hG_d2 : iteratedDerivWithin 2 G (Icc L₁ R₁) x =
      (iteratedDerivWithin 2 (fun t ↦ W t (y + hy)) (Icc L₁ R₁) x -
        2 * iteratedDerivWithin 2 (fun t ↦ W t y) (Icc L₁ R₁) x +
        iteratedDerivWithin 2 (fun t ↦ W t (y - hy)) (Icc L₁ R₁) x) / hy ^ 2 := by
    have hFy_cd2 : ∀ δ ∈ ({-hy, (0 : ℝ), hy} : Set ℝ),
        ContDiffOn ℝ 2 (fun s ↦ Fy s δ) (Icc L₁ R₁) := fun δ hδ ↦ (hFy_cd δ hδ).of_le (by norm_num)
    have h2 := iteratedDerivWithin_evenSecondDiff h₁ Fy hFy_cd2 hx0 (k := 2)
    simpa [G, Fy, sub_eq_add_neg] using h2
  have hstep2 := centeredSecondDiff_order2_bound hhy hym hy0 hyp (hySlice2 x hx0) hB₂₄
  have hlhs : ((W (x + hx) (y + hy) - 2 * W (x + hx) y + W (x + hx) (y - hy)) -
      2 * (W x (y + hy) - 2 * W x y + W x (y - hy)) +
      (W (x - hx) (y + hy) - 2 * W (x - hx) y + W (x - hx) (y - hy))) / (hx ^ 2 * hy ^ 2) =
      (G (x + hx) - 2 * G x + G (x - hx)) / hx ^ 2 := by
    simp only [G, Fy, add_zero, sub_eq_add_neg]
    field_simp
  rw [hlhs]
  calc |(G (x + hx) - 2 * G x + G (x - hx)) / hx ^ 2 -
        iteratedDerivWithin 2 (fun r ↦ iteratedDerivWithin 2 (fun t ↦ W t r) (Icc L₁ R₁) x)
          (Icc L₂ R₂) y|
      = |((G (x + hx) - 2 * G x + G (x - hx)) / hx ^ 2 - iteratedDerivWithin 2 G (Icc L₁ R₁) x) +
        (iteratedDerivWithin 2 G (Icc L₁ R₁) x -
          iteratedDerivWithin 2 (fun r ↦ iteratedDerivWithin 2 (fun t ↦ W t r) (Icc L₁ R₁) x)
            (Icc L₂ R₂) y)| := by ring_nf
    _ ≤ |(G (x + hx) - 2 * G x + G (x - hx)) / hx ^ 2 - iteratedDerivWithin 2 G (Icc L₁ R₁) x| +
        |iteratedDerivWithin 2 G (Icc L₁ R₁) x -
          iteratedDerivWithin 2 (fun r ↦ iteratedDerivWithin 2 (fun t ↦ W t r) (Icc L₁ R₁) x)
            (Icc L₂ R₂) y| := abs_add_le _ _
    _ ≤ (2 * M₄₂ / 3) * hx ^ 2 + (M₂₄ / 3) * hy ^ 2 := by
        refine add_le_add hstep1 ?_
        rw [hG_d2]
        exact hstep2
    _ = (2 / 3 : ℝ) * M₄₂ * hx ^ 2 + (M₂₄ / 3) * hy ^ 2 := by ring

private lemma crossDiff_δxSq_Δy_core {L₁ R₁ L₂ R₂ : ℝ} (W : ℝ → ℝ → ℝ)
    (h₁ : L₁ < R₁) (_h₂ : L₂ < R₂) {x y hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy)
    (hxm : x - hx ∈ Icc L₁ R₁) (hx0 : x ∈ Icc L₁ R₁) (hxp : x + hx ∈ Icc L₁ R₁)
    (hym : y - hy ∈ Icc L₂ R₂) (hy0 : y ∈ Icc L₂ R₂) (hyp : y + hy ∈ Icc L₂ R₂)
    (hxSlice : ∀ r ∈ Icc L₂ R₂, ContDiffOn ℝ 4 (fun s ↦ W s r) (Icc L₁ R₁))
    (hySlice2 : ∀ s ∈ Icc L₁ R₁,
      ContDiffOn ℝ 3 (fun r ↦ iteratedDerivWithin 2 (fun t ↦ W t r) (Icc L₁ R₁) s)
        (Icc L₂ R₂))
    {M₄₁ M₂₃ : ℝ}
    (hDx4_yCont : ∀ s ∈ Icc L₁ R₁,
      ContDiffOn ℝ 1 (fun r ↦ iteratedDerivWithin 4 (fun t ↦ W t r) (Icc L₁ R₁) s)
        (Icc L₂ R₂))
    (hB₄₁ : ∀ s ∈ Icc L₁ R₁, ∀ r ∈ Icc L₂ R₂,
      |iteratedDerivWithin 1
        (fun q ↦ iteratedDerivWithin 4 (fun t ↦ W t q) (Icc L₁ R₁) s) (Icc L₂ R₂) r| ≤ M₄₁)
    (hB₂₃ : ∀ r ∈ Icc L₂ R₂,
      |iteratedDerivWithin 3
        (fun q ↦ iteratedDerivWithin 2 (fun t ↦ W t q) (Icc L₁ R₁) x) (Icc L₂ R₂) r| ≤ M₂₃) :
    |((W (x + hx) (y + hy) - W (x + hx) (y - hy)) -
      2 * (W x (y + hy) - W x (y - hy)) +
      (W (x - hx) (y + hy) - W (x - hx) (y - hy))) / (2 * hx ^ 2 * hy) -
      iteratedDerivWithin 1
        (fun r ↦ iteratedDerivWithin 2 (fun t ↦ W t r) (Icc L₁ R₁) x) (Icc L₂ R₂) y|
      ≤ (M₄₁ / 3) * hx ^ 2 + (M₂₃ / 2) * hy ^ 2 := by
  let Fy : ℝ → ℝ → ℝ := fun s δ ↦ W s (y + δ)
  let G : ℝ → ℝ := fun s ↦ (Fy s hy - Fy s (-hy)) / (2 * hy)
  have hFy_cd : ∀ δ ∈ ({-hy, hy} : Set ℝ), ContDiffOn ℝ 4 (fun s ↦ Fy s δ) (Icc L₁ R₁) := by
    intro δ hδ
    rcases hδ with hδ | hδ
    · rw [hδ]; simpa [Fy, sub_eq_add_neg] using hxSlice (y - hy) hym
    · rw [Set.mem_singleton_iff.mp hδ]; simpa [Fy] using hxSlice (y + hy) hyp
  have hG_cd : ContDiffOn ℝ 4 G (Icc L₁ R₁) := contDiffOn_centeredFirstDiff (k := 4) Fy hFy_cd
  have hG_bound : ∀ s ∈ Icc L₁ R₁, |iteratedDerivWithin 4 G (Icc L₁ R₁) s| ≤ M₄₁ := by
    intro s hs
    have h4 := iteratedDerivWithin_centeredFirstDiff h₁ Fy hFy_cd hs (k := 4)
    rw [h4]
    simpa [Fy, sub_eq_add_neg] using deltaXCentered_abs_le hhy hym hyp (hDx4_yCont s hs) (hB₄₁ s hs)
  have hstep1 := centeredSecondDiff_order2_bound hhx hxm hx0 hxp hG_cd hG_bound
  have hG_d2 : iteratedDerivWithin 2 G (Icc L₁ R₁) x =
      (iteratedDerivWithin 2 (fun t ↦ W t (y + hy)) (Icc L₁ R₁) x -
        iteratedDerivWithin 2 (fun t ↦ W t (y - hy)) (Icc L₁ R₁) x) / (2 * hy) := by
    have hFy_cd2 : ∀ δ ∈ ({-hy, hy} : Set ℝ),
        ContDiffOn ℝ 2 (fun s ↦ Fy s δ) (Icc L₁ R₁) := fun δ hδ ↦ (hFy_cd δ hδ).of_le (by norm_num)
    have h2 := iteratedDerivWithin_centeredFirstDiff h₁ Fy hFy_cd2 hx0 (k := 2)
    simpa [G, Fy, sub_eq_add_neg] using h2
  have hstep2 := centeredFirstDiff_order2_bound hhy hym hy0 hyp (hySlice2 x hx0) hB₂₃
  have hlhs : ((W (x + hx) (y + hy) - W (x + hx) (y - hy)) -
      2 * (W x (y + hy) - W x (y - hy)) +
      (W (x - hx) (y + hy) - W (x - hx) (y - hy))) / (2 * hx ^ 2 * hy) =
      (G (x + hx) - 2 * G x + G (x - hx)) / hx ^ 2 := by
    simp only [G, Fy, sub_eq_add_neg]
    field_simp
  rw [hlhs]
  calc |(G (x + hx) - 2 * G x + G (x - hx)) / hx ^ 2 -
        iteratedDerivWithin 1 (fun r ↦ iteratedDerivWithin 2 (fun t ↦ W t r) (Icc L₁ R₁) x)
          (Icc L₂ R₂) y|
      = |((G (x + hx) - 2 * G x + G (x - hx)) / hx ^ 2 - iteratedDerivWithin 2 G (Icc L₁ R₁) x) +
        (iteratedDerivWithin 2 G (Icc L₁ R₁) x -
          iteratedDerivWithin 1 (fun r ↦ iteratedDerivWithin 2 (fun t ↦ W t r) (Icc L₁ R₁) x)
            (Icc L₂ R₂) y)| := by ring_nf
    _ ≤ |(G (x + hx) - 2 * G x + G (x - hx)) / hx ^ 2 - iteratedDerivWithin 2 G (Icc L₁ R₁) x| +
        |iteratedDerivWithin 2 G (Icc L₁ R₁) x -
          iteratedDerivWithin 1 (fun r ↦ iteratedDerivWithin 2 (fun t ↦ W t r) (Icc L₁ R₁) x)
            (Icc L₂ R₂) y| := abs_add_le _ _
    _ ≤ (M₄₁ / 3) * hx ^ 2 + (M₂₃ / 2) * hy ^ 2 := by
        refine add_le_add hstep1 ?_
        rw [hG_d2]
        exact hstep2

private lemma crossDiff_Δx_Δy_core {L₁ R₁ L₂ R₂ : ℝ} (W : ℝ → ℝ → ℝ)
    (h₁ : L₁ < R₁) (_h₂ : L₂ < R₂) {x y hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy)
    (hxm : x - hx ∈ Icc L₁ R₁) (hx0 : x ∈ Icc L₁ R₁) (hxp : x + hx ∈ Icc L₁ R₁)
    (hym : y - hy ∈ Icc L₂ R₂) (hy0 : y ∈ Icc L₂ R₂) (hyp : y + hy ∈ Icc L₂ R₂)
    (hxSlice : ∀ r ∈ Icc L₂ R₂, ContDiffOn ℝ 3 (fun s ↦ W s r) (Icc L₁ R₁))
    (hySlice1 : ∀ s ∈ Icc L₁ R₁,
      ContDiffOn ℝ 3 (fun r ↦ iteratedDerivWithin 1 (fun t ↦ W t r) (Icc L₁ R₁) s)
        (Icc L₂ R₂))
    {M₃₁ M₁₃ : ℝ}
    (hDx3_yCont : ∀ s ∈ Icc L₁ R₁,
      ContDiffOn ℝ 1 (fun r ↦ iteratedDerivWithin 3 (fun t ↦ W t r) (Icc L₁ R₁) s)
        (Icc L₂ R₂))
    (hB₃₁ : ∀ s ∈ Icc L₁ R₁, ∀ r ∈ Icc L₂ R₂,
      |iteratedDerivWithin 1
        (fun q ↦ iteratedDerivWithin 3 (fun t ↦ W t q) (Icc L₁ R₁) s) (Icc L₂ R₂) r| ≤ M₃₁)
    (hB₁₃ : ∀ r ∈ Icc L₂ R₂,
      |iteratedDerivWithin 3
        (fun q ↦ iteratedDerivWithin 1 (fun t ↦ W t q) (Icc L₁ R₁) x) (Icc L₂ R₂) r| ≤ M₁₃) :
    |(W (x + hx) (y + hy) - W (x + hx) (y - hy) - W (x - hx) (y + hy) +
      W (x - hx) (y - hy)) / (4 * hx * hy) -
      iteratedDerivWithin 1
        (fun r ↦ iteratedDerivWithin 1 (fun t ↦ W t r) (Icc L₁ R₁) x) (Icc L₂ R₂) y|
      ≤ (M₃₁ / 2) * hx ^ 2 + (M₁₃ / 2) * hy ^ 2 := by
  let Fy : ℝ → ℝ → ℝ := fun s δ ↦ W s (y + δ)
  let G : ℝ → ℝ := fun s ↦ (Fy s hy - Fy s (-hy)) / (2 * hy)
  have hFy_cd : ∀ δ ∈ ({-hy, hy} : Set ℝ), ContDiffOn ℝ 3 (fun s ↦ Fy s δ) (Icc L₁ R₁) := by
    intro δ hδ
    rcases hδ with hδ | hδ
    · rw [hδ]; simpa [Fy, sub_eq_add_neg] using hxSlice (y - hy) hym
    · rw [Set.mem_singleton_iff.mp hδ]; simpa [Fy] using hxSlice (y + hy) hyp
  have hG_cd : ContDiffOn ℝ 3 G (Icc L₁ R₁) := contDiffOn_centeredFirstDiff (k := 3) Fy hFy_cd
  have hG_bound : ∀ s ∈ Icc L₁ R₁, |iteratedDerivWithin 3 G (Icc L₁ R₁) s| ≤ M₃₁ := by
    intro s hs
    have h3 := iteratedDerivWithin_centeredFirstDiff h₁ Fy hFy_cd hs (k := 3)
    rw [h3]
    simpa [Fy, sub_eq_add_neg] using deltaXCentered_abs_le hhy hym hyp (hDx3_yCont s hs) (hB₃₁ s hs)
  have hstep1 := centeredFirstDiff_order2_bound hhx hxm hx0 hxp hG_cd hG_bound
  have hG_d1 : iteratedDerivWithin 1 G (Icc L₁ R₁) x =
      (iteratedDerivWithin 1 (fun t ↦ W t (y + hy)) (Icc L₁ R₁) x -
        iteratedDerivWithin 1 (fun t ↦ W t (y - hy)) (Icc L₁ R₁) x) / (2 * hy) := by
    have hFy_cd1 : ∀ δ ∈ ({-hy, hy} : Set ℝ),
        ContDiffOn ℝ 1 (fun s ↦ Fy s δ) (Icc L₁ R₁) := fun δ hδ ↦ (hFy_cd δ hδ).of_le (by norm_num)
    have h1 := iteratedDerivWithin_centeredFirstDiff h₁ Fy hFy_cd1 hx0 (k := 1)
    simpa [G, Fy, sub_eq_add_neg] using h1
  have hstep2 := centeredFirstDiff_order2_bound hhy hym hy0 hyp (hySlice1 x hx0) hB₁₃
  have hlhs : (W (x + hx) (y + hy) - W (x + hx) (y - hy) - W (x - hx) (y + hy) +
      W (x - hx) (y - hy)) / (4 * hx * hy) = (G (x + hx) - G (x - hx)) / (2 * hx) := by
    simp only [G, Fy, sub_eq_add_neg]
    field_simp
    ring
  rw [hlhs]
  calc |(G (x + hx) - G (x - hx)) / (2 * hx) -
        iteratedDerivWithin 1 (fun r ↦ iteratedDerivWithin 1 (fun t ↦ W t r) (Icc L₁ R₁) x)
          (Icc L₂ R₂) y|
      = |((G (x + hx) - G (x - hx)) / (2 * hx) - iteratedDerivWithin 1 G (Icc L₁ R₁) x) +
        (iteratedDerivWithin 1 G (Icc L₁ R₁) x -
          iteratedDerivWithin 1 (fun r ↦ iteratedDerivWithin 1 (fun t ↦ W t r) (Icc L₁ R₁) x)
            (Icc L₂ R₂) y)| := by ring_nf
    _ ≤ |(G (x + hx) - G (x - hx)) / (2 * hx) - iteratedDerivWithin 1 G (Icc L₁ R₁) x| +
        |iteratedDerivWithin 1 G (Icc L₁ R₁) x -
          iteratedDerivWithin 1 (fun r ↦ iteratedDerivWithin 1 (fun t ↦ W t r) (Icc L₁ R₁) x)
            (Icc L₂ R₂) y| := abs_add_le _ _
    _ ≤ (M₃₁ / 2) * hx ^ 2 + (M₁₃ / 2) * hy ^ 2 := by
        refine add_le_add hstep1 ?_
        rw [hG_d1]
        exact hstep2

/-! ### Slice Helpers for `MemSmooth2D` and `MemSmooth3D` -/

private lemma contDiffOn_wordDeriv2D_x {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁)
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u)
    {ds : List Coord2D} {m : ℕ} (hx : ds.count .x + m ≤ px) (hy : ds.count .y ≤ py)
    (ht : ds.count .t ≤ pt) {y : ℝ} (hy_mem : y ∈ Icc L₂ R₂) {t : ℝ} (ht_mem : t ∈ Icc 0 T) :
    ContDiffOn ℝ m (fun x ↦ wordDeriv2D L₁ R₁ L₂ R₂ T ds u (x, y) t) (Icc L₁ R₁) :=
  (memSmooth2D_contDiffOn_x h₁ hu hx hy ht hy_mem ht_mem).1

private lemma iter_x_wordDeriv2D {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁)
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u) (m : ℕ) (hm : m ≤ px)
    {x : ℝ} (hx_mem : x ∈ Icc L₁ R₁) {y : ℝ} (hy_mem : y ∈ Icc L₂ R₂)
    {t : ℝ} (ht_mem : t ∈ Icc 0 T) :
    iteratedDerivWithin m (fun s ↦ u (s, y) t) (Icc L₁ R₁) x =
      wordDeriv2D L₁ R₁ L₂ R₂ T (List.replicate m Coord2D.x) u (x, y) t := by
  have h := (memSmooth2D_contDiffOn_x h₁ hu (ds := []) (m := m) (by simp; omega) (by simp)
    (by simp) hy_mem ht_mem).2 m le_rfl x hx_mem
  simpa only [wordDeriv2D_nil, List.append_nil] using h

private lemma iter_y_wordDeriv2D {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₂ : L₂ < R₂)
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u) (m : ℕ) (hm : m ≤ py)
    {x : ℝ} (hx_mem : x ∈ Icc L₁ R₁) {y : ℝ} (hy_mem : y ∈ Icc L₂ R₂)
    {t : ℝ} (ht_mem : t ∈ Icc 0 T) :
    iteratedDerivWithin m (fun r ↦ u (x, r) t) (Icc L₂ R₂) y =
      wordDeriv2D L₁ R₁ L₂ R₂ T (List.replicate m Coord2D.y) u (x, y) t := by
  have h := (memSmooth2D_contDiffOn_y h₂ hu (ds := []) (m := m) (by simp) (by simp; omega)
    (by simp) hx_mem ht_mem).2 m le_rfl y hy_mem
  simpa only [wordDeriv2D_nil, List.append_nil] using h

private lemma count_replicate_ne {a b : Coord2D} (h : b ≠ a) (n : ℕ) :
    List.count a (List.replicate n b) = 0 := by
  simp only [List.count_replicate, beq_iff_eq, h, ↓reduceIte]

private lemma iter_yx_wordDeriv2D {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂)
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u) (mx my : ℕ) (hmx : mx ≤ px) (hmy : my ≤ py)
    {x : ℝ} (hx_mem : x ∈ Icc L₁ R₁) {y : ℝ} (hy_mem : y ∈ Icc L₂ R₂)
    {t : ℝ} (ht_mem : t ∈ Icc 0 T) :
    iteratedDerivWithin my
        (fun q ↦ iteratedDerivWithin mx (fun w ↦ u (w, q) t) (Icc L₁ R₁) x) (Icc L₂ R₂) y =
      wordDeriv2D L₁ R₁ L₂ R₂ T (List.replicate my Coord2D.y ++ List.replicate mx Coord2D.x)
        u (x, y) t := by
  have hEq : EqOn
      (fun q ↦ iteratedDerivWithin mx (fun w ↦ u (w, q) t) (Icc L₁ R₁) x)
      (fun q ↦ wordDeriv2D L₁ R₁ L₂ R₂ T (List.replicate mx Coord2D.x) u (x, q) t)
      (Icc L₂ R₂) :=
    fun q hq ↦ iter_x_wordDeriv2D h₁ hu mx hmx hx_mem hq ht_mem
  rw [iteratedDerivWithin_congr hEq hy_mem]
  exact (memSmooth2D_contDiffOn_y h₂ hu (ds := List.replicate mx Coord2D.x) (m := my)
    (by rw [List.count_replicate_self]; exact hmx)
    (by rw [count_replicate_ne (by decide)]; omega)
    (by rw [count_replicate_ne (by decide)]; omega) hx_mem ht_mem).2
    my le_rfl y hy_mem

private lemma iter_xy_wordDeriv2D {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂)
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u) (my mx : ℕ) (hmy : my ≤ py) (hmx : mx ≤ px)
    {x : ℝ} (hx_mem : x ∈ Icc L₁ R₁) {y : ℝ} (hy_mem : y ∈ Icc L₂ R₂)
    {t : ℝ} (ht_mem : t ∈ Icc 0 T) :
    iteratedDerivWithin mx
        (fun q ↦ iteratedDerivWithin my (fun w ↦ u (q, w) t) (Icc L₂ R₂) y) (Icc L₁ R₁) x =
      wordDeriv2D L₁ R₁ L₂ R₂ T (List.replicate mx Coord2D.x ++ List.replicate my Coord2D.y)
        u (x, y) t := by
  have hEq : EqOn
      (fun q ↦ iteratedDerivWithin my (fun w ↦ u (q, w) t) (Icc L₂ R₂) y)
      (fun q ↦ wordDeriv2D L₁ R₁ L₂ R₂ T (List.replicate my Coord2D.y) u (q, y) t)
      (Icc L₁ R₁) :=
    fun q hq ↦ iter_y_wordDeriv2D h₂ hu my hmy hq hy_mem ht_mem
  rw [iteratedDerivWithin_congr hEq hx_mem]
  exact (memSmooth2D_contDiffOn_x h₁ hu (ds := List.replicate my Coord2D.y) (m := mx)
    (by rw [count_replicate_ne (by decide)]; omega)
    (by rw [List.count_replicate_self]; exact hmy)
    (by rw [count_replicate_ne (by decide)]; omega) hy_mem ht_mem).2
    mx le_rfl x hx_mem

private lemma contDiffOn_iter_x_slice2D {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂)
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u) (mx my : ℕ) (hmx : mx ≤ px) (hmy : my ≤ py)
    {x : ℝ} (hx_mem : x ∈ Icc L₁ R₁) {t : ℝ} (ht_mem : t ∈ Icc 0 T) :
    ContDiffOn ℝ my
      (fun r ↦ iteratedDerivWithin mx (fun q ↦ u (q, r) t) (Icc L₁ R₁) x) (Icc L₂ R₂) := by
  have hcd := (memSmooth2D_contDiffOn_y h₂ hu (ds := List.replicate mx Coord2D.x) (m := my)
    (by rw [List.count_replicate_self]; exact hmx)
    (by rw [count_replicate_ne (by decide)]; omega)
    (by rw [count_replicate_ne (by decide)]; omega) hx_mem ht_mem).1
  exact hcd.congr fun r hr ↦ iter_x_wordDeriv2D h₁ hu mx hmx hx_mem hr ht_mem

private lemma contDiffOn_iter_y_slice2D {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂)
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u) (my mx : ℕ) (hmy : my ≤ py) (hmx : mx ≤ px)
    {y : ℝ} (hy_mem : y ∈ Icc L₂ R₂) {t : ℝ} (ht_mem : t ∈ Icc 0 T) :
    ContDiffOn ℝ mx
      (fun r ↦ iteratedDerivWithin my (fun q ↦ u (r, q) t) (Icc L₂ R₂) y) (Icc L₁ R₁) := by
  have hcd := (memSmooth2D_contDiffOn_x h₁ hu (ds := List.replicate my Coord2D.y) (m := mx)
    (by rw [count_replicate_ne (by decide)]; omega)
    (by rw [List.count_replicate_self]; exact hmy)
    (by rw [count_replicate_ne (by decide)]; omega) hy_mem ht_mem).1
  exact hcd.congr fun r hr ↦ iter_y_wordDeriv2D h₂ hu my hmy hr hy_mem ht_mem

private lemma contDiffOn_u_x2D {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁)
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u) (mx : ℕ) (hmx : mx ≤ px)
    {r : ℝ} (hr : r ∈ Icc L₂ R₂) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiffOn ℝ mx (fun s ↦ u (s, r) t) (Icc L₁ R₁) :=
  (contDiffOn_wordDeriv2D_x h₁ hu (ds := []) (by rw [List.count_nil, zero_add]; exact hmx)
    (by simp) (by simp) hr ht).congr
    fun s _ ↦ (congrFun (congrFun (wordDeriv2D_nil L₁ R₁ L₂ R₂ T u) (s, r)) t).symm

private lemma contDiffOn_u_y2D {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₂ : L₂ < R₂)
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u) (my : ℕ) (hmy : my ≤ py)
    {r : ℝ} (hr : r ∈ Icc L₁ R₁) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiffOn ℝ my (fun s ↦ u (r, s) t) (Icc L₂ R₂) :=
  ((memSmooth2D_contDiffOn_y h₂ hu (ds := []) (m := my)
    (by simp) (by rw [List.count_nil, zero_add]; exact hmy) (by simp) hr ht).1).congr
    fun s _ ↦ (congrFun (congrFun (wordDeriv2D_nil L₁ R₁ L₂ R₂ T u) (r, s)) t).symm

private lemma iter_yx_bound2D {L₁ R₁ L₂ R₂ T : ℝ} {px py pt : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂)
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u) (mx my : ℕ) (hmx : mx ≤ px) (hmy : my ≤ py)
    {M : ℝ}
    (hM : ∀ q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T,
      |wordDeriv2D L₁ R₁ L₂ R₂ T (List.replicate my Coord2D.y ++ List.replicate mx Coord2D.x)
        u q.1 q.2| ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) {s : ℝ} (hs : s ∈ Icc L₁ R₁) {r : ℝ} (hr : r ∈ Icc L₂ R₂) :
    |iteratedDerivWithin my
      (fun q ↦ iteratedDerivWithin mx (fun w ↦ u (w, q) t) (Icc L₁ R₁) s) (Icc L₂ R₂) r| ≤ M := by
  rw [iter_yx_wordDeriv2D h₁ h₂ hu mx my hmx hmy hs hr ht]
  exact hM ((s, r), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hs, hr⟩, ht⟩)

private lemma gridCoord_succ_pred {L R : ℝ} (m : ℕ) (i : ℤ) :
    gridCoord L R m (i - 1) = gridCoord L R m i - gridStep L R m ∧
      gridCoord L R m (i + 1) = gridCoord L R m i + gridStep L R m := by
  refine ⟨?_, ?_⟩
  · rw [show (i - 1 : ℤ) = i + (-1 : ℤ) by ring, gridCoord_add_int]; simp; ring
  · rw [show (i + 1 : ℤ) = i + (1 : ℤ) by ring, gridCoord_add_int]; simp

private lemma quad_max_combo {a b A x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hcore : A ≤ a * x + b * y) : A ≤ max a b * (x + y) := by
  have ha : a ≤ max a b := le_max_left a b
  have hb : b ≤ max a b := le_max_right a b
  calc A ≤ a * x + b * y := hcore
    _ ≤ max a b * x + max a b * y := by gcongr
    _ = max a b * (x + y) := by ring

private lemma omega2D_node_geometry {L₁ R₁ L₂ R₂ T : ℝ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    {m₁ m₂ n : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hn : 0 < n) {k : ℕ} (hk : k ≤ n)
    {i j : ℤ} (hij : (i, j) ∈ omega2D m₁ m₂) :
    0 < gridStep L₁ R₁ m₁ ∧ 0 < gridStep L₂ R₂ m₂ ∧
      (gridCoord L₁ R₁ m₁ i - gridStep L₁ R₁ m₁ ∈ Icc L₁ R₁ ∧
        gridCoord L₁ R₁ m₁ i ∈ Icc L₁ R₁ ∧
        gridCoord L₁ R₁ m₁ i + gridStep L₁ R₁ m₁ ∈ Icc L₁ R₁) ∧
      (gridCoord L₂ R₂ m₂ j - gridStep L₂ R₂ m₂ ∈ Icc L₂ R₂ ∧
        gridCoord L₂ R₂ m₂ j ∈ Icc L₂ R₂ ∧
        gridCoord L₂ R₂ m₂ j + gridStep L₂ R₂ m₂ ∈ Icc L₂ R₂) ∧
      gridTime T n k ∈ Icc 0 T := by
  rw [mem_omega2D_iff] at hij
  exact ⟨gridStep_pos h₁ hm₁, gridStep_pos h₂ hm₂,
    interior_gridCoord_triple h₁.le hij.1.1 hij.1.2,
    interior_gridCoord_triple h₂.le hij.2.1 hij.2.2,
    gridTime_mem_Icc hT.le hn hk⟩

private lemma crossDiff2D_bound_of_core {L₁ R₁ L₂ R₂ T : ℝ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (op : ℝ → ℝ → ((ℤ × ℤ) → ℝ) → (ℤ × ℤ) → ℝ)
    (w : List Coord2D) (A B : ℝ)
    (hstep : ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n →
      ∀ (k : ℕ), k ≤ n → ∀ i j : ℤ, (i, j) ∈ omega2D m₁ m₂ →
        0 < gridStep L₁ R₁ m₁ → 0 < gridStep L₂ R₂ m₂ →
        gridCoord L₁ R₁ m₁ i - gridStep L₁ R₁ m₁ ∈ Icc L₁ R₁ →
        gridCoord L₁ R₁ m₁ i ∈ Icc L₁ R₁ →
        gridCoord L₁ R₁ m₁ i + gridStep L₁ R₁ m₁ ∈ Icc L₁ R₁ →
        gridCoord L₂ R₂ m₂ j - gridStep L₂ R₂ m₂ ∈ Icc L₂ R₂ →
        gridCoord L₂ R₂ m₂ j ∈ Icc L₂ R₂ →
        gridCoord L₂ R₂ m₂ j + gridStep L₂ R₂ m₂ ∈ Icc L₂ R₂ →
        gridTime T n k ∈ Icc 0 T →
        |op (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂)
            (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) (i, j) -
          wordDeriv2D L₁ R₁ L₂ R₂ T w u
            (gridCoord L₁ R₁ m₁ i, gridCoord L₂ R₂ m₂ j) (gridTime T n k)| ≤
          A * gridStep L₁ R₁ m₁ ^ 2 + B * gridStep L₂ R₂ m₂ ^ 2)
    (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n →
      ∀ (k : ℕ), k ≤ n → ∀ ij ∈ omega2D m₁ m₂,
        |op (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂)
            (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) ij -
          wordDeriv2D L₁ R₁ L₂ R₂ T w u
            (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij) (gridTime T n k)| ≤
          C * (gridStep L₁ R₁ m₁ ^ 2 + gridStep L₂ R₂ m₂ ^ 2) := by
  refine ⟨max A B, le_max_of_le_right hB, ?_⟩
  rintro m₁ m₂ n hm₁ hm₂ hn k hk ⟨i, j⟩ hij
  obtain ⟨hhx, hhy, ⟨hxm, hx0, hxp⟩, ⟨hym, hy0, hyp⟩, ht0⟩ :=
    omega2D_node_geometry h₁ h₂ hT hm₁ hm₂ hn hk hij
  have hgp : gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ (i, j) =
      (gridCoord L₁ R₁ m₁ i, gridCoord L₂ R₂ m₂ j) := gridPoint2D_def _ _ _ _ _ _ _
  rw [hgp]
  exact quad_max_combo (sq_nonneg _) (sq_nonneg _)
    (hstep m₁ m₂ n hm₁ hm₂ hn k hk i j hij hhx hhy hxm hx0 hxp hym hy0 hyp ht0)

/-! ### 2D Cross-Difference Remainder Bounds on `MemC664` -/

/-- Under `MemC664`, there exists `C ≥ 0` independent of `(m₁, m₂, n, i, j, k)` such that
$|\delta_x^2 \delta_y^2 U_{ij}^k - u_{xxyy}(\mathbf{x}_{ij}, t_k)| \le C (h_x^2 + h_y^2)$ on `ω`. -/
theorem crossDiff2D_δxSq_δySq_bound {L₁ R₁ L₂ R₂ T : ℝ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hu : MemC664 L₁ R₁ L₂ R₂ T u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n →
      ∀ (k : ℕ), k ≤ n → ∀ ij ∈ omega2D m₁ m₂,
        |δxSq (gridStep L₁ R₁ m₁) (fun p ↦ δySq (gridStep L₂ R₂ m₂)
            (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) p) ij -
          wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .x, .x] u
            (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij) (gridTime T n k)| ≤
          C * (gridStep L₁ R₁ m₁ ^ 2 + gridStep L₂ R₂ m₂ ^ 2) := by
  have hu' : MemSmooth2D L₁ R₁ L₂ R₂ T 6 6 4 u := memC664_iff.mp hu
  obtain ⟨M₄₂, _, hM₄₂⟩ :=
    wordDeriv2D_bound hu' [.y, .y, .x, .x, .x, .x] (by decide) (by decide) (by decide)
  obtain ⟨M₂₄, hM₂₄_nonneg, hM₂₄⟩ :=
    wordDeriv2D_bound hu' [.y, .y, .y, .y, .x, .x] (by decide) (by decide) (by decide)
  refine crossDiff2D_bound_of_core h₁ h₂ hT
    (fun hx hy g p ↦ δxSq hx (fun q ↦ δySq hy g q) p) [.y, .y, .x, .x]
    ((2 / 3 : ℝ) * M₄₂) (M₂₄ / 3)
    (fun m₁ m₂ n _ _ _ k _ i j _ hhx hhy hxm hx0 hxp hym hy0 hyp ht0 ↦ ?_) (by positivity)
  set x := gridCoord L₁ R₁ m₁ i; set y := gridCoord L₂ R₂ m₂ j
  set hx := gridStep L₁ R₁ m₁; set hy := gridStep L₂ R₂ m₂; set t := gridTime T n k
  have hcore := crossDiff_δxSq_δySq_core (fun s r ↦ u (s, r) t) h₁ h₂ hhx hhy
    hxm hx0 hxp hym hy0 hyp
    (fun _ hr ↦ contDiffOn_u_x2D h₁ hu' 4 (by decide) hr ht0)
    (fun _ hs ↦ contDiffOn_iter_x_slice2D h₁ h₂ hu' 2 4 (by decide) (by decide) hs ht0)
    (fun _ hs ↦ contDiffOn_iter_x_slice2D h₁ h₂ hu' 4 2 (by decide) (by decide) hs ht0)
    (fun _ hs _ hr ↦ iter_yx_bound2D h₁ h₂ hu' 4 2 (by decide) (by decide) hM₄₂ ht0 hs hr)
    (fun _ hr ↦ iter_yx_bound2D h₁ h₂ hu' 2 4 (by decide) (by decide) hM₂₄ ht0 hx0 hr)
  obtain ⟨hm1, hp1⟩ := gridCoord_succ_pred m₁ i
  obtain ⟨hm2, hp2⟩ := gridCoord_succ_pred m₂ j
  have hdisc : δxSq hx (fun p ↦ δySq hy (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) p) (i, j) =
      ((u (x + hx, y + hy) t - 2 * u (x + hx, y) t + u (x + hx, y - hy) t) -
        2 * (u (x, y + hy) t - 2 * u (x, y) t + u (x, y - hy) t) +
        (u (x - hx, y + hy) t - 2 * u (x - hx, y) t + u (x - hx, y - hy) t)) /
        (hx ^ 2 * hy ^ 2) := by
    simp only [δxSq_apply, δySq_apply, sampleGrid2D_apply, gridPoint2D_def, x, y, hx, hy, t]
    rw [hm1, hp1, hm2, hp2]; ring
  have hw : wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .x, .x] u (x, y) t = _ :=
    (iter_yx_wordDeriv2D h₁ h₂ hu' 2 2 (by decide) (by decide) hx0 hy0 ht0).symm
  rw [hdisc, hw]
  exact hcore

/-- Under `MemC664`, there exists `C ≥ 0` independent of `(m₁, m₂, n, i, j, k)` such that
$|\delta_x^2 \Delta_y U_{ij}^k - u_{xxy}(\mathbf{x}_{ij}, t_k)| \le C (h_x^2 + h_y^2)$ on `ω`. -/
theorem crossDiff2D_δxSq_Δy_bound {L₁ R₁ L₂ R₂ T : ℝ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hu : MemC664 L₁ R₁ L₂ R₂ T u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n →
      ∀ (k : ℕ), k ≤ n → ∀ ij ∈ omega2D m₁ m₂,
        |δxSq (gridStep L₁ R₁ m₁) (fun p ↦ ΔyCentered (gridStep L₂ R₂ m₂)
            (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) p) ij -
          wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .x, .x] u
            (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij) (gridTime T n k)| ≤
          C * (gridStep L₁ R₁ m₁ ^ 2 + gridStep L₂ R₂ m₂ ^ 2) := by
  have hu' : MemSmooth2D L₁ R₁ L₂ R₂ T 6 6 4 u := memC664_iff.mp hu
  obtain ⟨M₄₁, _, hM₄₁⟩ :=
    wordDeriv2D_bound hu' [.y, .x, .x, .x, .x] (by decide) (by decide) (by decide)
  obtain ⟨M₂₃, hM₂₃_nonneg, hM₂₃⟩ :=
    wordDeriv2D_bound hu' [.y, .y, .y, .x, .x] (by decide) (by decide) (by decide)
  refine crossDiff2D_bound_of_core h₁ h₂ hT
    (fun hx hy g p ↦ δxSq hx (fun q ↦ ΔyCentered hy g q) p) [.y, .x, .x]
    (M₄₁ / 3) (M₂₃ / 2)
    (fun m₁ m₂ n _ _ _ k _ i j _ hhx hhy hxm hx0 hxp hym hy0 hyp ht0 ↦ ?_) (by positivity)
  set x := gridCoord L₁ R₁ m₁ i; set y := gridCoord L₂ R₂ m₂ j
  set hx := gridStep L₁ R₁ m₁; set hy := gridStep L₂ R₂ m₂; set t := gridTime T n k
  have hcore := crossDiff_δxSq_Δy_core (fun s r ↦ u (s, r) t) h₁ h₂ hhx hhy
    hxm hx0 hxp hym hy0 hyp
    (fun _ hr ↦ contDiffOn_u_x2D h₁ hu' 4 (by decide) hr ht0)
    (fun _ hs ↦ contDiffOn_iter_x_slice2D h₁ h₂ hu' 2 3 (by decide) (by decide) hs ht0)
    (fun _ hs ↦ contDiffOn_iter_x_slice2D h₁ h₂ hu' 4 1 (by decide) (by decide) hs ht0)
    (fun _ hs _ hr ↦ iter_yx_bound2D h₁ h₂ hu' 4 1 (by decide) (by decide) hM₄₁ ht0 hs hr)
    (fun _ hr ↦ iter_yx_bound2D h₁ h₂ hu' 2 3 (by decide) (by decide) hM₂₃ ht0 hx0 hr)
  obtain ⟨hm1, hp1⟩ := gridCoord_succ_pred m₁ i
  obtain ⟨hm2, hp2⟩ := gridCoord_succ_pred m₂ j
  have hdisc : δxSq hx (fun p ↦ ΔyCentered hy (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) p)
      (i, j) =
      ((u (x + hx, y + hy) t - u (x + hx, y - hy) t) -
        2 * (u (x, y + hy) t - u (x, y - hy) t) +
        (u (x - hx, y + hy) t - u (x - hx, y - hy) t)) / (2 * hx ^ 2 * hy) := by
    simp only [δxSq_apply, ΔyCentered_apply, sampleGrid2D_apply, gridPoint2D_def, x, y, hx, hy, t]
    rw [hm1, hp1, hm2, hp2]; ring
  have hw : wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .x, .x] u (x, y) t = _ :=
    (iter_yx_wordDeriv2D h₁ h₂ hu' 2 1 (by decide) (by decide) hx0 hy0 ht0).symm
  rw [hdisc, hw]
  exact hcore

/-- Under `MemC664`, there exists `C ≥ 0` independent of `(m₁, m₂, n, i, j, k)` such that
$|\delta_y^2 \Delta_x U_{ij}^k - u_{xyy}(\mathbf{x}_{ij}, t_k)| \le C (h_x^2 + h_y^2)$ on `ω`. -/
theorem crossDiff2D_δySq_Δx_bound {L₁ R₁ L₂ R₂ T : ℝ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hu : MemC664 L₁ R₁ L₂ R₂ T u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n →
      ∀ (k : ℕ), k ≤ n → ∀ ij ∈ omega2D m₁ m₂,
        |δySq (gridStep L₂ R₂ m₂) (fun p ↦ ΔxCentered (gridStep L₁ R₁ m₁)
            (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) p) ij -
          wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .y, .y] u
            (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij) (gridTime T n k)| ≤
          C * (gridStep L₁ R₁ m₁ ^ 2 + gridStep L₂ R₂ m₂ ^ 2) := by
  have hu' : MemSmooth2D L₁ R₁ L₂ R₂ T 6 6 4 u := memC664_iff.mp hu
  obtain ⟨M₁₄, _, hM₁₄⟩ :=
    wordDeriv2D_bound hu' [.x, .y, .y, .y, .y] (by decide) (by decide) (by decide)
  obtain ⟨M₃₂, hM₃₂_nonneg, hM₃₂⟩ :=
    wordDeriv2D_bound hu' [.x, .x, .x, .y, .y] (by decide) (by decide) (by decide)
  refine crossDiff2D_bound_of_core h₁ h₂ hT
    (fun hx hy g p ↦ δySq hy (fun q ↦ ΔxCentered hx g q) p) [.x, .y, .y]
    (M₃₂ / 2) (M₁₄ / 3)
    (fun m₁ m₂ n _ _ _ k _ i j _ hhx hhy hxm hx0 hxp hym hy0 hyp ht0 ↦ ?_) (by positivity)
  set x := gridCoord L₁ R₁ m₁ i; set y := gridCoord L₂ R₂ m₂ j
  set hx := gridStep L₁ R₁ m₁; set hy := gridStep L₂ R₂ m₂; set t := gridTime T n k
  have hB₁₄ : ∀ s ∈ Icc L₂ R₂, ∀ r ∈ Icc L₁ R₁,
      |iteratedDerivWithin 1
        (fun q ↦ iteratedDerivWithin 4 (fun w ↦ u (q, w) t) (Icc L₂ R₂) s) (Icc L₁ R₁) r|
        ≤ M₁₄ := fun s hs r hr ↦ by
    rw [iter_xy_wordDeriv2D h₁ h₂ hu' 4 1 (by decide) (by decide) hr hs ht0]
    exact hM₁₄ ((r, s), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hr, hs⟩, ht0⟩)
  have hB₃₂ : ∀ r ∈ Icc L₁ R₁,
      |iteratedDerivWithin 3
        (fun q ↦ iteratedDerivWithin 2 (fun w ↦ u (q, w) t) (Icc L₂ R₂) y) (Icc L₁ R₁) r|
        ≤ M₃₂ := fun r hr ↦ by
    rw [iter_xy_wordDeriv2D h₁ h₂ hu' 2 3 (by decide) (by decide) hr hy0 ht0]
    exact hM₃₂ ((r, y), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hr, hy0⟩, ht0⟩)
  have hcore := crossDiff_δxSq_Δy_core (fun s r ↦ u (r, s) t) h₂ h₁ hhy hhx
    hym hy0 hyp hxm hx0 hxp (fun _ hr ↦ contDiffOn_u_y2D h₂ hu' 4 (by decide) hr ht0)
    (fun _ hs ↦ contDiffOn_iter_y_slice2D h₁ h₂ hu' 2 3 (by decide) (by decide) hs ht0)
    (fun _ hs ↦ contDiffOn_iter_y_slice2D h₁ h₂ hu' 4 1 (by decide) (by decide) hs ht0)
    hB₁₄ hB₃₂
  obtain ⟨hm1, hp1⟩ := gridCoord_succ_pred m₁ i
  obtain ⟨hm2, hp2⟩ := gridCoord_succ_pred m₂ j
  have hdisc : δySq hy (fun p ↦ ΔxCentered hx (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) p)
      (i, j) =
      ((u (x + hx, y + hy) t - u (x - hx, y + hy) t) -
        2 * (u (x + hx, y) t - u (x - hx, y) t) +
        (u (x + hx, y - hy) t - u (x - hx, y - hy) t)) / (2 * hy ^ 2 * hx) := by
    simp only [δySq_apply, ΔxCentered_apply, sampleGrid2D_apply, gridPoint2D_def, x, y, hx, hy, t]
    rw [hm1, hp1, hm2, hp2]; ring
  have hw : wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .y, .y] u (x, y) t = _ :=
    (iter_xy_wordDeriv2D h₁ h₂ hu' 2 1 (by decide) (by decide) hx0 hy0 ht0).symm
  rw [hdisc, hw]
  linarith [hcore]

/-- Under `MemC664`, there exists `C ≥ 0` independent of `(m₁, m₂, n, i, j, k)` such that
$|\Delta_x \Delta_y U_{ij}^k - u_{xy}(\mathbf{x}_{ij}, t_k)| \le C (h_x^2 + h_y^2)$ on `ω`. -/
theorem crossDiff2D_Δx_Δy_bound {L₁ R₁ L₂ R₂ T : ℝ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hu : MemC664 L₁ R₁ L₂ R₂ T u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n →
      ∀ (k : ℕ), k ≤ n → ∀ ij ∈ omega2D m₁ m₂,
        |ΔxCentered (gridStep L₁ R₁ m₁) (fun p ↦ ΔyCentered (gridStep L₂ R₂ m₂)
            (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) p) ij -
          wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .x] u
            (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij) (gridTime T n k)| ≤
          C * (gridStep L₁ R₁ m₁ ^ 2 + gridStep L₂ R₂ m₂ ^ 2) := by
  have hu' : MemSmooth2D L₁ R₁ L₂ R₂ T 6 6 4 u := memC664_iff.mp hu
  obtain ⟨M₃₁, _, hM₃₁⟩ :=
    wordDeriv2D_bound hu' [.y, .x, .x, .x] (by decide) (by decide) (by decide)
  obtain ⟨M₁₃, hM₁₃_nonneg, hM₁₃⟩ :=
    wordDeriv2D_bound hu' [.y, .y, .y, .x] (by decide) (by decide) (by decide)
  refine crossDiff2D_bound_of_core h₁ h₂ hT
    (fun hx hy g p ↦ ΔxCentered hx (fun q ↦ ΔyCentered hy g q) p) [.y, .x]
    (M₃₁ / 2) (M₁₃ / 2)
    (fun m₁ m₂ n _ _ _ k _ i j _ hhx hhy hxm hx0 hxp hym hy0 hyp ht0 ↦ ?_) (by positivity)
  set x := gridCoord L₁ R₁ m₁ i; set y := gridCoord L₂ R₂ m₂ j
  set hx := gridStep L₁ R₁ m₁; set hy := gridStep L₂ R₂ m₂; set t := gridTime T n k
  have hcore := crossDiff_Δx_Δy_core (fun s r ↦ u (s, r) t) h₁ h₂ hhx hhy
    hxm hx0 hxp hym hy0 hyp
    (fun _ hr ↦ contDiffOn_u_x2D h₁ hu' 3 (by decide) hr ht0)
    (fun _ hs ↦ contDiffOn_iter_x_slice2D h₁ h₂ hu' 1 3 (by decide) (by decide) hs ht0)
    (fun _ hs ↦ contDiffOn_iter_x_slice2D h₁ h₂ hu' 3 1 (by decide) (by decide) hs ht0)
    (fun _ hs _ hr ↦ iter_yx_bound2D h₁ h₂ hu' 3 1 (by decide) (by decide) hM₃₁ ht0 hs hr)
    (fun _ hr ↦ iter_yx_bound2D h₁ h₂ hu' 1 3 (by decide) (by decide) hM₁₃ ht0 hx0 hr)
  obtain ⟨hm1, hp1⟩ := gridCoord_succ_pred m₁ i
  obtain ⟨hm2, hp2⟩ := gridCoord_succ_pred m₂ j
  have hdisc : ΔxCentered hx (fun p ↦ ΔyCentered hy (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) p)
      (i, j) =
      (u (x + hx, y + hy) t - u (x + hx, y - hy) t - u (x - hx, y + hy) t +
        u (x - hx, y - hy) t) / (4 * hx * hy) := by
    simp only [ΔxCentered_apply, ΔyCentered_apply, sampleGrid2D_apply,
      gridPoint2D_def, x, y, hx, hy, t]
    rw [hm1, hp1, hm2, hp2]; ring
  have hw : wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .x] u (x, y) t = _ :=
    (iter_yx_wordDeriv2D h₁ h₂ hu' 1 1 (by decide) (by decide) hx0 hy0 ht0).symm
  rw [hdisc, hw]
  exact hcore

end Papers.arxiv_2205_05864

