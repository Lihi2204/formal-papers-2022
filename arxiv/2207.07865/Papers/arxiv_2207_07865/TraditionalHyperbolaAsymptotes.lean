module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emily Frost, Dylan Helliwell, and Suki Shergill, "A new perspective on taxicab conic sections",
arXiv:2207.07865, https://arxiv.org/abs/2207.07865. Original paper copyright (c) 2022 Emily
Frost, Dylan Helliwell, and Suki Shergill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_07865.TraditionalConics
import Mathlib.Tactic.FinCases

/-!
# Section 6.4: Asymptotic Ray and Quadrant Obstructions for Taxicab Cones

Global and directional `infDist` bounds, ray slope constraints, and branch/quadrant impossibility
lemmas for nondegenerate taxicab cone slices in Section 6.4 of *A new perspective on taxicab conic
sections* (`arXiv:2207.07865`) under standard Lean axioms.

## Main declarations

* `coneLinearVal_ne_zero_on_slice`, `continuous_coneLinearVal_local`, `nonhoriz_rescale`
* `infDist_taxicabLine_vertical_lower_all`, `infDist_taxicabLine_horizontal_lower_all`,
  `infDist_taxicabLine_vertical_bounds_of_le`, `infDist_taxicabLine_horizontal_bounds_of_le`
* `vertical_ray_A1_ne_zero`, `horizontal_ray_A0_ne_zero`,
  `abs_A1_eq_of_vertical_ray`, `abs_A0_eq_of_horizontal_ray`
* `one_branch_vertical_rays_not_subset_taxicabCone`, `not_quadrant_subset_taxicabCone`,
  `extreme_of_branch_mem_vertices_of_taxicabCone_inter`,
  `nonhoriz_two_branch_extreme_contradiction`
-/

public section

namespace Papers.arxiv_2207_07865

open Metric Set

section HyperbolaAsymptotics

private lemma taxicabLine_closed_mem {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha : a ≠ 0)
    (hdist : Metric.infDist x (taxicabLine a) = 0) : ∃ t : ℝ, t • a = x := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, a k ≠ 0 := by
    by_contra h; push Not at h; exact ha (by ext i; exact h i)
  refine ⟨x k / a k, ?_⟩
  by_contra hne
  have hpos : 0 < dist x ((x k / a k) • a) := dist_pos.mpr (Ne.symm hne)
  have hak : 0 < |a k| := abs_pos.mpr hk
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  obtain ⟨_, ⟨s, rfl⟩, hy⟩ := (Metric.infDist_lt_iff (taxicabLine_nonempty a)).mp
    (by rw [hdist]; exact div_pos hpos (by positivity : 0 < 1 + ‖a‖ / |a k|))
  have hsk : |x k - linePoint a s k| ≤ dist x (linePoint a s) := by
    simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (x - linePoint a s) k
  have hts : |x k / a k - s| * |a k| ≤ dist x (linePoint a s) := by
    rw [← abs_mul, show (x k / a k - s) * a k = x k - linePoint a s k by
      rw [linePoint_apply]; field_simp [hk]]
    exact hsk
  have hts_dist : dist (linePoint a s) ((x k / a k) • a) ≤
      (‖a‖ / |a k|) * dist x (linePoint a s) := by
    rw [dist_eq_norm, linePoint_def, ← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm]
    calc |x k / a k - s| * ‖a‖ ≤ (dist x (linePoint a s) / |a k|) * ‖a‖ :=
          mul_le_mul_of_nonneg_right ((le_div_iff₀ hak).mpr hts) ha_pos.le
      _ = (‖a‖ / |a k|) * dist x (linePoint a s) := by ring
  have hmul : (1 + ‖a‖ / |a k|) * dist x (linePoint a s) < dist x ((x k / a k) • a) :=
    (mul_lt_mul_of_pos_left hy (by positivity)).trans_eq (by field_simp)
  linarith only [dist_triangle x (linePoint a s) ((x k / a k) • a), hts_dist, hmul]

lemma coneLinearVal_ne_zero_on_slice {a A x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha : a ≠ 0) (hA : A ≠ 0) (hdeg : IsNondegenerateCone A a) {κ : ℝ}
    (hx : x ∈ taxicabCone a A κ ∩ slicingPlane) : coneLinearVal A x ≠ 0 := by
  intro hz
  have hd_line : Metric.infDist x (taxicabLine a) = 0 := by
    rw [mem_taxicabCone_iff.mp hx.1, infDist_taxicabPlane_eq_div_planeMaxNorm hA, hz,
      abs_zero, zero_div, mul_zero]
  obtain ⟨t, rfl⟩ := taxicabLine_closed_mem ha hd_line
  rw [coneLinearVal_smul] at hz
  rcases mul_eq_zero.mp hz with rfl | h0
  · have h2 := mem_slicingPlane_iff.mp hx.2; simp at h2
  · exact (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg h0

lemma continuous_coneLinearVal_local (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    Continuous (coneLinearVal A) := by
  have h : coneLinearVal A = fun x ↦ A 0 * x 0 + A 1 * x 1 + A 2 * x 2 := by
    ext x; exact coneLinearVal_def A x
  rw [h]; fun_prop

lemma nonhoriz_rescale {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 ≠ 0) (hdeg : IsNondegenerateCone A a) (κ : ℝ) :
    ((a 2)⁻¹ • a) 2 = 1 ∧ IsNondegenerateCone A ((a 2)⁻¹ • a) ∧
      taxicabCone ((a 2)⁻¹ • a) A κ = taxicabCone a A κ := by
  refine ⟨by simp [inv_mul_cancel₀ ha2], ?_, taxicabCone_smul_line κ (inv_ne_zero ha2)⟩
  rw [isNondegenerateCone_iff_coneLinearVal_ne_zero, coneLinearVal_smul]
  exact mul_ne_zero (inv_ne_zero ha2) ((isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg)

private lemma real_vertical_lower (a1 y s : ℝ) :
    |y| / (2 * (|a1| + 1)) - 1 ≤ |y - s * a1| + |1 - s| := by
  set c : ℝ := |a1| + 1
  rcases le_total (|s| * c) (|y| / 2) with hs | hs
  · have hsa1 : |s| * |a1| ≤ |y| / 2 :=
      (mul_le_mul_of_nonneg_left (by dsimp [c]; linarith) (abs_nonneg s)).trans hs
    have hy_sub : |y| - |s| * |a1| ≤ |y - s * a1| := by
      simpa [abs_mul] using abs_sub_abs_le_abs_sub y (s * a1)
    have hdiv := div_le_div_of_nonneg_left (abs_nonneg y) zero_lt_two
      (by dsimp [c]; linarith [abs_nonneg a1] : 2 ≤ 2 * c)
    linarith [abs_nonneg (1 - s)]
  · have hlt : |y| / (2 * c) ≤ |s| :=
      (div_le_iff₀ (by dsimp [c]; linarith [abs_nonneg a1])).mpr (by linarith)
    have hs1 : |s| - 1 ≤ |1 - s| := by
      simpa [abs_sub_comm 1 s] using abs_sub_abs_le_abs_sub s 1
    linarith [abs_nonneg (y - s * a1)]

private lemma real_vertical_bound_of_le {a0 a1 : ℝ} (hle : |a1| ≤ |a0| + 1) (x y s : ℝ) :
    |y| - (|x| + 1) ≤ |x - s * a0| + |y - s * a1| + |1 - s| := by
  have hx : |s| * |a0| - |x| ≤ |x - s * a0| := by
    simpa [abs_mul, abs_sub_comm x (s * a0)] using abs_sub_abs_le_abs_sub (s * a0) x
  have hy : |y| - |s| * |a1| ≤ |y - s * a1| := by
    simpa [abs_mul] using abs_sub_abs_le_abs_sub y (s * a1)
  have hs : |s| - 1 ≤ |1 - s| := by
    simpa [abs_sub_comm 1 s] using abs_sub_abs_le_abs_sub s 1
  linarith [mul_nonneg (abs_nonneg s) (by linarith : 0 ≤ |a0| + 1 - |a1|)]

private lemma infDist_taxicabLine_ge_of_forall {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    {x y B : ℝ} (h : ∀ s : ℝ, B ≤ |x - s * a 0| + |y - s * a 1| + |1 - s|) :
    B ≤ Metric.infDist (mkVec3 x y 1) (taxicabLine a) := by
  refine (Metric.le_infDist (taxicabLine_nonempty a)).mpr ?_; rintro _ ⟨s, rfl⟩
  rw [dist_taxicab_fin3]
  simp only [mkVec3_zero, mkVec3_one, mkVec3_two, linePoint_apply, ha2, mul_one]; exact h s

private lemma infDist_taxicabLine_le_one {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (x y : ℝ) :
    Metric.infDist (mkVec3 x y 1) (taxicabLine a) ≤ |x - a 0| + |y - a 1| := by
  have hle1 := Metric.infDist_le_dist_of_mem (linePoint_mem_taxicabLine a 1) (x := mkVec3 x y 1)
  rw [dist_taxicab_fin3] at hle1; simpa [linePoint_apply, ha2] using hle1

lemma infDist_taxicabLine_vertical_lower_all {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (x y : ℝ) :
    |y| / (2 * (|a 1| + 1)) - 1 ≤ Metric.infDist (mkVec3 x y 1) (taxicabLine a) :=
  infDist_taxicabLine_ge_of_forall ha2 fun s ↦ by
    linarith [real_vertical_lower (a 1) y s, abs_nonneg (x - s * a 0)]

lemma infDist_taxicabLine_horizontal_lower_all {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (x y : ℝ) :
    |x| / (2 * (|a 0| + 1)) - 1 ≤ Metric.infDist (mkVec3 x y 1) (taxicabLine a) :=
  infDist_taxicabLine_ge_of_forall ha2 fun s ↦ by
    linarith [real_vertical_lower (a 0) x s, abs_nonneg (y - s * a 1)]

lemma infDist_taxicabLine_vertical_bounds_of_le {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hle : |a 1| ≤ |a 0| + 1) (x y : ℝ) :
    |y| - (|x| + 1) ≤ Metric.infDist (mkVec3 x y 1) (taxicabLine a) ∧
      Metric.infDist (mkVec3 x y 1) (taxicabLine a) ≤ |x - a 0| + |y - a 1| :=
  ⟨infDist_taxicabLine_ge_of_forall ha2 (real_vertical_bound_of_le hle x y),
    infDist_taxicabLine_le_one ha2 x y⟩

lemma infDist_taxicabLine_horizontal_bounds_of_le {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hle : |a 0| ≤ |a 1| + 1) (x y : ℝ) :
    |x| - (|y| + 1) ≤ Metric.infDist (mkVec3 x y 1) (taxicabLine a) ∧
      Metric.infDist (mkVec3 x y 1) (taxicabLine a) ≤ |x - a 0| + |y - a 1| :=
  ⟨infDist_taxicabLine_ge_of_forall ha2 fun s ↦ by
    linarith [real_vertical_bound_of_le hle y x s], infDist_taxicabLine_le_one ha2 x y⟩

private lemma linear_growth_absurd (α β : ℝ) (hα : 0 < α)
    (hbnd : ∀ t : ℝ, 0 ≤ t → α * t ≤ β) : False := by
  have h := hbnd (max 0 ((β + 1) / α)) (le_max_left _ _)
  have hm := (div_le_iff₀ hα).mp (le_max_right 0 ((β + 1) / α))
  linarith

private lemma abs_slope_eq_of_ray_sandwich {M κ m b C₁ C₂ : ℝ} (hM : 0 < M) (hκ : 0 < κ)
    (hbnd : ∀ t : ℝ, 0 ≤ t →
      t - C₁ ≤ κ * |m * t + b| / M ∧ κ * |m * t + b| / M ≤ t + C₂) :
    |m| = M / κ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine linear_growth_absurd (1 - κ * |m| / M) (C₁ + κ * |b| / M)
      (by rw [sub_pos, div_lt_one hM, mul_comm]; exact (lt_div_iff₀ hκ).mp hlt) fun t ht0 ↦ ?_
    have htri : |m * t + b| ≤ |m| * t + |b| := by
      simpa [abs_mul, abs_of_nonneg ht0] using abs_add_le (m * t) b
    have hdiv : κ * |m * t + b| / M ≤ (κ * |m| / M) * t + κ * |b| / M := by
      rw [div_le_iff₀ hM, add_mul, mul_right_comm _ t, div_mul_cancel₀ _ hM.ne',
        div_mul_cancel₀ _ hM.ne']; nlinarith [hκ.le]
    linarith [(hbnd t ht0).1]
  · refine linear_growth_absurd (κ * |m| / M - 1) (C₂ + κ * |b| / M)
      (by rw [sub_pos, one_lt_div hM, mul_comm]; exact (div_lt_iff₀ hκ).mp hgt) fun t ht0 ↦ ?_
    have htri : |m| * t - |b| ≤ |m * t + b| := by
      simpa [abs_mul, abs_of_nonneg ht0] using abs_sub_abs_le_abs_sub (m * t) (-b)
    have hdiv : (κ * |m| / M) * t - κ * |b| / M ≤ κ * |m * t + b| / M := by
      rw [le_div_iff₀ hM, sub_mul, mul_right_comm _ t, div_mul_cancel₀ _ hM.ne',
        div_mul_cancel₀ _ hM.ne']; nlinarith [hκ.le]
    linarith [(hbnd t ht0).2]

private lemma taxicabCone_mkVec3_eq {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0)
    {κ x y : ℝ} (hmem : mkVec3 x y 1 ∈ taxicabCone a A κ) :
    Metric.infDist (mkVec3 x y 1) (taxicabLine a) =
      κ * |A 0 * x + A 1 * y + A 2| / planeMaxNorm A := by
  rw [mem_taxicabCone_iff.mp hmem, infDist_taxicabPlane_eq_div_planeMaxNorm hA, coneLinearVal_def]
  simp [mul_div_assoc]

private lemma ray_coeff_ne_zero_of_lower {M κ c y₀ s : ℝ} (num : ℝ) (hM : 0 < M) (hκ : 0 < κ)
    (hc : 0 < c) (hs : s = 1 ∨ s = -1) (f : ℝ → ℝ)
    (hcone : ∀ t : ℝ, 0 ≤ t → f t = κ * |num| / M)
    (hlow : ∀ t : ℝ, 0 ≤ t → |y₀ + s * t| / (2 * c) - 1 ≤ f t) : False := by
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  set K : ℝ := κ * |num| / M
  let t : ℝ := |y₀| + 2 * c * (K + 2)
  have ht : 0 ≤ t := by positivity
  have h1 : |s * t| - |y₀| ≤ |y₀ + s * t| := by
    simpa [add_comm y₀ (s * t)] using abs_sub_abs_le_abs_sub (s * t) (-y₀)
  rw [abs_mul, hs1, one_mul, abs_of_nonneg ht] at h1
  have hdiv : K + 2 ≤ |y₀ + s * t| / (2 * c) :=
    (le_div_iff₀ (by positivity)).mpr (by dsimp [t] at h1; linarith)
  linarith [hlow t ht, hcone t ht]

lemma vertical_ray_A1_ne_zero {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (x₀ y₀ s : ℝ)
    (hs : s = 1 ∨ s = -1)
    (hray : ∀ t : ℝ, 0 ≤ t → mkVec3 x₀ (y₀ + s * t) 1 ∈ taxicabCone a A κ) :
    A 1 ≠ 0 := fun hA1 ↦
  ray_coeff_ne_zero_of_lower (A 0 * x₀ + A 2) ((planeMaxNorm_pos_iff A).mpr hA) hκ
    (by positivity) hs _ (fun t ht ↦ by
      rw [taxicabCone_mkVec3_eq hA (hray t ht), hA1, zero_mul, add_zero])
    fun t _ ↦ infDist_taxicabLine_vertical_lower_all ha2 x₀ (y₀ + s * t)

lemma horizontal_ray_A0_ne_zero {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (x₀ y₀ s : ℝ)
    (hs : s = 1 ∨ s = -1)
    (hray : ∀ t : ℝ, 0 ≤ t → mkVec3 (x₀ + s * t) y₀ 1 ∈ taxicabCone a A κ) :
    A 0 ≠ 0 := fun hA0 ↦
  ray_coeff_ne_zero_of_lower (A 1 * y₀ + A 2) ((planeMaxNorm_pos_iff A).mpr hA) hκ
    (by positivity) hs _ (fun t ht ↦ by
      rw [taxicabCone_mkVec3_eq hA (hray t ht), hA0, zero_mul, zero_add])
    fun t _ ↦ infDist_taxicabLine_horizontal_lower_all ha2 (x₀ + s * t) y₀

private lemma abs_coeff_eq_of_coord_ray {M κ Ak : ℝ} (b y₀ s ak C₁ C₂ : ℝ)
    (hM : 0 < M) (hκ : 0 < κ) (hs : s = 1 ∨ s = -1) (f : ℝ → ℝ)
    (hcone : ∀ t : ℝ, 0 ≤ t → f t = κ * |(Ak * s) * t + b| / M)
    (hbnds : ∀ t : ℝ, 0 ≤ t → |y₀ + s * t| - C₁ ≤ f t ∧ f t ≤ C₂ + |y₀ + s * t - ak|) :
    |Ak| = M / κ := by
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hslope : |Ak * s| = M / κ := by
    refine abs_slope_eq_of_ray_sandwich hM hκ (b := b) (C₁ := |y₀| + C₁) (C₂ := C₂ + |y₀ - ak|)
      fun t ht ↦ ?_
    obtain ⟨hlow, hupp⟩ := hbnds t ht; rw [hcone t ht] at hlow hupp
    have hy_low : t - |y₀| ≤ |y₀ + s * t| := by
      have h1 : |s * t| - |y₀| ≤ |y₀ + s * t| := by
        simpa [add_comm y₀ (s * t)] using abs_sub_abs_le_abs_sub (s * t) (-y₀)
      rwa [abs_mul, hs1, one_mul, abs_of_nonneg ht] at h1
    have hy_upp : |y₀ + s * t - ak| ≤ t + |y₀ - ak| := by
      calc |y₀ + s * t - ak| = |(y₀ - ak) + s * t| := by ring_nf
        _ ≤ |y₀ - ak| + |s * t| := abs_add_le _ _
        _ = t + |y₀ - ak| := by rw [abs_mul, hs1, one_mul, abs_of_nonneg ht, add_comm]
    exact ⟨by linarith, by linarith⟩
  rwa [abs_mul, hs1, mul_one] at hslope

lemma abs_A1_eq_of_vertical_ray {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hle : |a 1| ≤ |a 0| + 1)
    (x₀ y₀ s : ℝ) (hs : s = 1 ∨ s = -1)
    (hray : ∀ t : ℝ, 0 ≤ t → mkVec3 x₀ (y₀ + s * t) 1 ∈ taxicabCone a A κ) :
    |A 1| = planeMaxNorm A / κ :=
  abs_coeff_eq_of_coord_ray (A 0 * x₀ + A 1 * y₀ + A 2) y₀ s (a 1) (|x₀| + 1) |x₀ - a 0|
    ((planeMaxNorm_pos_iff A).mpr hA) hκ hs _
    (fun t ht ↦ by rw [taxicabCone_mkVec3_eq hA (hray t ht)]; ring_nf)
    fun t _ ↦ infDist_taxicabLine_vertical_bounds_of_le ha2 hle x₀ (y₀ + s * t)

lemma abs_A0_eq_of_horizontal_ray {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hle : |a 0| ≤ |a 1| + 1)
    (x₀ y₀ s : ℝ) (hs : s = 1 ∨ s = -1)
    (hray : ∀ t : ℝ, 0 ≤ t → mkVec3 (x₀ + s * t) y₀ 1 ∈ taxicabCone a A κ) :
    |A 0| = planeMaxNorm A / κ :=
  abs_coeff_eq_of_coord_ray (A 0 * x₀ + A 1 * y₀ + A 2) x₀ s (a 0) (|y₀| + 1) |y₀ - a 1|
    ((planeMaxNorm_pos_iff A).mpr hA) hκ hs _
    (fun t ht ↦ by rw [taxicabCone_mkVec3_eq hA (hray t ht)]; ring_nf) fun t _ ↦
    ⟨(infDist_taxicabLine_horizontal_bounds_of_le ha2 hle (x₀ + s * t) y₀).1,
      by linarith [(infDist_taxicabLine_horizontal_bounds_of_le ha2 hle (x₀ + s * t) y₀).2]⟩

private lemma branch_linear_sign {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha : a ≠ 0) (hA : A ≠ 0) (hdeg : IsNondegenerateCone A a) {κ : ℝ}
    {B : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))} (hB : IsConnected B)
    (hB_sub : B ⊆ taxicabCone a A κ ∩ slicingPlane)
    (x₀ y₀ s : ℝ) (hs : s = 1 ∨ s = -1) (hA1 : A 1 ≠ 0)
    (hray : ∀ t : ℝ, 0 ≤ t → mkVec3 x₀ (y₀ + s * t) 1 ∈ B) :
    ∀ x ∈ B, 0 < s * A 1 * coneLinearVal A x := by
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  let c₀ : ℝ := A 0 * x₀ + A 1 * y₀ + A 2
  let t : ℝ := (|c₀| + 1) / |s * A 1|
  have ht : 0 ≤ t := by positivity
  have hz_pos : 0 < s * A 1 * coneLinearVal A (mkVec3 x₀ (y₀ + s * t) 1) := by
    rw [coneLinearVal_def, mkVec3_zero, mkVec3_one, mkVec3_two, mul_one]
    have hsq : s * A 1 * (A 0 * x₀ + A 1 * (y₀ + s * t) + A 2) =
        |s * A 1| ^ 2 * t + (s * A 1) * c₀ := by
      rcases hs with rfl | rfl <;> simp only [one_mul, neg_mul, abs_neg, sq_abs, c₀] <;> ring
    have hterm : |s * A 1| ^ 2 * t = |(s * A 1) * c₀| + |s * A 1| := by
      dsimp [t]; rw [sq, mul_assoc, mul_div_cancel₀ _ (abs_ne_zero.mpr (mul_ne_zero hs_ne hA1)),
        mul_add, mul_one, ← abs_mul]
    linarith [hsq, hterm, neg_abs_le ((s * A 1) * c₀), abs_pos.mpr (mul_ne_zero hs_ne hA1)]
  let U : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) := {z | 0 < s * A 1 * coneLinearVal A z}
  let V : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) := {z | s * A 1 * coneLinearVal A z < 0}
  have hcont : Continuous (fun z ↦ s * A 1 * coneLinearVal A z) :=
    continuous_const.mul (continuous_coneLinearVal_local A)
  have hdisj : Disjoint U V := Set.disjoint_left.mpr fun z hzU hzV ↦ by
    change 0 < _ at hzU; change _ < 0 at hzV; linarith
  have hcov : B ⊆ U ∪ V := fun z hz ↦ (lt_or_gt_of_ne (mul_ne_zero (mul_ne_zero hs_ne hA1)
    (coneLinearVal_ne_zero_on_slice ha hA hdeg (hB_sub hz)))).symm
  exact hB.isPreconnected.subset_left_of_subset_union
    (isOpen_lt continuous_const hcont) (isOpen_lt hcont continuous_const)
    hdisj hcov ⟨_, hray t ht, hz_pos⟩

lemma one_branch_vertical_rays_not_subset_taxicabCone
    {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1) (hA : A ≠ 0) {κ : ℝ}
    (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    {C : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))} (hC_conn : IsConnected C)
    (hC_sub : C ⊆ taxicabCone a A κ ∩ slicingPlane) {x0p x1p y₀ y₁ : ℝ}
    (hu_p : ∀ t : ℝ, 0 ≤ t → mkVec3 x0p (y₁ + t) 1 ∈ C)
    (hd_p : ∀ t : ℝ, 0 ≤ t → mkVec3 x1p (y₀ - t) 1 ∈ C) : False := by
  have ha_ne : a ≠ 0 := fun hz ↦ by simp [hz] at ha2
  have hA1 : A 1 ≠ 0 := vertical_ray_A1_ne_zero ha2 hA hκ x0p y₁ 1 (Or.inl rfl)
    fun t ht ↦ by simpa using (hC_sub (hu_p t ht)).1
  have hC1 := branch_linear_sign ha_ne hA hdeg hC_conn hC_sub x0p y₁ 1 (Or.inl rfl) hA1
    (fun t ht ↦ by simpa using hu_p t ht) _ (hu_p 0 le_rfl)
  have hC2 := branch_linear_sign ha_ne hA hdeg hC_conn hC_sub x1p y₀ (-1) (Or.inr rfl) hA1
    (fun t ht ↦ by simpa [sub_eq_add_neg] using hd_p t ht) _ (hu_p 0 le_rfl)
  linarith

/-- Index type over the finitely many rays and complementary segments in a non-horizontal slice. -/
private abbrev ConeRayIndex :=
  ((Fin 3 × Bool) × (Fin 3 × Bool)) × Bool ⊕ (Fin 3 × Bool × Bool) × (Fin 3 × Bool)

private noncomputable def coneRayBase (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) :
    ConeRayIndex → PiLp 1 (fun _ : Fin 3 ↦ ℝ)
  | Sum.inl (p, true) => nonhorizontalVertex a A κ p.1.1 p.1.2
  | Sum.inl (p, false) => nonhorizontalVertex a A κ p.2.1 p.2.2
  | Sum.inr q => nonhorizontalVertex a A κ q.1.1 q.1.2.1

private noncomputable def coneRayDir (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) :
    ConeRayIndex → PiLp 1 (fun _ : Fin 3 ↦ ℝ)
  | Sum.inl (p, true) =>
      nonhorizontalVertex a A κ p.1.1 p.1.2 - nonhorizontalVertex a A κ p.2.1 p.2.2
  | Sum.inl (p, false) =>
      nonhorizontalVertex a A κ p.2.1 p.2.2 - nonhorizontalVertex a A κ p.1.1 p.1.2
  | Sum.inr q => signReal q.2.2 • refDirection a q.2.1

private lemma exists_radius_fin3_bool (g : Fin 3 × Bool → ℝ) :
    ∃ R : ℝ, ∀ i s, g (i, s) < R :=
  ⟨1 + ∑ p : Fin 3 × Bool, |g p|, fun i s ↦ by
    have hle := Finset.univ.single_le_sum (f := fun p ↦ |g p|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (i, s))
    linarith [le_abs_self (g (i, s))]⟩

private lemma ray_dir_of_inf_hits {x₀ u b d : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (N₀ : ℕ)
    (S : Set ℕ) (hS : S.Infinite) (hu : u ≠ 0)
    (hmem : ∀ k ∈ S, ∃ s : ℝ, 0 ≤ s ∧ x₀ + ((N₀ + k : ℕ) : ℝ) • u = b + s • d) :
    ∃ r : ℝ, 0 < r ∧ u = r • d := by
  have hex_gt : ∀ M : ℕ, ∃ k ∈ S, M < k := fun M ↦ by
    by_contra h; push Not at h
    exact hS ((Finset.range (M + 1)).finite_toSet.subset
      fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (h k hk)))
  obtain ⟨k₁, hk1⟩ := hS.nonempty; obtain ⟨s₁, _, h1⟩ := hmem k₁ hk1
  obtain ⟨k₂, hk2, hk12⟩ := hex_gt k₁; obtain ⟨s₂, _, h2⟩ := hmem k₂ hk2
  let Δn : ℝ := ((N₀ + k₂ : ℕ) : ℝ) - ((N₀ + k₁ : ℕ) : ℝ)
  have hΔn_pos : 0 < Δn := by dsimp [Δn]; rw [sub_pos, Nat.cast_lt]; omega
  have hdiff : Δn • u = (s₂ - s₁) • d := by
    rw [show Δn • u = (x₀ + ((N₀ + k₂ : ℕ) : ℝ) • u) - (x₀ + ((N₀ + k₁ : ℕ) : ℝ) • u) by
      dsimp [Δn]; module, h2, h1]; module
  let r : ℝ := (s₂ - s₁) / Δn
  have hu_eq : u = r • d := by
    rw [← inv_smul_smul₀ hΔn_pos.ne' u, hdiff, smul_smul]; dsimp [r]; rw [div_eq_inv_mul]
  have hr_ne : r ≠ 0 := fun hr0 ↦ by rw [hr0, zero_smul] at hu_eq; exact hu hu_eq
  refine ⟨r, ?_, hu_eq⟩
  by_contra hr_le
  have hr_neg : r < 0 := lt_of_le_of_ne (not_lt.mp hr_le) hr_ne
  obtain ⟨k₃, hk3, hk23⟩ := hex_gt (k₁ + Nat.ceil (s₁ / (-r)) + 1)
  obtain ⟨s₃, hs3, h3⟩ := hmem k₃ hk3
  let Δn₃ : ℝ := ((N₀ + k₃ : ℕ) : ℝ) - ((N₀ + k₁ : ℕ) : ℝ)
  have hΔn3_gt : s₁ / (-r) < Δn₃ := by
    have hk_cast : (k₁ : ℝ) + (Nat.ceil (s₁ / (-r)) : ℝ) + 1 < (k₃ : ℝ) := by exact_mod_cast hk23
    dsimp [Δn₃]; push_cast; linarith [Nat.le_ceil (s₁ / (-r))]
  have hs3_neg : s₁ + Δn₃ * r < 0 := by linarith [(div_lt_iff₀ (neg_pos.mpr hr_neg)).mp hΔn3_gt]
  have h3' : x₀ + ((N₀ + k₃ : ℕ) : ℝ) • u = b + (s₁ + Δn₃ * r) • d := by
    rw [show x₀ + ((N₀ + k₃ : ℕ) : ℝ) • u = (x₀ + ((N₀ + k₁ : ℕ) : ℝ) • u) + Δn₃ • u by
      dsimp [Δn₃]; module, h1, hu_eq, smul_smul]; module
  have hd0 : d = 0 := (smul_eq_zero.mp (by
    rw [show (s₃ - (s₁ + Δn₃ * r)) • d = (b + s₃ • d) - (b + (s₁ + Δn₃ * r) • d) by module,
      ← h3, ← h3', sub_self])).resolve_left (by linarith)
  rw [hd0, smul_zero] at hu_eq; exact hu hu_eq

private lemma exists_dir_ray_of_subset_taxicabCone
    {a A x₀ u : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1) (hA : A ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) (hu : u ≠ 0)
    (hray : ∀ t : ℝ, 0 ≤ t → x₀ + t • u ∈ taxicabCone a A κ ∩ slicingPlane) :
    ∃ (idx : ConeRayIndex) (r : ℝ), 0 < r ∧ u = r • coneRayDir a A κ idx := by
  obtain ⟨R, hv_lt⟩ :=
    exists_radius_fin3_bool (fun p ↦ dist (nonhorizontalVertex a A κ p.1 p.2) x₀)
  have hseg_lt : ∀ i₁ s₁ i₂ s₂ x,
      x ∈ segment ℝ (nonhorizontalVertex a A κ i₁ s₁) (nonhorizontalVertex a A κ i₂ s₂) →
      dist x x₀ < R := by
    intro i₁ s₁ i₂ s₂ x hx; rw [segment_eq_image] at hx; obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hx
    let v₁ := nonhorizontalVertex a A κ i₁ s₁; let v₂ := nonhorizontalVertex a A κ i₂ s₂
    have h1 : dist v₁ x₀ < R := hv_lt i₁ s₁; have h2 : dist v₂ x₀ < R := hv_lt i₂ s₂
    rw [dist_eq_norm, show (1 - θ) • v₁ + θ • v₂ - x₀ = (1 - θ) • (v₁ - x₀) + θ • (v₂ - x₀)
      by module]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0, ← dist_eq_norm, ← dist_eq_norm]
    rcases eq_or_lt_of_le hθ0 with rfl | hθpos
    · simpa using h1
    · exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr hθ1))
        (mul_lt_mul_of_pos_left h2 hθpos)).trans_eq (by ring)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let N₀ : ℕ := Nat.ceil (R / ‖u‖)
  have h_ex : ∀ n : ℕ, N₀ ≤ n → ∃ idx : ConeRayIndex,
      x₀ + (n : ℝ) • u ∈ closedRay (coneRayBase a A κ idx) (coneRayDir a A κ idx) := by
    intro n hn
    have hn_ge : R ≤ dist (x₀ + (n : ℝ) • u) x₀ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, Nat.abs_cast]
      exact (div_le_iff₀ hu_pos).mp (Nat.ceil_le.mp hn)
    have hx := hray n (Nat.cast_nonneg n)
    rw [taxicabCone_inter_slicingPlane_eq ha2 hA hκ hdeg] at hx
    simp only [mem_union, mem_ofPred_eq, mem_iUnion] at hx
    rcases hx with ((⟨i, s, _, _, hpt⟩ | ⟨⟨⟨i₁, s₁⟩, ⟨i₂, s₂⟩⟩, _, hp_seg⟩) |
        ⟨p, _, hp_comp⟩) | ⟨q, _, hq_ray⟩
    · rw [hpt] at hn_ge; exact absurd (hv_lt i s) (not_lt.mpr hn_ge)
    · exact absurd (hseg_lt i₁ s₁ i₂ s₂ _ hp_seg) (not_lt.mpr hn_ge)
    · rw [complementaryRays_def, mem_union] at hp_comp
      exact hp_comp.elim (fun h ↦ ⟨Sum.inl (p, true), h⟩) (fun h ↦ ⟨Sum.inl (p, false), h⟩)
    · exact ⟨Sum.inr q, hq_ray⟩
  let f : ℕ → ConeRayIndex := fun k ↦ Classical.choose (h_ex (N₀ + k) (Nat.le_add_right N₀ k))
  obtain ⟨idx, hinf⟩ := Finite.exists_infinite_fiber f
  exact ⟨idx, ray_dir_of_inf_hits N₀ (f ⁻¹' {idx}) (Set.infinite_coe_iff.mp hinf) hu fun k hk ↦ by
    have hspec := Classical.choose_spec (h_ex (N₀ + k) (Nat.le_add_right N₀ k))
    change x₀ + ((N₀ + k : ℕ) : ℝ) • u ∈
      closedRay (coneRayBase a A κ (f k)) (coneRayDir a A κ (f k)) at hspec
    rwa [show f k = idx from hk, mem_closedRay_iff] at hspec⟩

lemma not_quadrant_subset_taxicabCone {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    (x₀ y₀ : ℝ) :
    ¬ ({x ∈ slicingPlane | x₀ ≤ x 0 ∧ x 1 ≤ y₀} ⊆ taxicabCone a A κ ∩ slicingPlane) := by
  intro hsub
  have hray : ∀ k : Fin 200,
      ∃ (idx : ConeRayIndex) (r : ℝ),
        0 < r ∧ mkVec3 1 (-(k : ℝ)) 0 = r • coneRayDir a A κ idx := fun k ↦
    exists_dir_ray_of_subset_taxicabCone (x₀ := mkVec3 x₀ y₀ 1) (u := mkVec3 1 (-(k : ℝ)) 0)
      ha2 hA hκ hdeg (fun hz ↦ by have h0 := congrArg (· 0) hz; simp at h0) fun t ht ↦
      hsub ⟨by rw [mem_slicingPlane_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; simp,
        by simp [ht], by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkVec3_one]
          nlinarith [Nat.cast_nonneg (α := ℝ) k]⟩
  choose idx r _ hdir using hray
  have hinj : Function.Injective idx := fun k₁ k₂ heq ↦ by
    have h01 : (1 : ℝ) = r k₁ * coneRayDir a A κ (idx k₂) 0 := by
      simpa [heq] using congrArg (· 0) (hdir k₁)
    have h02 : (1 : ℝ) = r k₂ * coneRayDir a A κ (idx k₂) 0 := by
      simpa using congrArg (· 0) (hdir k₂)
    have hr_eq : r k₁ = r k₂ :=
      mul_right_cancel₀ (fun hz ↦ by rw [hz, mul_zero] at h02; norm_num at h02) (h01.symm.trans h02)
    have h11 : -(k₁ : ℝ) = r k₂ * coneRayDir a A κ (idx k₂) 1 := by
      simpa [heq, hr_eq] using congrArg (· 1) (hdir k₁)
    have h12 : -(k₂ : ℝ) = r k₂ * coneRayDir a A κ (idx k₂) 1 := by
      simpa using congrArg (· 1) (hdir k₂)
    exact Fin.ext (Nat.cast_injective (neg_inj.mp (h11.trans h12.symm)))
  have hcard := Fintype.card_le_of_injective idx hinj; simp at hcard

private lemma connected_component_in_side {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {T : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))} (hT_ne : ∀ x ∈ T, coneLinearVal A x ≠ 0)
    {C : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))} (hC_conn : IsConnected C) (hCT : C ⊆ T) :
    (∀ x ∈ C, 0 < coneLinearVal A x) ∨ (∀ x ∈ C, coneLinearVal A x < 0) :=
  hC_conn.isPreconnected.subset_or_subset
    (isOpen_lt continuous_const (continuous_coneLinearVal_local A))
    (isOpen_lt (continuous_coneLinearVal_local A) continuous_const)
    (Set.disjoint_left.mpr fun _ (h1 : 0 < _) (h2 : _ < 0) ↦ by linarith)
    fun x hx ↦ (lt_or_gt_of_ne (hT_ne x (hCT hx))).symm

lemma extreme_of_branch_mem_vertices_of_taxicabCone_inter
    {a A p : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1) (hA : A ≠ 0) {κ : ℝ}
    (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    {B : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))} (hB_sub : B ⊆ taxicabCone a A κ ∩ slicingPlane)
    (hp : IsExtremePoint B p)
    (hcone_to_B : ∀ C : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)), IsConnected C →
      C ⊆ taxicabCone a A κ ∩ slicingPlane → (∃ q ∈ C, q ∈ B) → C ⊆ B) :
    ∃ (i : Fin 3) (s : Bool), IsActiveRefLine a i ∧ IsFiniteVertex a A κ i s ∧
      p = nonhorizontalVertex a A κ i s := by
  obtain ⟨hpB, hp_ext⟩ := (isExtremePoint_def _ _).mp hp
  have hpT := hB_sub hpB
  have hray_pt : ∀ {i : Fin 3} {s : Bool} {d : PiLp 1 (fun _ : Fin 3 ↦ ℝ)},
      IsActiveRefLine a i → IsFiniteVertex a A κ i s →
      closedRay (nonhorizontalVertex a A κ i s) d ⊆ taxicabCone a A κ ∩ slicingPlane →
      p ∈ closedRay (nonhorizontalVertex a A κ i s) d →
      ∃ i' s', IsActiveRefLine a i' ∧ IsFiniteVertex a A κ i' s' ∧
        p = nonhorizontalVertex a A κ i' s' := by
    rintro i s d hact hfin hsub hp_ray
    have hcr_conn : IsConnected (closedRay (nonhorizontalVertex a A κ i s) d) := by
      have h1 : closedRay (nonhorizontalVertex a A κ i s) d =
          (fun t : ℝ ↦ nonhorizontalVertex a A κ i s + t • d) '' Ici 0 := by
        ext x; simp only [mem_closedRay_iff, mem_image, mem_Ici]
        exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩, fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩⟩
      rw [h1]; exact isConnected_Ici.image _ (Continuous.continuousOn (by fun_prop))
    have hsubB : closedRay (nonhorizontalVertex a A κ i s) d ⊆ B :=
      hcone_to_B _ hcr_conn hsub ⟨p, hp_ray, hpB⟩
    rcases hp_ray with ⟨t, ht0, hpt⟩
    rcases not_extreme_of_ray hp ht0 hpt (fun u hu ↦ hsubB ⟨u, hu, rfl⟩) with rfl | rfl <;>
      [rw [zero_smul, add_zero] at hpt; rw [smul_zero, add_zero] at hpt] <;>
      exact ⟨i, s, hact, hfin, hpt⟩
  rw [taxicabCone_inter_slicingPlane_eq ha2 hA hκ hdeg] at hpT
  rcases hpT with ((⟨i, s, hact, hfin, rfl⟩ | hseg) | hcomp) | hray
  · exact ⟨i, s, hact, hfin, rfl⟩
  · simp only [mem_iUnion] at hseg; obtain ⟨⟨⟨i₁, s₁⟩, ⟨i₂, s₂⟩⟩, hadj, hp_seg⟩ := hseg
    let v₁ := nonhorizontalVertex a A κ i₁ s₁
    let v₂ := nonhorizontalVertex a A κ i₂ s₂
    have hseg_sub : segment ℝ v₁ v₂ ⊆ taxicabCone a A κ ∩ slicingPlane := by
      rw [taxicabCone_inter_slicingPlane_eq ha2 hA hκ hdeg]
      exact fun x hx ↦ Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hadj, hx⟩⟩)))
    obtain ⟨hf1, hf2, _, _, _, hadj_r, _⟩ := hadj
    by_cases hp1 : p = nonhorizontalVertex a A κ i₁ s₁; · exact ⟨i₁, s₁, hadj_r.1, hf1, hp1⟩
    by_cases hp2 : p = nonhorizontalVertex a A κ i₂ s₂; · exact ⟨i₂, s₂, hadj_r.2.1, hf2, hp2⟩
    have hseg_conn : IsConnected (segment ℝ v₁ v₂) :=
      (convex_segment v₁ v₂).isConnected ⟨v₁, left_mem_segment ℝ v₁ v₂⟩
    have hseg_B : segment ℝ v₁ v₂ ⊆ B := hcone_to_B _ hseg_conn hseg_sub ⟨p, hp_seg, hpB⟩
    exact absurd (openSegment_of_mem_segment_ne hp_seg hp1 hp2) (hp_ext _
      (hseg_B (left_mem_segment ℝ v₁ v₂)) _ (hseg_B (right_mem_segment ℝ v₁ v₂)) fun heq ↦ by
        change p ∈ segment ℝ v₁ v₂ at hp_seg
        rw [heq, segment_same, mem_singleton_iff] at hp_seg; exact hp2 hp_seg)
  · simp only [mem_iUnion] at hcomp; obtain ⟨⟨⟨i₁, s₁⟩, ⟨i₂, s₂⟩⟩, hanti, hp_comp⟩ := hcomp
    obtain ⟨d₁, d₂, hadj_r, _⟩ := hanti.2.2.2
    have hsub_c : complementaryRays (nonhorizontalVertex a A κ i₁ s₁)
        (nonhorizontalVertex a A κ i₂ s₂) ⊆ taxicabCone a A κ ∩ slicingPlane := by
      rw [taxicabCone_inter_slicingPlane_eq ha2 hA hκ hdeg]
      exact fun x hx ↦ Or.inl (Or.inr (mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hanti, hx⟩⟩))
    exact hp_comp.elim (hray_pt hadj_r.1 hanti.1 (subset_union_left.trans hsub_c))
      (hray_pt hadj_r.2.1 hanti.2.1 (subset_union_right.trans hsub_c))
  · simp only [mem_iUnion] at hray
    obtain ⟨⟨⟨i₁, s₁, d₁⟩, ⟨j₂, d₂⟩⟩, hinf_r, hp_ray⟩ := hray
    refine hray_pt hinf_r.2.2.1.1 hinf_r.1 (fun x hx ↦ ?_) hp_ray
    rw [taxicabCone_inter_slicingPlane_eq ha2 hA hκ hdeg]
    exact Or.inr (mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hinf_r, hx⟩⟩)

private lemma planeMaxNorm_div_lt_of_vertex_opp
    {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    {i : Fin 3} {s : Bool} (hfin : IsFiniteVertex a A κ i s)
    (hopp : coneLinearVal A (nonhorizontalVertex a A κ i s) * coneLinearVal A a < 0) :
    planeMaxNorm A / κ < signReal s * coneLinearVal A (refDirection a i) := by
  set q : ℝ := planeMaxNorm A / κ
  have hq : 0 < q := div_pos ((planeMaxNorm_pos_iff A).mpr hA) hκ
  set c : ℝ := coneLinearVal A (refDirection a i); set d : ℝ := vertexDenom a A κ i s
  have hid : coneLinearVal A (nonhorizontalVertex a A κ i s) * coneLinearVal A a =
      (coneLinearVal A a ^ 2 / d ^ 2) * (q * (q - signReal s * c)) := by
    have h0 : coneLinearVal A (nonhorizontalVertex a A κ i s) * coneLinearVal A a =
        (coneLinearVal A a ^ 2 / d ^ 2) * ((signReal s * q) * d) := by
      rw [coneLinearVal_nonhorizontalVertex κ i s hfin]
      change (coneLinearVal A a * (signReal s * q) / d) * coneLinearVal A a = _; field_simp [hfin]
    have hnum : (signReal s * q) * d = q * (q - signReal s * c) := by
      change (signReal s * q) * (signReal s * q - c) = _
      linear_combination q ^ 2 * signReal_mul_self s
    rw [h0, hnum]
  rw [hid] at hopp
  have hq_neg : q * (q - signReal s * c) < 0 := by
    by_contra hle; push Not at hle
    linarith [mul_nonneg (by positivity : 0 ≤ coneLinearVal A a ^ 2 / d ^ 2) hle]
  by_contra hle; push Not at hle; linarith [mul_nonneg hq.le (by linarith : 0 ≤ q - signReal s * c)]

private lemma not_dom2_of_z_eq_one {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hgt : 1 < |a 0| + |a 1|) : ¬ (Dominates a 2 ∨ TransitionallyDominates a 2) := by
  rw [dominates_def, transitionallyDominates_def,
    show Finset.univ.erase (2 : Fin 3) = {0, 1} by ext j; fin_cases j <;> simp,
    Finset.sum_pair (by decide), ha2, abs_one]
  rintro (h | h) <;> linarith

private lemma not_dominates_zero_of_isActiveRefLine {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hact : IsActiveRefLine a 0) : |a 0| ≤ |a 1| + 1 := by
  by_contra hlt; push Not at hlt
  have hd0 : Dominates a 0 := by
    rw [dominates_def, show Finset.univ.erase (0 : Fin 3) = {1, 2} by ext j; fin_cases j <;> simp,
      Finset.sum_pair (by decide), ha2, abs_one]; exact hlt
  exact (isActiveRefLine_of_z_eq_one_iff ha2 0).mp hact 0
    ⟨not_dom2_of_z_eq_one ha2 (by linarith [abs_nonneg (a 1)]), Or.inl hd0⟩ rfl

private lemma not_dominates_one_of_isActiveRefLine {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hact : IsActiveRefLine a 1) : |a 1| ≤ |a 0| + 1 := by
  by_contra hlt; push Not at hlt
  have hd1 : Dominates a 1 := by
    rw [dominates_def, show Finset.univ.erase (1 : Fin 3) = {0, 2} by ext j; fin_cases j <;> simp,
      Finset.sum_pair (by decide), ha2, abs_one]; exact hlt
  have hnot0 : ¬ (Dominates a 0 ∨ TransitionallyDominates a 0) := by
    rw [dominates_def, transitionallyDominates_def,
      show Finset.univ.erase (0 : Fin 3) = {1, 2} by ext j; fin_cases j <;> simp,
      Finset.sum_pair (by decide), ha2, abs_one]
    rintro (h | h) <;> linarith [abs_nonneg (a 0)]
  exact (isActiveRefLine_of_z_eq_one_iff ha2 1).mp hact 1
    ⟨not_dom2_of_z_eq_one ha2 (by linarith [abs_nonneg (a 0)]), hnot0, Or.inl hd1⟩ rfl

lemma nonhoriz_two_branch_extreme_contradiction
    {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1) (hA : A ≠ 0) {κ : ℝ}
    (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    {B₁ B₂ : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))}
    (hB1_conn : IsConnected B₁) (hB1_sub : B₁ ⊆ taxicabCone a A κ ∩ slicingPlane)
    (hB2_conn : IsConnected B₂) (hB2_sub : B₂ ⊆ taxicabCone a A κ ∩ slicingPlane)
    (hT_cov : taxicabCone a A κ ∩ slicingPlane = B₁ ∪ B₂)
    {p₁ q₁ p₂ q₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hp1_B1 : p₁ ∈ B₁) (hq1_B1 : q₁ ∈ B₁) (hp2_B2 : p₂ ∈ B₂) (hq2_B2 : q₂ ∈ B₂)
    (hpq1 : p₁ ≠ q₁) (hpq2 : p₂ ≠ q₂)
    (hp1_ext : IsExtremePoint B₁ p₁) (hq1_ext : IsExtremePoint B₁ q₁)
    (hp2_ext : IsExtremePoint B₂ p₂) (hq2_ext : IsExtremePoint B₂ q₂)
    {x₁ y₁ u₁ v₁ x₂ y₂ : ℝ}
    (hp1_ray : ∀ t : ℝ, 0 ≤ t → mkVec3 x₁ (y₁ + t) 1 ∈ B₁)
    (hq1_ray : ∀ t : ℝ, 0 ≤ t → mkVec3 (u₁ + t) v₁ 1 ∈ B₁)
    (hp2_ray : ∀ t : ℝ, 0 ≤ t → mkVec3 x₂ (y₂ - t) 1 ∈ B₂) : False := by
  have ha_ne : a ≠ 0 := fun hz ↦ by simp [hz] at ha2
  have hq : 0 < planeMaxNorm A / κ := div_pos ((planeMaxNorm_pos_iff A).mpr hA) hκ
  have hD : coneLinearVal A a ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  have hA1 : A 1 ≠ 0 := vertical_ray_A1_ne_zero ha2 hA hκ x₁ y₁ 1 (Or.inl rfl)
    fun t ht ↦ by simpa using (hB1_sub (hp1_ray t ht)).1
  have hB1_pos := branch_linear_sign ha_ne hA hdeg hB1_conn hB1_sub x₁ y₁ 1 (Or.inl rfl) hA1
    fun t ht ↦ by simpa using hp1_ray t ht
  have hB2_neg := branch_linear_sign ha_ne hA hdeg hB2_conn hB2_sub x₂ y₂ (-1) (Or.inr rfl) hA1
    fun t ht ↦ by simpa [sub_eq_add_neg] using hp2_ray t ht
  have hT_ne : ∀ x ∈ taxicabCone a A κ ∩ slicingPlane, coneLinearVal A x ≠ 0 :=
    fun x hx ↦ coneLinearVal_ne_zero_on_slice ha_ne hA hdeg hx
  have hside_opp : ∀ x ∈ B₁, ∀ y ∈ B₂, coneLinearVal A x * coneLinearVal A y < 0 := by
    intro x hx y hy
    have h1 := hB1_pos x hx; have h2 := hB2_neg y hy
    have hprod : 0 < (1 * A 1 * coneLinearVal A x) * (-1 * A 1 * coneLinearVal A y) :=
      mul_pos h1 h2
    have hprod' : A 1 ^ 2 * (coneLinearVal A x * coneLinearVal A y) < 0 := by linarith
    by_contra hle; push Not at hle; linarith [mul_nonneg (sq_nonneg (A 1)) hle]
  have hcone_to_B1 : ∀ C : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)), IsConnected C →
      C ⊆ taxicabCone a A κ ∩ slicingPlane → (∃ q ∈ C, q ∈ B₁) → C ⊆ B₁ := by
    intro C hC hCT ⟨q, hqC, hqB1⟩ z hzC
    rcases (hT_cov ▸ hCT hzC) with hz1 | hz2
    · exact hz1
    · exfalso
      rcases connected_component_in_side hT_ne hC hCT with hc | hc
      · exact absurd (mul_pos (hc q hqC) (hc z hzC)) (hside_opp q hqB1 z hz2).not_gt
      · exact absurd (mul_pos_of_neg_of_neg (hc q hqC) (hc z hzC)) (hside_opp q hqB1 z hz2).not_gt
  have hcone_to_B2 : ∀ C : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)), IsConnected C →
      C ⊆ taxicabCone a A κ ∩ slicingPlane → (∃ q ∈ C, q ∈ B₂) → C ⊆ B₂ := by
    intro C hC hCT ⟨q, hqC, hqB2⟩ z hzC
    rcases (hT_cov ▸ hCT hzC) with hz1 | hz2
    · exfalso
      rcases connected_component_in_side hT_ne hC hCT with hc | hc
      · exact absurd (mul_pos (hc z hzC) (hc q hqC)) (hside_opp z hz1 q hqB2).not_gt
      · exact absurd (mul_pos_of_neg_of_neg (hc z hzC) (hc q hqC)) (hside_opp z hz1 q hqB2).not_gt
    · exact hz2
  have hopp_of : ∀ {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)},
      (A 1 * coneLinearVal A x) * (A 1 * coneLinearVal A a) < 0 →
      coneLinearVal A x * coneLinearVal A a < 0 := fun {x} hmul ↦ by
    have hsq : A 1 ^ 2 * (coneLinearVal A x * coneLinearVal A a) < 0 := by linarith
    by_contra hle; push Not at hle; linarith [mul_nonneg (sq_nonneg (A 1)) hle]
  have hr_pair : ∃ r₁ r₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ), r₁ ≠ r₂ ∧
      (∃ i₁ s₁, IsActiveRefLine a i₁ ∧ IsFiniteVertex a A κ i₁ s₁ ∧
        r₁ = nonhorizontalVertex a A κ i₁ s₁) ∧
      (∃ i₂ s₂, IsActiveRefLine a i₂ ∧ IsFiniteVertex a A κ i₂ s₂ ∧
        r₂ = nonhorizontalVertex a A κ i₂ s₂) ∧
      coneLinearVal A r₁ * coneLinearVal A a < 0 ∧
      coneLinearVal A r₂ * coneLinearVal A a < 0 := by
    rcases lt_or_gt_of_ne (mul_ne_zero hA1 hD) with ha_neg | ha_pos
    · exact ⟨p₁, q₁, hpq1,
        extreme_of_branch_mem_vertices_of_taxicabCone_inter ha2 hA hκ hdeg hB1_sub hp1_ext
          hcone_to_B1,
        extreme_of_branch_mem_vertices_of_taxicabCone_inter ha2 hA hκ hdeg hB1_sub hq1_ext
          hcone_to_B1,
        hopp_of (mul_neg_of_pos_of_neg (by simpa using hB1_pos p₁ hp1_B1) ha_neg),
        hopp_of (mul_neg_of_pos_of_neg (by simpa using hB1_pos q₁ hq1_B1) ha_neg)⟩
    · exact ⟨p₂, q₂, hpq2,
        extreme_of_branch_mem_vertices_of_taxicabCone_inter ha2 hA hκ hdeg hB2_sub hp2_ext
          hcone_to_B2,
        extreme_of_branch_mem_vertices_of_taxicabCone_inter ha2 hA hκ hdeg hB2_sub hq2_ext
          hcone_to_B2,
        hopp_of (mul_neg_of_neg_of_pos (by linarith [hB2_neg p₂ hp2_B2]) ha_pos),
        hopp_of (mul_neg_of_neg_of_pos (by linarith [hB2_neg q₂ hq2_B2]) ha_pos)⟩
  obtain ⟨r₁, r₂, hrne, ⟨i₁, s₁, hact1, hfin1, rfl⟩, ⟨i₂, s₂, hact2, hfin2, rfl⟩,
    hr1_opp, hr2_opp⟩ := hr_pair
  have hi_eq_two : ∀ {i : Fin 3} {s : Bool}, IsActiveRefLine a i → IsFiniteVertex a A κ i s →
      coneLinearVal A (nonhorizontalVertex a A κ i s) * coneLinearVal A a < 0 → i = 2 := by
    intro i s hact hfin hopp
    have hlt := planeMaxNorm_div_lt_of_vertex_opp hA hκ hfin hopp
    fin_cases i
    · have habs := abs_A0_eq_of_horizontal_ray ha2 hA hκ
        (not_dominates_zero_of_isActiveRefLine ha2 hact) u₁ v₁ 1 (Or.inl rfl)
        fun t ht ↦ by simpa using (hB1_sub (hq1_ray t ht)).1
      rw [coneLinearVal_refDirection] at hlt
      linarith [(le_abs_self (signReal s * A 0)).trans_eq (by rw [abs_mul, abs_signReal, one_mul])]
    · have habs := abs_A1_eq_of_vertical_ray ha2 hA hκ
        (not_dominates_one_of_isActiveRefLine ha2 hact) x₁ y₁ 1 (Or.inl rfl)
        fun t ht ↦ by simpa using (hB1_sub (hp1_ray t ht)).1
      rw [coneLinearVal_refDirection] at hlt
      linarith [(le_abs_self (signReal s * A 1)).trans_eq (by rw [abs_mul, abs_signReal, one_mul])]
    · rfl
  obtain rfl : i₁ = 2 := hi_eq_two hact1 hfin1 hr1_opp
  obtain rfl : i₂ = 2 := hi_eq_two hact2 hfin2 hr2_opp
  have hlt1 := planeMaxNorm_div_lt_of_vertex_opp hA hκ hfin1 hr1_opp
  have hlt2 := planeMaxNorm_div_lt_of_vertex_opp hA hκ hfin2 hr2_opp
  cases s₁ <;> cases s₂ <;> simp only [signReal_true, signReal_false, one_mul,
    neg_mul] at hlt1 hlt2 <;> [exact hrne rfl; linarith [hq]; linarith [hq]; exact hrne rfl]

end HyperbolaAsymptotics

end Papers.arxiv_2207_07865
