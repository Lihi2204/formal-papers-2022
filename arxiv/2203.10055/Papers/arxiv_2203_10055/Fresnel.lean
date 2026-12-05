module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schlosser, "Time evolution of
   superoscillations for the Schr\"odinger equation in $\mathbb{R}\setminus\{0\}$",
   arXiv:2203.10055 (v1), https://arxiv.org/abs/2203.10055. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2203_10055.Defs
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Contour.Primitive

/-!
# Fresnel Integrals on Complex Sectors

Section 2 of Peter Schlosser, *Time evolution of superoscillations for the Schrödinger equation
on `ℝ \ {0}`*, `arXiv:2203.10055v1`, under standard Lean axioms (`main.tex:114-280`).
-/

public section
noncomputable section
open Filter Set MeasureTheory
open scoped Topology Real Interval Pointwise

namespace Papers.arxiv_2203_10055

/-! ### Geometry of the complex sectors `S_α^+` and `S_α` -/

private lemma sin_pos_of_Ioo {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.sin α :=
  Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])
private lemma cos_pos_of_Ioo {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.cos α :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, hα.2], hα.2⟩
private lemma tan_pos_of_Ioo {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.tan α :=
  Real.tan_pos_of_pos_of_lt_pi_div_two hα.1 hα.2
private lemma re_mul_sin_sub_im_mul_cos (α : ℝ) (z : ℂ) :
    z.re * Real.sin α - z.im * Real.cos α = ‖z‖ * Real.sin (α - z.arg) := by
  rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z, Real.sin_sub]; ring
private lemma add_mul_I_mem_ball (z : ℂ) {t r : ℝ} (ht : |t| < r) :
    z + (t : ℂ) * Complex.I ∈ Metric.ball z r := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]; exact ht

/-- Cone-inequality characterization of membership in `S_α^+` for `α ∈ (0, π / 2)`. -/
theorem mem_sectorPos_iff_cone {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) {z : ℂ} :
    z ∈ sectorPos α ↔ z ≠ 0 ∧ 0 ≤ z.im ∧ z.im * Real.cos α ≤ z.re * Real.sin α := by
  have hsin := sin_pos_of_Ioo hα; have hcos := cos_pos_of_Ioo hα; rw [mem_sectorPos_iff]
  refine ⟨fun ⟨hz, h0, hle⟩ ↦ ⟨hz, Complex.arg_nonneg_iff.mp h0, ?_⟩,
    fun ⟨hz, him, hcone⟩ ↦ ⟨hz, Complex.arg_nonneg_iff.mpr him, ?_⟩⟩
  · linarith [re_mul_sin_sub_im_mul_cos α z, mul_nonneg (norm_nonneg z)
      (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hle) (by linarith [hα.1, hα.2]))]
  · have hre : 0 < z.re := by
      by_contra! hre_le; exact hz (Complex.ext (by simp; nlinarith) (by simp; nlinarith))
    have harg_lt := (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))).2
    by_contra! hgt; linarith [re_mul_sin_sub_im_mul_cos α z,
      mul_neg_of_pos_of_neg (norm_pos_iff.mpr hz)
        (Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hgt) (by linarith [hα.1]))]
/-- Cone representation of `sectorPos α` for `α ∈ (0, π / 2)`. -/
theorem sectorPos_eq_cone {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    sectorPos α = {z : ℂ | z ≠ 0 ∧ 0 ≤ z.im ∧ z.im * Real.cos α ≤ z.re * Real.sin α} :=
  Set.ext fun _ ↦ mem_sectorPos_iff_cone hα
private lemma openCone_eq_argIoo {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    {z : ℂ | 0 < z.im ∧ z.im * Real.cos α < z.re * Real.sin α} =
      {z : ℂ | z ≠ 0 ∧ z.arg ∈ Ioo 0 α} := by
  ext z; simp only [mem_ofPred_eq, mem_Ioo]; refine ⟨fun ⟨him, hlt⟩ ↦ ?_, fun ⟨hz, h0, hlt⟩ ↦ ?_⟩
  · have hz : z ≠ 0 := fun h0 ↦ by simp [h0] at him
    rcases (mem_sectorPos_iff.mp ((mem_sectorPos_iff_cone hα).mpr ⟨hz, him.le, hlt.le⟩)).2 with
      ⟨h0, hle⟩
    refine ⟨hz, lt_of_le_of_ne h0 fun h ↦ by linarith [(Complex.arg_eq_zero_iff.mp h.symm).2],
      lt_of_le_of_ne hle fun h ↦ ?_⟩
    have hid := re_mul_sin_sub_im_mul_cos α z; simp [h] at hid; linarith
  · refine ⟨(Complex.norm_mul_sin_arg z) ▸ mul_pos (norm_pos_iff.mpr hz)
      (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos, hα.2])), ?_⟩
    linarith [re_mul_sin_sub_im_mul_cos α z, mul_pos (norm_pos_iff.mpr hz)
      (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) (by linarith [hα.1, hα.2]))]
/-- Open cone characterization of `interior (sectorPos α)` for `α ∈ (0, π / 2)`. -/
theorem interior_sectorPos_eq_cone {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    interior (sectorPos α) = {z : ℂ | 0 < z.im ∧ z.im * Real.cos α < z.re * Real.sin α} := by
  have hcos := cos_pos_of_Ioo hα; refine Subset.antisymm (fun z hz ↦ ?_) <| interior_maximal
    (fun z hz ↦ (mem_sectorPos_iff_cone hα).mpr ⟨fun h0 ↦ by simp [h0] at hz, hz.1.le, hz.2.le⟩)
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt
      (Complex.continuous_im.mul continuous_const) (Complex.continuous_re.mul continuous_const)))
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz) with ⟨r, hr, hball⟩
  rcases (mem_sectorPos_iff_cone hα).mp (interior_subset hz) with ⟨_, him0, _⟩
  have him_pos : 0 < z.im := lt_of_le_of_ne him0 fun _ ↦ by
    have hw := ((mem_sectorPos_iff_cone hα).mp (hball (add_mul_I_mem_ball z (t := -(r / 2))
      (by rw [abs_neg, abs_of_pos (half_pos hr)]; linarith)))).2.1; simp at hw; linarith
  have hw := ((mem_sectorPos_iff_cone hα).mp (hball (add_mul_I_mem_ball z (t := r / 2)
    (by rw [abs_of_pos (half_pos hr)]; linarith)))).2.2; simp at hw; exact ⟨him_pos, by nlinarith⟩
/-- Cone-inequality characterization of membership in `interior (sectorPos α)`. -/
theorem mem_interior_sectorPos_iff_cone {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) {z : ℂ} :
    z ∈ interior (sectorPos α) ↔ 0 < z.im ∧ z.im * Real.cos α < z.re * Real.sin α :=
  Set.ext_iff.mp (interior_sectorPos_eq_cone hα) z
/-- Strict argument-interval characterization of `interior (sectorPos α)` for `α ∈ (0, π / 2)`. -/
theorem interior_sectorPos_eq_arg {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    interior (sectorPos α) = {z : ℂ | z ≠ 0 ∧ z.arg ∈ Ioo 0 α} :=
  (interior_sectorPos_eq_cone hα).trans (openCone_eq_argIoo hα)
/-- Argument characterization of membership in `interior (sectorPos α)`. -/
theorem mem_interior_sectorPos_iff_arg {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) {z : ℂ} :
    z ∈ interior (sectorPos α) ↔ z ≠ 0 ∧ z.arg ∈ Ioo 0 α :=
  Set.ext_iff.mp (interior_sectorPos_eq_arg hα) z
/-- Positive real numbers lie in `sectorPos α` for `α ∈ (0, π / 2)`. -/
theorem ofReal_mem_sectorPos {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) {y : ℝ} (hy : 0 < y) :
    (y : ℂ) ∈ sectorPos α := mem_sectorPos_iff.mpr ⟨Complex.ofReal_ne_zero.mpr hy.ne',
  by rw [Complex.arg_ofReal_of_nonneg hy.le]; exact ⟨le_rfl, hα.1.le⟩⟩
/-- Positive multiples of `e^{i α}` lie in `sectorPos α` for `α ∈ (0, π / 2)`. -/
theorem mul_exp_I_mem_sectorPos {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) {y : ℝ} (hy : 0 < y) :
    (y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) ∈ sectorPos α := by
  rw [mem_sectorPos_iff, Complex.exp_mul_I]; refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')
    (Complex.exp_mul_I (α : ℂ) ▸ Complex.exp_ne_zero _), ?_⟩
  rw [Complex.arg_mul_cos_add_sin_mul_I hy ⟨by linarith [Real.pi_pos, hα.1],
    by linarith [Real.pi_pos, hα.2]⟩]; exact ⟨hα.1.le, le_rfl⟩
private lemma neg_mem_doubleSector_of_mem_sectorPos {α : ℝ} {z : ℂ} (hz : z ∈ sectorPos α) :
    -z ∈ doubleSector α := mem_doubleSector_iff.mpr (Or.inr (by simpa using hz))
/-- Nonzero real numbers lie in `doubleSector α` for `α ∈ (0, π / 2)`. -/
theorem ofReal_mem_doubleSector {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) {y : ℝ} (hy : y ≠ 0) :
    (y : ℂ) ∈ doubleSector α := by
  rcases lt_or_gt_of_ne hy with h | h
  · simpa using neg_mem_doubleSector_of_mem_sectorPos (ofReal_mem_sectorPos hα (neg_pos.mpr h))
  · exact sectorPos_subset_doubleSector α (ofReal_mem_sectorPos hα h)
/-- Nonzero real multiples of `e^{i α}` lie in `doubleSector α` for `α ∈ (0, π / 2)`. -/
theorem mul_exp_I_mem_doubleSector {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) {y : ℝ} (hy : y ≠ 0) :
    (y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) ∈ doubleSector α := by
  rcases lt_or_gt_of_ne hy with h | h
  · convert neg_mem_doubleSector_of_mem_sectorPos (mul_exp_I_mem_sectorPos hα (neg_pos.mpr h))
      using 1; push_cast; ring
  · exact sectorPos_subset_doubleSector α (mul_exp_I_mem_sectorPos hα h)
/-- Closed cone characterization of `closure (sectorPos α)` for `α ∈ (0, π / 2)`. -/
theorem closure_sectorPos_eq_cone {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    closure (sectorPos α) = {z : ℂ | 0 ≤ z.im ∧ z.im * Real.cos α ≤ z.re * Real.sin α} := by
  refine Subset.antisymm (closure_minimal (fun z hz ↦ ?_) ((isClosed_le continuous_const
    Complex.continuous_im).inter (isClosed_le (Complex.continuous_im.mul continuous_const)
      (Complex.continuous_re.mul continuous_const)))) fun z ⟨him, hcone⟩ ↦ ?_
  · rcases (mem_sectorPos_iff_cone hα).mp hz with ⟨_, him, hcone⟩; exact ⟨him, hcone⟩
  · rcases eq_or_ne z 0 with rfl | hz
    · exact Metric.mem_closure_iff.mpr fun ε hε ↦ ⟨((ε / 2 : ℝ) : ℂ),
        ofReal_mem_sectorPos hα (half_pos hε),
        by rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith⟩
    · exact subset_closure ((mem_sectorPos_iff_cone hα).mpr ⟨hz, him, hcone⟩)
/-- Cone-inequality characterization of membership in `closure (sectorPos α)`. -/
theorem mem_closure_sectorPos_iff_cone {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) {z : ℂ} :
    z ∈ closure (sectorPos α) ↔ 0 ≤ z.im ∧ z.im * Real.cos α ≤ z.re * Real.sin α :=
  Set.ext_iff.mp (closure_sectorPos_eq_cone hα) z
/-- Zero belongs to the closure of `sectorPos α` for `α ∈ (0, π / 2)`. -/
theorem zero_mem_closure_sectorPos {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    (0 : ℂ) ∈ closure (sectorPos α) := by rw [mem_closure_sectorPos_iff_cone hα]; simp
/-- Nonnegative real numbers belong to `closure (sectorPos α)` for `α ∈ (0, π / 2)`. -/
theorem ofReal_mem_closure_sectorPos {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) {y : ℝ} (hy : 0 ≤ y) :
    (y : ℂ) ∈ closure (sectorPos α) := by
  rw [mem_closure_sectorPos_iff_cone hα]; simp [mul_nonneg hy (sin_pos_of_Ioo hα).le]
/-- Nonnegative multiples of `e^{i α}` belong to `closure (sectorPos α)` for `α ∈ (0, π / 2)`. -/
theorem mul_exp_I_mem_closure_sectorPos {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) {y : ℝ}
    (hy : 0 ≤ y) : (y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) ∈ closure (sectorPos α) := by
  rw [mem_closure_sectorPos_iff_cone hα]; simp [Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, mul_nonneg hy (sin_pos_of_Ioo hα).le, mul_right_comm]
/-- Convexity of the open sector `interior (sectorPos α)` for `α ∈ (0, π / 2)`. -/
theorem convex_interior_sectorPos {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    Convex ℝ (interior (sectorPos α)) := by
  rw [interior_sectorPos_eq_cone hα]; rintro z ⟨hz_im, hz_cone⟩ w ⟨hw_im, hw_cone⟩ a b ha hb hab
  have hab_pos : 0 < a ∨ 0 < b := by by_contra! h; linarith
  simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.smul_im, Complex.add_re, Complex.smul_re,
    smul_eq_mul]; rcases hab_pos with _ | _ <;> exact ⟨by nlinarith, by nlinarith⟩
/-- Convexity of the closed cone `closure (sectorPos α)` for `α ∈ (0, π / 2)`. -/
theorem convex_closure_sectorPos {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    Convex ℝ (closure (sectorPos α)) := by
  rw [closure_sectorPos_eq_cone hα]; rintro z ⟨hz_im, hz_cone⟩ w ⟨hw_im, hw_cone⟩ a b ha hb _
  simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.smul_im, Complex.add_re, Complex.smul_re,
    smul_eq_mul]; exact ⟨by nlinarith, by nlinarith⟩
/-- Translating `closure (sectorPos α)` by `η ∈ interior (sectorPos α)` lands in the interior. -/
theorem add_mem_interior_sectorPos_of_mem_closure {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) {z η : ℂ}
    (hz : z ∈ closure (sectorPos α)) (hη : η ∈ interior (sectorPos α)) :
    z + η ∈ interior (sectorPos α) := by
  rcases (mem_closure_sectorPos_iff_cone hα).mp hz with ⟨hz_im, hz_cone⟩
  rcases (mem_interior_sectorPos_iff_cone hα).mp hη with ⟨hη_im, hη_cone⟩
  rw [mem_interior_sectorPos_iff_cone hα]; exact ⟨by simp; linarith, by simp; linarith⟩
/-- Inclusion `interior (sectorPos α) ⊆ interior (doubleSector α)`. -/
theorem interior_sectorPos_subset_interior_doubleSector (α : ℝ) :
    interior (sectorPos α) ⊆ interior (doubleSector α) :=
  interior_mono (sectorPos_subset_doubleSector α)
/-- Inclusion `-interior (sectorPos α) ⊆ interior (doubleSector α)`. -/
theorem neg_interior_sectorPos_subset_interior_doubleSector (α : ℝ) :
    -interior (sectorPos α) ⊆ interior (doubleSector α) :=
  interior_maximal (fun _ hz ↦ mem_doubleSector_iff.mpr (Or.inr (interior_subset hz)))
    isOpen_interior.neg
private lemma mem_interior_sectorPos_of_im_pos {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) {z : ℂ}
    (hz : z ∈ interior (doubleSector α)) (him : 0 < z.im) : z ∈ interior (sectorPos α) := by
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz) with ⟨r, hr, hball⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨min r z.im, lt_min hr him, fun w hw ↦ ?_⟩
  rcases mem_doubleSector_iff.mp (hball (Metric.ball_subset_ball (min_le_left _ _) hw)) with h1 | h2
  · exact h1
  · have hnw_im := ((mem_sectorPos_iff_cone hα).mp h2).2.1; rw [Metric.mem_ball, dist_eq_norm] at hw
    have hdist := (Complex.abs_im_le_norm (w - z)).trans_lt (hw.trans_le (min_le_right _ _))
    simp only [Complex.sub_im, Complex.neg_im] at hnw_im hdist; linarith [(abs_lt.mp hdist).1]
/-- Identity `interior (doubleSector α) = interior (sectorPos α) ∪ -interior (sectorPos α)`. -/
theorem interior_doubleSector_eq {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    interior (doubleSector α) = interior (sectorPos α) ∪ -interior (sectorPos α) := by
  have hsin := sin_pos_of_Ioo hα; have hcos := cos_pos_of_Ioo hα
  have hneg_inv : ∀ w ∈ interior (doubleSector α), -w ∈ interior (doubleSector α) := fun w hw ↦
    interior_maximal (fun _ hu ↦ neg_mem_doubleSector_iff.mp (interior_subset hu))
      isOpen_interior.neg (Set.neg_mem_neg.mpr hw)
  refine Subset.antisymm (fun z hz ↦ ?_) (union_subset
    (interior_sectorPos_subset_interior_doubleSector α)
    (neg_interior_sectorPos_subset_interior_doubleSector α))
  have him_ne : z.im ≠ 0 := fun him0 ↦ by
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz) with ⟨r, hr, hball⟩
    have h1 := mem_doubleSector_iff.mp (hball (add_mul_I_mem_ball z (t := -(r / 2))
      (by rw [abs_neg, abs_of_pos (half_pos hr)]; linarith)))
    have h2 := mem_doubleSector_iff.mp (hball (add_mul_I_mem_ball z (t := r / 2)
      (by rw [abs_of_pos (half_pos hr)]; linarith)))
    rcases h1 with hw1 | hw1 <;> rcases h2 with hw2 | hw2 <;>
      · have a := (mem_sectorPos_iff_cone hα).mp hw1; have b := (mem_sectorPos_iff_cone hα).mp hw2
        simp [him0] at a b; nlinarith
  rcases lt_or_gt_of_ne him_ne with him_neg | him_pos
  · exact Or.inr (Set.mem_neg.mpr
      (mem_interior_sectorPos_of_im_pos hα (hneg_inv z hz) (by simp [him_neg])))
  · exact Or.inl (mem_interior_sectorPos_of_im_pos hα hz him_pos)

/-! ### Gaussian domination and subquadratic growth estimates -/

private abbrev fresnelTerm (ε a x y₀ : ℝ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (-(ε : ℂ) * (z - y₀) ^ 2) * Complex.exp (Complex.I * (a : ℂ) * (z - x) ^ 2) * h z
private abbrev rotRay (α y : ℝ) : ℂ := (y : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
private lemma rpow_add_le_two_rpow_mul {p u v : ℝ} (hp : 0 < p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ p ≤ 2 ^ p * (u ^ p + v ^ p) := by
  refine ((Real.rpow_le_rpow (add_nonneg hu hv) (by linarith [le_max_left u v, le_max_right u v])
    hp.le).trans_eq (Real.mul_rpow zero_le_two (le_max_of_le_left hu))).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two p))
  rcases le_total u v with huv | hvu
  · rw [max_eq_right huv]; linarith [Real.rpow_nonneg hu p]
  · rw [max_eq_left hvu]; linarith [Real.rpow_nonneg hv p]
private lemma shifted_sector_bound {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) {f : ℂ → ℂ} {A B p : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : p ∈ Ioo 0 2)
    (hf_bound : ∀ z ∈ sectorPos α, ‖f z‖ ≤ A * Real.exp (B * ‖z‖ ^ p)) {η z : ℂ}
    (hη : η ∈ interior (sectorPos α)) (hη_norm : ‖η‖ ≤ 1) (hz : z ∈ closure (sectorPos α)) :
    ‖f (z + η)‖ ≤ A * Real.exp (B * 2 ^ p) * Real.exp (B * 2 ^ p * ‖z‖ ^ p) := by
  have hzη := interior_subset (add_mem_interior_sectorPos_of_mem_closure hα hz hη)
  have hnorm_p : ‖z + η‖ ^ p ≤ 2 ^ p * (‖z‖ ^ p + 1) :=
    ((Real.rpow_le_rpow (norm_nonneg _) (norm_add_le z η) hp.1.le).trans
      (rpow_add_le_two_rpow_mul hp.1 (norm_nonneg z) (norm_nonneg η))).trans
      (mul_le_mul_of_nonneg_left (by linarith [Real.rpow_le_one (norm_nonneg η) hη_norm hp.1.le])
        (Real.rpow_nonneg zero_le_two p))
  refine ((hf_bound _ hzη).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnorm_p hB)) hA)).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring
private lemma quad_add_lin_add_rpow_le {c : ℝ} (hc : 0 < c) (L : ℝ) {B p : ℝ} (hB : 0 ≤ B)
    (hp : p ∈ Ioo 0 2) :
    ∃ C : ℝ, ∀ y : ℝ, 0 ≤ y → -c * y ^ 2 + L * y + B * y ^ p ≤ -(c / 2) * y ^ 2 + C := by
  set w₁ : ℝ := p / 2; set w₂ : ℝ := 1 - p / 2
  have hw₁ : 0 < w₁ := half_pos hp.1; have hw₂ : 0 < w₂ := by dsimp [w₂]; linarith [hp.2]
  have hc4 : 0 < (c / 4) ^ w₁ := Real.rpow_pos_of_pos (by positivity) w₁
  set α₀ : ℝ := (B + 1) / (c / 4) ^ w₁; have hα₀ : 0 < α₀ := div_pos (by linarith) hc4
  set v : ℝ := α₀ ^ (1 / w₂); have hv : 0 < v := Real.rpow_pos_of_pos hα₀ _
  refine ⟨L ^ 2 / c + w₂ * v, fun y hy ↦ ?_⟩
  set u : ℝ := (c / 4) * y ^ 2; have hu : 0 ≤ u := by positivity
  have hlin : L * y ≤ u + L ^ 2 / c := by
    have : 0 ≤ (c * y - 2 * L) ^ 2 / (4 * c) := div_nonneg (sq_nonneg _) (by positivity)
    linarith [show (c * y - 2 * L) ^ 2 / (4 * c) = u - L * y + L ^ 2 / c by
      dsimp [u]; field_simp; ring]
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le hu hv.le (by ring)
  have hu_pow : u ^ w₁ = (c / 4) ^ w₁ * y ^ p := by
    dsimp [u, w₁]; rw [Real.mul_rpow (by positivity) (sq_nonneg y), ← Real.rpow_natCast y 2,
      ← Real.rpow_mul hy]; congr 2; ring
  have hv_pow : v ^ w₂ = α₀ := by
    rw [← Real.rpow_mul hα₀.le, one_div_mul_cancel hw₂.ne', Real.rpow_one]
  have hlhs : u ^ w₁ * v ^ w₂ = (B + 1) * y ^ p := by
    rw [hu_pow, hv_pow]; dsimp [α₀]; field_simp [hc4.ne']
  rw [hlhs] at hgm; have hw₁_le : w₁ * u ≤ u := by nlinarith [show w₁ ≤ 1 by linarith]
  dsimp [u] at hlin hgm hw₁_le; nlinarith [Real.rpow_nonneg hy p]
private lemma integrableOn_exp_quad_add_lin_add_rpow {c : ℝ} (hc : 0 < c) (L : ℝ) {B p : ℝ}
    (hB : 0 ≤ B) (hp : p ∈ Ioo 0 2) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-c * y ^ 2 + L * y + B * y ^ p)) (Ioi 0) := by
  rcases quad_add_lin_add_rpow_le hc L hB hp with ⟨C, hC⟩
  have hcont : ContinuousOn (fun y : ℝ ↦ Real.exp (-c * y ^ 2 + L * y + B * y ^ p)) (Ioi 0) :=
    Real.continuous_exp.comp_continuousOn <| ((continuousOn_const.mul (continuousOn_pow 2)).add
      (continuousOn_const.mul continuousOn_id)).add
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hy ↦ Or.inl (ne_of_gt hy)))
  refine ((integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (half_pos hc)).const_mul (Real.exp C)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [hC y (le_of_lt hy)])
private lemma fresnelKernel_norm (ε a x y₀ : ℝ) (z : ℂ) :
    ‖Complex.exp (-(ε : ℂ) * (z - y₀) ^ 2) * Complex.exp (Complex.I * (a : ℂ) * (z - x) ^ 2)‖ =
      Real.exp (-ε * (z.re - y₀) ^ 2 + ε * z.im ^ 2 - 2 * a * (z.re - x) * z.im) := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
  congr 1; simp [sq, Complex.mul_re, Complex.mul_im]; ring
private lemma rotated_fresnelKernel_norm {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) {ε : ℝ}
    (hε0 : 0 ≤ ε) (a x y₀ : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ‖Complex.exp (-(ε : ℂ) * (rotRay α y - y₀) ^ 2) *
        Complex.exp (Complex.I * (a : ℂ) * (rotRay α y - x) ^ 2)‖ ≤
      Real.exp (-((2 * a / Real.tan α - ε) * Real.sin α ^ 2) * y ^ 2 - ε * y₀ ^ 2 +
        (2 * ε * |y₀| + 2 * |a| * |x|) * y) := by
  rw [fresnelKernel_norm]; simp only [rotRay, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Complex.mul_im, add_zero,
    Complex.exp_ofReal_mul_I_im]; refine Real.exp_le_exp.mpr ?_
  have htan : (2 * a / Real.tan α - ε) * Real.sin α ^ 2 =
      2 * a * Real.sin α * Real.cos α - ε * Real.sin α ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]; have := (sin_pos_of_Ioo hα).ne'; field_simp
  have h1 : y₀ * Real.cos α ≤ |y₀| := (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
    (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one α) (abs_nonneg _)).trans_eq (mul_one _)
  have h2 : a * x * Real.sin α ≤ |a| * |x| := (le_abs_self _).trans <|
    (by rw [abs_mul, abs_mul] : |a * x * Real.sin α| = _).trans_le <|
      (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one α) (by positivity)).trans_eq (mul_one _)
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * ε)) hy
  rw [htan]; nlinarith [show 0 ≤ ε * (y * Real.cos α) ^ 2 by positivity,
    show -ε * (y * Real.cos α - y₀) ^ 2 + ε * (y * Real.sin α) ^ 2 -
        2 * a * (y * Real.cos α - x) * (y * Real.sin α) =
      -(2 * a * Real.sin α * Real.cos α - ε * Real.sin α ^ 2) * y ^ 2 - ε * (y * Real.cos α) ^ 2 -
        ε * y₀ ^ 2 + 2 * ε * (y₀ * Real.cos α) * y + 2 * (a * x * Real.sin α) * y by ring]
private lemma real_fresnel_aemeas_and_bound {a x α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {h : ℂ → ℂ} (hh_cont : ContinuousOn h (sectorPos α)) {A B p : ℝ} (hA : 0 ≤ A)
    (hh_bound : ∀ z ∈ sectorPos α, ‖h z‖ ≤ A * Real.exp (B * ‖z‖ ^ p)) (y₀ : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) : AEStronglyMeasurable (fun y : ℝ ↦ fresnelTerm ε a x y₀ h y)
      (volume.restrict (Ioi (0 : ℝ))) ∧ ∀ᵐ (y : ℝ) ∂volume.restrict (Ioi (0 : ℝ)),
      ‖fresnelTerm ε a x y₀ h y‖ ≤ A * Real.exp (-ε * y ^ 2 + 2 * ε * y₀ * y + B * y ^ p) := by
  refine ⟨((by fun_prop : Continuous _).continuousOn.mul
    (hh_cont.comp Complex.continuous_ofReal.continuousOn
      fun _ hy ↦ ofReal_mem_sectorPos hα hy)).aestronglyMeasurable measurableSet_Ioi, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  rw [norm_mul, fresnelKernel_norm]; simp only [Complex.ofReal_re, Complex.ofReal_im, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, sub_zero]
  have hfn := hh_bound (y : ℂ) (ofReal_mem_sectorPos hα hy)
  rw [Complex.norm_real, Real.norm_of_nonneg hy.le] at hfn
  refine ((mul_le_mul_of_nonneg_left hfn (Real.exp_nonneg _)).trans_eq
    (by rw [mul_left_comm, ← Real.exp_add])).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA)
  linarith [show 0 ≤ ε * y₀ ^ 2 by positivity,
    show -ε * (y - y₀) ^ 2 = -ε * y ^ 2 + 2 * ε * y₀ * y - ε * y₀ ^ 2 by ring]
private lemma rotated_fresnel_aemeas_and_bound {a x α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {h : ℂ → ℂ} (hh_cont : ContinuousOn h (sectorPos α)) {A B p : ℝ} (hA : 0 ≤ A)
    (hh_bound : ∀ z ∈ sectorPos α, ‖h z‖ ≤ A * Real.exp (B * ‖z‖ ^ p)) (y₀ : ℝ) {ε : ℝ}
    (hε0 : 0 ≤ ε) : AEStronglyMeasurable (fun y : ℝ ↦ fresnelTerm ε a x y₀ h (rotRay α y))
      (volume.restrict (Ioi (0 : ℝ))) ∧
    ∀ᵐ (y : ℝ) ∂volume.restrict (Ioi (0 : ℝ)), ‖fresnelTerm ε a x y₀ h (rotRay α y)‖ ≤
      A * Real.exp (-((2 * a / Real.tan α - ε) * Real.sin α ^ 2) * y ^ 2 +
        (2 * ε * |y₀| + 2 * |a| * |x|) * y + B * y ^ p) := by
  refine ⟨((by fun_prop : Continuous _).continuousOn.mul
    (hh_cont.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
      fun _ hy ↦ mul_exp_I_mem_sectorPos hα hy)).aestronglyMeasurable measurableSet_Ioi, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  rw [norm_mul]; have hk := rotated_fresnelKernel_norm hα hε0 a x y₀ hy.le
  have hfn := hh_bound _ (mul_exp_I_mem_sectorPos hα hy)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hy.le] at hfn
  refine ((mul_le_mul hk hfn (norm_nonneg _) (Real.exp_nonneg _)).trans_eq
    (by rw [mul_left_comm, ← Real.exp_add])).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA)
  linarith [show 0 ≤ ε * y₀ ^ 2 by positivity]

/-! ### Proposition 2.1: Fresnel integral on `(0, ∞)` -/

/-- Absolute integrability of the Gaussian-damped Fresnel integrand on `(0, ∞)` for `ε > 0`. -/
theorem integrableOn_fresnel_real {a x α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f (sectorPos α)) {A B p : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : p ∈ Ioo 0 2) (hf_bound : ∀ z ∈ sectorPos α, ‖f z‖ ≤ A * Real.exp (B * ‖z‖ ^ p))
    (y₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y : ℝ ↦ Complex.exp (-(ε : ℂ) * ((y : ℂ) - y₀) ^ 2) *
      Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) - x) ^ 2) * f y) (Ioi 0) := by
  have h := real_fresnel_aemeas_and_bound (a := a) (x := x) hα hf_cont hA hf_bound y₀ hε.le
  exact ((integrableOn_exp_quad_add_lin_add_rpow hε (2 * ε * y₀) hB hp).const_mul A).mono' h.1 h.2
/-- Integrability of the rotated Fresnel integrand on `(0, ∞)` for `0 ≤ ε < 2 a / tan α`. -/
theorem integrableOn_fresnel_rotated {a x α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f (sectorPos α)) {A B p : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : p ∈ Ioo 0 2) (hf_bound : ∀ z ∈ sectorPos α, ‖f z‖ ≤ A * Real.exp (B * ‖z‖ ^ p))
    (y₀ : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 2 * a / Real.tan α) : IntegrableOn (fun y : ℝ ↦
      Complex.exp (-(ε : ℂ) * ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - y₀) ^ 2) *
        Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - x) ^ 2) *
        f ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) (Ioi 0) := by
  have hc := mul_pos (sub_pos.mpr hε) (sq_pos_of_pos (sin_pos_of_Ioo hα))
  have h := rotated_fresnel_aemeas_and_bound (a := a) (x := x) hα hf_cont hA hf_bound y₀ hε0
  exact ((integrableOn_exp_quad_add_lin_add_rpow hc (2 * ε * |y₀| + 2 * |a| * |x|)
    hB hp).const_mul A).mono' h.1 h.2
/-- Absolute integrability of the rotated Fresnel integrand at `ε = 0` on `(0, ∞)`. -/
theorem integrableOn_fresnel_rotated_zero {a x α : ℝ} (ha : 0 < a) (hα : α ∈ Ioo 0 (Real.pi / 2))
    {f : ℂ → ℂ} (hf_cont : ContinuousOn f (sectorPos α)) {A B p : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : p ∈ Ioo 0 2) (hf_bound : ∀ z ∈ sectorPos α, ‖f z‖ ≤ A * Real.exp (B * ‖z‖ ^ p)) :
    IntegrableOn (fun y : ℝ ↦
      Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - x) ^ 2) *
      f ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) (Ioi 0) := by
  simpa using integrableOn_fresnel_rotated (x := x) hα hf_cont hA hB hp hf_bound 0 le_rfl
    (div_pos (by positivity) (tan_pos_of_Ioo hα))
private lemma integral_ray_eq_sub_of_hasDerivAt {U : Set ℂ} {G g : ℂ → ℂ}
    (hg_cont : ContinuousOn g U) (hG : ∀ z ∈ U, HasDerivAt G (g z) z) (hU_conv : Convex ℝ U)
    (z₀ w : ℂ) {b : ℝ} (hb : 0 ≤ b) (hz₀ : z₀ ∈ U) (hzb : z₀ + (b : ℂ) * w ∈ U) :
    ∫ t in (0 : ℝ)..b, w * g (z₀ + (t : ℂ) * w) = G (z₀ + (b : ℂ) * w) - G z₀ := by
  have hseg : ∀ t ∈ Icc (0 : ℝ) b, z₀ + (t : ℂ) * w ∈ U := fun t ht ↦ by
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [le_antisymm ht.2 ht.1]; simpa using hz₀
    · convert hU_conv.add_smul_sub_mem hz₀ hzb ⟨div_nonneg ht.1 hb, (div_le_one hb_pos).mpr ht.2⟩
        using 1; rw [Complex.real_smul]; push_cast; field_simp [hb_pos.ne']; ring
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) b,
      HasDerivAt (G ∘ fun s : ℝ ↦ z₀ + (s : ℂ) * w) (w * g (z₀ + (t : ℂ) * w)) t := by
    rw [uIcc_of_le hb]; intro t ht; have hγ : HasDerivAt (fun s : ℝ ↦ z₀ + (s : ℂ) * w) w t := by
      simpa using (((hasDerivAt_id t).ofReal_comp).mul_const w).const_add z₀
    simpa [smul_eq_mul] using (hG _ (hseg t ht)).scomp t hγ
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ?_).trans (by simp)
  exact ContinuousOn.intervalIntegrable
    (by rw [uIcc_of_le hb]; exact continuousOn_const.mul (hg_cont.comp (by fun_prop) hseg))

/-- Contour-rotated Fresnel integral identity without limit (`0 < ε < 2 a / tan α`). -/
theorem fresnel_integral_pos_without_limit {a x α : ℝ} (ha : 0 < a) (hα : α ∈ Ioo 0 (Real.pi / 2))
    {f : ℂ → ℂ} (hf_cont : ContinuousOn f (sectorPos α))
    (hf_holo : DifferentiableOn ℂ f (interior (sectorPos α))) {A B p : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : p ∈ Ioo 0 2) (hf_bound : ∀ z ∈ sectorPos α, ‖f z‖ ≤ A * Real.exp (B * ‖z‖ ^ p))
    (y₀ : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 2 * a / Real.tan α) :
    (∫ y in Ioi (0 : ℝ), Complex.exp (-(ε : ℂ) * ((y : ℂ) - y₀) ^ 2) *
      Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) - x) ^ 2) * f y) =
    Complex.exp ((α : ℂ) * Complex.I) * ∫ y in Ioi (0 : ℝ),
      Complex.exp (-(ε : ℂ) * ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - y₀) ^ 2) *
        Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - x) ^ 2) *
        f ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) := by
  have hcos := cos_pos_of_Ioo hα; have htan := tan_pos_of_Ioo hα
  let η : ℕ → ℂ := fun n ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (((α / 2 : ℝ) : ℂ) * Complex.I)
  have hη_mem : ∀ n, η n ∈ interior (sectorPos α) := fun n ↦ by
    rw [mem_interior_sectorPos_iff_arg hα]; have hr : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _), ?_⟩
    dsimp [η]; rw [Complex.exp_mul_I, Complex.arg_mul_cos_add_sin_mul_I hr
      ⟨by linarith [Real.pi_pos, hα.1], by linarith [Real.pi_pos, hα.2]⟩]
    exact ⟨by linarith [hα.1], by linarith [hα.1]⟩
  have hη_norm : ∀ n, ‖η n‖ ≤ 1 := fun n ↦ by
    dsimp [η]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hη_lim : Tendsto η atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ by simp [one_div]
    simpa [η, zero_mul] using ((Complex.continuous_ofReal.tendsto 0).comp hinv).mul_const _
  have hf_shift_lim : ∀ z ∈ sectorPos α, Tendsto (fun n ↦ f (z + η n)) atTop (𝓝 (f z)) :=
    fun z hz ↦ (hf_cont z hz).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using tendsto_const_nhds.add hη_lim, Filter.Eventually.of_forall fun n ↦
        interior_subset (add_mem_interior_sectorPos_of_mem_closure hα (subset_closure hz)
          (hη_mem n))⟩
  set A₁ : ℝ := A * Real.exp (B * 2 ^ p); set B₁ : ℝ := B * 2 ^ p
  have ⟨hA₁, hB₁⟩ : 0 ≤ A₁ ∧ 0 ≤ B₁ := ⟨by positivity, by positivity⟩
  have hfη_cont : ∀ n, ContinuousOn (fun z : ℂ ↦ f (z + η n)) (sectorPos α) := fun n ↦
    hf_cont.comp (by fun_prop) fun _ hz ↦
      interior_subset (add_mem_interior_sectorPos_of_mem_closure hα (subset_closure hz) (hη_mem n))
  have hfη_cl : ∀ n, ∀ z ∈ closure (sectorPos α), ‖f (z + η n)‖ ≤ A₁ * Real.exp (B₁ * ‖z‖ ^ p) :=
    fun n _ hz ↦ shifted_sector_bound hα hA hB hp hf_bound (hη_mem n) (hη_norm n) hz
  have hfη_bnd : ∀ n, ∀ z ∈ sectorPos α, ‖f (z + η n)‖ ≤ A₁ * Real.exp (B₁ * ‖z‖ ^ p) :=
    fun n z hz ↦ hfη_cl n z (subset_closure hz)
  have hshift : ∀ n, (∫ y in Ioi (0 : ℝ), fresnelTerm ε a x y₀ (fun z ↦ f (z + η n)) y) =
      Complex.exp ((α : ℂ) * Complex.I) *
        ∫ y in Ioi (0 : ℝ), fresnelTerm ε a x y₀ (fun z ↦ f (z + η n)) (rotRay α y) := fun n ↦ by
    set U : Set ℂ := {z : ℂ | z + η n ∈ interior (sectorPos α)}
    have hU_conv : Convex ℝ U := fun z₁ hz₁ z₂ hz₂ t₁ t₂ ht₁ ht₂ ht ↦ by
      change (t₁ • z₁ + t₂ • z₂) + η n ∈ interior (sectorPos α)
      suffices (t₁ • z₁ + t₂ • z₂) + η n = t₁ • (z₁ + η n) + t₂ • (z₂ + η n) from
        this ▸ convex_interior_sectorPos hα hz₁ hz₂ ht₁ ht₂ ht
      calc (t₁ • z₁ + t₂ • z₂) + η n = t₁ • z₁ + t₂ • z₂ + (t₁ + t₂) • η n := by rw [ht, one_smul]
        _ = t₁ • (z₁ + η n) + t₂ • (z₂ + η n) := by rw [add_smul, smul_add, smul_add]; abel
    have h0U : (0 : ℂ) ∈ U := by simpa [U] using hη_mem n
    set g : ℂ → ℂ := fresnelTerm ε a x y₀ (fun z ↦ f (z + η n))
    have hg_diff : DifferentiableOn ℂ g U :=
      (Differentiable.differentiableOn (by fun_prop)).mul (hf_holo.comp (by fun_prop) fun _ ↦ id)
    rcases TauCeti.Contour.isExactOn_of_starConvex (isOpen_interior.preimage (by fun_prop))
      (hU_conv.starConvex h0U) hg_diff with ⟨G, hG⟩
    have htri : ∀ R : ℝ, 0 < R → (∫ y in (0 : ℝ)..R, g y) =
        (∫ y in (0 : ℝ)..(R / Real.cos α), Complex.exp ((α : ℂ) * Complex.I) * g (rotRay α y)) -
        ∫ y in (0 : ℝ)..(R * Real.tan α), Complex.I * g ((R : ℂ) + (y : ℂ) * Complex.I) := by
      intro R hR; have hRU : (R : ℂ) ∈ U := add_mem_interior_sectorPos_of_mem_closure hα
        (ofReal_mem_closure_sectorPos hα hR.le) (hη_mem n)
      have htop_eq : (((R / Real.cos α : ℝ) : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) =
          (R : ℂ) + ((R * Real.tan α : ℝ) : ℂ) * Complex.I := by
        have hcC : Complex.cos α ≠ 0 := by exact_mod_cast hcos.ne'
        rw [Complex.exp_mul_I, Real.tan_eq_sin_div_cos]; push_cast; field_simp [hcC]
      have htopU : (R : ℂ) + ((R * Real.tan α : ℝ) : ℂ) * Complex.I ∈ U := htop_eq ▸
        add_mem_interior_sectorPos_of_mem_closure hα
          (mul_exp_I_mem_closure_sectorPos hα (div_nonneg hR.le hcos.le)) (hη_mem n)
      have h1 : (∫ y in (0 : ℝ)..R, g y) = G R - G 0 := by
        simpa using integral_ray_eq_sub_of_hasDerivAt hg_diff.continuousOn hG hU_conv 0 1 hR.le h0U
          (by simpa using hRU)
      have h2 : (∫ y in (0 : ℝ)..(R / Real.cos α),
          Complex.exp ((α : ℂ) * Complex.I) * g (rotRay α y)) =
          G ((R : ℂ) + ((R * Real.tan α : ℝ) : ℂ) * Complex.I) - G 0 := by
        have := integral_ray_eq_sub_of_hasDerivAt hg_diff.continuousOn hG hU_conv 0
          (Complex.exp ((α : ℂ) * Complex.I)) (div_nonneg hR.le hcos.le) h0U
          (by rw [zero_add, htop_eq]; exact htopU)
        rw [zero_add, htop_eq] at this; simpa [rotRay] using this
      rw [h1, h2, integral_ray_eq_sub_of_hasDerivAt hg_diff.continuousOn hG hU_conv (R : ℂ)
        Complex.I (mul_nonneg hR.le htan.le) hRU htopU]; ring
    have hγ₁ := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_fresnel_real (a := a) (x := x) hα (hfη_cont n) hA₁ hB₁ hp (hfη_bnd n) y₀ hε0)
      tendsto_id
    have hγ₂ := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
      ((integrableOn_fresnel_rotated (x := x) hα (hfη_cont n) hA₁ hB₁ hp (hfη_bnd n) y₀ hε0.le
        hε).const_mul (Complex.exp ((α : ℂ) * Complex.I)))
      (by simpa [div_eq_inv_mul] using Tendsto.const_mul_atTop (inv_pos.mpr hcos) tendsto_id :
        Tendsto (fun R : ℝ ↦ R / Real.cos α) atTop atTop)
    have hγ₃ : Tendsto (fun R : ℝ ↦ ∫ y in (0 : ℝ)..(R * Real.tan α),
        Complex.I * g ((R : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      set δ : ℝ := 2 * a - ε * Real.tan α; have hδ : 0 < δ := by linarith [(lt_div_iff₀ htan).mp hε]
      set B₂ : ℝ := B₁ * (1 + Real.tan α) ^ p; have hB₂ : 0 ≤ B₂ := by positivity
      rcases quad_add_lin_add_rpow_le hε0 (2 * ε * y₀ + 1) hB₂ hp with ⟨C, hC⟩
      have hsq_atBot : Tendsto (fun R : ℝ ↦ -(ε / 2) * R ^ 2 + C) atTop atBot :=
        Tendsto.atBot_add ((tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (half_pos hε0)
          (tendsto_pow_atTop (n := 2) (by norm_num)))).congr fun _ ↦ by dsimp; ring)
          tendsto_const_nhds
      have hexp_zero : Tendsto (fun R : ℝ ↦ A₁ * Real.tan α * Real.exp (-(ε / 2) * R ^ 2 + C))
          atTop (𝓝 0) := by
        simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hsq_atBot).const_mul (A₁ * Real.tan α)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [eventually_gt_atTop (max 0 (2 * a * |x| / δ))] with R hR_gt
      have hR : 0 < R := (le_max_left _ _).trans_lt hR_gt; have hδR : 2 * a * x ≤ δ * R := by
        nlinarith [(div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hR_gt), le_abs_self x, ha]
      have hbound_seg : ∀ y ∈ Ι (0 : ℝ) (R * Real.tan α),
          ‖Complex.I * g ((R : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            A₁ * Real.exp (-ε * R ^ 2 + 2 * ε * y₀ * R + B₂ * R ^ p) := by
        rw [uIoc_of_le (mul_nonneg hR.le htan.le)]; intro y ⟨hy0, hytan⟩
        rw [norm_mul, Complex.norm_I, one_mul, norm_mul, fresnelKernel_norm]
        have hre : ((R : ℂ) + (y : ℂ) * Complex.I).re = R := by simp
        have him : ((R : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
        rw [hre, him]; have hz_cl : (R : ℂ) + (y : ℂ) * Complex.I ∈ closure (sectorPos α) := by
          rw [mem_closure_sectorPos_iff_cone hα, hre, him]
          refine ⟨hy0.le, (mul_le_mul_of_nonneg_right hytan hcos.le).trans_eq ?_⟩
          rw [Real.tan_eq_sin_div_cos]; field_simp [hcos.ne']
        have hexp1 : -ε * (R - y₀) ^ 2 + ε * y ^ 2 - 2 * a * (R - x) * y ≤
            -ε * R ^ 2 + 2 * ε * y₀ * R := by
          have hy_term : ε * y ≤ 2 * a * (R - x) := (mul_le_mul_of_nonneg_left hytan hε0.le).trans
            (by linarith [show ε * (R * Real.tan α) = 2 * a * R - δ * R by ring])
          linarith [mul_nonneg hy0.le (sub_nonneg.mpr hy_term), show 0 ≤ ε * y₀ ^ 2 by positivity,
            show -ε * (R - y₀) ^ 2 + ε * y ^ 2 - 2 * a * (R - x) * y =
              -ε * R ^ 2 + 2 * ε * y₀ * R - ε * y₀ ^ 2 - y * (2 * a * (R - x) - ε * y) by ring]
        have hfn2 : ‖f ((R : ℂ) + (y : ℂ) * Complex.I + η n)‖ ≤ A₁ * Real.exp (B₂ * R ^ p) := by
          refine (hfη_cl n _ hz_cl).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA₁)
          rw [show B₂ * R ^ p = B₁ * ((1 + Real.tan α) ^ p * R ^ p) from mul_assoc _ _ _,
            ← Real.mul_rpow (by positivity) hR.le]
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
            ((norm_add_le _ _).trans ?_) hp.1.le) hB₁
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hR.le, Real.norm_of_nonneg hy0.le]; linarith
        exact (mul_le_mul (Real.exp_le_exp.mpr hexp1) hfn2 (norm_nonneg _)
          (Real.exp_nonneg _)).trans_eq (by rw [mul_left_comm, ← Real.exp_add, add_assoc])
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound_seg
      rw [sub_zero, abs_of_nonneg (mul_nonneg hR.le htan.le)] at hint_le
      refine (hint_le.trans_eq ?_).trans (mul_le_mul_of_nonneg_left
        (((mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp R] : R ≤ Real.exp R)
          (Real.exp_nonneg (-ε * R ^ 2 + 2 * ε * y₀ * R + B₂ * R ^ p))).trans_eq ?_).trans
          (Real.exp_le_exp.mpr (hC R hR.le))) (mul_nonneg hA₁ htan.le))
      · ring
      · rw [← Real.exp_add]; congr 1; ring
    have hrhs := (hγ₂.sub hγ₃).congr'
      (by filter_upwards [eventually_gt_atTop 0] with R hR; exact (htri R hR).symm)
    simpa [g, fresnelTerm, rotRay, sub_zero, MeasureTheory.integral_const_mul] using
      tendsto_nhds_unique hγ₁ hrhs
  have hreal_ab := fun n ↦ real_fresnel_aemeas_and_bound (a := a) (x := x) hα (hfη_cont n) hA₁
    (hfη_bnd n) y₀ hε0.le
  have hlhs_lim := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun y : ℝ ↦ A₁ * Real.exp (-ε * y ^ 2 + 2 * ε * y₀ * y + B₁ * y ^ p)) (fun n ↦ (hreal_ab n).1)
    ((integrableOn_exp_quad_add_lin_add_rpow hε0 (2 * ε * y₀) hB₁ hp).const_mul A₁)
    (fun n ↦ (hreal_ab n).2) <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact tendsto_const_nhds.mul (hf_shift_lim (y : ℂ) (ofReal_mem_sectorPos hα hy))
  have hc := mul_pos (sub_pos.mpr hε) (sq_pos_of_pos (sin_pos_of_Ioo hα))
  have hrot_ab := fun n ↦ rotated_fresnel_aemeas_and_bound (a := a) (x := x) hα (hfη_cont n) hA₁
    (hfη_bnd n) y₀ hε0.le
  have hrhs_lim := (tendsto_const_nhds (x := Complex.exp ((α : ℂ) * Complex.I))).mul <|
    MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun y : ℝ ↦ A₁ * Real.exp (-((2 * a / Real.tan α - ε) * Real.sin α ^ 2) * y ^ 2 +
        (2 * ε * |y₀| + 2 * |a| * |x|) * y + B₁ * y ^ p)) (fun n ↦ (hrot_ab n).1)
      ((integrableOn_exp_quad_add_lin_add_rpow hc (2 * ε * |y₀| + 2 * |a| * |x|)
        hB₁ hp).const_mul A₁) (fun n ↦ (hrot_ab n).2) <| by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        exact tendsto_const_nhds.mul (hf_shift_lim _ (mul_exp_I_mem_sectorPos hα hy))
  exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun n ↦ (hshift n).symm)
/-- Limit as `ε → 0⁺` of the Gaussian-damped Fresnel integral on `(0, ∞)`. -/
theorem tendsto_fresnel_integral_pos {a x α : ℝ} (ha : 0 < a) (hα : α ∈ Ioo 0 (Real.pi / 2))
    {f : ℂ → ℂ} (hf_cont : ContinuousOn f (sectorPos α))
    (hf_holo : DifferentiableOn ℂ f (interior (sectorPos α))) {A B p : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : p ∈ Ioo 0 2) (hf_bound : ∀ z ∈ sectorPos α, ‖f z‖ ≤ A * Real.exp (B * ‖z‖ ^ p)) (y₀ : ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ y in Ioi (0 : ℝ), Complex.exp (-(ε : ℂ) * ((y : ℂ) - y₀) ^ 2) *
      Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) - x) ^ 2) * f y) (𝓝[>] 0)
      (𝓝 (Complex.exp ((α : ℂ) * Complex.I) * ∫ y in Ioi (0 : ℝ),
        Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - x) ^ 2) *
        f ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I)))) := by
  have htan := tan_pos_of_Ioo hα; set ε₀ : ℝ := a / Real.tan α; have hε₀ : 0 < ε₀ := div_pos ha htan
  set c₀ : ℝ := ε₀ * Real.sin α ^ 2; set L₀ : ℝ := 2 * ε₀ * |y₀| + 2 * |a| * |x|
  have hc₀ : 0 < c₀ := mul_pos hε₀ (sq_pos_of_pos (sin_pos_of_Ioo hα))
  refine ((tendsto_const_nhds (x := Complex.exp ((α : ℂ) * Complex.I))).mul <|
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (F := fun ε y ↦ fresnelTerm ε a x y₀ f (rotRay α y))
      (fun y : ℝ ↦ A * Real.exp (-c₀ * y ^ 2 + L₀ * y + B * y ^ p)) ?_ ?_
      ((integrableOn_exp_quad_add_lin_add_rpow hc₀ L₀ hB hp).const_mul A) ?_).congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (rotated_fresnel_aemeas_and_bound hα hf_cont hA hf_bound y₀ hε.le).1
  · filter_upwards [Ioo_mem_nhdsGT hε₀] with ε ⟨hε_pos, hε_lt⟩
    filter_upwards [(rotated_fresnel_aemeas_and_bound (a := a) (x := x) hα hf_cont hA hf_bound y₀
      hε_pos.le).2, ae_restrict_mem measurableSet_Ioi] with y hy_bnd (hy : 0 < y)
    refine hy_bnd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA)
    have hc_le : c₀ ≤ (2 * a / Real.tan α - ε) * Real.sin α ^ 2 := mul_le_mul_of_nonneg_right
      (by dsimp [ε₀] at hε_lt ⊢; linarith [mul_div_assoc (2 : ℝ) a (Real.tan α)]) (sq_nonneg _)
    nlinarith [sq_nonneg y, hy.le, show 2 * ε * |y₀| + 2 * |a| * |x| ≤ L₀ by
      dsimp [L₀]; nlinarith [hε_lt.le, abs_nonneg y₀] ]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
    have hcont_ε : Continuous fun ε : ℝ ↦ fresnelTerm ε a x y₀ f (rotRay α y) := by fun_prop
    simpa [fresnelTerm] using (hcont_ε.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (div_pos (mul_pos zero_lt_two ha) htan)] with ε ⟨hε0, hε_lt⟩
    exact (fresnel_integral_pos_without_limit ha hα hf_cont hf_holo hA hB hp hf_bound y₀
      hε0 hε_lt).symm
/-- Combined statement of the Fresnel integral theorem on `(0, ∞)` (`S_α^+`). -/
theorem prop_fresnel_integral {a x α : ℝ} (ha : 0 < a) (hα : α ∈ Ioo 0 (Real.pi / 2)) {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f (sectorPos α))
    (hf_holo : DifferentiableOn ℂ f (interior (sectorPos α))) {A B p : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : p ∈ Ioo 0 2) (hf_bound : ∀ z ∈ sectorPos α, ‖f z‖ ≤ A * Real.exp (B * ‖z‖ ^ p)) (y₀ : ℝ) :
    (∀ ε > (0 : ℝ), IntegrableOn (fun y : ℝ ↦ Complex.exp (-(ε : ℂ) * ((y : ℂ) - y₀) ^ 2) *
      Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) - x) ^ 2) * f y) (Ioi 0)) ∧
    IntegrableOn (fun y : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) *
      ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - x) ^ 2) *
      f ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) (Ioi 0) ∧
    (∀ ε : ℝ, 0 < ε → ε < 2 * a / Real.tan α →
      (∫ y in Ioi (0 : ℝ), Complex.exp (-(ε : ℂ) * ((y : ℂ) - y₀) ^ 2) *
          Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) - x) ^ 2) * f y) =
        Complex.exp ((α : ℂ) * Complex.I) * ∫ y in Ioi (0 : ℝ),
        Complex.exp (-(ε : ℂ) * ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - y₀) ^ 2) *
        Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - x) ^ 2) *
        f ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) ∧
    Tendsto (fun ε : ℝ ↦ ∫ y in Ioi (0 : ℝ), Complex.exp (-(ε : ℂ) * ((y : ℂ) - y₀) ^ 2) *
        Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) - x) ^ 2) * f y) (𝓝[>] 0)
      (𝓝 (Complex.exp ((α : ℂ) * Complex.I) * ∫ y in Ioi (0 : ℝ),
        Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - x) ^ 2) *
        f ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I)))) :=
  ⟨fun _ hε ↦ integrableOn_fresnel_real hα hf_cont hA hB hp hf_bound y₀ hε,
    integrableOn_fresnel_rotated_zero ha hα hf_cont hA hB hp hf_bound,
    fun _ hε0 hε ↦ fresnel_integral_pos_without_limit ha hα hf_cont hf_holo hA hB hp hf_bound
      y₀ hε0 hε, tendsto_fresnel_integral_pos ha hα hf_cont hf_holo hA hB hp hf_bound y₀⟩

/-! ### Corollary 2.2: Fresnel integral on `ℝ` (`doubleSector α`) -/

private lemma integrable_of_integrableOn_Ioi_and_neg {g : ℝ → ℂ}
    (hpos : IntegrableOn g (Ioi 0)) (hneg : IntegrableOn (fun y : ℝ ↦ g (-y)) (Ioi 0)) :
    Integrable g := by
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding (f := g) (s := Iio (0 : ℝ))
  rw [(by simp : (Neg.neg : ℝ → ℝ) ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ))] at hmp
  rw [← integrableOn_univ, ← union_compl_self (Ioi (0 : ℝ)), compl_Ioi]
  exact hpos.union ((hmp.mp hneg).congr_set_ae Iio_ae_eq_Iic.symm)
private lemma integral_univ_eq_integral_Ioi_add_neg {g : ℝ → ℂ} (hg : Integrable g) :
    (∫ y : ℝ, g y) = (∫ y in Ioi (0 : ℝ), g y) + ∫ y in Ioi (0 : ℝ), g (-y) := by
  rw [← MeasureTheory.integral_add_compl measurableSet_Ioi hg, compl_Ioi,
    ← integral_comp_neg_Ioi (0 : ℝ) g, neg_zero]
private lemma pos_comp_continuous_and_bound {α : ℝ} {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f (doubleSector α)) {A B p : ℝ}
    (hf_bound : ∀ z ∈ doubleSector α, ‖f z‖ ≤ A * Real.exp (B * ‖z‖ ^ p)) :
    ContinuousOn f (sectorPos α) ∧ (∀ z ∈ sectorPos α, ‖f z‖ ≤ A * Real.exp (B * ‖z‖ ^ p)) ∧
      ContinuousOn (fun z : ℂ ↦ f (-z)) (sectorPos α) ∧
      ∀ z ∈ sectorPos α, ‖f (-z)‖ ≤ A * Real.exp (B * ‖z‖ ^ p) :=
  ⟨hf_cont.mono (sectorPos_subset_doubleSector α),
    fun z hz ↦ hf_bound z (sectorPos_subset_doubleSector α hz),
    hf_cont.comp continuous_neg.continuousOn fun _ hz ↦ neg_mem_doubleSector_of_mem_sectorPos hz,
    fun z hz ↦ by simpa [norm_neg] using hf_bound (-z) (neg_mem_doubleSector_of_mem_sectorPos hz)⟩
private lemma neg_holo_sectorPos {α : ℝ} {f : ℂ → ℂ}
    (hf_holo : DifferentiableOn ℂ f (interior (doubleSector α))) :
    DifferentiableOn ℂ (fun z : ℂ ↦ f (-z)) (interior (sectorPos α)) :=
  hf_holo.comp differentiable_neg.differentiableOn fun _ hz ↦
    neg_interior_sectorPos_subset_interior_doubleSector α (Set.mem_neg.mpr (by simpa using hz))
private lemma fresnelTerm_neg_real (ε a x y₀ : ℝ) (f : ℂ → ℂ) (y : ℝ) :
    fresnelTerm ε a x y₀ f ((-y : ℝ) : ℂ) =
      fresnelTerm ε a (-x) (-y₀) (fun z ↦ f (-z)) (y : ℂ) := by
  simp only [fresnelTerm, Complex.ofReal_neg]; congr 1; congr 1 <;> (congr 1; ring)
private lemma fresnelTerm_neg_rotated (ε a x y₀ α : ℝ) (f : ℂ → ℂ) (y : ℝ) :
    fresnelTerm ε a x y₀ f (rotRay α (-y)) =
      fresnelTerm ε a (-x) (-y₀) (fun z ↦ f (-z)) (rotRay α y) := by
  simp only [fresnelTerm, rotRay, Complex.ofReal_neg, neg_mul]; congr 1; congr 1 <;> (congr 1; ring)
/-- Integrability on `ℝ` of the Gaussian-damped Fresnel integrand for `f` on `doubleSector α`. -/
theorem integrable_fresnel_doubleSector_real {a x α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f (doubleSector α)) {A B p : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : p ∈ Ioo 0 2) (hf_bound : ∀ z ∈ doubleSector α, ‖f z‖ ≤ A * Real.exp (B * ‖z‖ ^ p))
    (y₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun y : ℝ ↦ Complex.exp (-(ε : ℂ) * ((y : ℂ) - y₀) ^ 2) *
      Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) - x) ^ 2) * f y) := by
  rcases pos_comp_continuous_and_bound hf_cont hf_bound with ⟨hp_cont, hp_bnd, hn_cont, hn_bnd⟩
  exact integrable_of_integrableOn_Ioi_and_neg
    (integrableOn_fresnel_real hα hp_cont hA hB hp hp_bnd y₀ hε)
    ((integrableOn_fresnel_real hα hn_cont hA hB hp hn_bnd (-y₀) hε).congr_fun
      (fun y _ ↦ (fresnelTerm_neg_real ε a x y₀ f y).symm) measurableSet_Ioi)
/-- Integrability on `ℝ` of the rotated Fresnel integrand for `0 ≤ ε < 2 a / tan α`. -/
theorem integrable_fresnel_doubleSector_rotated {a x α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {f : ℂ → ℂ} (hf_cont : ContinuousOn f (doubleSector α)) {A B p : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : p ∈ Ioo 0 2) (hf_bound : ∀ z ∈ doubleSector α, ‖f z‖ ≤ A * Real.exp (B * ‖z‖ ^ p))
    (y₀ : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 2 * a / Real.tan α) : Integrable (fun y : ℝ ↦
      Complex.exp (-(ε : ℂ) * ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - y₀) ^ 2) *
        Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - x) ^ 2) *
        f ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) := by
  rcases pos_comp_continuous_and_bound hf_cont hf_bound with ⟨hp_cont, hp_bnd, hn_cont, hn_bnd⟩
  exact integrable_of_integrableOn_Ioi_and_neg
    (integrableOn_fresnel_rotated hα hp_cont hA hB hp hp_bnd y₀ hε0 hε)
    ((integrableOn_fresnel_rotated hα hn_cont hA hB hp hn_bnd (-y₀) hε0 hε).congr_fun
      (fun y _ ↦ (fresnelTerm_neg_rotated ε a x y₀ α f y).symm) measurableSet_Ioi)
/-- Integrability on `ℝ` of the rotated Fresnel integrand at `ε = 0` on `doubleSector α`. -/
theorem integrable_fresnel_doubleSector_rotated_zero {a x α : ℝ} (ha : 0 < a)
    (hα : α ∈ Ioo 0 (Real.pi / 2)) {f : ℂ → ℂ} (hf_cont : ContinuousOn f (doubleSector α))
    {A B p : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : p ∈ Ioo 0 2)
    (hf_bound : ∀ z ∈ doubleSector α, ‖f z‖ ≤ A * Real.exp (B * ‖z‖ ^ p)) : Integrable (fun y : ℝ ↦
      Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - x) ^ 2) *
      f ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) := by
  simpa using integrable_fresnel_doubleSector_rotated (x := x) hα hf_cont hA hB hp hf_bound 0
    le_rfl (div_pos (by positivity) (tan_pos_of_Ioo hα))
/-- Contour-rotated Fresnel integral identity on `ℝ` without limit (`0 < ε < 2 a / tan α`). -/
theorem fresnel_integral_doubleSector_without_limit {a x α : ℝ} (ha : 0 < a)
    (hα : α ∈ Ioo 0 (Real.pi / 2)) {f : ℂ → ℂ} (hf_cont : ContinuousOn f (doubleSector α))
    (hf_holo : DifferentiableOn ℂ f (interior (doubleSector α))) {A B p : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hp : p ∈ Ioo 0 2)
    (hf_bound : ∀ z ∈ doubleSector α, ‖f z‖ ≤ A * Real.exp (B * ‖z‖ ^ p)) (y₀ : ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < 2 * a / Real.tan α) :
    (∫ y : ℝ, Complex.exp (-(ε : ℂ) * ((y : ℂ) - y₀) ^ 2) *
      Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) - x) ^ 2) * f y) =
    Complex.exp ((α : ℂ) * Complex.I) * ∫ y : ℝ,
      Complex.exp (-(ε : ℂ) * ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - y₀) ^ 2) *
        Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - x) ^ 2) *
        f ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) := by
  rcases pos_comp_continuous_and_bound hf_cont hf_bound with ⟨hp_cont, hp_bnd, hn_cont, hn_bnd⟩
  rw [integral_univ_eq_integral_Ioi_add_neg
      (integrable_fresnel_doubleSector_real hα hf_cont hA hB hp hf_bound y₀ hε0),
    integral_univ_eq_integral_Ioi_add_neg
      (integrable_fresnel_doubleSector_rotated hα hf_cont hA hB hp hf_bound y₀ hε0.le hε)]
  have hlhs_neg := setIntegral_congr_fun (s := Ioi (0 : ℝ)) (μ := volume) measurableSet_Ioi
    fun y _ ↦ fresnelTerm_neg_real ε a x y₀ f y
  have hrhs_neg := setIntegral_congr_fun (s := Ioi (0 : ℝ)) (μ := volume) measurableSet_Ioi
    fun y _ ↦ fresnelTerm_neg_rotated ε a x y₀ α f y
  dsimp only [fresnelTerm, rotRay] at hlhs_neg hrhs_neg; rw [hlhs_neg, hrhs_neg,
    fresnel_integral_pos_without_limit ha hα hp_cont
      (hf_holo.mono (interior_sectorPos_subset_interior_doubleSector α)) hA hB hp hp_bnd y₀ hε0 hε,
    fresnel_integral_pos_without_limit ha hα hn_cont (neg_holo_sectorPos hf_holo) hA hB hp
      hn_bnd (-y₀) hε0 hε, mul_add]
/-- Limit as `ε → 0⁺` of the Gaussian-damped Fresnel integral on `ℝ` for `f` on `doubleSector α`. -/
theorem tendsto_fresnel_integral_doubleSector {a x α : ℝ} (ha : 0 < a)
    (hα : α ∈ Ioo 0 (Real.pi / 2)) {f : ℂ → ℂ} (hf_cont : ContinuousOn f (doubleSector α))
    (hf_holo : DifferentiableOn ℂ f (interior (doubleSector α))) {A B p : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hp : p ∈ Ioo 0 2)
    (hf_bound : ∀ z ∈ doubleSector α, ‖f z‖ ≤ A * Real.exp (B * ‖z‖ ^ p)) (y₀ : ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ y : ℝ, Complex.exp (-(ε : ℂ) * ((y : ℂ) - y₀) ^ 2) *
      Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) - x) ^ 2) * f y) (𝓝[>] 0)
      (𝓝 (Complex.exp ((α : ℂ) * Complex.I) * ∫ y : ℝ,
        Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - x) ^ 2) *
        f ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I)))) := by
  rcases pos_comp_continuous_and_bound hf_cont hf_bound with ⟨hp_cont, hp_bnd, hn_cont, hn_bnd⟩
  have hpos := tendsto_fresnel_integral_pos (x := x) ha hα hp_cont
    (hf_holo.mono (interior_sectorPos_subset_interior_doubleSector α)) hA hB hp hp_bnd y₀
  have hneg := tendsto_fresnel_integral_pos (x := -x) ha hα hn_cont (neg_holo_sectorPos hf_holo)
    hA hB hp hn_bnd (-y₀)
  rw [integral_univ_eq_integral_Ioi_add_neg
    (integrable_fresnel_doubleSector_rotated_zero ha hα hf_cont hA hB hp hf_bound), mul_add]
  have hrhs_neg : (∫ y in Ioi (0 : ℝ), Complex.exp (Complex.I * (a : ℂ) * (rotRay α (-y) - x) ^ 2) *
      f (rotRay α (-y))) = ∫ y in Ioi (0 : ℝ),
      Complex.exp (Complex.I * (a : ℂ) * (rotRay α y - (-x : ℝ)) ^ 2) * f (-(rotRay α y)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      simp only [rotRay, Complex.ofReal_neg]; congr 1 <;> (congr 1; ring)
  dsimp only [rotRay] at hrhs_neg; rw [hrhs_neg]; refine (hpos.add hneg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [integral_univ_eq_integral_Ioi_add_neg
    (integrable_fresnel_doubleSector_real hα hf_cont hA hB hp hf_bound y₀ hε)]
  exact congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun y _ ↦
    (fresnelTerm_neg_real ε a x y₀ f y).symm)
/-- Combined statement of the Fresnel integral theorem on `ℝ` (`S_α`). -/
theorem cor_fresnel_integral {a x α : ℝ} (ha : 0 < a) (hα : α ∈ Ioo 0 (Real.pi / 2)) {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f (doubleSector α))
    (hf_holo : DifferentiableOn ℂ f (interior (doubleSector α))) {A B p : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hp : p ∈ Ioo 0 2)
    (hf_bound : ∀ z ∈ doubleSector α, ‖f z‖ ≤ A * Real.exp (B * ‖z‖ ^ p)) (y₀ : ℝ) :
    (∀ ε > (0 : ℝ), Integrable (fun y : ℝ ↦ Complex.exp (-(ε : ℂ) * ((y : ℂ) - y₀) ^ 2) *
      Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) - x) ^ 2) * f y)) ∧
    Integrable (fun y : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) *
      ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - x) ^ 2) *
      f ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) ∧
    (∀ ε : ℝ, 0 < ε → ε < 2 * a / Real.tan α →
      (∫ y : ℝ, Complex.exp (-(ε : ℂ) * ((y : ℂ) - y₀) ^ 2) *
          Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) - x) ^ 2) * f y) =
        Complex.exp ((α : ℂ) * Complex.I) * ∫ y : ℝ,
        Complex.exp (-(ε : ℂ) * ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - y₀) ^ 2) *
        Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - x) ^ 2) *
        f ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) ∧
    Tendsto (fun ε : ℝ ↦ ∫ y : ℝ, Complex.exp (-(ε : ℂ) * ((y : ℂ) - y₀) ^ 2) *
        Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) - x) ^ 2) * f y) (𝓝[>] 0)
      (𝓝 (Complex.exp ((α : ℂ) * Complex.I) * ∫ y : ℝ,
        Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - x) ^ 2) *
        f ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I)))) :=
  ⟨fun _ hε ↦ integrable_fresnel_doubleSector_real hα hf_cont hA hB hp hf_bound y₀ hε,
    integrable_fresnel_doubleSector_rotated_zero ha hα hf_cont hA hB hp hf_bound,
    fun _ hε0 hε ↦ fresnel_integral_doubleSector_without_limit ha hα hf_cont hf_holo hA hB hp
      hf_bound y₀ hε0 hε,
    tendsto_fresnel_integral_doubleSector ha hα hf_cont hf_holo hA hB hp hf_bound y₀⟩

end Papers.arxiv_2203_10055
