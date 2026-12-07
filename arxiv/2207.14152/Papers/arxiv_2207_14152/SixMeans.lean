module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asha Barua, Angelina Chavera, Ivan
   Djordjevic, Valerie Manzano, Sergio Soto Quintero, Mrinal Kanti Roychowdhury, Hilda Tejeda,
   "Quantization for the mixtures of overlap probability distributions", arXiv:2207.14152v2,
   https://arxiv.org/abs/2207.14152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_14152.FourFive

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PaperLib.Probability.Quantization.VoronoiCVT
import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
import Papers.arxiv_2207_14152.VoronoiConditions
import TauCeti.Probability.Density

/-!
# Interval Membership for $n \ge 4$ and Six-Means Analysis (`p = 1/2`)

This module formalizes Lemma 3.6 ($n \ge 4$) and Proposition 3.7 ($n = 6$) of
`arXiv:2207.14152v2` for the symmetric overlap uniform mixture `overlapUniformMeasure (1 / 2)`.

## Main declarations

- `symmetricSixCodebook`, `symmetricSixCodebook_def`, `symmetricSixCodebook_card`: the $6$-point
  symmetric codebook $\{1/8, 3/8, 5/8, 7/8, 9/8, 11/8\}$ of Proposition 3.7.
- `lemma3_interval_membership`: Lemma 3.6 proved unconditionally for every
  optimal set of $n$-means ($n \ge 4$) without assuming reflection symmetry.
- `lemma3_symmetric_interval_membership`: Lemma 3.6 proved for every optimal
  symmetric set of $n$-means ($n \ge 4$).
- `prop6_six_means_symmetric`: Proposition 3.7 proved in its exact domain of
  validity — `symmetricSixCodebook` is the unique optimal symmetric $6$-means with distortion error
  $1 / 192$.
- `prop6_six_means_not_globally_optimal`, `six_means_not_symmetric_optimal`: global suboptimality
  of `symmetricSixCodebook` ($V_6 \le 7961 / 1536000 < 1 / 192$) and non-existence of any
  reflection-symmetric globally optimal $6$-means.

## Source correspondence

- `08.02.2025.Overlap_mixed_distribution.tex` (`arXiv:2207.14152v2`):
  - Lemma 3.6 (lines 631–642): `lemma3_interval_membership`,
    `lemma3_symmetric_interval_membership`.
  - Proposition 3.7 (lines 645–688): `symmetricSixCodebook`,
    `prop6_six_means_symmetric`, `prop6_six_means_not_globally_optimal`,
    `six_means_not_symmetric_optimal`.

## Formalization Notes

- Lemma 3.6 (`08.02.2025.Overlap_mixed_distribution.tex:636-640`) invokes Remark 3.1 to assume
  reflection symmetry for $n \ge 6$ and writes $V_n \ge 2 \int_{1/2}^{3/4} (x - 1/2)^2 \, dx =
  1 / 96$ when $\alpha \cap (1/2, 3/4) = \emptyset$, overlooking $3 / 4 \in \alpha$ for odd $n$.
  Both `lemma3_interval_membership` and `lemma3_symmetric_interval_membership` hold for all
  $n \ge 4$ via Voronoi centroid bounds.
- Proposition 3.7 (`08.02.2025.Overlap_mixed_distribution.tex:645-647`) claims global optimality of
  $\{1/8, 3/8, 5/8, 7/8, 9/8, 11/8\}$ with $V_6 = 1 / 192 \approx 0.00520833$ via Remark 3.1.
  Because Remark 3.1 fails at $n = 6$, this codebook is uniquely optimal among symmetric $6$-means
  (`prop6_six_means_symmetric`), while no symmetric $6$-means can be globally optimal
  ($V_6 \le 7961 / 1536000 < 1 / 192$, `prop6_six_means_not_globally_optimal` and
  `six_means_not_symmetric_optimal`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2207_14152

/-! ### Symmetric 6-Means Codebook and Distortion `1 / 192` -/

/-- The $6$-point reflection-symmetric codebook
$\{1 / 8, 3 / 8, 5 / 8, 7 / 8, 9 / 8, 11 / 8\}$ of Proposition 3.7. -/
@[expose] noncomputable def symmetricSixCodebook : Finset ℝ :=
  {1 / 8, 3 / 8, 5 / 8, 7 / 8, 9 / 8, 11 / 8}

/-- Definitional equation for `symmetricSixCodebook`. -/
theorem symmetricSixCodebook_def :
    symmetricSixCodebook = {1 / 8, 3 / 8, 5 / 8, 7 / 8, 9 / 8, 11 / 8} :=
  rfl

/-- `symmetricSixCodebook` has cardinality $6$. -/
theorem symmetricSixCodebook_card : symmetricSixCodebook.card = 6 := by
  rw [symmetricSixCodebook_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp only [Finset.mem_singleton]; norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num

private lemma isSymmetricCodebook_of_forall_reflect {α : Finset ℝ}
    (h : ∀ a ∈ α, 3 / 2 - a ∈ α) : IsSymmetricCodebook α := by
  rw [isSymmetricCodebook_iff]; ext y; simp only [Finset.mem_image]
  exact ⟨fun ⟨a, ha, hya⟩ ↦ hya ▸ h a ha, fun hy ↦ ⟨3 / 2 - y, h y hy, by ring⟩⟩

private lemma isSymmetricCodebook_mem_iff {α : Finset ℝ} (hsymm : IsSymmetricCodebook α) (a : ℝ) :
    3 / 2 - a ∈ α ↔ a ∈ α := by
  have hmem : ∀ x ∈ α, 3 / 2 - x ∈ α := fun x hx ↦ by
    rw [← (isSymmetricCodebook_iff α).mp hsymm]; exact Finset.mem_image_of_mem _ hx
  refine ⟨fun h ↦ ?_, hmem a⟩
  have h' := hmem (3 / 2 - a) h
  rwa [show (3 / 2 : ℝ) - (3 / 2 - a) = a by ring] at h'

private lemma isSymmetricCodebook_symmetricSixCodebook :
    IsSymmetricCodebook symmetricSixCodebook := by
  refine isSymmetricCodebook_of_forall_reflect fun a ha ↦ ?_
  rw [symmetricSixCodebook_def] at ha ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by norm_num)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by norm_num)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))
  · exact Or.inr (Or.inr (Or.inl (by norm_num)))
  · exact Or.inr (Or.inl (by norm_num))
  · exact Or.inl (by norm_num)

private lemma intervalIntegral_minSqDist_of_midpoints {α : Finset ℝ} {a u v : ℝ}
    (ha : a ∈ α) (huv : u ≤ v)
    (hmid : ∀ b ∈ α, (b < a → (a + b) / 2 ≤ u) ∧ (a < b → v ≤ (a + b) / 2)) :
    ∫ x in u..v, minSqDist α x = (v - u) ^ 3 / 12 + (v - u) * (a - (u + v) / 2) ^ 2 := by
  rw [intervalIntegral.integral_of_le huv, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have hcongr : EqOn (minSqDist α) (fun x : ℝ ↦ (x - a) ^ 2) (Ioo u v) := fun x hx ↦ by
    refine le_antisymm (by simpa [Real.norm_eq_abs, sq_abs] using minSqDist_le ha x) ?_
    rw [minSqDist_of_nonempty ⟨a, ha⟩, Finset.le_min'_iff]
    intro w hw; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
    rw [Real.norm_eq_abs, sq_abs]
    rcases lt_trichotomy b a with hlt | rfl | hgt
    · have h1 := (hmid b hb).1 hlt; nlinarith [hx.1]
    · exact le_rfl
    · have h2 := (hmid b hb).2 hgt; nlinarith [hx.2]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← intervalIntegral.integral_of_le huv,
    intervalIntegral_sub_sq_eq]

private lemma intervalIntegral_split_minSqDist (α : Finset ℝ) (a b c : ℝ) :
    ∫ x in a..c, minSqDist α x =
      (∫ x in a..b, minSqDist α x) + ∫ x in b..c, minSqDist α x :=
  (intervalIntegral.integral_add_adjacent_intervals
    ((continuous_minSqDist α).intervalIntegrable _ _)
    ((continuous_minSqDist α).intervalIntegrable _ _)).symm

private lemma distortionError_symmetricSixCodebook :
    distortionError (overlapUniformMeasure (1 / 2)) symmetricSixCodebook = 1 / 192 := by
  rw [distortionError_overlapUniformHalf_eq_half_left _ isSymmetricCodebook_symmetricSixCodebook]
  have hI1 : ∫ x in (0 : ℝ)..(1 / 2), minSqDist symmetricSixCodebook x = 1 / 384 := by
    rw [intervalIntegral_split_minSqDist symmetricSixCodebook 0 (1 / 4) (1 / 2),
      intervalIntegral_minSqDist_of_midpoints (a := 1 / 8)
        (by rw [symmetricSixCodebook_def]; simp) (by norm_num)
        (by rw [symmetricSixCodebook_def]; simp; norm_num),
      intervalIntegral_minSqDist_of_midpoints (a := 3 / 8)
        (by rw [symmetricSixCodebook_def]; simp) (by norm_num)
        (by rw [symmetricSixCodebook_def]; simp; norm_num)]
    norm_num
  have hI2 : ∫ x in (1 / 2 : ℝ)..(3 / 4), minSqDist symmetricSixCodebook x = 1 / 768 := by
    rw [intervalIntegral_minSqDist_of_midpoints (a := 5 / 8)
      (by rw [symmetricSixCodebook_def]; simp) (by norm_num)
      (by rw [symmetricSixCodebook_def]; simp; norm_num)]
    norm_num
  rw [hI1, hI2]; norm_num

/-! ### Symmetric Voronoi Positivity, Centroid, and Interior Support -/

private lemma integrable_minSqDist_half (α : Finset ℝ) :
    Integrable (fun x : ℝ ↦ minSqDist α x) (overlapUniformMeasure (1 / 2)) := by
  have := isProbabilityMeasure_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  have hP2 := memLp_id_two_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  by_cases hα : α.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hα
    have hdom : Integrable (fun x : ℝ ↦ x ^ 2 - 2 * a₀ * x + a₀ ^ 2)
        (overlapUniformMeasure (1 / 2)) :=
      (hP2.integrable_sq.sub ((hP2.integrable one_le_two).const_mul (2 * a₀))).add
        (integrable_const _)
    refine hdom.mono' (continuous_minSqDist α).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (minSqDist_nonneg α x)]
    have hle := minSqDist_le ha₀ x
    rw [Real.norm_eq_abs, sq_abs] at hle
    linarith [show (x - a₀) ^ 2 = x ^ 2 - 2 * a₀ * x + a₀ ^ 2 by ring]
  · have heq : (fun x : ℝ ↦ minSqDist α x) = fun _ ↦ 0 := by
      ext x; rw [Finset.not_nonempty_iff_eq_empty.mp hα, minSqDist_empty]
    rw [heq]; exact integrable_zero _ _ _

private lemma voronoiCell_reflect {α : Finset ℝ} (hsymm : IsSymmetricCodebook α) (c : ℝ) :
    Metric.voronoiCell (α : Set ℝ) (3 / 2 - c) =
      (fun x : ℝ ↦ 3 / 2 - x) ⁻¹' Metric.voronoiCell (α : Set ℝ) c := by
  ext x; simp only [mem_preimage, Metric.mem_voronoiCell_iff, Finset.mem_coe, Real.dist_eq]
  constructor <;> intro h b hb
  · have h1 := h (3 / 2 - b) ((isSymmetricCodebook_mem_iff hsymm b).mpr hb)
    rwa [show x - (3 / 2 - c) = -((3 / 2 - x) - c) by ring,
      show x - (3 / 2 - b) = -((3 / 2 - x) - b) by ring, abs_neg, abs_neg] at h1
  · have h1 := h (3 / 2 - b) ((isSymmetricCodebook_mem_iff hsymm b).mpr hb)
    rwa [show (3 / 2 - x) - c = -(x - (3 / 2 - c)) by ring,
      show (3 / 2 - x) - (3 / 2 - b) = -(x - b) by ring, abs_neg, abs_neg] at h1

private lemma isSymmetricCodebook_replace_pair {α : Finset ℝ} (hsymm : IsSymmetricCodebook α)
    (c y : ℝ) :
    IsSymmetricCodebook (insert y (insert (3 / 2 - y) ((α.erase c).erase (3 / 2 - c)))) := by
  refine isSymmetricCodebook_of_forall_reflect fun z hz ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_erase] at hz ⊢
  rcases hz with rfl | rfl | ⟨hz_nc', hz_nc, hzα⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (by ring)
  · exact Or.inr (Or.inr ⟨fun h ↦ hz_nc (by linarith), fun h ↦ hz_nc' (by linarith),
      (isSymmetricCodebook_mem_iff hsymm z).mpr hzα⟩)

private lemma card_replace_pair_le {α : Finset ℝ} {c : ℝ} (hc : c ∈ α)
    (hsymm : IsSymmetricCodebook α) (hne : c ≠ 3 / 4) (y : ℝ) :
    (insert y (insert (3 / 2 - y) ((α.erase c).erase (3 / 2 - c)))).card ≤ α.card := by
  have hc' : 3 / 2 - c ∈ α.erase c := Finset.mem_erase.mpr ⟨fun h ↦ hne (by linarith),
    (isSymmetricCodebook_mem_iff hsymm c).mpr hc⟩
  calc
    (insert y (insert (3 / 2 - y) ((α.erase c).erase (3 / 2 - c)))).card
      ≤ ((α.erase c).erase (3 / 2 - c)).card + 1 + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
    _ = α.card := by rw [Finset.card_erase_add_one hc', Finset.card_erase_add_one hc]

private lemma mem_voronoiCell_of_minSqDist_eq {α : Finset ℝ} {d x : ℝ}
    (hmin : minSqDist α x = ‖x - d‖ ^ 2) :
    x ∈ Metric.voronoiCell (α : Set ℝ) d := by
  rw [Metric.mem_voronoiCell_iff]; intro b hb
  have hle : ‖x - d‖ ^ 2 ≤ ‖x - b‖ ^ 2 := hmin ▸ minSqDist_le hb x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_le_sq] at hle
  simpa [Real.dist_eq] using hle

private lemma voronoi_measure_pos_of_isOptimalSymmetricQuantizer {n : ℕ} {α : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) n α)
    {c : ℝ} (hc : c ∈ α) (hne : c ≠ 3 / 4) :
    0 < overlapUniformMeasure (1 / 2) (Metric.voronoiCell (α : Set ℝ) c) := by
  let P := overlapUniformMeasure (1 / 2)
  have := isProbabilityMeasure_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  by_contra hzero
  rw [not_lt, nonpos_iff_eq_zero] at hzero
  let V := Metric.voronoiCell (α : Set ℝ) c
  let V' := Metric.voronoiCell (α : Set ℝ) (3 / 2 - c)
  have hrefl_meas : Measurable (fun x : ℝ ↦ 3 / 2 - x) := measurable_const.sub measurable_id
  have hV_meas : MeasurableSet V := (Metric.isClosed_voronoiCell (α : Set ℝ) c).measurableSet
  have hPV' : P V' = 0 := by
    dsimp only [V', P]
    rw [voronoiCell_reflect hopt.1 c, ← Measure.map_apply hrefl_meas hV_meas,
      overlapUniformMeasure_map_reflect]; exact hzero
  obtain ⟨y, hyIoo, hyα⟩ :=
    ((Set.Ioo_infinite (by norm_num : (0 : ℝ) < 3 / 4)).sdiff α.finite_toSet).nonempty
  have hα_ne : α.Nonempty := ⟨c, hc⟩
  let r := (α.image (fun b ↦ |y - b|)).min' (hα_ne.image _)
  have hr_pos : 0 < r := by
    rw [Finset.lt_min'_iff]; intro w hw
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
    exact abs_pos.mpr (sub_ne_zero.mpr fun hby ↦ hyα (hby ▸ hb))
  let a' := max (0 : ℝ) (y - r / 3)
  let b' := min (3 / 4 : ℝ) (y + r / 3)
  have ha'b' : a' < b' := by
    simp only [a', b', lt_min_iff, max_lt_iff]
    exact ⟨⟨by norm_num, by linarith [hyIoo.2]⟩, ⟨by linarith [hyIoo.1], by linarith⟩⟩
  have hPU_pos : 0 < P (Ioo a' b') :=
    overlapUniformMeasure_Ioo_pos (by norm_num) (by norm_num) (le_max_left _ _) ha'b'
      ((min_le_left _ _).trans (by norm_num))
  let β := insert y (insert (3 / 2 - y) ((α.erase c).erase (3 / 2 - c)))
  have hβ_symm : IsSymmetricCodebook β := isSymmetricCodebook_replace_pair hopt.1 c y
  have hβ1 : 1 ≤ β.card := Finset.one_le_card.mpr ⟨y, Finset.mem_insert_self _ _⟩
  have hβn : β.card ≤ n := (card_replace_pair_le hc hopt.1 hne y).trans hopt.2.2.1
  have hle_ae : ∀ᵐ x ∂P, minSqDist β x ≤ minSqDist α x := by
    have hV0 : ∀ᵐ x ∂P, x ∉ V := by simp only [ae_iff, not_not]; exact hzero
    have hV'0 : ∀ᵐ x ∂P, x ∉ V' := by simp only [ae_iff, not_not]; exact hPV'
    filter_upwards [hV0, hV'0] with x hxV hxV'
    obtain ⟨d, hdα, hmin⟩ := exists_mem_minSqDist_eq hα_ne x
    have hxd : x ∈ Metric.voronoiCell (α : Set ℝ) d := mem_voronoiCell_of_minSqDist_eq hmin
    have hdc : d ≠ c := fun h ↦ by subst h; exact hxV hxd
    have hdc' : d ≠ 3 / 2 - c := fun h ↦ by subst h; exact hxV' hxd
    exact hmin ▸ minSqDist_le (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hdc', Finset.mem_erase.mpr ⟨hdc, hdα⟩⟩))) x
  have hstrict : ∀ x ∈ Ioo a' b', minSqDist β x < minSqDist α x := fun x hxU ↦ by
    have hx1 : y - r / 3 < x := lt_of_le_of_lt (le_max_right _ _) hxU.1
    have hx2 : x < y + r / 3 := lt_of_lt_of_le hxU.2 (min_le_right _ _)
    have hxy : ‖x - y‖ < r / 3 := by rw [Real.norm_eq_abs, abs_lt]; exact ⟨by linarith, by linarith⟩
    have hleft : minSqDist β x < (r / 3) ^ 2 :=
      (minSqDist_le (Finset.mem_insert_self _ _) x).trans_lt
        (pow_lt_pow_left₀ hxy (norm_nonneg _) (by decide))
    obtain ⟨d, hdα, hmin⟩ := exists_mem_minSqDist_eq hα_ne x
    have hrd : r ≤ |y - d| := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hdα)
    have htri : |y - d| ≤ |x - y| + |x - d| := by
      rw [abs_sub_comm x y]; simpa [sub_add_sub_cancel] using abs_add_le (y - x) (x - d)
    have hxd : 2 * r / 3 ≤ ‖x - d‖ := by rw [Real.norm_eq_abs] at hxy ⊢; linarith
    have hright : (2 * r / 3) ^ 2 ≤ minSqDist α x := hmin ▸ pow_le_pow_left₀ (by positivity) hxd 2
    have hlt_sq : (r / 3) ^ 2 < (2 * r / 3) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
    linarith
  have hint := (integrable_minSqDist_half α).sub (integrable_minSqDist_half β)
  have hpos : 0 < ∫ x : ℝ, (minSqDist α x - minSqDist β x) ∂P :=
    (integral_pos_iff_support_of_nonneg_ae (hle_ae.mono fun _ hx ↦ sub_nonneg.mpr hx) hint).mpr
      (hPU_pos.trans_le (measure_mono fun x hx ↦ sub_ne_zero.mpr (hstrict x hx).ne'))
  rw [integral_sub (integrable_minSqDist_half α) (integrable_minSqDist_half β)] at hpos
  have hge := hopt.2.2.2 β hβ_symm hβ1 hβn
  rw [distortionError_eq_integral_minSqDist, distortionError_eq_integral_minSqDist] at hge
  linarith

private lemma setIntegral_sub_sq_half {V : Set ℝ} (a : ℝ) :
    ∫ x in V, (x - a) ^ 2 ∂(overlapUniformMeasure (1 / 2)) =
      (∫ x in V, x ^ 2 ∂(overlapUniformMeasure (1 / 2))) -
        2 * a * (∫ x in V, x ∂(overlapUniformMeasure (1 / 2))) +
        a ^ 2 * (overlapUniformMeasure (1 / 2)).real V := by
  let P := overlapUniformMeasure (1 / 2)
  have := isProbabilityMeasure_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  have hP2 := memLp_id_two_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  have hint_id : IntegrableOn (fun x : ℝ ↦ x) V P := (hP2.integrable one_le_two).integrableOn
  have hint_sq : IntegrableOn (fun x : ℝ ↦ x ^ 2) V P := hP2.integrable_sq.integrableOn
  have hmul : IntegrableOn (fun x : ℝ ↦ 2 * a * x) V P := hint_id.const_mul (2 * a)
  have hsub : IntegrableOn (fun x : ℝ ↦ x ^ 2 - 2 * a * x) V P := hint_sq.sub hmul
  have hexp : (fun x : ℝ ↦ (x - a) ^ 2) = fun x ↦ (x ^ 2 - 2 * a * x) + a ^ 2 := by ext x; ring
  rw [hexp, integral_add hsub (integrableOn_const (measure_ne_top P V)),
    integral_sub hint_sq hmul, integral_const_mul, integral_const]
  simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul, P]; ring

private lemma setIntegral_union_of_inter_null {P : Measure ℝ} {s t : Set ℝ}
    (ht : MeasurableSet t) (hs : MeasurableSet s) (hnull : P (t ∩ s) = 0)
    {f : ℝ → ℝ} (hf : Integrable f P) :
    ∫ x in s ∪ t, f x ∂P = (∫ x in s, f x ∂P) + ∫ x in t, f x ∂P := by
  have hu1 : s ∪ t = s ∪ (t \ s) := union_sdiff_self.symm
  have hu2 : t = (t \ s) ∪ (t ∩ s) := (Set.sdiff_union_inter t s).symm
  have hd2 : Disjoint (t \ s) (t ∩ s) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
  rw [hu1, setIntegral_union disjoint_sdiff_self_right (ht.diff hs) hf.integrableOn hf.integrableOn]
  conv_rhs => rw [hu2, setIntegral_union hd2 (ht.inter hs) hf.integrableOn hf.integrableOn,
    setIntegral_measure_zero _ hnull, add_zero]

private lemma optimal_symmetric_centroid_mul_eq {n : ℕ} {α : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) n α)
    {c : ℝ} (hc : c ∈ α) (hne : c ≠ 3 / 4) :
    c * (overlapUniformMeasure (1 / 2)).real (Metric.voronoiCell (α : Set ℝ) c) =
      ∫ x in Metric.voronoiCell (α : Set ℝ) c, x ∂(overlapUniformMeasure (1 / 2)) := by
  let P := overlapUniformMeasure (1 / 2)
  have := isProbabilityMeasure_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  have := nullSingletonClass_overlapUniformMeasure (1 / 2)
  have hP2 := memLp_id_two_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  let V := Metric.voronoiCell (α : Set ℝ) c
  let V' := Metric.voronoiCell (α : Set ℝ) (3 / 2 - c)
  have hV_meas : MeasurableSet V := (Metric.isClosed_voronoiCell (α : Set ℝ) c).measurableSet
  have hV'_meas : MeasurableSet V' :=
    (Metric.isClosed_voronoiCell (α : Set ℝ) (3 / 2 - c)).measurableSet
  have hrefl_meas : Measurable (fun x : ℝ ↦ 3 / 2 - x) := measurable_const.sub measurable_id
  have hPV_pos : 0 < P V := voronoi_measure_pos_of_isOptimalSymmetricQuantizer hopt hc hne
  let m : ℝ := P.real V
  have hm_pos : 0 < m := ENNReal.toReal_pos hPV_pos.ne' (measure_ne_top P V)
  let μc : ℝ := m⁻¹ * ∫ x in V, x ∂P
  have hmμ : m * μc = ∫ x in V, x ∂P := by
    dsimp only [μc]; rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]
  have hpar : ∫ x in V, (x - c) ^ 2 ∂P = (∫ x in V, (x - μc) ^ 2 ∂P) + m * (μc - c) ^ 2 := by
    have h1 := setIntegral_sub_sq_half (V := V) c
    have h2 := setIntegral_sub_sq_half (V := V) μc
    change ∫ x in V, (x - c) ^ 2 ∂P = (∫ x in V, x ^ 2 ∂P) - 2 * c * (∫ x in V, x ∂P) +
      c ^ 2 * m at h1
    change ∫ x in V, (x - μc) ^ 2 ∂P = (∫ x in V, x ^ 2 ∂P) - 2 * μc * (∫ x in V, x ∂P) +
      μc ^ 2 * m at h2
    rw [h1, h2, ← hmμ]; ring
  have hrefl_sq : ∀ d : ℝ, ∫ x in V', (x - (3 / 2 - d)) ^ 2 ∂P = ∫ x in V, (x - d) ^ 2 ∂P := by
    intro d; dsimp only [V', P]
    rw [voronoiCell_reflect hopt.1 c, ← integral_indicator hV_meas,
      ← integral_indicator (hrefl_meas hV_meas)]
    conv_lhs => rw [← overlapUniformMeasure_map_reflect]
    have hg_meas : Measurable (fun x : ℝ ↦ (x - (3 / 2 - d)) ^ 2) := by fun_prop
    rw [integral_map hrefl_meas.aemeasurable
      (hg_meas.indicator (hrefl_meas hV_meas)).aestronglyMeasurable]
    congr 1; ext x
    by_cases hx : x ∈ V
    · have hx' : 3 / 2 - x ∈ (fun t : ℝ ↦ 3 / 2 - t) ⁻¹' V := by
        simp only [mem_preimage, show (3 / 2 : ℝ) - (3 / 2 - x) = x by ring, hx]
      simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hx']; ring
    · have hx' : 3 / 2 - x ∉ (fun t : ℝ ↦ 3 / 2 - t) ⁻¹' V := by
        simp only [mem_preimage, show (3 / 2 : ℝ) - (3 / 2 - x) = x by ring, hx, not_false_eq_true]
      simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  have hnull : P (V' ∩ V) = 0 := by
    have hsub : V' ∩ V ⊆ {(3 / 4 : ℝ)} := fun x ⟨hxV', hxV⟩ ↦ by
      rw [Metric.mem_voronoiCell_iff] at hxV hxV'
      have hc' : 3 / 2 - c ∈ α := (isSymmetricCodebook_mem_iff hopt.1 c).mpr hc
      have h1 := hxV (3 / 2 - c) hc'
      have h2 := hxV' c hc
      rw [Real.dist_eq, Real.dist_eq] at h1 h2
      have hsq : (x - c) ^ 2 = (x - (3 / 2 - c)) ^ 2 := by
        rw [← sq_abs, le_antisymm h1 h2, sq_abs]
      have hmul : (3 / 2 - 2 * c) * (2 * x - 3 / 2) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hmul with h3 | h4
      · exact absurd (by linarith : c = 3 / 4) hne
      · exact mem_singleton_iff.mpr (by linarith)
    exact measure_mono_null hsub (measure_singleton _)
  let β := insert μc (insert (3 / 2 - μc) ((α.erase c).erase (3 / 2 - c)))
  have hβ_symm : IsSymmetricCodebook β := isSymmetricCodebook_replace_pair hopt.1 c μc
  have hβ1 : 1 ≤ β.card := Finset.one_le_card.mpr ⟨μc, Finset.mem_insert_self _ _⟩
  have hβn : β.card ≤ n := (card_replace_pair_le hc hopt.1 hne μc).trans hopt.2.2.1
  have hint_sq_d : ∀ (S : Set ℝ) (d : ℝ), IntegrableOn (fun x : ℝ ↦ (x - d) ^ 2) S P := fun S d ↦ by
    have hexp : (fun x : ℝ ↦ (x - d) ^ 2) = fun x ↦ (x ^ 2 - 2 * d * x) + d ^ 2 := by ext x; ring
    rw [hexp]
    exact ((hP2.integrable_sq.sub ((hP2.integrable one_le_two).const_mul (2 * d))).add
      (integrable_const _)).integrableOn
  have hβ_V : ∫ x in V, minSqDist β x ∂P ≤ ∫ x in V, (x - μc) ^ 2 ∂P :=
    setIntegral_mono_on (integrable_minSqDist_half β).integrableOn (hint_sq_d V μc)
      hV_meas fun x _ ↦ by
        simpa [Real.norm_eq_abs, sq_abs] using minSqDist_le (Finset.mem_insert_self _ _) x
  have hβ_V' : ∫ x in V', minSqDist β x ∂P ≤ ∫ x in V', (x - (3 / 2 - μc)) ^ 2 ∂P :=
    setIntegral_mono_on (integrable_minSqDist_half β).integrableOn
      (hint_sq_d V' (3 / 2 - μc)) hV'_meas fun x _ ↦ by
        simpa [Real.norm_eq_abs, sq_abs] using
          minSqDist_le (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) x
  have hα_V : ∫ x in V, minSqDist α x ∂P = ∫ x in V, (x - c) ^ 2 ∂P :=
    setIntegral_congr_fun hV_meas fun x hx ↦ by
      rw [minSqDist_eq_of_mem_voronoiCell hc hx, Real.norm_eq_abs, sq_abs]
  have hα_V' : ∫ x in V', minSqDist α x ∂P = ∫ x in V', (x - (3 / 2 - c)) ^ 2 ∂P :=
    setIntegral_congr_fun hV'_meas fun x hx ↦ by
      rw [minSqDist_eq_of_mem_voronoiCell ((isSymmetricCodebook_mem_iff hopt.1 c).mpr hc) hx,
        Real.norm_eq_abs, sq_abs]
  have h_compl : ∫ x in (V ∪ V')ᶜ, minSqDist β x ∂P ≤ ∫ x in (V ∪ V')ᶜ, minSqDist α x ∂P := by
    refine setIntegral_mono_on (integrable_minSqDist_half β).integrableOn
      (integrable_minSqDist_half α).integrableOn (hV_meas.union hV'_meas).compl fun x hx ↦ ?_
    obtain ⟨d, hdα, hmin⟩ := exists_mem_minSqDist_eq ⟨c, hc⟩ x
    have hxd : x ∈ Metric.voronoiCell (α : Set ℝ) d := mem_voronoiCell_of_minSqDist_eq hmin
    have hdc : d ≠ c := fun h ↦ by subst h; exact hx (Or.inl hxd)
    have hdc' : d ≠ 3 / 2 - c := fun h ↦ by subst h; exact hx (Or.inr hxd)
    exact hmin ▸ minSqDist_le (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hdc', Finset.mem_erase.mpr ⟨hdc, hdα⟩⟩))) x
  have hsplit_β := integral_add_compl (hV_meas.union hV'_meas) (integrable_minSqDist_half β)
  have hsplit_α := integral_add_compl (hV_meas.union hV'_meas) (integrable_minSqDist_half α)
  have hun_β := setIntegral_union_of_inter_null hV'_meas hV_meas hnull
    (integrable_minSqDist_half β)
  have hun_α := setIntegral_union_of_inter_null hV'_meas hV_meas hnull
    (integrable_minSqDist_half α)
  have hge := hopt.2.2.2 β hβ_symm hβ1 hβn
  rw [distortionError_eq_integral_minSqDist, distortionError_eq_integral_minSqDist] at hge
  rw [hrefl_sq μc] at hβ_V'
  rw [hα_V', hrefl_sq c, hα_V] at hun_α
  have hnonpos : 2 * (m * (μc - c) ^ 2) ≤ 0 := by
    linarith [hsplit_β, hsplit_α, hun_β, hun_α, hβ_V, hβ_V', h_compl, hpar, hge]
  have hdiff0 : μc - c = 0 := by
    by_contra hne0
    linarith [show 0 < 2 * (m * (μc - c) ^ 2) by positivity]
  have hcμ : c = μc := (sub_eq_zero.mp hdiff0).symm
  nth_rw 1 [hcμ]; rw [mul_comm]; exact hmμ

private lemma setIntegral_pos_of_vanish_singleton {V : Set ℝ} (hV_meas : MeasurableSet V)
    (hPV_pos : 0 < overlapUniformMeasure (1 / 2) V) {g : ℝ → ℝ}
    (hint : IntegrableOn g V (overlapUniformMeasure (1 / 2)))
    (hnn : 0 ≤ᵐ[(overlapUniformMeasure (1 / 2)).restrict V] g)
    {x₀ : ℝ} (hvan : ∀ x, g x = 0 → x = x₀) :
    0 < ∫ x in V, g x ∂(overlapUniformMeasure (1 / 2)) := by
  have := nullSingletonClass_overlapUniformMeasure (1 / 2)
  refine (integral_pos_iff_support_of_nonneg_ae hnn hint).mpr ?_
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero, Measure.restrict_apply' hV_meas] at h0
  have hsub : V ⊆ (Function.support g ∩ V) ∪ {x₀} := fun x hxV ↦ by
    by_cases hg0 : g x = 0
    · exact Or.inr (mem_singleton_iff.mpr (hvan x hg0))
    · exact Or.inl ⟨hg0, hxV⟩
  have hle : overlapUniformMeasure (1 / 2) V ≤
      overlapUniformMeasure (1 / 2) (Function.support g ∩ V) +
        overlapUniformMeasure (1 / 2) {x₀} :=
    (measure_mono hsub).trans (measure_union_le (Function.support g ∩ V) {x₀})
  rw [h0, measure_singleton, add_zero] at hle
  exact hPV_pos.not_ge hle

private lemma subset_Ioo_of_isOptimalSymmetricQuantizer {n : ℕ} {α : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) n α)
    {c : ℝ} (hc : c ∈ α) :
    0 < c ∧ c < 3 / 2 := by
  by_cases h34 : c = 3 / 4
  · rw [h34]; norm_num
  · let P := overlapUniformMeasure (1 / 2)
    have := isProbabilityMeasure_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
    have hP2 := memLp_id_two_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
    let V := Metric.voronoiCell (α : Set ℝ) c
    have hV_meas : MeasurableSet V := (Metric.isClosed_voronoiCell (α : Set ℝ) c).measurableSet
    have hPV_pos : 0 < P V := voronoi_measure_pos_of_isOptimalSymmetricQuantizer hopt hc h34
    have hm_pos : 0 < P.real V := ENNReal.toReal_pos hPV_pos.ne' (measure_ne_top P V)
    have hcent := optimal_symmetric_centroid_mul_eq hopt hc h34
    have hae_Icc : ∀ᵐ x ∂P, x ∈ Icc (0 : ℝ) (3 / 2) :=
      ae_iff.mpr (overlapUniformMeasure_compl_Icc_eq_zero (1 / 2))
    have hint_id : IntegrableOn (fun x : ℝ ↦ x) V P := (hP2.integrable one_le_two).integrableOn
    have hpos_lo : 0 < ∫ x in V, x ∂P :=
      setIntegral_pos_of_vanish_singleton (x₀ := 0) hV_meas hPV_pos hint_id
        ((ae_restrict_of_ae hae_Icc).mono fun _ hx ↦ hx.1) (fun _ h ↦ h)
    have hpos_hi : 0 < ∫ x in V, (3 / 2 - x) ∂P :=
      setIntegral_pos_of_vanish_singleton (x₀ := 3 / 2) hV_meas hPV_pos
        ((integrableOn_const (measure_ne_top P V)).sub hint_id)
        ((ae_restrict_of_ae hae_Icc).mono fun _ hx ↦ sub_nonneg.mpr hx.2)
        (fun x (h : 3 / 2 - x = 0) ↦ by linarith)
    rw [integral_sub (integrableOn_const (measure_ne_top P V)) hint_id, integral_const] at hpos_hi
    simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul] at hpos_hi hcent hm_pos
    change c * ((overlapUniformMeasure (1 / 2)) V).toReal = ∫ x in V, x ∂P at hcent
    rw [← hcent] at hpos_hi
    refine ⟨?_, ?_⟩
    · by_contra hle
      linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hm_pos.le, hcent, hpos_lo]
    · by_contra hge
      have : (3 / 2 - c) * ((overlapUniformMeasure (1 / 2)) V).toReal ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.mp hge]) hm_pos.le
      linarith

private lemma optimal_centroid_mul_eq {n : ℕ} {α : Finset ℝ}
    (hopt : IsOptimalNMeans n (overlapUniformMeasure (1 / 2)) α) {a : ℝ} (ha : a ∈ α) :
    a * (overlapUniformMeasure (1 / 2)).real (Metric.voronoiCell (α : Set ℝ) a) =
      ∫ x in Metric.voronoiCell (α : Set ℝ) a, x ∂(overlapUniformMeasure (1 / 2)) := by
  have := isProbabilityMeasure_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  have hP2 := memLp_id_two_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  have hsupp := support_overlapUniformMeasure_infinite (1 / 2)
  have hcent := optimal_quantizer_centroid_of_inner hP2 hsupp hopt ha
  have hpos : 0 < overlapUniformMeasure (1 / 2) (Metric.voronoiCell (α : Set ℝ) a) := by
    rw [← voronoiRegion_eq_voronoiCell]
    exact hopt.measure_voronoiRegion_pos hP2.norm.integrable_sq
      (by rw [hsupp.encard_eq]; exact le_top) ha
  have hm_pos : 0 < (overlapUniformMeasure (1 / 2)).real (Metric.voronoiCell (α : Set ℝ) a) :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at hcent
  change a = ((overlapUniformMeasure (1 / 2)).real (Metric.voronoiCell (α : Set ℝ) a))⁻¹ *
    ∫ x in Metric.voronoiCell (α : Set ℝ) a, x ∂(overlapUniformMeasure (1 / 2)) at hcent
  nth_rw 1 [hcent]; rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]

/-! ### Cumulative Mass, First Moment on `[0, 1]`, and 1D Voronoi Cells -/

private noncomputable def cdfHalf (t : ℝ) : ℝ := if t ≤ 1 / 2 then t / 2 else t - 1 / 4

private noncomputable def momHalf (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then t ^ 2 / 4 else t ^ 2 / 2 - 1 / 16

private lemma cdfHalf_le_half {t : ℝ} (h : t ≤ 1 / 2) : cdfHalf t = t / 2 := by
  unfold cdfHalf; split_ifs <;> linarith

private lemma cdfHalf_mid {t : ℝ} (h : 1 / 2 ≤ t) : cdfHalf t = t - 1 / 4 := by
  unfold cdfHalf; split_ifs <;> linarith

private lemma momHalf_le_half {t : ℝ} (h : t ≤ 1 / 2) : momHalf t = t ^ 2 / 4 := by
  unfold momHalf; split_ifs <;> nlinarith

private lemma momHalf_mid {t : ℝ} (h : 1 / 2 ≤ t) : momHalf t = t ^ 2 / 2 - 1 / 16 := by
  unfold momHalf; split_ifs <;> nlinarith

private lemma setIntegral_Iic_overlapUniformHalf_continuous {g : ℝ → ℝ} (hg : Continuous g)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ x in Iic t, g x ∂(overlapUniformMeasure (1 / 2)) =
      if t ≤ 1 / 2 then (1 / 2) * ∫ x in (0 : ℝ)..t, g x
      else (1 / 2) * (∫ x in (0 : ℝ)..(1 / 2), g x) + ∫ x in (1 / 2 : ℝ)..t, g x := by
  have hwd : ∫ x in Iic t, g x ∂(overlapUniformMeasure (1 / 2)) =
      ∫ x in Iic t, overlapUniformDensity (1 / 2) x * g x := by
    rw [overlapUniformMeasure_def, ← integral_indicator measurableSet_Iic,
      TauCeti.Probability.integral_withDensity_ofReal
        (measurable_overlapUniformDensity (1 / 2)).aemeasurable
        (Filter.Eventually.of_forall (overlapUniformDensity_nonneg (by norm_num) (by norm_num))),
      ← integral_indicator measurableSet_Iic]
    congr 1; ext x; by_cases hx : x ∈ Iic t <;> simp [hx, smul_eq_mul]
  rw [hwd]
  have hint_all : Integrable (fun x ↦ overlapUniformDensity (1 / 2) x * g x) volume := by
    obtain ⟨M, hM⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 3 / 2).exists_bound_of_continuousOn
      hg.continuousOn
    refine ((integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ ↦ M) (Icc 0 (3 / 2)) volume)
      |>.integrable_indicator measurableSet_Icc).mono'
      ((measurable_overlapUniformDensity (1 / 2)).mul hg.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Icc (0 : ℝ) (3 / 2)
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
      have hd : |overlapUniformDensity (1 / 2) x| ≤ 1 := by
        rw [abs_of_nonneg (overlapUniformDensity_nonneg (by norm_num) (by norm_num) x),
          overlapUniformDensity_def]; split_ifs <;> norm_num
      exact (mul_le_mul hd (by simpa [Real.norm_eq_abs] using hM x hx) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul M)
    · rw [Set.indicator_of_notMem hx, overlapUniformDensity_def]
      have h1 : x ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ hx ⟨h.1, by linarith [h.2]⟩
      have h2 : x ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
      have h3 : x ∉ Ioc (1 : ℝ) (3 / 2) := fun h ↦ hx ⟨by linarith [h.1], h.2⟩
      simp only [h1, h2, h3, ↓reduceIte, zero_mul, norm_zero, le_refl]
  have hIic0 : ∫ x in Iic (0 : ℝ), overlapUniformDensity (1 / 2) x * g x = 0 := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x (hx : x < 0) ↦ ?_
    have h1 : x ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ by linarith [h.1]
    have h2 : x ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ by linarith [h.1]
    have h3 : x ∉ Ioc (1 : ℝ) (3 / 2) := fun h ↦ by linarith [h.1]
    simp only [overlapUniformDensity_def, h1, h2, h3, ↓reduceIte, zero_mul]
  rw [← Iic_union_Ioc_eq_Iic ht0, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
    hint_all.integrableOn hint_all.integrableOn, hIic0, zero_add]
  have hseg1 : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 / 2 →
      ∫ x in Ioc (0 : ℝ) u, overlapUniformDensity (1 / 2) x * g x =
        (1 / 2) * ∫ x in (0 : ℝ)..u, g x := by
    intro u hu0 hu12
    have hc : EqOn (fun x ↦ overlapUniformDensity (1 / 2) x * g x) (fun x ↦ (1 / 2) * g x)
        (Ioc (0 : ℝ) u) := fun x hx ↦ by
      have hx1 : x ∈ Icc (0 : ℝ) (1 / 2) := ⟨hx.1.le, hx.2.trans hu12⟩
      simp only [overlapUniformDensity_def, hx1, ↓reduceIte]
    rw [setIntegral_congr_fun measurableSet_Ioc hc, integral_const_mul,
      ← intervalIntegral.integral_of_le hu0]
  have hseg2 : ∀ {u : ℝ}, 1 / 2 ≤ u → u ≤ 1 →
      ∫ x in Ioc (1 / 2 : ℝ) u, overlapUniformDensity (1 / 2) x * g x =
        ∫ x in (1 / 2 : ℝ)..u, g x := by
    intro u hu12 hu1
    have hc : EqOn (fun x ↦ overlapUniformDensity (1 / 2) x * g x) g (Ioc (1 / 2 : ℝ) u) :=
      fun x hx ↦ by
        have hx1 : x ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ not_lt.mpr h.2 hx.1
        have hx2 : x ∈ Ioc (1 / 2 : ℝ) 1 := ⟨hx.1, hx.2.trans hu1⟩
        simp only [overlapUniformDensity_def, hx1, hx2, ↓reduceIte, one_mul]
    rw [setIntegral_congr_fun measurableSet_Ioc hc, ← intervalIntegral.integral_of_le hu12]
  split_ifs with h1
  · exact hseg1 ht0 h1
  · have ht12 : (1 / 2 : ℝ) ≤ t := (not_le.mp h1).le
    rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) ht12,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        hint_all.integrableOn hint_all.integrableOn,
      hseg1 (by norm_num) le_rfl, hseg2 ht12 ht1]

private lemma overlapUniformHalf_real_Iic {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (overlapUniformMeasure (1 / 2)).real (Iic t) = cdfHalf t := by
  have h := setIntegral_Iic_overlapUniformHalf_continuous (g := fun _ : ℝ ↦ (1 : ℝ))
    continuous_const ht0 ht1
  simp only [setIntegral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const,
    sub_zero] at h
  rw [h]; unfold cdfHalf; split_ifs <;> ring

private lemma setIntegral_Iic_overlapUniformHalf {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ x in Iic t, x ∂(overlapUniformMeasure (1 / 2)) = momHalf t := by
  have h := setIntegral_Iic_overlapUniformHalf_continuous (g := id) continuous_id' ht0 ht1
  have hint_id : ∀ a b : ℝ, ∫ x in a..b, (x : ℝ) = (b ^ 2 - a ^ 2) / 2 := fun a b ↦ by
    have hp := integral_pow (a := a) (b := b) (n := 1); simp only [pow_one, Nat.cast_one] at hp
    linarith
  simp only [id_eq] at h; simp_rw [hint_id] at h
  rw [h]; unfold momHalf; split_ifs <;> ring

private lemma overlapUniformHalf_real_Icc {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    (overlapUniformMeasure (1 / 2)).real (Icc u v) = cdfHalf v - cdfHalf u := by
  have := isProbabilityMeasure_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  have := nullSingletonClass_overlapUniformMeasure (1 / 2)
  have hcongr : (overlapUniformMeasure (1 / 2)).real (Icc u v) =
      (overlapUniformMeasure (1 / 2)).real (Ioc u v) := measureReal_congr Ioc_ae_eq_Icc.symm
  have hadd : (overlapUniformMeasure (1 / 2)).real (Iic v) =
      (overlapUniformMeasure (1 / 2)).real (Iic u) +
        (overlapUniformMeasure (1 / 2)).real (Ioc u v) := by
    rw [← measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, Iic_union_Ioc_eq_Iic huv]
  rw [overlapUniformHalf_real_Iic (hu0.trans huv) hv1,
    overlapUniformHalf_real_Iic hu0 (huv.trans hv1)] at hadd
  linarith

private lemma setIntegral_Icc_overlapUniformHalf {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v)
    (hv1 : v ≤ 1) :
    ∫ x in Icc u v, x ∂(overlapUniformMeasure (1 / 2)) = momHalf v - momHalf u := by
  have := isProbabilityMeasure_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  have := nullSingletonClass_overlapUniformMeasure (1 / 2)
  have hint : Integrable (fun x : ℝ ↦ x) (overlapUniformMeasure (1 / 2)) :=
    (memLp_id_two_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)).integrable
      one_le_two
  have hcongr : ∫ x in Icc u v, x ∂(overlapUniformMeasure (1 / 2)) =
      ∫ x in Ioc u v, x ∂(overlapUniformMeasure (1 / 2)) := setIntegral_congr_set Ioc_ae_eq_Icc.symm
  have hadd : ∫ x in Iic v, x ∂(overlapUniformMeasure (1 / 2)) =
      (∫ x in Iic u, x ∂(overlapUniformMeasure (1 / 2))) +
        ∫ x in Ioc u v, x ∂(overlapUniformMeasure (1 / 2)) := by
    rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hint.integrableOn hint.integrableOn, Iic_union_Ioc_eq_Iic huv]
  rw [setIntegral_Iic_overlapUniformHalf (hu0.trans huv) hv1,
    setIntegral_Iic_overlapUniformHalf hu0 (huv.trans hv1)] at hadd
  linarith

private lemma abs_sub_le_iff_le_mid {a b x : ℝ} (hab : a < b) :
    |x - a| ≤ |x - b| ↔ x ≤ (a + b) / 2 := by
  rw [← sq_le_sq]; constructor <;> intro h <;> nlinarith

private lemma abs_sub_le_iff_mid_le {a b x : ℝ} (hab : a < b) :
    |x - b| ≤ |x - a| ↔ (a + b) / 2 ≤ x := by
  rw [← sq_le_sq]; constructor <;> intro h <;> nlinarith

private lemma voronoiCell_orderEmbOfFin_zero {α : Finset ℝ} {n : ℕ} (hcard : α.card = n)
    (hn : 2 ≤ n) :
    Metric.voronoiCell (α : Set ℝ) ((α.orderEmbOfFin hcard) ⟨0, by omega⟩) =
      Iic (((α.orderEmbOfFin hcard) ⟨0, by omega⟩ +
        (α.orderEmbOfFin hcard) ⟨1, by omega⟩) / 2) := by
  let c := α.orderEmbOfFin hcard
  ext x; simp only [Metric.mem_voronoiCell_iff, Real.dist_eq, mem_Iic]
  refine ⟨fun h ↦ (abs_sub_le_iff_le_mid (c.strictMono (Fin.mk_lt_mk.mpr (by omega)))).mp
    (h (c ⟨1, by omega⟩) (Finset.orderEmbOfFin_mem α hcard ⟨1, by omega⟩)), fun hx b hb ↦ ?_⟩
  obtain ⟨i, rfl⟩ : b ∈ Set.range c := by simpa [c, Finset.range_orderEmbOfFin] using hb
  by_cases hi0 : i.1 = 0
  · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hieq]
  · have h1le : c ⟨1, by omega⟩ ≤ c i := c.monotone (Fin.mk_le_mk.mpr (by omega))
    exact (abs_sub_le_iff_le_mid (c.strictMono (Fin.mk_lt_mk.mpr (by omega)))).mpr (by linarith)

private lemma voronoiCell_orderEmbOfFin_mid {α : Finset ℝ} {n j : ℕ} (hcard : α.card = n)
    (hj0 : 0 < j) (hj1 : j + 1 < n) :
    Metric.voronoiCell (α : Set ℝ) ((α.orderEmbOfFin hcard) ⟨j, by omega⟩) =
      Icc (((α.orderEmbOfFin hcard) ⟨j - 1, by omega⟩ +
          (α.orderEmbOfFin hcard) ⟨j, by omega⟩) / 2)
        (((α.orderEmbOfFin hcard) ⟨j, by omega⟩ +
          (α.orderEmbOfFin hcard) ⟨j + 1, by omega⟩) / 2) := by
  let c := α.orderEmbOfFin hcard
  ext x; simp only [Metric.mem_voronoiCell_iff, Real.dist_eq, mem_Icc]
  refine ⟨fun h ↦ ⟨(abs_sub_le_iff_mid_le (c.strictMono (Fin.mk_lt_mk.mpr (by omega)))).mp
      (h (c ⟨j - 1, by omega⟩) (Finset.orderEmbOfFin_mem α hcard ⟨j - 1, by omega⟩)),
    (abs_sub_le_iff_le_mid (c.strictMono (Fin.mk_lt_mk.mpr (by omega)))).mp
      (h (c ⟨j + 1, by omega⟩) (Finset.orderEmbOfFin_mem α hcard ⟨j + 1, by omega⟩))⟩, ?_⟩
  rintro ⟨hx1, hx2⟩ b hb
  obtain ⟨i, rfl⟩ : b ∈ Set.range c := by simpa [c, Finset.range_orderEmbOfFin] using hb
  rcases lt_trichotomy i.1 j with hlt | heq | hgt
  · have hle : c i ≤ c ⟨j - 1, by omega⟩ := c.monotone (Fin.mk_le_mk.mpr (by omega))
    exact (abs_sub_le_iff_mid_le (c.strictMono (Fin.mk_lt_mk.mpr hlt))).mpr (by linarith)
  · have hieq : i = ⟨j, by omega⟩ := Fin.ext heq; rw [hieq]
  · have hge : c ⟨j + 1, by omega⟩ ≤ c i := c.monotone (Fin.mk_le_mk.mpr (by omega))
    exact (abs_sub_le_iff_le_mid (c.strictMono (Fin.mk_lt_mk.mpr hgt))).mpr (by linarith)

private lemma mid_no_two_cuts {a₁ a₂ y₁ y₂ : ℝ} (hy1_ge : 1 / 2 ≤ y₁) (hy12 : y₁ < y₂)
    (hy2_lt : y₂ < 1) (hm1 : y₁ = (a₁ + a₂) / 2)
    (hC1 : a₁ * (y₁ - 1 / 4) = y₁ ^ 2 / 2 - 1 / 16)
    (hC2 : a₂ * ((y₂ - 1 / 4) - (y₁ - 1 / 4)) = (y₂ ^ 2 / 2 - 1 / 16) - (y₁ ^ 2 / 2 - 1 / 16)) :
    False := by
  have ha2 : a₂ = (y₁ + y₂) / 2 :=
    mul_right_cancel₀ (sub_ne_zero.mpr hy12.ne') (by linear_combination hC2)
  have ha1 : a₁ = (3 * y₁ - y₂) / 2 := by linarith
  rw [ha1] at hC1
  have hfac : 2 * (y₂ - 1) * (4 * y₁ - 1) = (2 * y₁ - 1) * (8 * y₁ - 3) := by
    linear_combination -16 * hC1
  linarith [mul_neg_of_neg_of_pos (by linarith : 2 * (y₂ - 1) < 0) (by linarith : 0 < 4 * y₁ - 1),
    mul_nonneg (by linarith : 0 ≤ 2 * y₁ - 1) (by linarith : 0 ≤ 8 * y₁ - 3)]

private lemma prefix_uniform_step {n m : ℕ} (c : Fin n ↪o ℝ) (hm : m < n)
    (hc0 : 0 < c ⟨0, by omega⟩)
    (hfirst : (h1 : 1 ≤ m) →
      c ⟨0, by omega⟩ * (((c ⟨0, by omega⟩ + c ⟨1, by omega⟩) / 2) / 2) =
        ((c ⟨0, by omega⟩ + c ⟨1, by omega⟩) / 2) ^ 2 / 4)
    (hmid : ∀ j : ℕ, (hj0 : 0 < j) → (hjm : j < m) →
      c ⟨j, by omega⟩ *
          (((c ⟨j, by omega⟩ + c ⟨j + 1, by omega⟩) / 2) / 2 -
            ((c ⟨j - 1, by omega⟩ + c ⟨j, by omega⟩) / 2) / 2) =
        ((c ⟨j, by omega⟩ + c ⟨j + 1, by omega⟩) / 2) ^ 2 / 4 -
          ((c ⟨j - 1, by omega⟩ + c ⟨j, by omega⟩) / 2) ^ 2 / 4) :
    ∀ j : ℕ, (hjm : j ≤ m) → c ⟨j, by omega⟩ = (2 * (j : ℝ) + 1) * c ⟨0, by omega⟩ := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      intro hjm
      rcases j with _ | _ | j
      · simp
      · have hf := hfirst hjm
        have h01 : c ⟨0, by omega⟩ < c ⟨1, by omega⟩ :=
          c.strictMono (Fin.mk_lt_mk.mpr (by omega))
        push_cast; nlinarith
      · have hm_eq := hmid (j + 1) (by omega) hjm
        simp only [Nat.add_sub_cancel] at hm_eq
        have hlt1 : c ⟨j, by omega⟩ < c ⟨j + 1, by omega⟩ :=
          c.strictMono (Fin.mk_lt_mk.mpr (by omega))
        have hlt2 : c ⟨j + 1, by omega⟩ < c ⟨j + 2, by omega⟩ :=
          c.strictMono (Fin.mk_lt_mk.mpr (by omega))
        have hmul : (c ⟨j + 2, by omega⟩ - c ⟨j, by omega⟩) *
            (c ⟨j + 2, by omega⟩ - (2 * c ⟨j + 1, by omega⟩ - c ⟨j, by omega⟩)) = 0 := by
          linear_combination -16 * hm_eq
        have hlin : c ⟨j + 2, by omega⟩ = 2 * c ⟨j + 1, by omega⟩ - c ⟨j, by omega⟩ := by
          rcases mul_eq_zero.mp hmul with h1 | h2 <;> linarith
        rw [hlin, ih (j + 1) (by omega) (by omega), ih j (by omega) (by omega)]
        push_cast; ring

private lemma sqrt_two_bounds :
    (141421 : ℝ) / 100000 < Real.sqrt 2 ∧ Real.sqrt 2 < 141422 / 100000 :=
  ⟨(Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141421 / 100000)) ▸
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141422 / 100000)) ▸
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

private lemma sqrt_five_bounds :
    (223606 : ℝ) / 100000 < Real.sqrt 5 ∧ Real.sqrt 5 < 223607 / 100000 :=
  ⟨(Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 223606 / 100000)) ▸
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 223607 / 100000)) ▸
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

/-! ### Lemma 3.6: Interval Membership for $n \ge 4$ -/

private lemma intervalIntegral_minSqDist_pos {α : Finset ℝ} (hα : α.Nonempty) {u v : ℝ}
    (huv : u < v) :
    0 < ∫ x in u..v, minSqDist α x := by
  obtain ⟨y, hyIoo, hyα⟩ := ((Set.Ioo_infinite huv).sdiff α.finite_toSet).nonempty
  let r := (α.image (fun b ↦ |y - b|)).min' (hα.image _)
  have hr_pos : 0 < r := by
    rw [Finset.lt_min'_iff]; intro w hw
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
    exact abs_pos.mpr (sub_ne_zero.mpr fun hby ↦ hyα (hby ▸ hb))
  let u' := max u (y - r / 3)
  let v' := min v (y + r / 3)
  have hu'v' : u' < v' := by
    simp only [u', v', lt_min_iff, max_lt_iff]
    exact ⟨⟨huv, by linarith [hyIoo.2]⟩, ⟨by linarith [hyIoo.1], by linarith⟩⟩
  have h1 : 0 ≤ ∫ x in u..u', minSqDist α x :=
    intervalIntegral.integral_nonneg (le_max_left u (y - r / 3)) fun x _ ↦ minSqDist_nonneg α x
  have h3 : 0 ≤ ∫ x in v'..v, minSqDist α x :=
    intervalIntegral.integral_nonneg (min_le_left v (y + r / 3)) fun x _ ↦ minSqDist_nonneg α x
  have h2 : (v' - u') * (r / 3) ^ 2 ≤ ∫ x in u'..v', minSqDist α x := by
    have hbd : ∀ x ∈ Icc u' v', (r / 3) ^ 2 ≤ minSqDist α x := fun x hx ↦ by
      obtain ⟨b, hb, hmin⟩ := exists_mem_minSqDist_eq hα x
      have hrb : r ≤ |y - b| := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hb)
      have hx1 : y - r / 3 ≤ x := (le_max_right _ _).trans hx.1
      have hx2 : x ≤ y + r / 3 := hx.2.trans (min_le_right _ _)
      have hxy : |y - x| ≤ r / 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      have htri : |y - b| ≤ |y - x| + |x - b| := by
        simpa [sub_add_sub_cancel] using abs_add_le (y - x) (x - b)
      have hxb : r / 3 ≤ ‖x - b‖ := by rw [Real.norm_eq_abs]; linarith
      exact hmin ▸ pow_le_pow_left₀ (by positivity) hxb 2
    have hmono := intervalIntegral.integral_mono_on hu'v'.le
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (r / 3) ^ 2) volume u' v')
      ((continuous_minSqDist α).intervalIntegrable _ _) hbd
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono
  have hpos : 0 < (v' - u') * (r / 3) ^ 2 := mul_pos (sub_pos.mpr hu'v') (by positivity)
  rw [intervalIntegral_split_minSqDist α u u' v, intervalIntegral_split_minSqDist α u' v' v]
  linarith

private lemma exists_mem_Ioo_zero_half_of_distortion_le {α : Finset ℝ} (hα : α.Nonempty)
    (hdist : distortionError (overlapUniformMeasure (1 / 2)) α ≤ 1 / 192) :
    ∃ a ∈ α, a ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  by_contra hno
  simp only [not_exists, not_and, Set.mem_Ioo, not_lt] at hno
  have hsplit : ∀ a ∈ α, a ≤ 0 ∨ 1 / 2 ≤ a := fun a ha ↦
    if ha0 : a ≤ 0 then Or.inl ha0 else Or.inr (hno a ha (not_le.mp ha0))
  have hI01 : (1 / 192 : ℝ) ≤ ∫ x in (0 : ℝ)..(1 / 4), minSqDist α x := by
    have hbd : ∀ x ∈ Icc (0 : ℝ) (1 / 4), x ^ 2 ≤ minSqDist α x := fun x hx ↦ by
      obtain ⟨a, ha, hmin⟩ := exists_mem_minSqDist_eq hα x
      rw [hmin, Real.norm_eq_abs, sq_abs]
      rcases hsplit a ha with ha0 | ha12 <;> nlinarith [hx.1, hx.2]
    have hm : ∫ x in (0 : ℝ)..(1 / 4), x ^ 2 ≤ ∫ x in (0 : ℝ)..(1 / 4), minSqDist α x :=
      intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 4)
        ((continuous_pow 2).intervalIntegrable _ _)
        ((continuous_minSqDist α).intervalIntegrable _ _) hbd
    rw [integral_pow] at hm
    linarith [show ((1 / 4 : ℝ) ^ (2 + 1) - 0 ^ (2 + 1)) / (2 + 1) = 1 / 192 by norm_num]
  have hI02 : (1 / 192 : ℝ) ≤ ∫ x in (1 / 4 : ℝ)..(1 / 2), minSqDist α x := by
    have hbd : ∀ x ∈ Icc (1 / 4 : ℝ) (1 / 2), (x - 1 / 2) ^ 2 ≤ minSqDist α x := fun x hx ↦ by
      obtain ⟨a, ha, hmin⟩ := exists_mem_minSqDist_eq hα x
      rw [hmin, Real.norm_eq_abs, sq_abs]
      rcases hsplit a ha with ha0 | ha12 <;> nlinarith [hx.1, hx.2]
    have hm : ∫ x in (1 / 4 : ℝ)..(1 / 2), (x - 1 / 2) ^ 2 ≤
        ∫ x in (1 / 4 : ℝ)..(1 / 2), minSqDist α x :=
      intervalIntegral.integral_mono_on (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
        ((by fun_prop : Continuous fun x : ℝ ↦ (x - 1 / 2) ^ 2).intervalIntegrable _ _)
        ((continuous_minSqDist α).intervalIntegrable _ _) hbd
    rw [intervalIntegral_sub_sq_eq] at hm; norm_num at hm; exact hm
  have hI1 : (1 / 96 : ℝ) ≤ ∫ x in (0 : ℝ)..(1 / 2), minSqDist α x := by
    rw [intervalIntegral_split_minSqDist α 0 (1 / 4) (1 / 2)]; linarith
  have hI2 := intervalIntegral_minSqDist_pos hα (by norm_num : (1 / 2 : ℝ) < 1)
  have hI3 : 0 ≤ ∫ x in (1 : ℝ)..(3 / 2), minSqDist α x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ minSqDist_nonneg α x
  rw [distortionError_eq_integral_minSqDist,
    integral_overlapUniformMeasure (by norm_num) (by norm_num) (continuous_minSqDist α)] at hdist
  linarith

private lemma false_of_distortion_le_of_Icc_mid_ge {α : Finset ℝ} (hα : α.Nonempty)
    (hdist : distortionError (overlapUniformMeasure (1 / 2)) α ≤ 1 / 192)
    {c₀ : ℝ} (hc₀ : c₀ = 1 / 2 ∨ c₀ = 3 / 4)
    (hbd : ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 4), (x - c₀) ^ 2 ≤ minSqDist α x) : False := by
  have hm : ∫ x in (1 / 2 : ℝ)..(3 / 4), (x - c₀) ^ 2 ≤
      ∫ x in (1 / 2 : ℝ)..(3 / 4), minSqDist α x :=
    intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
      ((by fun_prop : Continuous fun x : ℝ ↦ (x - c₀) ^ 2).intervalIntegrable _ _)
      ((continuous_minSqDist α).intervalIntegrable _ _) hbd
  rw [intervalIntegral_sub_sq_eq] at hm
  have hge : (1 / 192 : ℝ) ≤ ∫ x in (1 / 2 : ℝ)..(3 / 4), minSqDist α x := by
    rcases hc₀ with rfl | rfl <;> norm_num at hm <;> exact hm
  have hI1 := intervalIntegral_minSqDist_pos hα (by norm_num : (0 : ℝ) < 1 / 2)
  have hI23 : 0 ≤ ∫ x in (3 / 4 : ℝ)..1, minSqDist α x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ minSqDist_nonneg α x
  have hI3 : 0 ≤ ∫ x in (1 : ℝ)..(3 / 2), minSqDist α x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ minSqDist_nonneg α x
  rw [distortionError_eq_integral_minSqDist,
    integral_overlapUniformMeasure (by norm_num) (by norm_num) (continuous_minSqDist α),
    intervalIntegral_split_minSqDist α (1 / 2) (3 / 4) 1] at hdist
  linarith

private lemma exists_mem_Ioo_half_three_fourths_of_centroid {α : Finset ℝ} (hα : α.Nonempty)
    (hdist : distortionError (overlapUniformMeasure (1 / 2)) α ≤ 1 / 192)
    (hIoo : ∀ a ∈ α, 0 < a ∧ a < 3 / 2)
    (hcent : ∀ a ∈ α, a ≤ 1 / 2 →
      a * (overlapUniformMeasure (1 / 2)).real (Metric.voronoiCell (α : Set ℝ) a) =
        ∫ x in Metric.voronoiCell (α : Set ℝ) a, x ∂(overlapUniformMeasure (1 / 2))) :
    ∃ b ∈ α, b ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4) := by
  obtain ⟨a₀, ha₀α, ha₀Ioo⟩ := exists_mem_Ioo_zero_half_of_distortion_le hα hdist
  by_contra hno
  simp only [not_exists, not_and, Set.mem_Ioo, not_lt] at hno
  let m := α.card
  have hm_pos : 0 < m := Finset.card_pos.mpr hα
  let c := α.orderEmbOfFin (rfl : α.card = m)
  have hgap : ∀ j : Fin m, c j ≤ 1 / 2 ∨ 3 / 4 ≤ c j := fun j ↦
    if hj : c j ≤ 1 / 2 then Or.inl hj
    else Or.inr (hno (c j) (Finset.orderEmbOfFin_mem α rfl j) (not_le.mp hj))
  obtain ⟨i₀, hi₀_le, hj_gt⟩ :
      ∃ i₀ : Fin m, c i₀ ≤ 1 / 2 ∧ ∀ j : Fin m, i₀ < j → 3 / 4 ≤ c j := by
    let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ c j ≤ 1 / 2
    obtain ⟨j₀, rfl⟩ : a₀ ∈ Set.range c := by simpa [c, Finset.range_orderEmbOfFin] using ha₀α
    have hS_ne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀Ioo.2.le⟩⟩
    refine ⟨S.max' hS_ne, (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2, fun j hj ↦ ?_⟩
    rcases hgap j with hj_le | hj_ge
    · exact absurd (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_le⟩))
        (not_le.mpr hj)
    · exact hj_ge
  by_cases hi₀_last : i₀.1 + 1 = m
  · refine false_of_distortion_le_of_Icc_mid_ge hα hdist (Or.inl rfl) fun x hx ↦ ?_
    obtain ⟨d, hd, hmin⟩ := exists_mem_minSqDist_eq hα x
    obtain ⟨j, rfl⟩ : d ∈ Set.range c := by simpa [c, Finset.range_orderEmbOfFin] using hd
    have hcj : c j ≤ 1 / 2 := (c.monotone (Fin.mk_le_mk.mpr (by omega))).trans hi₀_le
    rw [hmin, Real.norm_eq_abs, sq_abs]; nlinarith [hcj, hx.1]
  · have hi₀_lt : i₀.1 + 1 < m := by omega
    set a := c i₀
    set b := c ⟨i₀.1 + 1, hi₀_lt⟩
    set mid := (a + b) / 2 with hmid_def
    have ha_Ioo := hIoo a (Finset.orderEmbOfFin_mem α rfl i₀)
    have hb_ge : 3 / 4 ≤ b := hj_gt ⟨i₀.1 + 1, hi₀_lt⟩ (Fin.mk_lt_mk.mpr (by omega))
    by_cases hmid_lo : mid ≤ 1 / 2
    · refine false_of_distortion_le_of_Icc_mid_ge hα hdist (Or.inr rfl) fun x hx ↦ ?_
      obtain ⟨d, hd, hmin⟩ := exists_mem_minSqDist_eq hα x
      obtain ⟨j, rfl⟩ : d ∈ Set.range c := by simpa [c, Finset.range_orderEmbOfFin] using hd
      rw [hmin, Real.norm_eq_abs, sq_abs]
      by_cases hj : j ≤ i₀
      · have h1 : c j ≤ a := c.monotone hj
        nlinarith [hx.1, hx.2, h1, hmid_def, hmid_lo, hb_ge]
      · nlinarith [hx.1, hx.2, hj_gt j (not_le.mp hj)]
    · by_cases hmid_hi : 3 / 4 ≤ mid
      · refine false_of_distortion_le_of_Icc_mid_ge hα hdist (Or.inl rfl) fun x hx ↦ ?_
        obtain ⟨d, hd, hmin⟩ := exists_mem_minSqDist_eq hα x
        obtain ⟨j, rfl⟩ : d ∈ Set.range c := by simpa [c, Finset.range_orderEmbOfFin] using hd
        rw [hmin, Real.norm_eq_abs, sq_abs]
        by_cases hj : j ≤ i₀
        · nlinarith [hx.1, hx.2, (c.monotone hj).trans hi₀_le]
        · have h1 : b ≤ c j := c.monotone (Fin.mk_le_mk.mpr (by have := not_le.mp hj; omega))
          nlinarith [hx.1, hx.2, h1, hmid_def, hmid_hi, hi₀_le]
      · have hmid_gt : 1 / 2 < mid := not_le.mp hmid_lo
        have hmid_lt : mid < 3 / 4 := not_le.mp hmid_hi
        by_cases hi₀0 : i₀.1 = 0
        · have hI0_eq : ∫ x in (0 : ℝ)..(1 / 2), minSqDist α x =
              (1 / 2 - 0) ^ 3 / 12 + (1 / 2 - 0) * (a - (0 + 1 / 2) / 2) ^ 2 := by
            refine intervalIntegral_minSqDist_of_midpoints
              (Finset.orderEmbOfFin_mem α rfl i₀) (by norm_num) fun d hd ↦ ?_
            obtain ⟨j, rfl⟩ : d ∈ Set.range c := by simpa [c, Finset.range_orderEmbOfFin] using hd
            refine ⟨fun hlt ↦ absurd (c.lt_iff_lt.mp hlt) (by simp [Fin.lt_def, hi₀0]),
              fun hgt ↦ ?_⟩
            have hj1 : i₀.1 + 1 ≤ j.1 := by have := c.lt_iff_lt.mp hgt; omega
            have hbj : b ≤ c j := c.monotone (Fin.mk_le_mk.mpr hj1)
            linarith [hmid_def, hmid_gt]
          have hI0_ge : (1 / 96 : ℝ) ≤ ∫ x in (0 : ℝ)..(1 / 2), minSqDist α x := by
            rw [hI0_eq]; nlinarith [sq_nonneg (a - (0 + 1 / 2) / 2)]
          have hI2_pos := intervalIntegral_minSqDist_pos hα (by norm_num : (1 / 2 : ℝ) < 1)
          have hI3_nn : 0 ≤ ∫ x in (1 : ℝ)..(3 / 2), minSqDist α x :=
            intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ minSqDist_nonneg α x
          rw [distortionError_eq_integral_minSqDist,
            integral_overlapUniformMeasure (by norm_num) (by norm_num) (continuous_minSqDist α)]
            at hdist
          linarith
        · have hi₀_pos : 0 < i₀.1 := Nat.pos_of_ne_zero hi₀0
          have hc0_pos : 0 < c ⟨0, hm_pos⟩ :=
            (hIoo (c ⟨0, hm_pos⟩) (Finset.orderEmbOfFin_mem α rfl ⟨0, hm_pos⟩)).1
          have hunif : ∀ j : ℕ, (hj : j ≤ i₀.1) →
              c ⟨j, by omega⟩ = (2 * (j : ℝ) + 1) * c ⟨0, hm_pos⟩ := by
            refine prefix_uniform_step c i₀.2 hc0_pos (fun h1 ↦ ?_) (fun j hj0 hji ↦ ?_)
            · set y₁ := (c ⟨0, hm_pos⟩ + c ⟨1, by omega⟩) / 2
              have hc1_pos := (hIoo _ (Finset.orderEmbOfFin_mem α rfl ⟨1, by omega⟩)).1
              have hy1_0 : 0 ≤ y₁ := by dsimp only [y₁]; linarith
              have hy1_le : y₁ ≤ 1 / 2 := by
                have hc1 : c ⟨1, by omega⟩ ≤ a := c.monotone (Fin.mk_le_mk.mpr h1)
                have hc0a : c ⟨0, hm_pos⟩ ≤ a := c.monotone (Fin.mk_le_mk.mpr (by omega))
                dsimp only [y₁]; linarith
              have hC := hcent (c ⟨0, hm_pos⟩) (Finset.orderEmbOfFin_mem α rfl ⟨0, hm_pos⟩)
                ((c.monotone (Fin.mk_le_mk.mpr (by omega))).trans hi₀_le)
              have hV := voronoiCell_orderEmbOfFin_zero (α := α) (n := m) rfl (by omega)
              change Metric.voronoiCell (α : Set ℝ) (c ⟨0, hm_pos⟩) = Iic y₁ at hV
              rw [hV, overlapUniformHalf_real_Iic hy1_0 (hy1_le.trans (by norm_num)),
                setIntegral_Iic_overlapUniformHalf hy1_0 (hy1_le.trans (by norm_num)),
                cdfHalf_le_half hy1_le, momHalf_le_half hy1_le] at hC
              exact hC
            · set u₁ := (c ⟨j - 1, by omega⟩ + c ⟨j, by omega⟩) / 2
              set u₂ := (c ⟨j, by omega⟩ + c ⟨j + 1, by omega⟩) / 2
              have hu1_0 : 0 ≤ u₁ := by
                have h1 := (hIoo _ (Finset.orderEmbOfFin_mem α rfl ⟨j - 1, by omega⟩)).1
                have h2 := (hIoo _ (Finset.orderEmbOfFin_mem α rfl ⟨j, by omega⟩)).1
                dsimp only [u₁]; linarith
              have hu12 : u₁ ≤ u₂ := by
                have hlt : c ⟨j - 1, by omega⟩ ≤ c ⟨j + 1, by omega⟩ :=
                  c.monotone (Fin.mk_le_mk.mpr (by omega))
                dsimp only [u₁, u₂]; linarith
              have hu2_le : u₂ ≤ 1 / 2 := by
                have h1 : c ⟨j, by omega⟩ ≤ a := c.monotone (Fin.mk_le_mk.mpr (by omega))
                have h2 : c ⟨j + 1, by omega⟩ ≤ a := c.monotone (Fin.mk_le_mk.mpr (by omega))
                dsimp only [u₂]; linarith
              have hC := hcent (c ⟨j, by omega⟩) (Finset.orderEmbOfFin_mem α rfl ⟨j, by omega⟩)
                ((c.monotone (Fin.mk_le_mk.mpr (by omega))).trans hi₀_le)
              have hV := voronoiCell_orderEmbOfFin_mid (α := α) (n := m) rfl hj0 (by omega)
              change Metric.voronoiCell (α : Set ℝ) (c ⟨j, by omega⟩) = Icc u₁ u₂ at hV
              rw [hV, overlapUniformHalf_real_Icc hu1_0 hu12 (hu2_le.trans (by norm_num)),
                setIntegral_Icc_overlapUniformHalf hu1_0 hu12 (hu2_le.trans (by norm_num)),
                cdfHalf_le_half (hu12.trans hu2_le), momHalf_le_half (hu12.trans hu2_le),
                cdfHalf_le_half hu2_le, momHalf_le_half hu2_le] at hC
              exact hC
          have ha_unif : a = (2 * (i₀.1 : ℝ) + 1) * c ⟨0, hm_pos⟩ := hunif i₀.1 le_rfl
          have hprev_unif : c ⟨i₀.1 - 1, by omega⟩ = (2 * (i₀.1 : ℝ) - 1) * c ⟨0, hm_pos⟩ := by
            have h := hunif (i₀.1 - 1) (by omega)
            rw [Nat.cast_sub (by omega : 1 ≤ i₀.1), Nat.cast_one] at h; linarith
          set u := (c ⟨i₀.1 - 1, by omega⟩ + a) / 2 with hu_def
          have hau : a - u = c ⟨0, hm_pos⟩ := by linarith only [hu_def, ha_unif, hprev_unif]
          have hu_eq : u = 2 * (i₀.1 : ℝ) * c ⟨0, hm_pos⟩ := by linarith only [hau, ha_unif]
          have hc0_le : c ⟨0, hm_pos⟩ ≤ 1 / 6 := by
            have hi1 : (1 : ℝ) ≤ (i₀.1 : ℝ) := by exact_mod_cast hi₀_pos
            nlinarith only [ha_unif, hi₀_le, hc0_pos, hi1]
          have hu0 : 0 ≤ u := by rw [hu_eq]; positivity
          have hu_le : u ≤ 1 / 2 := by linarith only [hau, hc0_pos, hi₀_le]
          have hCa := hcent a (Finset.orderEmbOfFin_mem α rfl i₀) hi₀_le
          have hVa := voronoiCell_orderEmbOfFin_mid (α := α) (n := m) rfl hi₀_pos hi₀_lt
          change Metric.voronoiCell (α : Set ℝ) a = Icc u mid at hVa
          rw [hVa, overlapUniformHalf_real_Icc hu0 (hu_le.trans hmid_gt.le) (by linarith),
            setIntegral_Icc_overlapUniformHalf hu0 (hu_le.trans hmid_gt.le) (by linarith),
            cdfHalf_le_half hu_le, momHalf_le_half hu_le,
            cdfHalf_mid hmid_gt.le, momHalf_mid hmid_gt.le] at hCa
          have hsq_eq : (a - u) ^ 2 = 2 * (mid - a) ^ 2 - (1 / 2 - a) ^ 2 := by
            linear_combination 4 * hCa
          have hmid_sub : 3 / 8 - a / 2 ≤ mid - a := by linarith only [hmid_def, hb_ge]
          have hmid_nn : 0 ≤ 3 / 8 - a / 2 := by linarith only [hi₀_le]
          have hsq_ge : 1 / 32 ≤ (a - u) ^ 2 := by
            have h1 := pow_le_pow_left₀ hmid_nn hmid_sub 2
            nlinarith only [hsq_eq, h1, ha_Ioo.1, hi₀_le]
          have hsq_le : (a - u) ^ 2 ≤ 1 / 36 := by
            rw [hau]; nlinarith only [hc0_pos, hc0_le]
          linarith only [hsq_ge, hsq_le]

private lemma mem_intervals_optimalFourCodebook :
    (∃ a ∈ optimalFourCodebook, a ∈ Set.Ioo (0 : ℝ) (1 / 2)) ∧
      (∃ b ∈ optimalFourCodebook, b ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4)) := by
  obtain ⟨hlo, hhi⟩ := sqrt_two_bounds
  refine ⟨⟨(3 - Real.sqrt 2) / 8, by rw [optimalFourCodebook_def]; simp,
      ⟨by linarith, by linarith⟩⟩,
    ⟨3 * (3 - Real.sqrt 2) / 8, by rw [optimalFourCodebook_def]; simp,
      ⟨by linarith, by linarith⟩⟩⟩

private lemma mem_intervals_optimalFiveCodebook :
    (∃ a ∈ optimalFiveCodebook, a ∈ Set.Ioo (0 : ℝ) (1 / 2)) ∧
      (∃ b ∈ optimalFiveCodebook, b ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4)) := by
  obtain ⟨hlo, hhi⟩ := sqrt_five_bounds
  refine ⟨⟨(3 + 2 * Real.sqrt 5) / 44, by rw [optimalFiveCodebook_def]; simp,
      ⟨by linarith, by linarith⟩⟩,
    ⟨3 * (3 + 2 * Real.sqrt 5) / 44, by rw [optimalFiveCodebook_def]; simp,
      ⟨by linarith, by linarith⟩⟩⟩

/-- **Lemma 3.6 (`08.02.2025.Overlap_mixed_distribution.tex:631-633`, unconditional)**: For every
$n \ge 4$, any optimal set of $n$-means for `overlapUniformMeasure (1 / 2)` contains at least one
point in $(0, 1 / 2)$ and at least one point in $(1 / 2, 3 / 4)$. -/
theorem lemma3_interval_membership {n : ℕ} (hn : 4 ≤ n) {α : Finset ℝ}
    (hopt : IsOptimalNMeans n (overlapUniformMeasure (1 / 2)) α) :
    (∃ a ∈ α, a ∈ Set.Ioo (0 : ℝ) (1 / 2)) ∧
      (∃ b ∈ α, b ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4)) := by
  by_cases hn4 : n = 4
  · subst hn4; rw [prop3_four_means.2.2 α hopt]; exact mem_intervals_optimalFourCodebook
  · by_cases hn5 : n = 5
    · subst hn5; rw [prop4_five_means.2.2 α hopt]; exact mem_intervals_optimalFiveCodebook
    · have hn6 : 6 ≤ n := by omega
      have hα_ne : α.Nonempty := hopt.nonempty
      have hdist : distortionError (overlapUniformMeasure (1 / 2)) α ≤ 1 / 192 :=
        hopt.distortionError_eq_quantizationError.trans_le
          ((ProbabilityTheory.quantizationError_anti (by norm_num) hn6 _).trans
            ((quantizationError_le_distortionError
              (Finset.card_pos.mp (by rw [symmetricSixCodebook_card]; norm_num))
              (by rw [symmetricSixCodebook_card])).trans_eq distortionError_symmetricSixCodebook))
      exact ⟨exists_mem_Ioo_zero_half_of_distortion_le hα_ne hdist,
        exists_mem_Ioo_half_three_fourths_of_centroid hα_ne hdist
          (fun a ha ↦ optimal_quantizer_subset_Ioo (by norm_num) (by norm_num) hopt ha)
          (fun a ha _ ↦ optimal_centroid_mul_eq hopt ha)⟩

private lemma isOptimalQuantizer_of_isOptimalSymmetric {n : ℕ} {α γ : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) n α)
    (hsymm : IsSymmetricCodebook γ)
    (hglob : IsOptimalNMeans n (overlapUniformMeasure (1 / 2)) γ) :
    IsOptimalNMeans n (overlapUniformMeasure (1 / 2)) α :=
  isOptimalNMeans_iff_distortionError_eq_quantizationError.mpr
    ⟨Finset.card_pos.mp hopt.2.1, hopt.2.2.1, le_antisymm
      ((hopt.2.2.2 γ hsymm (Finset.one_le_card.mpr hglob.nonempty) hglob.card_le).trans_eq
        hglob.distortionError_eq_quantizationError)
      (quantizationError_le_distortionError (Finset.card_pos.mp hopt.2.1) hopt.2.2.1)⟩

/-- **Lemma 3.6 (`08.02.2025.Overlap_mixed_distribution.tex:631-633`, symmetric)**: For every
$n \ge 4$, any optimal symmetric set of $n$-means for `overlapUniformMeasure (1 / 2)` contains at
least one point in $(0, 1 / 2)$ and at least one point in $(1 / 2, 3 / 4)$. -/
theorem lemma3_symmetric_interval_membership {n : ℕ} (hn : 4 ≤ n) {α : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) n α) :
    (∃ a ∈ α, a ∈ Set.Ioo (0 : ℝ) (1 / 2)) ∧
      (∃ b ∈ α, b ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4)) := by
  by_cases hn4 : n = 4
  · subst hn4
    have hsymm4 : IsSymmetricCodebook optimalFourCodebook := by
      refine isSymmetricCodebook_of_forall_reflect fun a ha ↦ ?_
      rw [optimalFourCodebook_def] at ha ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (by ring)))
      · exact Or.inr (Or.inr (Or.inl (by ring)))
      · exact Or.inr (Or.inl (by ring))
      · exact Or.inl (by ring)
    rw [prop3_four_means.2.2 α (isOptimalQuantizer_of_isOptimalSymmetric hopt hsymm4
      prop3_four_means.1)]
    exact mem_intervals_optimalFourCodebook
  · by_cases hn5 : n = 5
    · subst hn5
      have hsymm5 : IsSymmetricCodebook optimalFiveCodebook := by
        refine isSymmetricCodebook_of_forall_reflect fun a ha ↦ ?_
        rw [optimalFiveCodebook_def] at ha ⊢
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
        rcases ha with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by ring))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))
        · exact Or.inr (Or.inr (Or.inl (by ring)))
        · exact Or.inr (Or.inl (by ring))
        · exact Or.inl (by ring)
      rw [prop4_five_means.2.2 α (isOptimalQuantizer_of_isOptimalSymmetric hopt hsymm5
        prop4_five_means.1)]
      exact mem_intervals_optimalFiveCodebook
    · have hn6 : 6 ≤ n := by omega
      have hα_ne : α.Nonempty := Finset.card_pos.mp hopt.2.1
      have hdist : distortionError (overlapUniformMeasure (1 / 2)) α ≤ 1 / 192 :=
        (hopt.2.2.2 symmetricSixCodebook isSymmetricCodebook_symmetricSixCodebook
          (by rw [symmetricSixCodebook_card]; norm_num)
          (by rw [symmetricSixCodebook_card]; exact hn6)).trans_eq
          distortionError_symmetricSixCodebook
      exact ⟨exists_mem_Ioo_zero_half_of_distortion_le hα_ne hdist,
        exists_mem_Ioo_half_three_fourths_of_centroid hα_ne hdist
          (fun a ha ↦ subset_Ioo_of_isOptimalSymmetricQuantizer hopt ha)
          (fun a ha ha_le ↦ optimal_symmetric_centroid_mul_eq hopt ha (by linarith))⟩

/-! ### Proposition 3.7: Symmetric 6-Means and Global Suboptimality -/

private lemma eq_symmetricSixCodebook_of_isOptimalSymmetricQuantizer {α : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) 6 α) :
    α = symmetricSixCodebook := by
  have hdist : distortionError (overlapUniformMeasure (1 / 2)) α ≤ 1 / 192 :=
    (hopt.2.2.2 symmetricSixCodebook isSymmetricCodebook_symmetricSixCodebook
      (by rw [symmetricSixCodebook_card]; norm_num)
      (by rw [symmetricSixCodebook_card])).trans_eq distortionError_symmetricSixCodebook
  have hcard : α.card = 6 := by
    by_contra hne6
    have hle5 : α.card ≤ 5 := by have := hopt.2.2.1; omega
    have hge5 := quantizationError_le_distortionError (P := overlapUniformMeasure (1 / 2))
      (Finset.card_pos.mp hopt.2.1) hle5
    rw [prop4_five_means.2.1] at hge5
    linarith [sqrt_five_bounds.2]
  let c := α.orderEmbOfFin hcard
  have hmono_refl : StrictMono (fun j : Fin 6 ↦ 3 / 2 - c ⟨5 - j.1, by omega⟩) := fun i j hij ↦ by
    have hlt : c ⟨5 - j.1, by omega⟩ < c ⟨5 - i.1, by omega⟩ :=
      c.strictMono (Fin.mk_lt_mk.mpr (by omega))
    dsimp only; linarith
  have hc_refl : c = OrderEmbedding.ofStrictMono _ hmono_refl :=
    (Finset.orderEmbOfFin_unique' hcard fun j ↦ (isSymmetricCodebook_mem_iff hopt.1 _).mpr
      (Finset.orderEmbOfFin_mem α hcard ⟨5 - j.1, by omega⟩)).symm
  have hrefl_at : ∀ j : Fin 6, c j = 3 / 2 - c ⟨5 - j.1, by omega⟩ := fun j ↦ by
    conv_lhs => rw [hc_refl]
    rfl
  set a₁ := c 0; set a₂ := c 1; set a₃ := c 2
  set a₄ := c 3; set a₅ := c 4; set a₆ := c 5
  have hα_eq : α = {a₁, a₂, a₃, a₄, a₅, a₆} := by
    ext x; rw [← Finset.image_orderEmbOfFin_univ α hcard, Finset.mem_image]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, -, rfl⟩; fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, Finset.mem_univ _, rfl⟩
      · exact ⟨1, Finset.mem_univ _, rfl⟩
      · exact ⟨2, Finset.mem_univ _, rfl⟩
      · exact ⟨3, Finset.mem_univ _, rfl⟩
      · exact ⟨4, Finset.mem_univ _, rfl⟩
      · exact ⟨5, Finset.mem_univ _, rfl⟩
  have ha4_eq : a₄ = 3 / 2 - a₃ := hrefl_at 3
  have ha5_eq : a₅ = 3 / 2 - a₂ := hrefl_at 4
  have ha6_eq : a₆ = 3 / 2 - a₁ := hrefl_at 5
  have h12 : a₁ < a₂ := c.strictMono (by decide : (0 : Fin 6) < 1)
  have h23 : a₂ < a₃ := c.strictMono (by decide : (1 : Fin 6) < 2)
  have h34 : a₃ < a₄ := c.strictMono (by decide : (2 : Fin 6) < 3)
  have ha3_lt : a₃ < 3 / 4 := by linarith [h34, ha4_eq]
  have ha1_pos : 0 < a₁ :=
    (subset_Ioo_of_isOptimalSymmetricQuantizer hopt (Finset.orderEmbOfFin_mem α hcard 0)).1
  set y₁ := (a₁ + a₂) / 2 with hy1_def
  set y₂ := (a₂ + a₃) / 2 with hy2_def
  have hy1_0 : 0 ≤ y₁ := by linarith
  have hy12 : y₁ < y₂ := by linarith
  have hy2_lt : y₂ < 3 / 4 := by linarith
  have hy3_eq : (a₃ + a₄) / 2 = 3 / 4 := by linarith [ha4_eq]
  have hC1 : a₁ * cdfHalf y₁ = momHalf y₁ := by
    have h := optimal_symmetric_centroid_mul_eq hopt (Finset.orderEmbOfFin_mem α hcard 0)
      (by linarith)
    have hV : Metric.voronoiCell (α : Set ℝ) a₁ = Iic y₁ :=
      voronoiCell_orderEmbOfFin_zero hcard (by omega)
    rwa [hV, overlapUniformHalf_real_Iic hy1_0 (by linarith),
      setIntegral_Iic_overlapUniformHalf hy1_0 (by linarith)] at h
  have hC2 : a₂ * (cdfHalf y₂ - cdfHalf y₁) = momHalf y₂ - momHalf y₁ := by
    have h := optimal_symmetric_centroid_mul_eq hopt (Finset.orderEmbOfFin_mem α hcard 1)
      (by linarith)
    have hV : Metric.voronoiCell (α : Set ℝ) a₂ = Icc y₁ y₂ :=
      voronoiCell_orderEmbOfFin_mid hcard (j := 1) (by omega) (by omega)
    rwa [hV, overlapUniformHalf_real_Icc hy1_0 hy12.le (by linarith),
      setIntegral_Icc_overlapUniformHalf hy1_0 hy12.le (by linarith)] at h
  have hC3 : a₃ * (cdfHalf (3 / 4) - cdfHalf y₂) = momHalf (3 / 4) - momHalf y₂ := by
    have h := optimal_symmetric_centroid_mul_eq hopt (Finset.orderEmbOfFin_mem α hcard 2)
      ha3_lt.ne
    have hV : Metric.voronoiCell (α : Set ℝ) a₃ = Icc y₂ (3 / 4) := by
      have hm := voronoiCell_orderEmbOfFin_mid hcard (j := 2) (by omega) (by omega)
      change Metric.voronoiCell (α : Set ℝ) a₃ = Icc y₂ ((a₃ + a₄) / 2) at hm
      rwa [hy3_eq] at hm
    rwa [hV, overlapUniformHalf_real_Icc (by linarith) hy2_lt.le (by norm_num),
      setIntegral_Icc_overlapUniformHalf (by linarith) hy2_lt.le (by norm_num)] at h
  have ha1_val : a₁ = 1 / 8 ∧ a₂ = 3 / 8 ∧ a₃ = 5 / 8 := by
    by_cases hy1_hi : 1 / 2 ≤ y₁
    · rw [cdfHalf_mid hy1_hi, momHalf_mid hy1_hi] at hC1 hC2
      rw [cdfHalf_mid (by linarith), momHalf_mid (by linarith)] at hC2
      exact (mid_no_two_cuts hy1_hi hy12 (by linarith) hy1_def hC1 hC2).elim
    · have hy1_lt : y₁ < 1 / 2 := not_le.mp hy1_hi
      rw [cdfHalf_le_half hy1_lt.le, momHalf_le_half hy1_lt.le] at hC1
      have ha2_eq : a₂ = 3 * a₁ := by
        have hmul : (a₁ + a₂) * (a₂ - 3 * a₁) = 0 := by linear_combination -16 * hC1
        rcases mul_eq_zero.mp hmul with h1 | h2 <;> linarith
      have hy1_eq : y₁ = 2 * a₁ := by linarith
      by_cases hy2_lo : y₂ ≤ 1 / 2
      · rw [cdfHalf_le_half hy1_lt.le, momHalf_le_half hy1_lt.le,
          cdfHalf_le_half hy2_lo, momHalf_le_half hy2_lo, ha2_eq, hy1_eq] at hC2
        have hy2_eq : y₂ = 4 * a₁ :=
          mul_right_cancel₀ (by linarith : y₂ - 2 * a₁ ≠ 0) (by linear_combination -4 * hC2)
        have ha3_eq : a₃ = 5 * a₁ := by linarith
        rw [cdfHalf_mid (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4),
          momHalf_mid (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4),
          cdfHalf_le_half hy2_lo, momHalf_le_half hy2_lo, ha3_eq, hy2_eq] at hC3
        have hfac : (8 * a₁ - 1) * (24 * a₁ - 7) = 0 := by linear_combination -32 * hC3
        have ha1_one_eighth : a₁ = 1 / 8 := by
          rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith
        exact ⟨ha1_one_eighth, by linarith, by linarith⟩
      · have hy2_gt : 1 / 2 < y₂ := not_le.mp hy2_lo
        rw [cdfHalf_mid (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4),
          momHalf_mid (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4),
          cdfHalf_mid hy2_gt.le, momHalf_mid hy2_gt.le] at hC3
        have ha3_mid : a₃ = (y₂ + 3 / 4) / 2 :=
          mul_right_cancel₀ (sub_ne_zero.mpr hy2_lt.ne') (by linear_combination hC3)
        have hy2_eq : y₂ = 2 * a₁ + 1 / 4 := by linarith [hy2_def, ha2_eq, ha3_mid]
        rw [cdfHalf_le_half hy1_lt.le, momHalf_le_half hy1_lt.le,
          cdfHalf_mid hy2_gt.le, momHalf_mid hy2_gt.le, ha2_eq, hy1_eq, hy2_eq] at hC2
        have hsq : (8 * a₁ - 1) ^ 2 = 0 := by linear_combination 32 * hC2
        linarith [sq_eq_zero_iff.mp hsq]
  rcases ha1_val with ⟨h1, h2, h3⟩
  rw [hα_eq, symmetricSixCodebook_def, h1, h2, h3,
    show a₄ = 7 / 8 by linarith, show a₅ = 9 / 8 by linarith, show a₆ = 11 / 8 by linarith]

/-- **Proposition 3.7 (`08.02.2025.Overlap_mixed_distribution.tex:645-647`, symmetric optimality)**:
`symmetricSixCodebook` ($\{1/8, 3/8, 5/8, 7/8, 9/8, 11/8\}$) is the unique optimal symmetric set of
$6$-means for `overlapUniformMeasure (1 / 2)`, with exact distortion error $1 / 192$. -/
theorem prop6_six_means_symmetric :
    IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) 6 symmetricSixCodebook ∧
      distortionError (overlapUniformMeasure (1 / 2)) symmetricSixCodebook = 1 / 192 ∧
      ∀ α : Finset ℝ, IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) 6 α →
        α = symmetricSixCodebook := by
  obtain ⟨α₀, hopt₀, -⟩ := exists_isOptimalSymmetricQuantizer_overlapUniform (by norm_num : 1 ≤ 6)
  rw [eq_symmetricSixCodebook_of_isOptimalSymmetricQuantizer hopt₀] at hopt₀
  exact ⟨hopt₀, distortionError_symmetricSixCodebook,
    fun _ hopt ↦ eq_symmetricSixCodebook_of_isOptimalSymmetricQuantizer hopt⟩

/-- **Proposition 3.7 (`08.02.2025.Overlap_mixed_distribution.tex:645-647`, global suboptimality)**:
Because Remark 3.1 fails at $n = 6$, the global $6$-th quantization error satisfies
$V_6 \le 7961 / 1536000 < 1 / 192$, so `symmetricSixCodebook` is not an unconstrained optimal set of
$6$-means. -/
theorem prop6_six_means_not_globally_optimal :
    quantizationError 6 (overlapUniformMeasure (1 / 2)) ≤ 7961 / 1536000 ∧
      quantizationError 6 (overlapUniformMeasure (1 / 2)) < 1 / 192 ∧
      ¬ IsOptimalNMeans 6 (overlapUniformMeasure (1 / 2)) symmetricSixCodebook := by
  let β : Finset ℝ := {3 / 20, 9 / 20, 27 / 40, 9 / 10, 23 / 20, 11 / 8}
  have hβ_card : β.card = 6 := by
    dsimp only [β]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
  have hle : quantizationError 6 (overlapUniformMeasure (1 / 2)) ≤ 7961 / 1536000 :=
    (quantizationError_le_distortionError (Finset.card_pos.mp (by rw [hβ_card]; norm_num))
      (by rw [hβ_card])).trans_eq remark31_symmetry_counterexample.2.1
  have hlt : quantizationError 6 (overlapUniformMeasure (1 / 2)) < 1 / 192 :=
    hle.trans_lt remark31_symmetry_counterexample.2.2
  refine ⟨hle, hlt, fun hopt ↦ ?_⟩
  have heq := hopt.distortionError_eq_quantizationError
  rw [distortionError_symmetricSixCodebook] at heq
  linarith

/-- **Remark 3.1 / Proposition 3.7 refutation for $n = 6$**: no reflection-symmetric codebook can be
an unconstrained optimal set of $6$-means for `overlapUniformMeasure (1 / 2)`. -/
theorem six_means_not_symmetric_optimal :
    ¬ ∃ α : Finset ℝ,
      IsOptimalNMeans 6 (overlapUniformMeasure (1 / 2)) α ∧ IsSymmetricCodebook α := by
  rintro ⟨α, hopt, hsymm⟩
  have hsymm_opt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) 6 α :=
    ⟨hsymm, Finset.one_le_card.mpr hopt.nonempty, hopt.card_le,
      fun β _ h1 hn ↦ hopt.distortionError_le (Finset.card_pos.mp h1) hn⟩
  have hα_eq : α = symmetricSixCodebook := prop6_six_means_symmetric.2.2 α hsymm_opt
  exact prop6_six_means_not_globally_optimal.2.2 (hα_eq ▸ hopt)

end Papers.arxiv_2207_14152
