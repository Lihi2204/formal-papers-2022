module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Balkanski, Vasilis Gkatzelis, Xizhi
   Tan, "Strategyproof Scheduling with Predictions", arXiv:2209.04058,
   https://arxiv.org/abs/2209.04058. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04058.Defs
public import Mathlib.Analysis.Convex.Basic
import CslibFrontier.GameTheory.Mechanism.Taxation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Characterization of Strategyproof Scheduling Mechanisms (Lemma 1)

Formalizes Lemma 1 (`lem:monotonicity`, `main.tex:253-255`, citing Nisan–Ronen 2001 and Saks–Yu
2005): an unrelated-machine scheduling allocation rule `x` admits a payment rule `ρ` making
`(x, ρ)` strategyproof (DSIC) on convex row domains `D` (in particular on all real profiles,
nonnegative profiles, or strictly positive profiles) if and only if `x` satisfies the Monotonicity
Property (`IsMonotoneOn x D` / `IsMonotone x`).

The necessity direction follows directly from weak monotonicity (`Mechanism.IsDSICOn.rowLoad_sub_le`
in `CslibFrontier.GameTheory.Mechanism.Scheduling.UnrelatedMachines`). For sufficiency, we prove
Saks–Yu's theorem for finite outcome sets on arbitrary convex subsets of `Job → ℝ` using line
integrals of antitone step profiles, Goursat triangle subdivision, local piecewise-linear
potentials near the limit point, and the Rockafellar–Rochet cyclic-monotonicity characterization
(`Cslib.GameTheory.Mechanism.isImplementableOn_iff_isCyclicallyMonotoneOn` from
`CslibFrontier.GameTheory.Mechanism.Taxation`).

## Main results

* `Papers.arxiv_2209_04058.isImplementableOn_iff_isMonotoneOn`: Lemma 1 (`lem:monotonicity`,
  `main.tex:253-255`) on arbitrary convex row domains `D : Machine → Set (Job → ℝ)`.
* `Papers.arxiv_2209_04058.isImplementable_iff_isMonotone`: Lemma 1 (`lem:monotonicity`) on all
  real processing-time profiles.
* `Papers.arxiv_2209_04058.isImplementableOn_pos_iff_isMonotoneOn_pos`,
  `Papers.arxiv_2209_04058.isImplementableOn_nonneg_iff_isMonotoneOn_nonneg`: specializations to
  strictly positive and nonnegative processing-time domains.
-/

public section

namespace Papers.arxiv_2209_04058

open Cslib.GameTheory.Scheduling MeasureTheory Filter Topology

/-! ### Line segments and midpoints in `Job → ℝ` -/

section SegmentHelpers

variable {Job : Type*}

private def segLine (p q : Job → ℝ) (t : ℝ) : Job → ℝ :=
  (1 - t) • p + t • q

private theorem segLine_zero (p q : Job → ℝ) : segLine p q 0 = p := by
  simp [segLine]

private theorem segLine_one (p q : Job → ℝ) : segLine p q 1 = q := by
  simp [segLine]

private theorem segLine_mem {D : Set (Job → ℝ)} (hD : Convex ℝ D) {p q : Job → ℝ}
    (hp : p ∈ D) (hq : q ∈ D) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    segLine p q t ∈ D :=
  hD hp hq (by linarith) ht0 (by ring)

private theorem segLine_sub (p q : Job → ℝ) (s t : ℝ) :
    segLine p q t - segLine p q s = (t - s) • (q - p) := by
  funext j
  simp only [segLine, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem segLine_rev (p q : Job → ℝ) (t : ℝ) :
    segLine q p (1 - t) = segLine p q t := by
  funext j
  simp only [segLine, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private noncomputable def midPt (p q : Job → ℝ) : Job → ℝ :=
  (1 / 2 : ℝ) • (p + q)

private theorem midPt_mem {D : Set (Job → ℝ)} (hD : Convex ℝ D) {p q : Job → ℝ}
    (hp : p ∈ D) (hq : q ∈ D) : midPt p q ∈ D := by
  have heq : midPt p q = (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q := by
    funext j; simp only [midPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [heq]
  exact hD hp hq (by norm_num) (by norm_num) (by norm_num)

private theorem segLine_firstHalf (p q : Job → ℝ) (s : ℝ) :
    segLine p q ((1 / 2 : ℝ) * s) = segLine p (midPt p q) s := by
  funext j
  simp only [segLine, midPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem segLine_secondHalf (p q : Job → ℝ) (s : ℝ) :
    segLine p q ((1 / 2 : ℝ) + (1 / 2 : ℝ) * s) = segLine (midPt p q) q s := by
  funext j
  simp only [segLine, midPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem sub_midPt_eq (p q : Job → ℝ) :
    q - p = (2 : ℝ) • (midPt p q - p) := by
  funext j
  simp only [midPt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem sub_midPt_eq' (p q : Job → ℝ) :
    q - p = (2 : ℝ) • (q - midPt p q) := by
  funext j
  simp only [midPt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private def jobSetCostVal (r : Job → ℝ) : Finset Job → ℝ :=
  fun S ↦ -∑ j ∈ S, r j

private theorem jobSetCostVal_injective : Function.Injective (jobSetCostVal (Job := Job)) := by
  intro r₁ r₂ h
  funext j
  have hj := congrFun h {j}
  simp only [jobSetCostVal, Finset.sum_singleton, neg_inj] at hj
  exact hj

/-- Convexity of the strictly positive processing-time row domain `posRowDomain Job`. -/
theorem convex_posRowDomain : Convex ℝ (posRowDomain Job) := by
  intro r₁ hr₁ r₂ hr₂ a b ha hb hab j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · have hb' : b = 1 := by linarith
    rw [hb', zero_mul, one_mul, zero_add]
    exact hr₂ j
  · linarith [mul_pos ha' (hr₁ j), mul_nonneg hb (hr₂ j).le]

/-- Convexity of the nonnegative processing-time row domain `nonnegRowDomain Job`. -/
theorem convex_nonnegRowDomain : Convex ℝ (nonnegRowDomain Job) := by
  intro r₁ hr₁ r₂ hr₂ a b ha hb _ j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hr₁ j)) (mul_nonneg hb (hr₂ j))

end SegmentHelpers

/-! ### Saks–Yu theorem for finite outcome sets on convex domains in `Job → ℝ` -/

section SaksYu

variable {Job A : Type*} [Fintype Job]

private def dot (u w : Job → ℝ) : ℝ :=
  ∑ j : Job, u j * w j

private theorem dot_sub_left (u₁ u₂ w : Job → ℝ) :
    dot (u₁ - u₂) w = dot u₁ w - dot u₂ w := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem dot_sub_right (u w₁ w₂ : Job → ℝ) :
    dot u (w₁ - w₂) = dot u w₁ - dot u w₂ := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem dot_neg_right (u w : Job → ℝ) :
    dot u (-w) = -dot u w := by
  simp only [dot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

private theorem dot_smul_right (u : Job → ℝ) (c : ℝ) (w : Job → ℝ) :
    dot u (c • w) = c * dot u w := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem dot_zero_right (u : Job → ℝ) : dot u 0 = 0 := by
  simp [dot]

private theorem continuous_dot (u : Job → ℝ) : Continuous (dot u) := by
  unfold dot
  fun_prop

private def segVal (v : A → Job → ℝ) (f : (Job → ℝ) → A) (p q : Job → ℝ) (t : ℝ) : ℝ :=
  dot (v (f (segLine p q t))) (q - p)

private noncomputable def segInt (v : A → Job → ℝ) (f : (Job → ℝ) → A) (p q : Job → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, segVal v f p q t

private noncomputable def triCirc (v : A → Job → ℝ) (f : (Job → ℝ) → A)
    (p q r : Job → ℝ) : ℝ :=
  segInt v f p q + segInt v f q r + segInt v f r p

private theorem segVal_antitoneOn {D : Set (Job → ℝ)} (hD : Convex ℝ D)
    {v : A → Job → ℝ} {f : (Job → ℝ) → A}
    (hf : ∀ x ∈ D, ∀ y ∈ D, dot (v (f x) - v (f y)) (x - y) ≤ 0)
    {p q : Job → ℝ} (hp : p ∈ D) (hq : q ∈ D) :
    AntitoneOn (segVal v f p q) (Set.Icc 0 1) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hw := hf (segLine p q t) (segLine_mem hD hp hq ht.1 ht.2)
      (segLine p q s) (segLine_mem hD hp hq hs.1 hs.2)
    rw [segLine_sub, dot_smul_right, dot_sub_left] at hw
    have hpos : 0 < t - s := sub_pos.mpr hlt
    have hle : dot (v (f (segLine p q t))) (q - p) - dot (v (f (segLine p q s))) (q - p) ≤ 0 :=
      nonpos_of_mul_nonpos_right hw hpos
    linarith [show segVal v f p q t = dot (v (f (segLine p q t))) (q - p) from rfl,
      show segVal v f p q s = dot (v (f (segLine p q s))) (q - p) from rfl]

private theorem segVal_intervalIntegrable {D : Set (Job → ℝ)} (hD : Convex ℝ D)
    {v : A → Job → ℝ} {f : (Job → ℝ) → A}
    (hf : ∀ x ∈ D, ∀ y ∈ D, dot (v (f x) - v (f y)) (x - y) ≤ 0)
    {p q : Job → ℝ} (hp : p ∈ D) (hq : q ∈ D) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (segVal v f p q) volume a b := by
  have hsub : Set.uIcc a b ⊆ Set.Icc (0 : ℝ) 1 := Set.uIcc_subset_Icc ha hb
  exact ((segVal_antitoneOn hD hf hp hq).mono hsub).intervalIntegrable

private theorem segInt_self (v : A → Job → ℝ) (f : (Job → ℝ) → A) (p : Job → ℝ) :
    segInt v f p p = 0 := by
  simp [segInt, segVal, sub_self, dot_zero_right]

private theorem segInt_swap (v : A → Job → ℝ) (f : (Job → ℝ) → A) (p q : Job → ℝ) :
    segInt v f q p = -segInt v f p q := by
  unfold segInt
  have h1 : ∀ t : ℝ, segVal v f q p t = -segVal v f p q (1 - t) := fun t ↦ by
    unfold segVal
    have hsub : p - q = -(q - p) := by abel
    have hrev : segLine p q (1 - t) = segLine q p t := segLine_rev q p t
    rw [hsub, dot_neg_right, hrev]
  simp_rw [h1]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left (f := segVal v f p q)]
  norm_num

private theorem segInt_split_mid {D : Set (Job → ℝ)} (hD : Convex ℝ D)
    {v : A → Job → ℝ} {f : (Job → ℝ) → A}
    (hf : ∀ x ∈ D, ∀ y ∈ D, dot (v (f x) - v (f y)) (x - y) ≤ 0)
    {p q : Job → ℝ} (hp : p ∈ D) (hq : q ∈ D) :
    segInt v f p q = segInt v f p (midPt p q) + segInt v f (midPt p q) q := by
  unfold segInt
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (segVal_intervalIntegrable hD hf hp hq h0 hhalf)
    (segVal_intervalIntegrable hD hf hp hq hhalf h1)]
  congr 1
  · have hcomp := intervalIntegral.integral_comp_mul_left (f := segVal v f p q)
      (a := (0 : ℝ)) (b := 1) (c := (1 / 2 : ℝ)) (by norm_num)
    have hfeq : (fun s : ℝ ↦ segVal v f p q ((1 / 2 : ℝ) * s)) =
        fun s ↦ 2 * segVal v f p (midPt p q) s := by
      funext s
      simp only [segVal, segLine_firstHalf, sub_midPt_eq p q, dot_smul_right]
    rw [hfeq, intervalIntegral.integral_const_mul] at hcomp
    simp only [smul_eq_mul, mul_zero, mul_one, one_div, inv_inv] at hcomp
    linarith
  · have hshift : (∫ x in (0 : ℝ)..(1 / 2 : ℝ), segVal v f p q ((1 / 2 : ℝ) + x)) =
        ∫ x in (1 / 2 : ℝ)..1, segVal v f p q x := by
      have h := intervalIntegral.integral_comp_add_left (f := segVal v f p q)
        (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (1 / 2 : ℝ)
      rw [add_zero, add_halves] at h
      exact h
    rw [← hshift]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun x ↦ segVal v f p q ((1 / 2 : ℝ) + x))
      (a := (0 : ℝ)) (b := 1) (c := (1 / 2 : ℝ)) (by norm_num)
    have hfeq : (fun s : ℝ ↦ segVal v f p q ((1 / 2 : ℝ) + (1 / 2 : ℝ) * s)) =
        fun s ↦ 2 * segVal v f (midPt p q) q s := by
      funext s
      simp only [segVal, segLine_secondHalf, sub_midPt_eq' p q, dot_smul_right]
    rw [hfeq, intervalIntegral.integral_const_mul] at hcomp
    simp only [smul_eq_mul, mul_zero, mul_one, one_div, inv_inv] at hcomp
    linarith

private theorem triCirc_subdivide {D : Set (Job → ℝ)} (hD : Convex ℝ D)
    {v : A → Job → ℝ} {f : (Job → ℝ) → A}
    (hf : ∀ x ∈ D, ∀ y ∈ D, dot (v (f x) - v (f y)) (x - y) ≤ 0)
    {p q r : Job → ℝ} (hp : p ∈ D) (hq : q ∈ D) (hr : r ∈ D) :
    triCirc v f p q r =
      triCirc v f p (midPt p q) (midPt r p) +
        triCirc v f (midPt p q) q (midPt q r) +
        triCirc v f (midPt r p) (midPt q r) r +
        triCirc v f (midPt q r) (midPt r p) (midPt p q) := by
  unfold triCirc
  rw [segInt_split_mid hD hf hp hq, segInt_split_mid hD hf hq hr, segInt_split_mid hD hf hr hp]
  have h1 := segInt_swap v f (midPt p q) (midPt r p)
  have h2 := segInt_swap v f (midPt q r) (midPt p q)
  have h3 := segInt_swap v f (midPt r p) (midPt q r)
  linarith

private theorem dot_le_segInt {D : Set (Job → ℝ)} (hD : Convex ℝ D)
    {v : A → Job → ℝ} {f : (Job → ℝ) → A}
    (hf : ∀ x ∈ D, ∀ y ∈ D, dot (v (f x) - v (f y)) (x - y) ≤ 0)
    {p q : Job → ℝ} (hp : p ∈ D) (hq : q ∈ D) :
    dot (v (f q)) (q - p) ≤ segInt v f p q := by
  unfold segInt
  have hconst : dot (v (f q)) (q - p) = ∫ _t in (0 : ℝ)..1, dot (v (f q)) (q - p) := by
    simp
  rw [hconst]
  refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
    (segVal_intervalIntegrable hD hf hp hq ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
    fun t ht ↦ ?_
  have hanti := segVal_antitoneOn hD hf hp hq ht ⟨zero_le_one, le_rfl⟩ ht.2
  simpa only [segVal, segLine_one] using hanti

private def triDiam (p q r : Job → ℝ) : ℝ :=
  max (dist p q) (max (dist q r) (dist r p))

private theorem triDiam_nonneg (p q r : Job → ℝ) : 0 ≤ triDiam p q r :=
  le_trans dist_nonneg (le_max_left _ _)

private theorem dist_midPt_left (p q : Job → ℝ) :
    dist p (midPt p q) = (1 / 2 : ℝ) * dist p q := by
  rw [dist_eq_norm, dist_eq_norm]
  have h : p - midPt p q = (1 / 2 : ℝ) • (p - q) := by
    funext j; simp only [midPt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h, norm_smul, Real.norm_of_nonneg (by norm_num)]

private theorem dist_midPt_right (p q : Job → ℝ) :
    dist (midPt p q) q = (1 / 2 : ℝ) * dist p q := by
  rw [dist_eq_norm, dist_eq_norm]
  have h : midPt p q - q = (1 / 2 : ℝ) • (p - q) := by
    funext j; simp only [midPt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h, norm_smul, Real.norm_of_nonneg (by norm_num)]

private theorem dist_midPt_midPt (p q r : Job → ℝ) :
    dist (midPt p q) (midPt r p) = (1 / 2 : ℝ) * dist q r := by
  rw [dist_eq_norm, dist_eq_norm]
  have h : midPt p q - midPt r p = (1 / 2 : ℝ) • (q - r) := by
    funext j; simp only [midPt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h, norm_smul, Real.norm_of_nonneg (by norm_num)]

private theorem triDiam_sub1 (p q r : Job → ℝ) :
    triDiam p (midPt p q) (midPt r p) = (1 / 2 : ℝ) * triDiam p q r := by
  unfold triDiam
  rw [dist_midPt_left p q, dist_midPt_midPt p q r, dist_midPt_right r p]
  have h : max ((1 / 2 : ℝ) * dist q r) ((1 / 2 : ℝ) * dist r p) =
      (1 / 2 : ℝ) * max (dist q r) (dist r p) := (mul_max_of_nonneg _ _ (by norm_num)).symm
  rw [h, ← mul_max_of_nonneg _ _ (by norm_num)]

private theorem triDiam_sub2 (p q r : Job → ℝ) :
    triDiam (midPt p q) q (midPt q r) = (1 / 2 : ℝ) * triDiam p q r := by
  unfold triDiam
  have hmid : dist (midPt q r) (midPt p q) = (1 / 2 : ℝ) * dist r p := by
    rw [dist_comm (midPt q r) (midPt p q)]
    have h : midPt p q - midPt q r = (1 / 2 : ℝ) • (p - r) := by
      funext j; simp only [midPt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [dist_eq_norm, dist_eq_norm, h, norm_smul, Real.norm_of_nonneg (by norm_num),
      norm_sub_rev]
  rw [dist_midPt_right p q, dist_midPt_left q r, hmid]
  have h : max ((1 / 2 : ℝ) * dist q r) ((1 / 2 : ℝ) * dist r p) =
      (1 / 2 : ℝ) * max (dist q r) (dist r p) := (mul_max_of_nonneg _ _ (by norm_num)).symm
  rw [h, ← mul_max_of_nonneg _ _ (by norm_num)]

private theorem triDiam_sub3 (p q r : Job → ℝ) :
    triDiam (midPt r p) (midPt q r) r = (1 / 2 : ℝ) * triDiam p q r := by
  unfold triDiam
  have hmid : dist (midPt r p) (midPt q r) = (1 / 2 : ℝ) * dist p q := by
    have h : midPt r p - midPt q r = (1 / 2 : ℝ) • (p - q) := by
      funext j; simp only [midPt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [dist_eq_norm, dist_eq_norm, h, norm_smul, Real.norm_of_nonneg (by norm_num)]
  rw [hmid, dist_midPt_right q r, dist_midPt_left r p]
  have h : max ((1 / 2 : ℝ) * dist q r) ((1 / 2 : ℝ) * dist r p) =
      (1 / 2 : ℝ) * max (dist q r) (dist r p) := (mul_max_of_nonneg _ _ (by norm_num)).symm
  rw [h, ← mul_max_of_nonneg _ _ (by norm_num)]

private theorem triDiam_sub4 (p q r : Job → ℝ) :
    triDiam (midPt q r) (midPt r p) (midPt p q) = (1 / 2 : ℝ) * triDiam p q r := by
  unfold triDiam
  have h1 : dist (midPt q r) (midPt r p) = (1 / 2 : ℝ) * dist p q := by
    rw [dist_comm]
    have h : midPt r p - midPt q r = (1 / 2 : ℝ) • (p - q) := by
      funext j; simp only [midPt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [dist_eq_norm, dist_eq_norm, h, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h2 : dist (midPt r p) (midPt p q) = (1 / 2 : ℝ) * dist q r := by
    rw [dist_comm, dist_midPt_midPt]
  have h3 : dist (midPt p q) (midPt q r) = (1 / 2 : ℝ) * dist r p := by
    have h : midPt p q - midPt q r = (1 / 2 : ℝ) • (p - r) := by
      funext j; simp only [midPt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [dist_eq_norm, dist_eq_norm, h, norm_smul, Real.norm_of_nonneg (by norm_num),
      norm_sub_rev]
  rw [h1, h2, h3]
  have h : max ((1 / 2 : ℝ) * dist q r) ((1 / 2 : ℝ) * dist r p) =
      (1 / 2 : ℝ) * max (dist q r) (dist r p) := (mul_max_of_nonneg _ _ (by norm_num)).symm
  rw [h, ← mul_max_of_nonneg _ _ (by norm_num)]

/-- Exact integral of a supergradient along `[0, 1]` via uniform Riemann-sum telescoping:
if `g` is antitone on `[0, 1]` and `(t - s) * g t ≤ φ t - φ s ≤ (t - s) * g s` for all
`0 ≤ s ≤ t ≤ 1`, then `∫ t in 0..1, g t = φ 1 - φ 0`. -/
private theorem intervalIntegral_eq_sub_of_antitone_sandwich {g φ : ℝ → ℝ}
    (hg : AntitoneOn g (Set.Icc 0 1))
    (hφ : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 →
      (t - s) * g t ≤ φ t - φ s ∧ φ t - φ s ≤ (t - s) * g s) :
    ∫ t in (0 : ℝ)..1, g t = φ 1 - φ 0 := by
  have hint : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      IntervalIntegrable g volume a b := fun a b ha hb ↦
    (hg.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hbound : ∀ N : ℕ, 0 < N →
      |(∫ t in (0 : ℝ)..1, g t) - (φ 1 - φ 0)| ≤ (g 0 - g 1) / (N : ℝ) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let pt : ℕ → ℝ := fun k ↦ (k : ℝ) / (N : ℝ)
    have hpt_mem : ∀ k ≤ N, pt k ∈ Set.Icc (0 : ℝ) 1 := fun k hk ↦
      ⟨div_nonneg (Nat.cast_nonneg k) hNpos.le,
        (div_le_one hNpos).mpr (by exact_mod_cast hk)⟩
    have hpt0 : pt 0 = 0 := by simp [pt]
    have hptN : pt N = 1 := div_self hNpos.ne'
    have hsplit_int : ∫ t in (0 : ℝ)..1, g t =
        ∑ k ∈ Finset.range N, ∫ t in pt k..pt (k + 1), g t := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := g) (a := pt)
        (n := N) fun k hk ↦ hint (pt k) (pt (k + 1)) (hpt_mem k (Nat.le_of_lt hk))
          (hpt_mem (k + 1) hk)
      rw [hpt0, hptN] at h
      exact h.symm
    have hsplit_φ : φ 1 - φ 0 = ∑ k ∈ Finset.range N, (φ (pt (k + 1)) - φ (pt k)) := by
      rw [Finset.sum_range_sub (fun k ↦ φ (pt k)) N, hpt0, hptN]
    have hsplit_g : g 0 - g 1 = ∑ k ∈ Finset.range N, (g (pt k) - g (pt (k + 1))) := by
      rw [Finset.sum_range_sub' (fun k ↦ g (pt k)) N, hpt0, hptN]
    rw [hsplit_int, hsplit_φ, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.range N, ((∫ t in pt k..pt (k + 1), g t) - (φ (pt (k + 1)) - φ (pt k)))|
        ≤ ∑ k ∈ Finset.range N,
            |(∫ t in pt k..pt (k + 1), g t) - (φ (pt (k + 1)) - φ (pt k))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, (1 / (N : ℝ)) * (g (pt k) - g (pt (k + 1))) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hklt : k < N := Finset.mem_range.mp hk
          have hmem1 := hpt_mem k hklt.le
          have hmem2 := hpt_mem (k + 1) hklt
          have hstep : pt (k + 1) - pt k = 1 / (N : ℝ) := by
            simp only [pt, Nat.cast_add, Nat.cast_one]
            ring
          have hle : pt k ≤ pt (k + 1) := by linarith [show (0 : ℝ) < 1 / (N : ℝ) by positivity]
          have hI_lo : (1 / (N : ℝ)) * g (pt (k + 1)) ≤ ∫ t in pt k..pt (k + 1), g t := by
            have hc : (1 / (N : ℝ)) * g (pt (k + 1)) =
                ∫ _t in pt k..pt (k + 1), g (pt (k + 1)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, hstep]
            rw [hc]
            exact intervalIntegral.integral_mono_on hle intervalIntegrable_const
              (hint _ _ hmem1 hmem2) fun t ht ↦ hg ⟨hmem1.1.trans ht.1, ht.2.trans hmem2.2⟩
                hmem2 ht.2
          have hI_hi : ∫ t in pt k..pt (k + 1), g t ≤ (1 / (N : ℝ)) * g (pt k) := by
            have hc : (1 / (N : ℝ)) * g (pt k) =
                ∫ _t in pt k..pt (k + 1), g (pt k) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, hstep]
            rw [hc]
            exact intervalIntegral.integral_mono_on hle (hint _ _ hmem1 hmem2)
              intervalIntegrable_const fun t ht ↦ hg hmem1
                ⟨hmem1.1.trans ht.1, ht.2.trans hmem2.2⟩ ht.1
          obtain ⟨hφ_lo, hφ_hi⟩ := hφ (pt k) (pt (k + 1)) hmem1.1 hle hmem2.2
          rw [hstep] at hφ_lo hφ_hi
          rw [abs_le]
          exact ⟨by linarith, by linarith⟩
      _ = (g 0 - g 1) / (N : ℝ) := by
          rw [← Finset.mul_sum, ← hsplit_g, one_div, mul_comm, div_eq_mul_inv]
  have hzero : |(∫ t in (0 : ℝ)..1, g t) - (φ 1 - φ 0)| = 0 := by
    refine le_antisymm ?_ (abs_nonneg _)
    by_contra hpos
    push Not at hpos
    have hg_nn : 0 ≤ g 0 - g 1 := sub_nonneg.mpr
      (hg ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one)
    obtain ⟨N, hN⟩ := exists_nat_gt ((g 0 - g 1) / |(∫ t in (0 : ℝ)..1, g t) - (φ 1 - φ 0)|)
    have hNpos : 0 < N := by
      have : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (div_nonneg hg_nn hpos.le) hN
      exact Nat.cast_pos.mp this
    have h1 := hbound N hNpos
    have h2 : (g 0 - g 1) / (N : ℝ) < |(∫ t in (0 : ℝ)..1, g t) - (φ 1 - φ 0)| := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
      rwa [div_lt_iff₀ hpos, mul_comm] at hN
    linarith
  linarith [abs_eq_zero.mp hzero]

/-- On a convex subset `U ⊆ D` where `f` only takes values in `B = {a | z₀ ∈ closure {x ∈ D |
f x = a}}`, `segInt v f p q` equals `Φ q - Φ p` for the piecewise-linear concave potential
`Φ x = min_{b ∈ B} dot (v b) (x - z₀)`. -/
private theorem segInt_eq_potential_sub {D : Set (Job → ℝ)} (hD : Convex ℝ D)
    {v : A → Job → ℝ} {f : (Job → ℝ) → A}
    (hf : ∀ x ∈ D, ∀ y ∈ D, dot (v (f x) - v (f y)) (x - y) ≤ 0)
    {z₀ : Job → ℝ} {B : Finset A} (hBne : B.Nonempty)
    (hB : ∀ a ∈ B, z₀ ∈ closure {x ∈ D | f x = a})
    {p q : Job → ℝ} (hp : p ∈ D) (hq : q ∈ D)
    (hsegB : ∀ t ∈ Set.Icc (0 : ℝ) 1, f (segLine p q t) ∈ B) :
    segInt v f p q =
      B.inf' hBne (fun b ↦ dot (v b) (q - z₀)) - B.inf' hBne (fun b ↦ dot (v b) (p - z₀)) := by
  let Φ : (Job → ℝ) → ℝ := fun x ↦ B.inf' hBne fun b ↦ dot (v b) (x - z₀)
  have hΦ_eq : ∀ x ∈ D, f x ∈ B → Φ x = dot (v (f x)) (x - z₀) := by
    intro x hx hfx
    refine le_antisymm (Finset.inf'_le (fun b ↦ dot (v b) (x - z₀)) hfx)
      (Finset.le_inf' hBne _ fun b hb ↦ ?_)
    obtain ⟨y, hy_mem, hy_lim⟩ := mem_closure_iff_seq_limit.mp (hB b hb)
    have hle_seq : ∀ n : ℕ, dot (v b - v (f x)) (y n) ≤ dot (v b - v (f x)) x := fun n ↦ by
      have hw := hf x hx (y n) (hy_mem n).1
      rw [(hy_mem n).2, dot_sub_right] at hw
      have hneg : dot (v (f x) - v b) x - dot (v (f x) - v b) (y n) =
          -(dot (v b - v (f x)) x - dot (v b - v (f x)) (y n)) := by
        simp only [dot_sub_left]; ring
      linarith
    have hlim : Tendsto (fun n ↦ dot (v b - v (f x)) (y n)) atTop
        (𝓝 (dot (v b - v (f x)) z₀)) :=
      ((continuous_dot (v b - v (f x))).tendsto z₀).comp hy_lim
    have hle_lim : dot (v b - v (f x)) z₀ ≤ dot (v b - v (f x)) x :=
      le_of_tendsto hlim (Eventually.of_forall hle_seq)
    simp only [dot_sub_left, dot_sub_right] at hle_lim ⊢
    linarith
  have hΦ_le : ∀ x b, b ∈ B → Φ x ≤ dot (v b) (x - z₀) := fun x b hb ↦
    Finset.inf'_le (fun b' ↦ dot (v b') (x - z₀)) hb
  have hsand : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 →
      (t - s) * segVal v f p q t ≤ Φ (segLine p q t) - Φ (segLine p q s) ∧
        Φ (segLine p q t) - Φ (segLine p q s) ≤ (t - s) * segVal v f p q s := by
    intro s t hs0 hst ht1
    have hsm : segLine p q s ∈ D := segLine_mem hD hp hq hs0 (hst.trans ht1)
    have htm : segLine p q t ∈ D := segLine_mem hD hp hq (hs0.trans hst) ht1
    have hfs : f (segLine p q s) ∈ B := hsegB s ⟨hs0, hst.trans ht1⟩
    have hft : f (segLine p q t) ∈ B := hsegB t ⟨hs0.trans hst, ht1⟩
    have h1 : Φ (segLine p q t) ≤ dot (v (f (segLine p q s))) (segLine p q t - z₀) :=
      hΦ_le _ _ hfs
    have h2 : Φ (segLine p q s) ≤ dot (v (f (segLine p q t))) (segLine p q s - z₀) :=
      hΦ_le _ _ hft
    have heqs : Φ (segLine p q s) = dot (v (f (segLine p q s))) (segLine p q s - z₀) :=
      hΦ_eq _ hsm hfs
    have heqt : Φ (segLine p q t) = dot (v (f (segLine p q t))) (segLine p q t - z₀) :=
      hΦ_eq _ htm hft
    have hid : ∀ a : A, dot (v a) (segLine p q t - z₀) - dot (v a) (segLine p q s - z₀) =
        (t - s) * dot (v a) (q - p) := fun a ↦ by
      rw [← dot_sub_right, sub_sub_sub_cancel_right, segLine_sub, dot_smul_right]
    constructor
    · have := hid (f (segLine p q t))
      unfold segVal; linarith
    · have := hid (f (segLine p q s))
      unfold segVal; linarith
  have hres := intervalIntegral_eq_sub_of_antitone_sandwich (segVal_antitoneOn hD hf hp hq) hsand
  simpa only [segInt, segLine_zero, segLine_one] using hres

/-- **Goursat-style vanishing of triangle circulations**: for any finite outcome set `A` and
weakly monotone rule `f` on a convex domain `D ⊆ Job → ℝ`, every triangle `(p, q, r)` in `D` has
`triCirc v f p q r ≤ 0`. -/
private theorem triCirc_nonpos [Finite A] {D : Set (Job → ℝ)} (hD : Convex ℝ D)
    {v : A → Job → ℝ} {f : (Job → ℝ) → A}
    (hf : ∀ x ∈ D, ∀ y ∈ D, dot (v (f x) - v (f y)) (x - y) ≤ 0)
    {p₀ q₀ r₀ : Job → ℝ} (hp₀ : p₀ ∈ D) (hq₀ : q₀ ∈ D) (hr₀ : r₀ ∈ D) :
    triCirc v f p₀ q₀ r₀ ≤ 0 := by
  classical
  have := Fintype.ofFinite A
  by_contra hpos
  push Not at hpos
  let Tri := {T : (Job → ℝ) × (Job → ℝ) × (Job → ℝ) // T.1 ∈ D ∧ T.2.1 ∈ D ∧ T.2.2 ∈ D}
  let nextTri : Tri → Tri := fun ⟨⟨p, q, r⟩, hp, hq, hr⟩ ↦
    let t1 : Tri := ⟨(p, midPt p q, midPt r p), hp, midPt_mem hD hp hq, midPt_mem hD hr hp⟩
    let t2 : Tri := ⟨(midPt p q, q, midPt q r), midPt_mem hD hp hq, hq, midPt_mem hD hq hr⟩
    let t3 : Tri := ⟨(midPt r p, midPt q r, r), midPt_mem hD hr hp, midPt_mem hD hq hr, hr⟩
    let t4 : Tri := ⟨(midPt q r, midPt r p, midPt p q),
      midPt_mem hD hq hr, midPt_mem hD hr hp, midPt_mem hD hp hq⟩
    let c (t : Tri) := triCirc v f t.1.1 t.1.2.1 t.1.2.2
    if c t2 ≤ c t1 ∧ c t3 ≤ c t1 ∧ c t4 ≤ c t1 then t1
    else if c t3 ≤ c t2 ∧ c t4 ≤ c t2 then t2
    else if c t4 ≤ c t3 then t3
    else t4
  let seq : ℕ → Tri := fun n ↦ nextTri^[n] ⟨(p₀, q₀, r₀), hp₀, hq₀, hr₀⟩
  let P (n : ℕ) := (seq n).1.1
  let Q (n : ℕ) := (seq n).1.2.1
  let R (n : ℕ) := (seq n).1.2.2
  have hstep_circ : ∀ n : ℕ,
      triCirc v f (P n) (Q n) (R n) ≤ 4 * triCirc v f (P (n + 1)) (Q (n + 1)) (R (n + 1)) := by
    intro n
    have hnext : seq (n + 1) = nextTri (seq n) := Function.iterate_succ_apply' nextTri n _
    change triCirc v f (seq n).1.1 (seq n).1.2.1 (seq n).1.2.2 ≤
      4 * triCirc v f (seq (n + 1)).1.1 (seq (n + 1)).1.2.1 (seq (n + 1)).1.2.2
    rw [hnext]
    rcases seq n with ⟨⟨p, q, r⟩, hp, hq, hr⟩
    have hsub := triCirc_subdivide hD hf hp hq hr
    dsimp only at hsub ⊢
    dsimp only [nextTri]
    split_ifs with h1 h2 h3
    · linarith
    · rcases not_and_or.mp h1 with h12 | h134
      · linarith [not_le.mp h12]
      · rcases not_and_or.mp h134 with h13 | h14
        · linarith [not_le.mp h13, h2.1]
        · linarith [not_le.mp h14, h2.2]
    · rcases not_and_or.mp h2 with h23 | h24
      · have h23' : triCirc v f (midPt p q) q (midPt q r) <
            triCirc v f (midPt r p) (midPt q r) r := not_le.mp h23
        rcases not_and_or.mp h1 with h12 | h134
        · linarith [not_le.mp h12]
        · rcases not_and_or.mp h134 with h13 | h14
          · linarith [not_le.mp h13]
          · linarith [not_le.mp h14]
      · have h24' : triCirc v f (midPt p q) q (midPt q r) <
            triCirc v f (midPt q r) (midPt r p) (midPt p q) := not_le.mp h24
        rcases not_and_or.mp h1 with h12 | h134
        · linarith [not_le.mp h12]
        · rcases not_and_or.mp h134 with h13 | h14
          · linarith [not_le.mp h13]
          · linarith [not_le.mp h14]
    · have h34' : triCirc v f (midPt r p) (midPt q r) r <
          triCirc v f (midPt q r) (midPt r p) (midPt p q) := not_le.mp h3
      rcases not_and_or.mp h2 with h23 | h24
      · have h23' := not_le.mp h23
        rcases not_and_or.mp h1 with h12 | h134
        · linarith [not_le.mp h12]
        · rcases not_and_or.mp h134 with h13 | h14
          · linarith [not_le.mp h13]
          · linarith [not_le.mp h14]
      · have h24' := not_le.mp h24
        rcases not_and_or.mp h1 with h12 | h134
        · linarith [not_le.mp h12]
        · rcases not_and_or.mp h134 with h13 | h14
          · linarith [not_le.mp h13]
          · linarith [not_le.mp h14]
  have hcirc_pos : ∀ n : ℕ, 0 < triCirc v f (P n) (Q n) (R n) := by
    intro n
    induction n with
    | zero => simpa [P, Q, R, seq] using hpos
    | succ n ih => linarith [hstep_circ n]
  have hstep_diam : ∀ n : ℕ,
      triDiam (P (n + 1)) (Q (n + 1)) (R (n + 1)) = (1 / 2 : ℝ) * triDiam (P n) (Q n) (R n) := by
    intro n
    have hnext : seq (n + 1) = nextTri (seq n) := Function.iterate_succ_apply' nextTri n _
    change triDiam (seq (n + 1)).1.1 (seq (n + 1)).1.2.1 (seq (n + 1)).1.2.2 =
      (1 / 2 : ℝ) * triDiam (seq n).1.1 (seq n).1.2.1 (seq n).1.2.2
    rw [hnext]
    rcases seq n with ⟨⟨p, q, r⟩, hp, hq, hr⟩
    dsimp only [nextTri]
    split_ifs
    · exact triDiam_sub1 p q r
    · exact triDiam_sub2 p q r
    · exact triDiam_sub3 p q r
    · exact triDiam_sub4 p q r
  have hdiam_eq : ∀ n : ℕ,
      triDiam (P n) (Q n) (R n) = triDiam p₀ q₀ r₀ * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [P, Q, R, seq]
    | succ n ih => rw [hstep_diam n, ih, pow_succ]; ring
  have hstep_dist : ∀ n : ℕ, dist (P n) (P (n + 1)) ≤ triDiam (P n) (Q n) (R n) := by
    intro n
    have hnext : seq (n + 1) = nextTri (seq n) := Function.iterate_succ_apply' nextTri n _
    change dist (seq n).1.1 (seq (n + 1)).1.1 ≤ triDiam (seq n).1.1 (seq n).1.2.1 (seq n).1.2.2
    rw [hnext]
    rcases seq n with ⟨⟨p, q, r⟩, hp, hq, hr⟩
    have hD_nn := triDiam_nonneg p q r
    have hpq : dist p q ≤ triDiam p q r := le_max_left _ _
    have hrp : dist r p ≤ triDiam p q r := (le_max_right _ _).trans (le_max_right _ _)
    dsimp only [nextTri]
    split_ifs
    · simp [hD_nn]
    · rw [dist_midPt_left]; linarith
    · rw [dist_comm, dist_midPt_right]; linarith
    · have hmid : p - midPt q r = (1 / 2 : ℝ) • ((p - q) + (p - r)) := by
        funext j; simp only [midPt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [dist_eq_norm, hmid, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hle := norm_add_le (p - q) (p - r)
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm p r] at hle
      linarith
  have hCauchy : CauchySeq P :=
    cauchySeq_of_le_geometric (1 / 2) (triDiam p₀ q₀ r₀) (by norm_num) fun n ↦ by
      rw [← hdiam_eq n]
      exact hstep_dist n
  obtain ⟨z₀, hz₀⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hdiam_lim : Tendsto (fun n ↦ triDiam (P n) (Q n) (R n)) atTop (𝓝 0) := by
    simp_rw [hdiam_eq]
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [mul_zero] using hpow.const_mul (triDiam p₀ q₀ r₀)
  have hQ_lim : Tendsto Q atTop (𝓝 z₀) := by
    rw [Metric.tendsto_atTop] at hz₀ ⊢
    rw [Metric.tendsto_atTop] at hdiam_lim
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hz₀ (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hdiam_lim (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have h1 := hN₁ n (le_of_max_le_left hn)
    have h2 := hN₂ n (le_of_max_le_right hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (triDiam_nonneg _ _ _)] at h2
    have hqp : dist (Q n) (P n) ≤ triDiam (P n) (Q n) (R n) := by
      rw [dist_comm]; exact le_max_left _ _
    linarith [dist_triangle (Q n) (P n) z₀]
  have hR_lim : Tendsto R atTop (𝓝 z₀) := by
    rw [Metric.tendsto_atTop] at hz₀ ⊢
    rw [Metric.tendsto_atTop] at hdiam_lim
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hz₀ (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hdiam_lim (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have h1 := hN₁ n (le_of_max_le_left hn)
    have h2 := hN₂ n (le_of_max_le_right hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (triDiam_nonneg _ _ _)] at h2
    have hrp : dist (R n) (P n) ≤ triDiam (P n) (Q n) (R n) :=
      (le_max_right _ _).trans (le_max_right _ _)
    linarith [dist_triangle (R n) (P n) z₀]
  let B : Finset A := Finset.univ.filter fun a ↦ z₀ ∈ closure {x ∈ D | f x = a}
  let outB : Finset A := Finset.univ.filter fun a ↦ z₀ ∉ closure {x ∈ D | f x = a}
  have hex_rad : ∀ a ∈ outB, ∃ r > 0, Metric.ball z₀ r ∩ {x ∈ D | f x = a} = ∅ := by
    intro a ha
    have hnot : z₀ ∉ closure {x ∈ D | f x = a} := (Finset.mem_filter.mp ha).2
    have hopen : IsOpen (closure {x ∈ D | f x = a})ᶜ := isClosed_closure.isOpen_compl
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z₀ hnot
    refine ⟨r, hr, Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx1, hx2⟩ ↦ ?_⟩
    exact hball hx1 (subset_closure hx2)
  choose rad hrad_pos hrad_disj using hex_rad
  let ε : ℝ :=
    if h : outB.Nonempty then outB.inf' h fun a ↦ if ha : a ∈ outB then rad a ha else 1 else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    split_ifs with h
    · rw [Finset.lt_inf'_iff]
      intro a ha
      rw [dite_eq_left ha]
      exact hrad_pos a ha
    · exact zero_lt_one
  have hball_memB : ∀ x ∈ D, x ∈ Metric.ball z₀ ε → f x ∈ B := by
    intro x hxD hxBall
    by_contra hnotB
    have hout : f x ∈ outB := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun hcl ↦ hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩)⟩
    have hne : outB.Nonempty := ⟨f x, hout⟩
    have hε_le : ε ≤ rad (f x) hout := by
      dsimp only [ε]
      rw [dite_eq_left hne]
      have := Finset.inf'_le (f := fun a ↦ if ha : a ∈ outB then rad a ha else 1) hout
      simpa only [dite_eq_left hout] using this
    have hx_in : x ∈ Metric.ball z₀ (rad (f x) hout) ∩ {y ∈ D | f y = f x} :=
      ⟨Metric.ball_subset_ball hε_le hxBall, hxD, rfl⟩
    rw [hrad_disj (f x) hout] at hx_in
    exact hx_in
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hz₀ ε hε_pos
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hQ_lim ε hε_pos
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hR_lim ε hε_pos
  let N := max N₁ (max N₂ N₃)
  have hPN : P N ∈ Metric.ball z₀ ε := by
    rw [Metric.mem_ball]; exact hN₁ N (le_of_max_le_left le_rfl)
  have hQN : Q N ∈ Metric.ball z₀ ε := by
    rw [Metric.mem_ball]; exact hN₂ N (le_of_max_le_left (le_of_max_le_right le_rfl))
  have hRN : R N ∈ Metric.ball z₀ ε := by
    rw [Metric.mem_ball]; exact hN₃ N (le_of_max_le_right (le_of_max_le_right le_rfl))
  have hPD : P N ∈ D := (seq N).2.1
  have hQD : Q N ∈ D := (seq N).2.2.1
  have hRD : R N ∈ D := (seq N).2.2.2
  have hBne : B.Nonempty := ⟨f (P N), hball_memB (P N) hPD hPN⟩
  have hB_cl : ∀ a ∈ B, z₀ ∈ closure {x ∈ D | f x = a} := fun a ha ↦ (Finset.mem_filter.mp ha).2
  have hseg_in : ∀ {x y : Job → ℝ}, x ∈ D → y ∈ D →
      x ∈ Metric.ball z₀ ε → y ∈ Metric.ball z₀ ε →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, f (segLine x y t) ∈ B :=
    fun hxD hyD hxB hyB t ht ↦
      hball_memB _ (segLine_mem hD hxD hyD ht.1 ht.2)
        (segLine_mem (convex_ball z₀ ε) hxB hyB ht.1 ht.2)
  have h1 := segInt_eq_potential_sub hD hf hBne hB_cl hPD hQD (hseg_in hPD hQD hPN hQN)
  have h2 := segInt_eq_potential_sub hD hf hBne hB_cl hQD hRD (hseg_in hQD hRD hQN hRN)
  have h3 := segInt_eq_potential_sub hD hf hBne hB_cl hRD hPD (hseg_in hRD hPD hRN hPN)
  have hcirc0 : triCirc v f (P N) (Q N) (R N) = 0 := by
    unfold triCirc; linarith
  linarith [hcirc_pos N]

private theorem triCirc_eq_zero [Finite A] {D : Set (Job → ℝ)} (hD : Convex ℝ D)
    {v : A → Job → ℝ} {f : (Job → ℝ) → A}
    (hf : ∀ x ∈ D, ∀ y ∈ D, dot (v (f x) - v (f y)) (x - y) ≤ 0)
    {p q r : Job → ℝ} (hp : p ∈ D) (hq : q ∈ D) (hr : r ∈ D) :
    triCirc v f p q r = 0 := by
  have h1 := triCirc_nonpos hD hf hp hq hr
  have h2 := triCirc_nonpos hD hf hp hr hq
  have hneg : triCirc v f p r q = -triCirc v f p q r := by
    unfold triCirc
    rw [segInt_swap v f p r, segInt_swap v f r q, segInt_swap v f q p]
    ring
  linarith

private theorem sum_segInt_cycle_eq_zero [Finite A] {D : Set (Job → ℝ)} (hD : Convex ℝ D)
    {v : A → Job → ℝ} {f : (Job → ℝ) → A}
    (hf : ∀ x ∈ D, ∀ y ∈ D, dot (v (f x) - v (f y)) (x - y) ≤ 0) :
    ∀ (k : ℕ) (x : Fin (k + 1) → Job → ℝ), (∀ t, x t ∈ D) →
      ∑ t : Fin (k + 1), segInt v f (x t) (x (t + 1)) = 0 := by
  intro k
  induction k with
  | zero =>
    intro x _
    simp [segInt_self]
  | succ k ih =>
    intro x hx
    let x' : Fin (k + 1) → Job → ℝ := fun t ↦ x t.castSucc
    have hih := ih x' fun t ↦ hx t.castSucc
    have htri := triCirc_eq_zero hD hf (hx 0) (hx (Fin.last k).castSucc) (hx (Fin.last (k + 1)))
    have hsplit : ∑ t : Fin (k + 2), segInt v f (x t) (x (t + 1)) =
        (∑ t : Fin (k + 1), segInt v f (x' t) (x' (t + 1))) +
          triCirc v f (x 0) (x (Fin.last k).castSucc) (x (Fin.last (k + 1))) := by
      conv_lhs =>
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      conv_rhs =>
        rw [Fin.sum_univ_castSucc]
      simp only [Fin.last_add_one]
      have hcast_succ : ∀ t : Fin k,
          x' t.castSucc = x t.castSucc.castSucc ∧
            x' (t.castSucc + 1) = x (t.castSucc.castSucc + 1) := fun t ↦ by
        refine ⟨rfl, ?_⟩
        have h1 : t.castSucc + 1 = t.succ := Fin.coeSucc_eq_succ
        have h2 : t.castSucc.castSucc + 1 = t.succ.castSucc := by
          ext; simp [Fin.val_castSucc, Fin.val_succ]
        rw [h1, h2]
      have hsum_eq : ∑ t : Fin k, segInt v f (x t.castSucc.castSucc) (x (t.castSucc.castSucc + 1)) =
          ∑ t : Fin k, segInt v f (x' t.castSucc) (x' (t.castSucc + 1)) :=
        Finset.sum_congr rfl fun t _ ↦ by rw [(hcast_succ t).1, (hcast_succ t).2]
      have hlast_k : (Fin.last k).castSucc + 1 = Fin.last (k + 1) := by
        ext; simp
      have h0_eq : x' 0 = x 0 := rfl
      have hlast_eq : x' (Fin.last k) = x (Fin.last k).castSucc := rfl
      rw [hsum_eq, hlast_k, h0_eq, hlast_eq]
      unfold triCirc
      have hsw := segInt_swap v f (x 0) (x (Fin.last k).castSucc)
      linarith
    rw [hsplit, hih, htri, add_zero]

/-- **Saks–Yu cycle-monotonicity theorem** for finite outcome sets on convex domains in `Job → ℝ`:
every weakly monotone map `f : (Job → ℝ) → A` on a convex set `D` satisfies cyclic monotonicity
for every finite cycle in `D`. -/
private theorem saksYu_cycle_nonneg [Finite A] {D : Set (Job → ℝ)} (hD : Convex ℝ D)
    {v : A → Job → ℝ} {f : (Job → ℝ) → A}
    (hf : ∀ x ∈ D, ∀ y ∈ D, dot (v (f x) - v (f y)) (x - y) ≤ 0)
    (k : ℕ) (x : Fin (k + 1) → Job → ℝ) (hx : ∀ t, x t ∈ D) :
    0 ≤ ∑ t : Fin (k + 1), dot (v (f (x (t + 1))) - v (f (x t))) (x t) := by
  have hcyc := sum_segInt_cycle_eq_zero hD hf k x hx
  have hle : ∑ t : Fin (k + 1), dot (v (f (x (t + 1)))) (x (t + 1) - x t) ≤
      ∑ t : Fin (k + 1), segInt v f (x t) (x (t + 1)) :=
    Finset.sum_le_sum fun t _ ↦ dot_le_segInt hD hf (hx t) (hx (t + 1))
  rw [hcyc] at hle
  have hshift : ∑ t : Fin (k + 1), dot (v (f (x (t + 1)))) (x (t + 1)) =
      ∑ t : Fin (k + 1), dot (v (f (x t))) (x t) := by
    conv_lhs => simp only [Fin.sum_univ_castSucc, Fin.last_add_one, Fin.coeSucc_eq_succ]
    rw [add_comm]
    exact (Fin.sum_univ_succ fun t ↦ dot (v (f (x t))) (x t)).symm
  have hrew : ∑ t : Fin (k + 1), dot (v (f (x (t + 1)))) (x (t + 1) - x t) =
      -∑ t : Fin (k + 1), dot (v (f (x (t + 1))) - v (f (x t))) (x t) := by
    simp only [dot_sub_right, dot_sub_left, Finset.sum_sub_distrib, hshift]
    ring
  linarith

end SaksYu

/-! ### Lemma 1 (`lem:monotonicity`): Monotonicity characterizes strategyproof scheduling -/

section MonotonicityCharacterization

variable {Machine Job : Type*} [Fintype Job] [DecidableEq Machine]

private def setInd [DecidableEq Job] (S : Finset Job) (j : Job) : ℝ :=
  if j ∈ S then 1 else 0

private theorem dot_setInd_eq [DecidableEq Job] (S : Finset Job) (r : Job → ℝ) :
    dot (setInd S) r = ∑ j ∈ S, r j := by
  simp only [dot, setInd, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  congr 1
  ext j
  simp

private theorem dot_assignedJobs_eq [DecidableEq Job] (i : Machine) (σ : Job → Machine)
    (r : Job → ℝ) :
    dot (setInd (assignedJobs σ i)) r = rowLoad i r σ := by
  rw [dot_setInd_eq]
  rfl

/-- **Lemma 1 (`lem:monotonicity`, `main.tex:253-255`, [NR01], [SY05]) on convex domains**:
an unrelated-machine allocation rule `x` admits a payment rule `ρ` making `(x, ρ)` DSIC on
convex row domains `D : Machine → Set (Job → ℝ)` if and only if `x` satisfies the Monotonicity
Property on `D`. -/
theorem isImplementableOn_iff_isMonotoneOn {x : AllocRule Machine Job}
    {D : Machine → Set (Job → ℝ)} (hD : ∀ i, Convex ℝ (D i)) :
    IsImplementableOn x D ↔ IsMonotoneOn x D := by
  classical
  constructor
  · rintro ⟨ρ, hdsic⟩ i p r r' hp hr hr'
    rw [sum_allocInd_sub_mul_eq_rowLoad]
    have hmem : ∀ k, Function.update p i r k ∈ D k := fun k ↦ by
      rcases eq_or_ne k i with rfl | hki
      · simpa using hr
      · simpa [Function.update_of_ne hki] using hp k hki
    have hw := hdsic.rowLoad_sub_le (i := i) (b := Function.update p i r) (r := r) (r' := r')
      hmem hr hr'
    simp only [Function.update_idem] at hw
    linarith
  · intro hmono
    have hex_price : ∀ (i : Machine) (p : Machine → Job → ℝ), (∀ k, k ≠ i → p k ∈ D k) →
        ∃ price : Finset Job → ℝ, ∀ r ∈ D i, ∀ r' ∈ D i,
          -rowLoad i r (x (Function.update p i r')) -
              price (assignedJobs (x (Function.update p i r')) i) ≤
            -rowLoad i r (x (Function.update p i r)) -
              price (assignedJobs (x (Function.update p i r)) i) := by
      intro i p hp
      let V : Unit → Set (Finset Job → ℝ) := fun _ ↦ jobSetCostVal '' D i
      let f_row : (Job → ℝ) → Finset Job := fun r ↦ assignedJobs (x (Function.update p i r)) i
      let g : (Unit → Finset Job → ℝ) → Finset Job := fun B ↦
        if h : ∃ r ∈ D i, jobSetCostVal r = B () then f_row h.choose else ∅
      have hg_apply : ∀ r ∈ D i, g (fun _ ↦ jobSetCostVal r) = f_row r := by
        intro r hr
        have hex : ∃ r' ∈ D i, jobSetCostVal r' = jobSetCostVal r := ⟨r, hr, rfl⟩
        dsimp only [g]
        rw [dite_eq_left hex]
        have heq : hex.choose = r := jobSetCostVal_injective hex.choose_spec.2
        rw [heq]
      have hf_wmon : ∀ r ∈ D i, ∀ r' ∈ D i,
          dot (setInd (f_row r) - setInd (f_row r')) (r - r') ≤ 0 := by
        intro r hr r' hr'
        have hm := hmono i p r r' hp hr hr'
        rw [sum_allocInd_sub_mul_eq_rowLoad] at hm
        rw [dot_sub_left, dot_sub_right, dot_sub_right,
          dot_assignedJobs_eq, dot_assignedJobs_eq, dot_assignedJobs_eq, dot_assignedJobs_eq]
        linarith
      have hcyc : Cslib.GameTheory.Mechanism.IsCyclicallyMonotoneOn g V := by
        intro u B _ k val hval
        have hex_r : ∀ t : Fin (k + 1), ∃ r ∈ D i, jobSetCostVal r = val t := fun t ↦ hval t
        choose r hrD hrEq using hex_r
        have hsy := saksYu_cycle_nonneg (hD i) hf_wmon k r hrD
        have hterm : ∀ t : Fin (k + 1),
            val t (g (Function.update B u (val t))) -
              val t (g (Function.update B u (val (t + 1)))) =
            dot (setInd (f_row (r (t + 1))) - setInd (f_row (r t))) (r t) := by
          intro t
          have hupd1 : Function.update B u (val t) = fun _ ↦ jobSetCostVal (r t) := by
            funext u'; cases u'; cases u; simp [hrEq t]
          have hupd2 : Function.update B u (val (t + 1)) = fun _ ↦ jobSetCostVal (r (t + 1)) := by
            funext u'; cases u'; cases u; simp [hrEq (t + 1)]
          rw [hupd1, hupd2, hg_apply (r t) (hrD t), hg_apply (r (t + 1)) (hrD (t + 1)),
            ← hrEq t, jobSetCostVal, jobSetCostVal, dot_sub_left,
            dot_setInd_eq, dot_setInd_eq]
          ring
        simp_rw [hterm]
        exact hsy
      have himpl :=
        Cslib.GameTheory.Mechanism.isImplementableOn_iff_isCyclicallyMonotoneOn.mpr hcyc
      have hprices := Cslib.GameTheory.Mechanism.isImplementableOn_iff_exists_prices.mp himpl
      obtain ⟨price, hprice⟩ := hprices () (fun _ _ ↦ 0)
        (fun j hj ↦ absurd (Subsingleton.elim j ()) hj)
      refine ⟨price, fun r hr r' hr' ↦ ?_⟩
      have h1 := hprice (jobSetCostVal r) ⟨r, hr, rfl⟩ (f_row r')
        ⟨jobSetCostVal r', ⟨r', hr', rfl⟩, by
          dsimp only
          have hupd : Function.update (fun (_ : Unit) (_ : Finset Job) ↦ (0 : ℝ)) ()
              (jobSetCostVal r') = fun _ ↦ jobSetCostVal r' := by
            funext u; cases u; simp
          rw [hupd, hg_apply r' hr']⟩
      have hupd : Function.update (fun (_ : Unit) (_ : Finset Job) ↦ (0 : ℝ)) ()
          (jobSetCostVal r) = fun _ ↦ jobSetCostVal r := by
        funext u; cases u; simp
      rw [hupd, hg_apply r hr] at h1
      simpa only [jobSetCostVal, f_row, rowLoad_eq_sum_assignedJobs] using h1
    let priceOf (i : Machine) (p : Machine → Job → ℝ) : Finset Job → ℝ :=
      if hp : ∀ k, k ≠ i → p k ∈ D k then (hex_price i p hp).choose else 0
    let ρ : (Machine → Job → ℝ) → Machine → ℝ := fun p i ↦
      -priceOf i (Function.update p i 0) (assignedJobs (x p) i)
    refine ⟨ρ, fun i p r hp hr ↦ ?_⟩
    have hp0 : ∀ k, k ≠ i → (Function.update p i 0) k ∈ D k := fun k hki ↦ by
      rw [Function.update_of_ne hki]
      exact hp k
    have hspec := (hex_price i (Function.update p i 0) hp0).choose_spec r hr (p i) (hp i)
    simp only [Function.update_idem, Function.update_eq_self] at hspec
    have hpay1 : ρ p i = -(hex_price i (Function.update p i 0) hp0).choose
        (assignedJobs (x p) i) := by
      simp only [ρ, priceOf, dite_eq_left hp0]
    have hpay2 : ρ (Function.update p i r) i = -(hex_price i (Function.update p i 0) hp0).choose
        (assignedJobs (x (Function.update p i r)) i) := by
      dsimp only [ρ]
      rw [Function.update_idem]
      simp only [priceOf, dite_eq_left hp0]
    simp only [Mechanism.utility, hpay1, hpay2]
    linarith

/-- **Lemma 1 (`lem:monotonicity`, `main.tex:253-255`, [NR01], [SY05])**:
an unrelated-machine scheduling allocation rule `x` admits a payment rule `ρ` making `(x, ρ)`
strategyproof across all real processing-time profiles if and only if `x` satisfies the
Monotonicity Property. -/
theorem isImplementable_iff_isMonotone {x : AllocRule Machine Job} :
    IsImplementable x ↔ IsMonotone x := by
  rw [← isImplementableOn_univ_iff, ← isMonotoneOn_univ_iff]
  exact isImplementableOn_iff_isMonotoneOn fun _ ↦ convex_univ

/-- **Lemma 1 (`lem:monotonicity`) on strictly positive processing times**. -/
theorem isImplementableOn_pos_iff_isMonotoneOn_pos {x : AllocRule Machine Job} :
    IsImplementableOn x (fun _ ↦ posRowDomain Job) ↔
      IsMonotoneOn x (fun _ ↦ posRowDomain Job) :=
  isImplementableOn_iff_isMonotoneOn fun _ ↦ convex_posRowDomain

/-- **Lemma 1 (`lem:monotonicity`) on nonnegative processing times**. -/
theorem isImplementableOn_nonneg_iff_isMonotoneOn_nonneg {x : AllocRule Machine Job} :
    IsImplementableOn x (fun _ ↦ nonnegRowDomain Job) ↔
      IsMonotoneOn x (fun _ ↦ nonnegRowDomain Job) :=
  isImplementableOn_iff_isMonotoneOn fun _ ↦ convex_nonnegRowDomain

end MonotonicityCharacterization

end Papers.arxiv_2209_04058
