/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Behr, Georg Dolzmann, Klaus Hackl,
   Ghina Jezdan, "Analytical and numerical relaxation results for models in soil mechanics",
   arXiv:2212.11783 (arXiv:2212.11783v1), https://arxiv.org/abs/2212.11783, DOI:
   https://doi.org/10.1007/s00161-023-01225-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11783.RelaxationCandidate

import Papers.arxiv_2212_11783.ConvexAnalysisAppendix

/-!
# Characterization of the Relaxed Energy for the One-Dimensional Model (`arXiv:2212.11783`)

Formalization of the main analytical theorem and corollary of Section 5 of Behr, Dolzmann,
Hackl, and Jezdan, *Analytical and numerical relaxation results for models in soil mechanics*
(`arXiv:2212.11783v1`, lines 558--682):

1. **Global convexity of the candidate energy `relaxedEnergy1D`** (Section 5, Theorem 1,
   Step 1): local convexity on the open interiors of `Y₁`, `Y₂`, `Y₃`, and `Y₄`, iterative gluing
   across interfaces via `isLocallyConvexOn_interior_union_closure_hasGradientAt`, passage from
   local to global convexity on the open strip `(y_min, y_max) × ℝ` via
   `convexOn_of_convex_isLocallyConvexOn`, and global convexity on `ℝ²` via
   `convexOn_univ_of_convexOn_minorant` with minorant `convexLowerBoundG b`.
2. **Upper bound `f_c ≤ f_a` via explicit two- and three-point laminates**
   (Section 5, Theorem 1, Step 2): explicit convex combinations along
   `(α_min^±(s), β_min^±(s))`, `(α_max^±(s), β_max^±(s))`, `(y_*^±, y_{* min}^±, y_{* max}^±)`,
   and `(α_∞^±(s), β_∞^±(s))` establishing
   `Convex.convexEnvelopeOf Set.univ (condensedEnergy b r 0) ≤ relaxedEnergy1D y_min y_max b` for
   every `r ∈ ℛ` (without requiring `ConditionSmallb`).
3. **Lower bound `f_a ≤ f^{(r₀)} ≤ f^{(r)}` and main relaxation characterization**
   (Section 5, Theorem 1, Step 3, Corollary 1, and Remark):
   pointwise inequality `relaxedEnergy1D y_min y_max b ≤ condensedEnergy b (rZero y_min y_max b) 0`,
   exact identification `Convex.convexEnvelopeOf Set.univ (condensedEnergy b r z_n) y =
   relaxedEnergy1D y_min y_max b (pair (y 0) (y 1 - z_n))` for every `r ∈ ℛ` under
   `ConditionSmallb y_min y_max b r`, independence of `r` (`f_c^{(r)} = f_c^{(r₀)}`), and
   the general Remark invariance `f_c^{(r)} = f_c^{(min r r₀)}` for all `r ∈ ℛ` without
   `ConditionSmallb`.

## Main declarations

* `VariationalPlasticity.convexOn_univ_relaxedEnergy1D`: global convexity of `relaxedEnergy1D`.
* `VariationalPlasticity.convexEnvelopeOf_condensedEnergy_le_relaxedEnergy1D`: upper bound
  `f_c^{(r)} ≤ f_a` via two- and three-point laminates (for any `r ∈ ℛ`).
* `VariationalPlasticity.relaxedEnergy1D_le_condensedEnergy_rZero`: lower bound `f_a ≤ f^{(r₀)}`.
* `VariationalPlasticity.convexEnvelopeOf_condensedEnergy_eq_relaxedEnergy1D`: Theorem 1 for
  `z_n = 0`.
* `VariationalPlasticity.convexEnvelopeOf_condensedEnergy_shift_eq_relaxedEnergy1D`: Theorem 1
  for arbitrary history state `z_n ∈ ℝ`.
* `VariationalPlasticity.convexEnvelopeOf_condensedEnergy_eq_rZero`: Corollary 1.
* `VariationalPlasticity.min_eq_rZero_of_conditionSmallb` and
  `VariationalPlasticity.convexEnvelopeOf_condensedEnergy_eq_min_rZero`: Remark on `min(r, r₀)`
  (holding for all `r ∈ ℛ` without `ConditionSmallb`).

## Source correspondence

Read against `Behr_ea_2022.tex` (`arXiv:2212.11783v1`, Section 5):
* Theorem 1 (lines 558--650): `convexOn_univ_relaxedEnergy1D`,
  `convexEnvelopeOf_condensedEnergy_le_relaxedEnergy1D`,
  `relaxedEnergy1D_le_condensedEnergy_rZero`,
  `convexEnvelopeOf_condensedEnergy_eq_relaxedEnergy1D`,
  `convexEnvelopeOf_condensedEnergy_shift_eq_relaxedEnergy1D`.
* Corollary 1 (lines 664--677):
  `convexEnvelopeOf_condensedEnergy_eq_rZero`.
* Remark (lines 679--681): `min_eq_rZero_of_conditionSmallb`,
  `convexEnvelopeOf_condensedEnergy_eq_min_rZero`.

## Formalization Notes

* In the Section 5 Remark (lines 679--681), `convexEnvelopeOf_condensedEnergy_eq_min_rZero`
  establishes invariance of the convex envelope under replacing `r` by `min r r₀` for every
  admissible dissipation function `r ∈ ℛ` without assuming `ConditionSmallb`.
-/

public section

namespace Papers.arxiv_2212_11783.VariationalPlasticity

open Filter Set Topology
open scoped InnerProductSpace

/-! ### 1. Step 1: Global Convexity of `relaxedEnergy1D` -/

section GlobalConvexity

private lemma convexOn_quad_linear {α β c d e : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      α * (y 0 + c * y 1 + d) ^ 2 + β * y 1 ^ 2 + e * y 0) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  let L₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0 + c * z 1 + d
  have hL₁ : L₁ (u • x + v • y) = u * L₁ x + v * L₁ y := by
    simp only [L₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc u * x 0 + v * y 0 + c * (u * x 1 + v * y 1) + d
        = u * x 0 + v * y 0 + c * (u * x 1 + v * y 1) + (u + v) * d := by rw [huv, one_mul]
      _ = u * (x 0 + c * x 1 + d) + v * (y 0 + c * y 1 + d) := by ring
  have hsq₁ : (u * L₁ x + v * L₁ y) ^ 2 ≤ u * L₁ x ^ 2 + v * L₁ y ^ 2 := by
    have hdiff : u * L₁ x ^ 2 + v * L₁ y ^ 2 - (u * L₁ x + v * L₁ y) ^ 2 =
        u * v * (L₁ x - L₁ y) ^ 2 := by
      calc u * L₁ x ^ 2 + v * L₁ y ^ 2 - (u * L₁ x + v * L₁ y) ^ 2
          = (u + v) * (u * L₁ x ^ 2 + v * L₁ y ^ 2) - (u * L₁ x + v * L₁ y) ^ 2 := by
              rw [huv, one_mul]
        _ = u * v * (L₁ x - L₁ y) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg hu hv) (sq_nonneg (L₁ x - L₁ y))]
  have hsq₂ : (u * x 1 + v * y 1) ^ 2 ≤ u * x 1 ^ 2 + v * y 1 ^ 2 := by
    have hdiff : u * x 1 ^ 2 + v * y 1 ^ 2 - (u * x 1 + v * y 1) ^ 2 =
        u * v * (x 1 - y 1) ^ 2 := by
      calc u * x 1 ^ 2 + v * y 1 ^ 2 - (u * x 1 + v * y 1) ^ 2
          = (u + v) * (u * x 1 ^ 2 + v * y 1 ^ 2) - (u * x 1 + v * y 1) ^ 2 := by
              rw [huv, one_mul]
        _ = u * v * (x 1 - y 1) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg hu hv) (sq_nonneg (x 1 - y 1))]
  have h1 : α * L₁ (u • x + v • y) ^ 2 ≤ u * (α * L₁ x ^ 2) + v * (α * L₁ y ^ 2) := by
    rw [hL₁]; nlinarith [mul_le_mul_of_nonneg_left hsq₁ hα]
  have h2 : β * (u * x 1 + v * y 1) ^ 2 ≤ u * (β * x 1 ^ 2) + v * (β * y 1 ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hsq₂ hβ]
  dsimp only [L₁] at h1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
  linarith

private lemma isLocallyConvexOn_of_eqOn_convex {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (heq : Set.EqOn f g U) :
    Convex.IsLocallyConvexOn U f := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  refine ⟨r, hr, hball, (hg.subset (Set.subset_univ _) (convex_ball x r)).congr ?_⟩
  exact fun y hy ↦ (heq (hball hy)).symm

private lemma isOpen_relaxY1 {y_min y_max b : ℝ} :
    IsOpen (relaxY1 y_min y_max b) := by
  have h0 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) := continuous_apply_fin2 0
  have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ |y 1|) :=
    continuous_abs.comp (continuous_apply_fin2 1)
  rw [relaxY1_def]
  exact isOpen_lt h1 ((continuous_rZero y_min y_max b).comp h0)

private lemma convex_relaxY1 (y_min y_max b : ℝ) :
    Convex ℝ (relaxY1 y_min y_max b) := by
  intro x hx y hy u v hu hv huv
  have hx0 := mem_relaxY1_iff.mp hx
  have hy0 := mem_relaxY1_iff.mp hy
  rw [mem_relaxY1_iff]
  rcases le_or_gt y_max y_min with hymm | hymm
  · have h0x : rZero y_min y_max b (x 0) ≤ 0 := by
      by_cases hmem : x 0 ∈ Icc y_min y_max
      · have hxeq : x 0 = y_min := le_antisymm (hmem.2.trans hymm) hmem.1
        rw [hxeq, rZero_left (hmem.1.trans hmem.2)]
      · rw [rZero_of_notMem_Icc hmem]
    linarith [abs_nonneg (x 1), hx0]
  · have hx_mem : x 0 ∈ Icc y_min y_max :=
      Ioo_subset_Icc_self (mem_relaxY1_imp_mem_Ioo hymm.le hx)
    have hy_mem : y 0 ∈ Icc y_min y_max :=
      Ioo_subset_Icc_self (mem_relaxY1_imp_mem_Ioo hymm.le hy)
    have hconc := (concaveOn_rZero y_min y_max b).2 hx_mem hy_mem hu hv huv
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hconc ⊢
    have habs : |u * x 1 + v * y 1| ≤ u * |x 1| + v * |y 1| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv])
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have hv1 : v = 1 := by linarith
      subst hv1; simp only [zero_mul, one_mul, zero_add]; exact hy0
    · rcases eq_or_lt_of_le hv with rfl | hv_pos
      · have hu1 : u = 1 := by linarith
        subst hu1; simp only [zero_mul, one_mul, add_zero]; exact hx0
      · linarith [mul_lt_mul_of_pos_left hx0 hu_pos, mul_lt_mul_of_pos_left hy0 hv_pos]

private lemma isLocallyConvexOn_relaxY1 {y_min y_max b : ℝ} (hymm : y_min ≤ y_max) :
    Convex.IsLocallyConvexOn (relaxY1 y_min y_max b) (relaxedEnergy1D y_min y_max b) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2)
  have hg : ConvexOn ℝ Set.univ g := by
    have h1 := convexOn_quad_linear (α := 1 / 2) (β := 1 / 2) (c := 0) (d := 0) (e := 0)
      (by positivity) (by positivity)
    exact h1.congr fun y _ ↦ by dsimp [g]; ring
  exact isLocallyConvexOn_of_eqOn_convex isOpen_relaxY1 hg
    fun y hy ↦ relaxedEnergy1D_eq_of_mem_relaxY1 hymm hy

private def openRelaxY2 (y_min y_max b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Ioo y_min y_max ∧ rZero y_min y_max b (y 0) < |y 1| ∧
    |y 1| < (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b}

private lemma isOpen_openRelaxY2 (y_min y_max b : ℝ) : IsOpen (openRelaxY2 y_min y_max b) := by
  have h0 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) := continuous_apply_fin2 0
  have ha : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ |y 1|) :=
    continuous_abs.comp (continuous_apply_fin2 1)
  have hr : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ rZero y_min y_max b (y 0)) :=
    (continuous_rZero y_min y_max b).comp h0
  set M := (b + 1) / √b * halfWidth y_min y_max
  exact ((isOpen_Ioo (a := y_min) (b := y_max)).preimage h0).and
    ((isOpen_lt hr ha).and (isOpen_lt ha ((continuous_const (y := M)).sub (hr.div_const b))))

private lemma isLocallyConvexOn_openRelaxY2 {y_min y_max b : ℝ} (hymm : y_min < y_max)
    (hb : 0 < b) :
    Convex.IsLocallyConvexOn (openRelaxY2 y_min y_max b) (relaxedEnergy1D y_min y_max b) := by
  intro y hy
  have hy2 : y ∈ relaxY2 y_min y_max b := mem_relaxY2_iff.mpr ⟨hy.1, hy.2.1.le, hy.2.2⟩
  have hne_mid := ne_yMid_of_mem_relaxY2 hymm.le hb hy2
  have hne_snd := ne_zero_snd_of_mem_relaxY2 hymm hb hy2
  have h0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) := continuous_apply_fin2 0
  have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) := continuous_apply_fin2 1
  rcases lt_or_gt_of_ne hne_mid with hm | hm <;> rcases lt_or_gt_of_ne hne_snd with hs | hs
  · let U := openRelaxY2 y_min y_max b ∩ {z | z 0 < yMid y_min y_max} ∩ {z | z 1 < 0}
    have hU : IsOpen U :=
      ((isOpen_openRelaxY2 y_min y_max b).inter (isOpen_lt h0 continuous_const)).inter
        (isOpen_lt h1 continuous_const)
    have hg := (convexOn_quad_linear (α := 1 / (2 * (b + 1))) (β := 0)
      (c := -√b) (d := -y_min) (e := y_min) (by positivity) le_rfl).add_const
      (-(1 / 2 : ℝ) * y_min ^ 2)
    obtain ⟨r, hr, hball, hconv⟩ := isLocallyConvexOn_of_eqOn_convex
      (f := relaxedEnergy1D y_min y_max b) hU hg (fun z hz ↦ by
        have hz2 := mem_relaxY2_iff.mpr ⟨hz.1.1.1, hz.1.1.2.1.le, hz.1.1.2.2⟩
        rw [relaxedEnergy1D_eq_quad_of_mem_relaxY2_left_neg hb hz2 hz.1.2.le hz.2.le]
        dsimp only [Pi.add_apply]; ring) y ⟨⟨hy, hm⟩, hs⟩
    exact ⟨r, hr, hball.trans (inter_subset_left.trans inter_subset_left), hconv⟩
  · let U := openRelaxY2 y_min y_max b ∩ {z | z 0 < yMid y_min y_max} ∩ {z | 0 < z 1}
    have hU : IsOpen U :=
      ((isOpen_openRelaxY2 y_min y_max b).inter (isOpen_lt h0 continuous_const)).inter
        (isOpen_lt continuous_const h1)
    have hg := (convexOn_quad_linear (α := 1 / (2 * (b + 1))) (β := 0)
      (c := √b) (d := -y_min) (e := y_min) (by positivity) le_rfl).add_const
      (-(1 / 2 : ℝ) * y_min ^ 2)
    obtain ⟨r, hr, hball, hconv⟩ := isLocallyConvexOn_of_eqOn_convex
      (f := relaxedEnergy1D y_min y_max b) hU hg (fun z hz ↦ by
        have hz2 := mem_relaxY2_iff.mpr ⟨hz.1.1.1, hz.1.1.2.1.le, hz.1.1.2.2⟩
        rw [relaxedEnergy1D_eq_quad_of_mem_relaxY2_left_pos hb hz2 hz.1.2.le hz.2.le]
        dsimp only [Pi.add_apply]; ring) y ⟨⟨hy, hm⟩, hs⟩
    exact ⟨r, hr, hball.trans (inter_subset_left.trans inter_subset_left), hconv⟩
  · let U := openRelaxY2 y_min y_max b ∩ {z | yMid y_min y_max < z 0} ∩ {z | z 1 < 0}
    have hU : IsOpen U :=
      ((isOpen_openRelaxY2 y_min y_max b).inter (isOpen_lt continuous_const h0)).inter
        (isOpen_lt h1 continuous_const)
    have hg := (convexOn_quad_linear (α := 1 / (2 * (b + 1))) (β := 0)
      (c := √b) (d := -y_max) (e := y_max) (by positivity) le_rfl).add_const
      (-(1 / 2 : ℝ) * y_max ^ 2)
    obtain ⟨r, hr, hball, hconv⟩ := isLocallyConvexOn_of_eqOn_convex
      (f := relaxedEnergy1D y_min y_max b) hU hg (fun z hz ↦ by
        have hz2 := mem_relaxY2_iff.mpr ⟨hz.1.1.1, hz.1.1.2.1.le, hz.1.1.2.2⟩
        rw [relaxedEnergy1D_eq_quad_of_mem_relaxY2_right_neg hb hz2 hz.1.2.le hz.2.le]
        dsimp only [Pi.add_apply]; ring) y ⟨⟨hy, hm⟩, hs⟩
    exact ⟨r, hr, hball.trans (inter_subset_left.trans inter_subset_left), hconv⟩
  · let U := openRelaxY2 y_min y_max b ∩ {z | yMid y_min y_max < z 0} ∩ {z | 0 < z 1}
    have hU : IsOpen U :=
      ((isOpen_openRelaxY2 y_min y_max b).inter (isOpen_lt continuous_const h0)).inter
        (isOpen_lt continuous_const h1)
    have hg := (convexOn_quad_linear (α := 1 / (2 * (b + 1))) (β := 0)
      (c := -√b) (d := -y_max) (e := y_max) (by positivity) le_rfl).add_const
      (-(1 / 2 : ℝ) * y_max ^ 2)
    obtain ⟨r, hr, hball, hconv⟩ := isLocallyConvexOn_of_eqOn_convex
      (f := relaxedEnergy1D y_min y_max b) hU hg (fun z hz ↦ by
        have hz2 := mem_relaxY2_iff.mpr ⟨hz.1.1.1, hz.1.1.2.1.le, hz.1.1.2.2⟩
        rw [relaxedEnergy1D_eq_quad_of_mem_relaxY2_right_pos hb hz2 hz.1.2.le hz.2.le]
        dsimp only [Pi.add_apply]; ring) y ⟨⟨hy, hm⟩, hs⟩
    exact ⟨r, hr, hball.trans (inter_subset_left.trans inter_subset_left), hconv⟩

private def openRelaxY3Pos (y_min y_max b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Ioo y_min y_max ∧
    (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b < y 1 ∧
    y 1 < (b + 1) / √b * halfWidth y_min y_max}

private def openRelaxY3Neg (y_min y_max b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Ioo y_min y_max ∧
    (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b < -y 1 ∧
    -y 1 < (b + 1) / √b * halfWidth y_min y_max}

private lemma isOpen_openRelaxY3Pos (y_min y_max b : ℝ) :
    IsOpen (openRelaxY3Pos y_min y_max b) := by
  have h0 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) := continuous_apply_fin2 0
  have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) := continuous_apply_fin2 1
  have hr : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ rZero y_min y_max b (y 0)) :=
    (continuous_rZero y_min y_max b).comp h0
  set M := (b + 1) / √b * halfWidth y_min y_max
  exact ((isOpen_Ioo (a := y_min) (b := y_max)).preimage h0).and
    ((isOpen_lt ((continuous_const (y := M)).sub (hr.div_const b)) h1).and
      (isOpen_lt h1 (continuous_const (y := M))))

private lemma isOpen_openRelaxY3Neg (y_min y_max b : ℝ) :
    IsOpen (openRelaxY3Neg y_min y_max b) := by
  have h0 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) := continuous_apply_fin2 0
  have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y 1) :=
    (continuous_apply_fin2 1).neg
  have hr : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ rZero y_min y_max b (y 0)) :=
    (continuous_rZero y_min y_max b).comp h0
  set M := (b + 1) / √b * halfWidth y_min y_max
  exact ((isOpen_Ioo (a := y_min) (b := y_max)).preimage h0).and
    ((isOpen_lt ((continuous_const (y := M)).sub (hr.div_const b)) h1).and
      (isOpen_lt h1 (continuous_const (y := M))))

private lemma rZero_le_sqrt_mul_halfWidth' {y_min y_max b : ℝ}
    (hymm : y_min ≤ y_max) (y₁ : ℝ) :
    rZero y_min y_max b y₁ ≤ √b * halfWidth y_min y_max := by
  by_cases hy : y₁ ∈ Icc y_min y_max
  · rw [rZero_of_mem_Icc hy]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (abs_nonneg _)) (Real.sqrt_nonneg b)
  · rw [rZero_of_notMem_Icc hy]
    exact mul_nonneg (Real.sqrt_nonneg b) (by rw [halfWidth_def]; linarith)

private lemma rZero_le_upper_sub' {y_min y_max b : ℝ} (hymm : y_min ≤ y_max) (hb : 0 < b)
    (y₁ : ℝ) :
    rZero y_min y_max b y₁ ≤
      (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b y₁ / b := by
  have hb_sqrt : 0 < √b := Real.sqrt_pos.mpr hb
  have hle := rZero_le_sqrt_mul_halfWidth' (b := b) hymm y₁
  rw [le_sub_iff_add_le, show rZero y_min y_max b y₁ + rZero y_min y_max b y₁ / b =
      (b + 1) / b * rZero y_min y_max b y₁ by field_simp [hb.ne']]
  calc (b + 1) / b * rZero y_min y_max b y₁
      ≤ (b + 1) / b * (√b * halfWidth y_min y_max) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (b + 1) / √b * halfWidth y_min y_max := by
        field_simp [hb.ne', hb_sqrt.ne']; rw [Real.sq_sqrt hb.le]

private lemma sqrt_mul_halfWidth_le_upper' {y_min y_max b : ℝ} (hymm : y_min ≤ y_max)
    (hb : 0 < b) (y₁ : ℝ) :
    √b * halfWidth y_min y_max ≤
      (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b y₁ / b := by
  have hb_sqrt : 0 < √b := Real.sqrt_pos.mpr hb
  have hle := div_le_div_of_nonneg_right (rZero_le_sqrt_mul_halfWidth' (b := b) hymm y₁) hb.le
  have heq : (b + 1) / √b * halfWidth y_min y_max - √b * halfWidth y_min y_max / b =
      √b * halfWidth y_min y_max := by
    field_simp [hb.ne', hb_sqrt.ne']; rw [Real.sq_sqrt hb.le]; ring
  linarith

private lemma convex_openRelaxY3Pos {y_min y_max b : ℝ} (hb : 0 < b) :
    Convex ℝ (openRelaxY3Pos y_min y_max b) := by
  intro x hx y hy u v hu hv huv
  refine ⟨convex_Ioo y_min y_max hx.1 hy.1 hu hv huv, ?_, ?_⟩
  · have hconc := (concaveOn_rZero y_min y_max b).2 (Ioo_subset_Icc_self hx.1)
      (Ioo_subset_Icc_self hy.1) hu hv huv
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hconc ⊢
    set M := (b + 1) / √b * halfWidth y_min y_max
    have hlin : M - (u * rZero y_min y_max b (x 0) + v * rZero y_min y_max b (y 0)) / b =
        u * (M - rZero y_min y_max b (x 0) / b) + v * (M - rZero y_min y_max b (y 0) / b) := by
      calc M - (u * rZero y_min y_max b (x 0) + v * rZero y_min y_max b (y 0)) / b
          = (u + v) * M - (u * rZero y_min y_max b (x 0) + v * rZero y_min y_max b (y 0)) / b := by
              rw [huv, one_mul]
        _ = u * (M - rZero y_min y_max b (x 0) / b) +
              v * (M - rZero y_min y_max b (y 0) / b) := by field_simp [hb.ne']; ring
    have hdiv : (u * rZero y_min y_max b (x 0) + v * rZero y_min y_max b (y 0)) / b ≤
        rZero y_min y_max b (u * x 0 + v * y 0) / b := div_le_div_of_nonneg_right hconc hb.le
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have hv1 : v = 1 := by linarith
      subst hv1; simp only [zero_mul, one_mul, zero_add] at hconc ⊢
      have hdiv' := div_le_div_of_nonneg_right hconc hb.le; linarith [hy.2.1]
    · rcases eq_or_lt_of_le hv with rfl | hv_pos
      · have hu1 : u = 1 := by linarith
        subst hu1; simp only [zero_mul, one_mul, add_zero] at hconc ⊢
        have hdiv' := div_le_div_of_nonneg_right hconc hb.le; linarith [hx.2.1]
      · nlinarith [mul_lt_mul_of_pos_left hx.2.1 hu_pos, mul_lt_mul_of_pos_left hy.2.1 hv_pos]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have hv1 : v = 1 := by linarith
      subst hv1; simp only [zero_mul, one_mul, zero_add]; exact hy.2.2
    · rcases eq_or_lt_of_le hv with rfl | hv_pos
      · have hu1 : u = 1 := by linarith
        subst hu1; simp only [zero_mul, one_mul, add_zero]; exact hx.2.2
      · set M := (b + 1) / √b * halfWidth y_min y_max
        have hM : u * M + v * M = M := by linear_combination M * huv
        nlinarith [mul_lt_mul_of_pos_left hx.2.2 hu_pos, mul_lt_mul_of_pos_left hy.2.2 hv_pos]

private lemma convex_openRelaxY3Neg {y_min y_max b : ℝ} (hb : 0 < b) :
    Convex ℝ (openRelaxY3Neg y_min y_max b) := by
  intro x hx y hy u v hu hv huv
  refine ⟨convex_Ioo y_min y_max hx.1 hy.1 hu hv huv, ?_, ?_⟩
  · have hconc := (concaveOn_rZero y_min y_max b).2 (Ioo_subset_Icc_self hx.1)
      (Ioo_subset_Icc_self hy.1) hu hv huv
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hconc ⊢
    set M := (b + 1) / √b * halfWidth y_min y_max
    have hlin : M - (u * rZero y_min y_max b (x 0) + v * rZero y_min y_max b (y 0)) / b =
        u * (M - rZero y_min y_max b (x 0) / b) + v * (M - rZero y_min y_max b (y 0) / b) := by
      calc M - (u * rZero y_min y_max b (x 0) + v * rZero y_min y_max b (y 0)) / b
          = (u + v) * M - (u * rZero y_min y_max b (x 0) + v * rZero y_min y_max b (y 0)) / b := by
              rw [huv, one_mul]
        _ = u * (M - rZero y_min y_max b (x 0) / b) +
              v * (M - rZero y_min y_max b (y 0) / b) := by field_simp [hb.ne']; ring
    have hdiv : (u * rZero y_min y_max b (x 0) + v * rZero y_min y_max b (y 0)) / b ≤
        rZero y_min y_max b (u * x 0 + v * y 0) / b := div_le_div_of_nonneg_right hconc hb.le
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have hv1 : v = 1 := by linarith
      subst hv1; simp only [zero_mul, one_mul, zero_add] at hconc ⊢
      have hdiv' := div_le_div_of_nonneg_right hconc hb.le; linarith [hy.2.1]
    · rcases eq_or_lt_of_le hv with rfl | hv_pos
      · have hu1 : u = 1 := by linarith
        subst hu1; simp only [zero_mul, one_mul, add_zero] at hconc ⊢
        have hdiv' := div_le_div_of_nonneg_right hconc hb.le; linarith [hx.2.1]
      · nlinarith [mul_lt_mul_of_pos_left hx.2.1 hu_pos, mul_lt_mul_of_pos_left hy.2.1 hv_pos]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have hv1 : v = 1 := by linarith
      subst hv1; simp only [zero_mul, one_mul, zero_add]; exact hy.2.2
    · rcases eq_or_lt_of_le hv with rfl | hv_pos
      · have hu1 : u = 1 := by linarith
        subst hu1; simp only [zero_mul, one_mul, add_zero]; exact hx.2.2
      · set M := (b + 1) / √b * halfWidth y_min y_max
        have hM : u * M + v * M = M := by linear_combination M * huv
        nlinarith [mul_lt_mul_of_pos_left hx.2.2 hu_pos, mul_lt_mul_of_pos_left hy.2.2 hv_pos]

private lemma isLocallyConvexOn_openRelaxY3Pos {y_min y_max b : ℝ} (hymm : y_min < y_max)
    (hb : 0 < b) :
    Convex.IsLocallyConvexOn (openRelaxY3Pos y_min y_max b) (relaxedEnergy1D y_min y_max b) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    yMid y_min y_max * z 0 + √b * halfWidth y_min y_max * z 1 -
      (1 / 2 : ℝ) * yMid y_min y_max ^ 2 - (b / 2) * halfWidth y_min y_max ^ 2
  have hg : ConvexOn ℝ Set.univ g := ⟨convex_univ, fun x _ y _ u v _ _ huv ↦ by
    simp only [g, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    have h1 : (u + v) * ((1 / 2 : ℝ) * yMid y_min y_max ^ 2 +
        (b / 2) * halfWidth y_min y_max ^ 2) =
        (1 / 2 : ℝ) * yMid y_min y_max ^ 2 + (b / 2) * halfWidth y_min y_max ^ 2 := by
      rw [huv, one_mul]
    linarith⟩
  exact isLocallyConvexOn_of_eqOn_convex (isOpen_openRelaxY3Pos y_min y_max b) hg fun z hz ↦ by
    have hy1_pos : 0 < z 1 :=
      (sqrt_mul_halfWidth_le_upper' hymm.le hb (z 0)).trans_lt hz.2.1 |>.trans_le'
        (mul_nonneg (Real.sqrt_nonneg b) (halfWidth_pos hymm).le)
    have hz3 : z ∈ relaxY3 y_min y_max b :=
      mem_relaxY3_iff.mpr ⟨hz.1, by rw [abs_of_pos hy1_pos]; exact hz.2.1.le,
        by rw [abs_of_pos hy1_pos]; exact hz.2.2.le⟩
    rw [relaxedEnergy1D_eq_affine_of_mem_relaxY3 hymm hb hz3, abs_of_pos hy1_pos]

private lemma isLocallyConvexOn_openRelaxY3Neg {y_min y_max b : ℝ} (hymm : y_min < y_max)
    (hb : 0 < b) :
    Convex.IsLocallyConvexOn (openRelaxY3Neg y_min y_max b) (relaxedEnergy1D y_min y_max b) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    yMid y_min y_max * z 0 - √b * halfWidth y_min y_max * z 1 -
      (1 / 2 : ℝ) * yMid y_min y_max ^ 2 - (b / 2) * halfWidth y_min y_max ^ 2
  have hg : ConvexOn ℝ Set.univ g := ⟨convex_univ, fun x _ y _ u v _ _ huv ↦ by
    simp only [g, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    have h1 : (u + v) * ((1 / 2 : ℝ) * yMid y_min y_max ^ 2 +
        (b / 2) * halfWidth y_min y_max ^ 2) =
        (1 / 2 : ℝ) * yMid y_min y_max ^ 2 + (b / 2) * halfWidth y_min y_max ^ 2 := by
      rw [huv, one_mul]
    linarith⟩
  exact isLocallyConvexOn_of_eqOn_convex (isOpen_openRelaxY3Neg y_min y_max b) hg fun z hz ↦ by
    have hy1_neg : 0 < -z 1 :=
      (sqrt_mul_halfWidth_le_upper' hymm.le hb (z 0)).trans_lt hz.2.1 |>.trans_le'
        (mul_nonneg (Real.sqrt_nonneg b) (halfWidth_pos hymm).le)
    have hz3 : z ∈ relaxY3 y_min y_max b :=
      mem_relaxY3_iff.mpr ⟨hz.1, by rw [abs_of_neg (neg_pos.mp hy1_neg)]; exact hz.2.1.le,
        by rw [abs_of_neg (neg_pos.mp hy1_neg)]; exact hz.2.2.le⟩
    rw [relaxedEnergy1D_eq_affine_of_mem_relaxY3 hymm hb hz3, abs_of_neg (neg_pos.mp hy1_neg)]
    dsimp only [g]; ring

private def openRelaxY4Pos (y_min y_max b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Ioo y_min y_max ∧ (b + 1) / √b * halfWidth y_min y_max < y 1}

private def openRelaxY4Neg (y_min y_max b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Ioo y_min y_max ∧ (b + 1) / √b * halfWidth y_min y_max < -y 1}

private lemma isOpen_openRelaxY4Pos (y_min y_max b : ℝ) : IsOpen (openRelaxY4Pos y_min y_max b) :=
  (isOpen_Ioo.preimage (continuous_apply_fin2 0)).inter
    (isOpen_lt continuous_const (continuous_apply_fin2 1))

private lemma isOpen_openRelaxY4Neg (y_min y_max b : ℝ) : IsOpen (openRelaxY4Neg y_min y_max b) :=
  (isOpen_Ioo.preimage (continuous_apply_fin2 0)).inter
    (isOpen_lt continuous_const (continuous_apply_fin2 1).neg)

private lemma convex_openRelaxY4Pos (y_min y_max b : ℝ) :
    Convex ℝ (openRelaxY4Pos y_min y_max b) := by
  intro x hx y hy u v hu hv huv
  refine ⟨convex_Ioo y_min y_max hx.1 hy.1 hu hv huv, ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hv1 : v = 1 := by linarith
    subst hv1; simp only [zero_mul, one_mul, zero_add]; exact hy.2
  · rcases eq_or_lt_of_le hv with rfl | hv_pos
    · have hu1 : u = 1 := by linarith
      subst hu1; simp only [zero_mul, one_mul, add_zero]; exact hx.2
    · set M := (b + 1) / √b * halfWidth y_min y_max
      have h1 : u * M < u * x 1 := mul_lt_mul_of_pos_left hx.2 hu_pos
      have h2 : v * M < v * y 1 := mul_lt_mul_of_pos_left hy.2 hv_pos
      have hM : u * M + v * M = M := by linear_combination M * huv
      linarith

private lemma convex_openRelaxY4Neg (y_min y_max b : ℝ) :
    Convex ℝ (openRelaxY4Neg y_min y_max b) := by
  intro x hx y hy u v hu hv huv
  refine ⟨convex_Ioo y_min y_max hx.1 hy.1 hu hv huv, ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hv1 : v = 1 := by linarith
    subst hv1; simp only [zero_mul, one_mul, zero_add]; exact hy.2
  · rcases eq_or_lt_of_le hv with rfl | hv_pos
    · have hu1 : u = 1 := by linarith
      subst hu1; simp only [zero_mul, one_mul, add_zero]; exact hx.2
    · set M := (b + 1) / √b * halfWidth y_min y_max
      have h1 : u * M < u * (-x 1) := mul_lt_mul_of_pos_left hx.2 hu_pos
      have h2 : v * M < v * (-y 1) := mul_lt_mul_of_pos_left hy.2 hv_pos
      have hM : u * M + v * M = M := by linear_combination M * huv
      linarith

private lemma isLocallyConvexOn_openRelaxY4Pos {y_min y_max b : ℝ} (hymm : y_min < y_max)
    (hb : 0 < b) :
    Convex.IsLocallyConvexOn (openRelaxY4Pos y_min y_max b) (relaxedEnergy1D y_min y_max b) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    yMid y_min y_max * z 0 + (1 / 2 : ℝ) * (b / (b + 1)) * z 1 ^ 2 - (1 / 2 : ℝ) * y_min * y_max
  have hg : ConvexOn ℝ Set.univ g :=
    ((convexOn_quad_linear (c := 0) (d := 0) (e := yMid y_min y_max)
      le_rfl (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (b / (b + 1)))).add_const
      (-(1 / 2 : ℝ) * y_min * y_max)).congr fun z _ ↦ by dsimp only [g, Pi.add_apply]; ring
  exact isLocallyConvexOn_of_eqOn_convex (isOpen_openRelaxY4Pos y_min y_max b) hg fun z hz ↦ by
    have hpos : 0 < (b + 1) / √b * halfWidth y_min y_max := by
      have := Real.sqrt_pos.mpr hb; have := halfWidth_pos hymm; positivity
    have hz4 : z ∈ relaxY4 y_min y_max b :=
      mem_relaxY4_iff.mpr ⟨hz.1, by rw [abs_of_pos (hpos.trans hz.2)]; exact hz.2⟩
    exact relaxedEnergy1D_eq_quad_of_mem_relaxY4 hymm hb hz4

private lemma isLocallyConvexOn_openRelaxY4Neg {y_min y_max b : ℝ} (hymm : y_min < y_max)
    (hb : 0 < b) :
    Convex.IsLocallyConvexOn (openRelaxY4Neg y_min y_max b) (relaxedEnergy1D y_min y_max b) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    yMid y_min y_max * z 0 + (1 / 2 : ℝ) * (b / (b + 1)) * z 1 ^ 2 - (1 / 2 : ℝ) * y_min * y_max
  have hg : ConvexOn ℝ Set.univ g :=
    ((convexOn_quad_linear (c := 0) (d := 0) (e := yMid y_min y_max)
      le_rfl (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (b / (b + 1)))).add_const
      (-(1 / 2 : ℝ) * y_min * y_max)).congr fun z _ ↦ by dsimp only [g, Pi.add_apply]; ring
  exact isLocallyConvexOn_of_eqOn_convex (isOpen_openRelaxY4Neg y_min y_max b) hg fun z hz ↦ by
    have hpos : 0 < (b + 1) / √b * halfWidth y_min y_max := by
      have := Real.sqrt_pos.mpr hb; have := halfWidth_pos hymm; positivity
    have hz4 : z ∈ relaxY4 y_min y_max b :=
      mem_relaxY4_iff.mpr ⟨hz.1, by rw [abs_of_neg (neg_pos.mp (hpos.trans hz.2))]; exact hz.2⟩
    exact relaxedEnergy1D_eq_quad_of_mem_relaxY4 hymm hb hz4

private lemma tendsto_pair_snd_mul (y : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ pair (y 0) ((1 - c / ((n : ℝ) + 2)) * y 1)) atTop (𝓝 y) := by
  have h0n : Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ c * (1 / (((n + 1 : ℕ) : ℝ) + 1))) atTop (𝓝 (c * 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).const_mul c
    rw [mul_zero] at h1
    exact h1.congr fun n ↦ by push_cast; ring
  have hlim : Tendsto (fun n : ℕ ↦ (1 - c / ((n : ℝ) + 2)) * y 1) atTop (𝓝 (y 1)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub h0n).mul_const (y 1)
  have hpair : Tendsto (fun n : ℕ ↦ pair (y 0) ((1 - c / ((n : ℝ) + 2)) * y 1))
      atTop (𝓝 (pair (y 0) (y 1))) :=
    (continuous_pair (continuous_const (y := y 0)) continuous_id).continuousAt.tendsto.comp hlim
  rwa [pair_coords_eq] at hpair

private lemma tendsto_pair_snd_add (y : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ pair (y 0) (y 1 + c / ((n : ℝ) + 2))) atTop (𝓝 y) := by
  have h0n : Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ c * (1 / (((n + 1 : ℕ) : ℝ) + 1))) atTop (𝓝 (c * 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).const_mul c
    rw [mul_zero] at h1
    exact h1.congr fun n ↦ by push_cast; ring
  have hlim : Tendsto (fun n : ℕ ↦ y 1 + c / ((n : ℝ) + 2)) atTop (𝓝 (y 1)) := by
    simpa using tendsto_const_nhds.add h0n
  have hpair : Tendsto (fun n : ℕ ↦ pair (y 0) (y 1 + c / ((n : ℝ) + 2)))
      atTop (𝓝 (pair (y 0) (y 1))) :=
    (continuous_pair (continuous_const (y := y 0)) continuous_id).continuousAt.tendsto.comp hlim
  rwa [pair_coords_eq] at hpair

private lemma convexLowerBoundG_le_relaxedEnergy1D {y_min y_max b : ℝ} (hymm : y_min < y_max)
    (hb : 0 < b) (y : EuclideanSpace ℝ (Fin 2)) :
    convexLowerBoundG b y ≤ relaxedEnergy1D y_min y_max b y := by
  have hb_sqrt : 0 < √b := Real.sqrt_pos.mpr hb
  have hb1 : b + 1 ≠ 0 := by linarith
  have hw_pos : 0 < halfWidth y_min y_max := halfWidth_pos hymm
  have h_all : y ∈ tildeY y_min y_max ∪ relaxY1 y_min y_max b ∪ relaxY2 y_min y_max b ∪
      relaxY3 y_min y_max b ∪ relaxY4 y_min y_max b := by
    rw [regions5_union_eq_univ]; exact Set.mem_univ y
  rcases h_all with (((hy | hy) | hy) | hy) | hy
  · rw [convexLowerBoundG_def]; exact (relaxedEnergy1D_eq_of_mem_tildeY hy).ge
  · rw [relaxedEnergy1D_eq_of_mem_relaxY1 hymm.le hy, convexLowerBoundG_def]
    have hle : b / (b + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith [sq_nonneg (y 1)]
  · rw [relaxedEnergy1D_eq_of_mem_relaxY2 hy, convexLowerBoundG_def]
    have hdiff : ((1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) -
        (|y 1| - rZero y_min y_max b (y 0)) ^ 2 / (2 * (b + 1))) -
        ((1 / 2 : ℝ) * y 0 ^ 2 + (1 / 2 : ℝ) * (b / (b + 1)) * y 1 ^ 2) =
        (2 * rZero y_min y_max b (y 0) * |y 1| - rZero y_min y_max b (y 0) ^ 2) /
          (2 * (b + 1)) := by
      rw [← sq_abs (y 1)]; field_simp [hb1]; ring
    have hnum : 0 ≤ 2 * rZero y_min y_max b (y 0) * |y 1| - rZero y_min y_max b (y 0) ^ 2 := by
      nlinarith [rZero_nonneg y_min y_max b (y 0), (mem_relaxY2_iff.mp hy).2.1]
    have hdiv : 0 ≤ (2 * rZero y_min y_max b (y 0) * |y 1| - rZero y_min y_max b (y 0) ^ 2) /
        (2 * (b + 1)) := div_nonneg hnum (by linarith)
    linarith
  · rw [relaxedEnergy1D_eq_affine_of_mem_relaxY3 hymm hb hy, convexLowerBoundG_def]
    have hy3 := mem_relaxY3_iff.mp hy
    have hdiff : (yMid y_min y_max * y 0 + √b * halfWidth y_min y_max * |y 1| -
        (1 / 2 : ℝ) * yMid y_min y_max ^ 2 - (b / 2) * halfWidth y_min y_max ^ 2) -
        ((1 / 2 : ℝ) * y 0 ^ 2 + (1 / 2 : ℝ) * (b / (b + 1)) * y 1 ^ 2) =
        (1 / 2 : ℝ) * (y 0 - y_min) * (y_max - y 0) -
        (1 / 2 : ℝ) * (b / (b + 1)) * (|y 1| - (b + 1) / √b * halfWidth y_min y_max) ^ 2 := by
      rw [← sq_abs (y 1), yMid_def, halfWidth_def]
      set sb : ℝ := √b; have hsb : b = sb ^ 2 := (Real.sq_sqrt hb.le).symm
      field_simp [hb.ne', hb_sqrt.ne', hb1]; rw [hsb]; ring
    have hgap_nn : 0 ≤ (b + 1) / √b * halfWidth y_min y_max - |y 1| := sub_nonneg.mpr hy3.2.2
    have hgap_le : (b + 1) / √b * halfWidth y_min y_max - |y 1| ≤
        rZero y_min y_max b (y 0) / b := by linarith [hy3.2.1]
    have hsq_le : (|y 1| - (b + 1) / √b * halfWidth y_min y_max) ^ 2 ≤
        (rZero y_min y_max b (y 0) / b) ^ 2 := by
      rw [← neg_sub ((b + 1) / √b * halfWidth y_min y_max) |y 1|, neg_sq]
      exact pow_le_pow_left₀ hgap_nn hgap_le 2
    have hr0_sq : rZero y_min y_max b (y 0) ^ 2 ≤ b * (y 0 - y_min) * (y_max - y 0) := by
      rw [rZero_of_mem_Icc (Ioo_subset_Icc_self hy3.1), mul_pow, Real.sq_sqrt hb.le]
      have hsub_le : halfWidth y_min y_max - |y 0 - yMid y_min y_max| ≤
          halfWidth y_min y_max + |y 0 - yMid y_min y_max| := by
        linarith [abs_nonneg (y 0 - yMid y_min y_max)]
      have hnn : 0 ≤ halfWidth y_min y_max - |y 0 - yMid y_min y_max| := by
        rw [halfWidth_def, yMid_def]
        cases abs_cases (y 0 - (y_min + y_max) / 2) <;> linarith [hy3.1.1, hy3.1.2]
      have hprod_eq : (halfWidth y_min y_max - |y 0 - yMid y_min y_max|) *
          (halfWidth y_min y_max + |y 0 - yMid y_min y_max|) = (y 0 - y_min) * (y_max - y 0) := by
        calc (halfWidth y_min y_max - |y 0 - yMid y_min y_max|) *
              (halfWidth y_min y_max + |y 0 - yMid y_min y_max|)
            = halfWidth y_min y_max ^ 2 - |y 0 - yMid y_min y_max| ^ 2 := by ring
          _ = halfWidth y_min y_max ^ 2 - (y 0 - yMid y_min y_max) ^ 2 := by rw [sq_abs]
          _ = (y 0 - y_min) * (y_max - y 0) := by rw [halfWidth_def, yMid_def]; ring
      nlinarith [mul_le_mul_of_nonneg_left hsub_le hnn]
    have hquad_le : (1 / 2 : ℝ) * (b / (b + 1)) *
        (|y 1| - (b + 1) / √b * halfWidth y_min y_max) ^ 2 ≤
        (1 / 2 : ℝ) * (y 0 - y_min) * (y_max - y 0) := by
      calc (1 / 2 : ℝ) * (b / (b + 1)) * (|y 1| - (b + 1) / √b * halfWidth y_min y_max) ^ 2
          ≤ (1 / 2 : ℝ) * (b / (b + 1)) * (rZero y_min y_max b (y 0) / b) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
        _ = rZero y_min y_max b (y 0) ^ 2 / (2 * b * (b + 1)) := by
            field_simp [hb.ne', hb1]
        _ ≤ (b * (y 0 - y_min) * (y_max - y 0)) / (2 * b * (b + 1)) :=
            div_le_div_of_nonneg_right hr0_sq (by positivity)
        _ = ((1 / 2 : ℝ) * (y 0 - y_min) * (y_max - y 0)) / (b + 1) := by
            field_simp [hb.ne', hb1]
        _ ≤ (1 / 2 : ℝ) * (y 0 - y_min) * (y_max - y 0) :=
            div_le_self (by have := sub_pos.mpr hy3.1.1; have := sub_pos.mpr hy3.1.2; positivity)
              (by linarith)
    linarith
  · rw [relaxedEnergy1D_eq_quad_of_mem_relaxY4 hymm hb hy, convexLowerBoundG_def]
    have hy4 := mem_relaxY4_iff.mp hy
    have hprod : 0 < (y 0 - y_min) * (y_max - y 0) :=
      mul_pos (sub_pos.mpr hy4.1.1) (sub_pos.mpr hy4.1.2)
    have hdiff : yMid y_min y_max * y 0 - (1 / 2 : ℝ) * y_min * y_max - (1 / 2 : ℝ) * y 0 ^ 2 =
        (1 / 2 : ℝ) * (y 0 - y_min) * (y_max - y 0) := by rw [yMid_def]; ring
    linarith

private lemma interior_subset_strip_of_subset_Icc {y_min y_max : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hsub : S ⊆ {w : EuclideanSpace ℝ (Fin 2) | w 0 ∈ Icc y_min y_max}) :
    interior S ⊆ {w : EuclideanSpace ℝ (Fin 2) | w 0 ∈ Ioo y_min y_max} := by
  intro x hx
  have hz_int : x ∈ interior {w : EuclideanSpace ℝ (Fin 2) | w 0 ∈ Icc y_min y_max} :=
    interior_mono hsub hx
  obtain ⟨r, hr_pos, hball⟩ :=
    Metric.isOpen_iff.mp
      (isOpen_interior (s := {w : EuclideanSpace ℝ (Fin 2) | w 0 ∈ Icc y_min y_max}))
      x hz_int
  have hmem := hsub (interior_subset hx)
  have hdist_lt : ∀ δ : ℝ, |δ| < r → pair (x 0 + δ) (x 1) ∈ Metric.ball x r := by
    intro δ hδ
    rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, pair_apply_zero, pair_apply_one,
      add_sub_cancel_left, sub_self, Real.norm_eq_abs, abs_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [Real.sqrt_sq (abs_nonneg δ)]
    exact hδ
  refine ⟨lt_of_le_of_ne hmem.1 fun heq ↦ ?_, lt_of_le_of_ne hmem.2 fun heq ↦ ?_⟩
  · have hm : pair (x 0 + (-r / 2)) (x 1) ∈ Metric.ball x r := by
      refine hdist_lt (-r / 2) ?_
      rw [show -r / 2 = -(r / 2) by ring, abs_neg, abs_of_pos (half_pos hr_pos)]
      exact half_lt_self hr_pos
    have h1 := (interior_subset (hball hm)).1
    simp only [pair_apply_zero] at h1
    linarith
  · have hm : pair (x 0 + r / 2) (x 1) ∈ Metric.ball x r := by
      refine hdist_lt (r / 2) ?_
      rw [abs_of_pos (half_pos hr_pos)]
      exact half_lt_self hr_pos
    have h2 := (interior_subset (hball hm)).2
    simp only [pair_apply_zero] at h2
    linarith

private lemma isLocallyConvexOn_union_open {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {A B : Set E} {f : E → ℝ}
    (hfA : Convex.IsLocallyConvexOn A f) (hfB : Convex.IsLocallyConvexOn B f) :
    Convex.IsLocallyConvexOn (A ∪ B) f := by
  intro x hx
  rcases hx with hxA | hxB
  · obtain ⟨r, hr, hball, hconv⟩ := hfA x hxA
    exact ⟨r, hr, hball.trans subset_union_left, hconv⟩
  · obtain ⟨r, hr, hball, hconv⟩ := hfB x hxB
    exact ⟨r, hr, hball.trans subset_union_right, hconv⟩

/-- **Step 1 of Theorem 5.1**: for `y_min < y_max` and `0 < b`,
the candidate relaxed energy `relaxedEnergy1D y_min y_max b` is globally convex on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_univ_relaxedEnergy1D {y_min y_max b : ℝ} (hymm : y_min < y_max) (hb : 0 < b) :
    ConvexOn ℝ Set.univ (relaxedEnergy1D y_min y_max b) := by
  have hb_sqrt : 0 < √b := Real.sqrt_pos.mpr hb
  have hw_pos : 0 < halfWidth y_min y_max := halfWidth_pos hymm
  have h0 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) := continuous_apply_fin2 0
  have ha : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ |y 1|) :=
    continuous_abs.comp (continuous_apply_fin2 1)
  have hr : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ rZero y_min y_max b (y 0)) :=
    (continuous_rZero y_min y_max b).comp h0
  let strip : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 0 ∈ Ioo y_min y_max}
  have hstrip_open : IsOpen strip := (isOpen_Ioo (a := y_min) (b := y_max)).preimage h0
  have hstrip_conv : Convex ℝ strip := fun x hx y hy u v hu hv huv ↦
    convex_Ioo y_min y_max hx hy hu hv huv
  have hgrad_strip : ∀ x ∈ strip,
      HasGradientAt (relaxedEnergy1D y_min y_max b) (relaxedEnergy1DGrad y_min y_max b x) x :=
    fun x hx ↦ hasGradientAt_relaxedEnergy1D_of_mem_strip hymm hb hx
  have h_icc_of_ioo : ∀ {S : Set (EuclideanSpace ℝ (Fin 2))},
      S ⊆ strip → closure S ⊆ {w : EuclideanSpace ℝ (Fin 2) | w 0 ∈ Icc y_min y_max} :=
    fun hS ↦ (isClosed_Icc.preimage h0).closure_subset_iff.mpr fun z hz ↦
      Ioo_subset_Icc_self (hS hz)
  -- Stage A: glue `openRelaxY2` and `relaxY1` across `{|y₁| = r₀(y₀)}`
  let U12 : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | y 0 ∈ Ioo y_min y_max ∧
      |y 1| < (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b}
  have hU12_open : IsOpen U12 :=
    ((isOpen_Ioo (a := y_min) (b := y_max)).preimage h0).inter
      (isOpen_lt ha (continuous_const.sub (hr.div_const b)))
  have hU12_sub : U12 ⊆ interior (openRelaxY2 y_min y_max b ∪ closure (relaxY1 y_min y_max b)) :=
    hU12_open.subset_interior_iff.mpr fun y hy ↦ by
      rcases lt_or_ge |y 1| (rZero y_min y_max b (y 0)) with hlt | hge
      · exact Or.inr (subset_closure (mem_relaxY1_iff.mpr hlt))
      · rcases eq_or_lt_of_le hge with heq | hgt
        · refine Or.inr (mem_closure_iff_seq_limit.mpr ⟨fun n : ℕ ↦
              pair (y 0) ((1 - 1 / ((n : ℝ) + 2)) * y 1), fun n ↦ ?_, tendsto_pair_snd_mul y 1⟩)
          have hr_pos : 0 < rZero y_min y_max b (y 0) :=
            (isAdmissibleDissipation_rZero hymm hb).pos_of_mem_Ioo hymm hy.1
          have hc1 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
            have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
            linarith
          have hc2 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
            have : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
            linarith
          rw [mem_relaxY1_iff, pair_apply_zero, pair_apply_one, abs_mul, abs_of_nonneg hc1, ← heq]
          exact mul_lt_of_lt_one_left hr_pos hc2
        · exact Or.inl ⟨hy.1, hgt, hy.2⟩
  have hloc_U12 : Convex.IsLocallyConvexOn U12 (relaxedEnergy1D y_min y_max b) := by
    have hunion := isLocallyConvexOn_union_open
      (isLocallyConvexOn_openRelaxY2 hymm hb) (isLocallyConvexOn_relaxY1 hymm.le)
    refine Convex.IsLocallyConvexOn.mono
      (isLocallyConvexOn_interior_union_closure_hasGradientAt (isOpen_openRelaxY2 y_min y_max b)
        isOpen_relaxY1 (convex_relaxY1 y_min y_max b) hunion fun x hx ↦ hgrad_strip x ?_)
      hU12_open hU12_sub
    refine interior_subset_strip_of_subset_Icc (fun z hz ↦ ?_) hx
    rcases hz with h2 | h1
    · exact Ioo_subset_Icc_self h2.1
    · exact h_icc_of_ioo (S := relaxY1 y_min y_max b)
        (fun w hw ↦ mem_relaxY1_imp_mem_Ioo hymm.le hw) h1
  -- Stage B: glue `U12 ∪ openRelaxY3Neg` with `openRelaxY3Pos`
  let M : ℝ := (b + 1) / √b * halfWidth y_min y_max
  let U123Pos : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | y 0 ∈ Ioo y_min y_max ∧ -(M - rZero y_min y_max b (y 0) / b) < y 1 ∧ y 1 < M}
  have hU123Pos_open : IsOpen U123Pos :=
    ((isOpen_Ioo (a := y_min) (b := y_max)).preimage h0).and
      ((isOpen_lt ((continuous_const (y := M)).sub (hr.div_const b)).neg
        (continuous_apply_fin2 1)).and
        (isOpen_lt (continuous_apply_fin2 1) (continuous_const (y := M))))
  have hU123Pos_sub : U123Pos ⊆
      interior ((U12 ∪ openRelaxY3Neg y_min y_max b) ∪ closure (openRelaxY3Pos y_min y_max b)) :=
    hU123Pos_open.subset_interior_iff.mpr fun y hy ↦ by
      set B_y := M - rZero y_min y_max b (y 0) / b
      rcases lt_or_ge (y 1) B_y with hlt | hge
      · exact Or.inl (Or.inl ⟨hy.1, abs_lt.mpr ⟨hy.2.1, hlt⟩⟩)
      · rcases eq_or_lt_of_le hge with heq | hgt
        · refine Or.inr (mem_closure_iff_seq_limit.mpr ⟨fun n : ℕ ↦
              pair (y 0) (y 1 + (rZero y_min y_max b (y 0) / b) / ((n : ℝ) + 2)), fun n ↦ ?_,
              tendsto_pair_snd_add y _⟩)
          have hr_pos : 0 < rZero y_min y_max b (y 0) :=
            (isAdmissibleDissipation_rZero hymm hb).pos_of_mem_Ioo hymm hy.1
          have hstep_pos : 0 < (rZero y_min y_max b (y 0) / b) / ((n : ℝ) + 2) := by positivity
          have hstep_lt : (rZero y_min y_max b (y 0) / b) / ((n : ℝ) + 2) <
              rZero y_min y_max b (y 0) / b :=
            div_lt_self (by positivity) (by linarith)
          refine ⟨by simpa using hy.1, ?_, ?_⟩
          · simp only [pair_apply_zero, pair_apply_one]; linarith
          · dsimp [B_y] at heq; simp only [pair_apply_one]; linarith
        · exact Or.inr (subset_closure ⟨hy.1, hgt, hy.2.2⟩)
  have hloc_U123Pos : Convex.IsLocallyConvexOn U123Pos (relaxedEnergy1D y_min y_max b) := by
    have hunion1 := isLocallyConvexOn_union_open
      hloc_U12 (isLocallyConvexOn_openRelaxY3Neg hymm hb)
    have hunion2 := isLocallyConvexOn_union_open
      hunion1 (isLocallyConvexOn_openRelaxY3Pos hymm hb)
    refine Convex.IsLocallyConvexOn.mono
      (isLocallyConvexOn_interior_union_closure_hasGradientAt
        (hU12_open.union (isOpen_openRelaxY3Neg y_min y_max b))
        (isOpen_openRelaxY3Pos y_min y_max b) (convex_openRelaxY3Pos hb) hunion2
        fun x hx ↦ hgrad_strip x ?_)
      hU123Pos_open hU123Pos_sub
    refine interior_subset_strip_of_subset_Icc (fun z hz ↦ ?_) hx
    rcases hz with (h1 | h3n) | h3p
    · exact Ioo_subset_Icc_self h1.1
    · exact Ioo_subset_Icc_self h3n.1
    · exact h_icc_of_ioo (S := openRelaxY3Pos y_min y_max b) (fun w hw ↦ hw.1) h3p
  -- Stage C: glue `U123Pos` with `openRelaxY3Neg` to obtain `U123 = {|y₁| < M}`
  let U123 : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 0 ∈ Ioo y_min y_max ∧ |y 1| < M}
  have hU123_open : IsOpen U123 :=
    ((isOpen_Ioo (a := y_min) (b := y_max)).preimage h0).inter
      (isOpen_lt ha (continuous_const (y := M)))
  have hU123_sub : U123 ⊆ interior (U123Pos ∪ closure (openRelaxY3Neg y_min y_max b)) :=
    hU123_open.subset_interior_iff.mpr fun y hy ↦ by
      set B_y := M - rZero y_min y_max b (y 0) / b
      rcases lt_or_ge (-B_y) (y 1) with hgt | hle
      · exact Or.inl ⟨hy.1, hgt, (abs_lt.mp hy.2).2⟩
      · rcases eq_or_lt_of_le hle with heq | hlt
        · refine Or.inr (mem_closure_iff_seq_limit.mpr ⟨fun n : ℕ ↦
              pair (y 0) (y 1 + (-(rZero y_min y_max b (y 0) / b)) / ((n : ℝ) + 2)), fun n ↦ ?_,
              tendsto_pair_snd_add y _⟩)
          have hr_pos : 0 < rZero y_min y_max b (y 0) :=
            (isAdmissibleDissipation_rZero hymm hb).pos_of_mem_Ioo hymm hy.1
          have hrb_pos : 0 < rZero y_min y_max b (y 0) / b := by positivity
          have hstep_pos : 0 < (rZero y_min y_max b (y 0) / b) / ((n : ℝ) + 2) := by positivity
          have hstep_lt : (rZero y_min y_max b (y 0) / b) / ((n : ℝ) + 2) <
              rZero y_min y_max b (y 0) / b :=
            div_lt_self (by positivity) (by linarith)
          have hneg : -(y 1 + (-(rZero y_min y_max b (y 0) / b)) / ((n : ℝ) + 2)) =
              -y 1 + (rZero y_min y_max b (y 0) / b) / ((n : ℝ) + 2) := by ring
          refine ⟨by simpa using hy.1, ?_, ?_⟩
          · dsimp [B_y, M] at heq; simp only [pair_apply_zero, pair_apply_one]; rw [hneg]; linarith
          · dsimp [B_y, M] at heq; simp only [pair_apply_one]; rw [hneg]; linarith
        · exact Or.inr (subset_closure ⟨hy.1, by linarith, by linarith [(abs_lt.mp hy.2).1]⟩)
  have hloc_U123 : Convex.IsLocallyConvexOn U123 (relaxedEnergy1D y_min y_max b) := by
    have hunion := isLocallyConvexOn_union_open
      hloc_U123Pos (isLocallyConvexOn_openRelaxY3Neg hymm hb)
    refine Convex.IsLocallyConvexOn.mono
      (isLocallyConvexOn_interior_union_closure_hasGradientAt hU123Pos_open
        (isOpen_openRelaxY3Neg y_min y_max b) (convex_openRelaxY3Neg hb) hunion
        fun x hx ↦ hgrad_strip x ?_)
      hU123_open hU123_sub
    refine interior_subset_strip_of_subset_Icc (fun z hz ↦ ?_) hx
    rcases hz with h1 | h3n
    · exact Ioo_subset_Icc_self h1.1
    · exact h_icc_of_ioo (S := openRelaxY3Neg y_min y_max b) (fun w hw ↦ hw.1) h3n
  -- Stage D: glue `U123` with `openRelaxY4Pos` and `openRelaxY4Neg` to cover `strip`
  let U1234Pos : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 0 ∈ Ioo y_min y_max ∧ -M < y 1}
  have hU1234Pos_open : IsOpen U1234Pos :=
    ((isOpen_Ioo (a := y_min) (b := y_max)).preimage h0).inter
      (isOpen_lt (continuous_const (y := -M)) (continuous_apply_fin2 1))
  have hU1234Pos_sub : U1234Pos ⊆ interior (U123 ∪ closure (openRelaxY4Pos y_min y_max b)) :=
    hU1234Pos_open.subset_interior_iff.mpr fun y hy ↦ by
      rcases lt_or_ge (y 1) M with hlt | hge
      · exact Or.inl ⟨hy.1, abs_lt.mpr ⟨hy.2, hlt⟩⟩
      · rcases eq_or_lt_of_le hge with heq | hgt
        · refine Or.inr (mem_closure_iff_seq_limit.mpr ⟨fun n : ℕ ↦
              pair (y 0) (y 1 + 1 / ((n : ℝ) + 2)), fun n ↦ ?_, tendsto_pair_snd_add y 1⟩)
          have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
          refine ⟨by simpa using hy.1, ?_⟩
          simp only [pair_apply_one]; dsimp [M] at heq ⊢; linarith
        · exact Or.inr (subset_closure ⟨hy.1, hgt⟩)
  have hloc_U1234Pos : Convex.IsLocallyConvexOn U1234Pos (relaxedEnergy1D y_min y_max b) := by
    have hunion := isLocallyConvexOn_union_open
      hloc_U123 (isLocallyConvexOn_openRelaxY4Pos hymm hb)
    refine Convex.IsLocallyConvexOn.mono
      (isLocallyConvexOn_interior_union_closure_hasGradientAt hU123_open
        (isOpen_openRelaxY4Pos y_min y_max b) (convex_openRelaxY4Pos y_min y_max b) hunion
        fun x hx ↦ hgrad_strip x ?_)
      hU1234Pos_open hU1234Pos_sub
    refine interior_subset_strip_of_subset_Icc (fun z hz ↦ ?_) hx
    rcases hz with h1 | h4p
    · exact Ioo_subset_Icc_self h1.1
    · exact h_icc_of_ioo (S := openRelaxY4Pos y_min y_max b) (fun w hw ↦ hw.1) h4p
  have hstrip_sub : strip ⊆ interior (U1234Pos ∪ closure (openRelaxY4Neg y_min y_max b)) :=
    hstrip_open.subset_interior_iff.mpr fun y hy ↦ by
      rcases lt_or_ge (-M) (y 1) with hgt | hle
      · exact Or.inl ⟨hy, hgt⟩
      · rcases eq_or_lt_of_le hle with heq | hlt
        · refine Or.inr (mem_closure_iff_seq_limit.mpr ⟨fun n : ℕ ↦
              pair (y 0) (y 1 + (-1 : ℝ) / ((n : ℝ) + 2)), fun n ↦ ?_, tendsto_pair_snd_add y (-1)⟩)
          have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
          refine ⟨by simpa [strip] using hy, ?_⟩
          simp only [pair_apply_one]
          have hneg : -(y 1 + (-1 : ℝ) / ((n : ℝ) + 2)) = -y 1 + 1 / ((n : ℝ) + 2) := by ring
          rw [hneg]; dsimp [M] at heq ⊢; linarith
        · exact Or.inr (subset_closure ⟨hy, by linarith⟩)
  have hloc_strip : Convex.IsLocallyConvexOn strip (relaxedEnergy1D y_min y_max b) := by
    have hunion := isLocallyConvexOn_union_open
      hloc_U1234Pos (isLocallyConvexOn_openRelaxY4Neg hymm hb)
    refine Convex.IsLocallyConvexOn.mono
      (isLocallyConvexOn_interior_union_closure_hasGradientAt hU1234Pos_open
        (isOpen_openRelaxY4Neg y_min y_max b) (convex_openRelaxY4Neg y_min y_max b) hunion
        fun x hx ↦ hgrad_strip x ?_)
      hstrip_open hstrip_sub
    refine interior_subset_strip_of_subset_Icc (fun z hz ↦ ?_) hx
    rcases hz with h1 | h4n
    · exact Ioo_subset_Icc_self h1.1
    · exact h_icc_of_ioo (S := openRelaxY4Neg y_min y_max b) (fun w hw ↦ hw.1) h4n
  -- Stage E: global convexity on `strip`, then extend across `convexLowerBoundG b`
  have hconv_strip : ConvexOn ℝ strip (relaxedEnergy1D y_min y_max b) :=
    convexOn_of_convex_isLocallyConvexOn hstrip_conv
      (continuous_relaxedEnergy1D hymm hb).continuousOn hloc_strip
  exact convexOn_univ_of_convexOn_minorant hstrip_conv (continuous_relaxedEnergy1D hymm hb)
    hconv_strip (convexOn_convexLowerBoundG hb.le)
    (convexLowerBoundG_le_relaxedEnergy1D hymm hb)
    fun y hy ↦ by
      rw [convexLowerBoundG_def]
      exact (relaxedEnergy1D_eq_of_mem_tildeY (by
        simp only [strip, Set.mem_ofPred_eq, mem_Ioo, not_and_or, not_lt] at hy
        exact mem_tildeY_iff.mpr hy)).symm

end GlobalConvexity

/-! ### 2. Step 2: Upper Bound `f_c ≤ f_a` via Laminate Convex Combinations -/

section LaminateUpperBound

private lemma convexEnvelopeOf_univ_le_two_point {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hbdd : BddBelow (Set.range f))
    {y p₁ p₂ : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hcomb : t • p₁ + (1 - t) • p₂ = y) :
    Convex.convexEnvelopeOf Set.univ f y ≤ t * f p₁ + (1 - t) * f p₂ := by
  have henv := (Convex.isConvexEnvelopeOn_univ_convexEnvelopeOf hbdd).1
  have hle1 : Convex.convexEnvelopeOf Set.univ f p₁ ≤ f p₁ := henv.2 p₁ (Set.mem_univ p₁)
  have hle2 : Convex.convexEnvelopeOf Set.univ f p₂ ≤ f p₂ := henv.2 p₂ (Set.mem_univ p₂)
  have hj := henv.1.2 (Set.mem_univ p₁) (Set.mem_univ p₂) ht0 (sub_nonneg.mpr ht1)
    (add_sub_cancel t 1)
  rw [hcomb] at hj
  simp only [smul_eq_mul] at hj
  nlinarith

private lemma convexEnvelopeOf_univ_le_three_point {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hbdd : BddBelow (Set.range f))
    {y p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)} {w₁ w₂ w₃ : ℝ}
    (hw1 : 0 ≤ w₁) (hw2 : 0 ≤ w₂) (hw3 : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1)
    (hcomb : w₁ • p₁ + w₂ • p₂ + w₃ • p₃ = y) :
    Convex.convexEnvelopeOf Set.univ f y ≤ w₁ * f p₁ + w₂ * f p₂ + w₃ * f p₃ := by
  let w : Fin 3 → ℝ := ![w₁, w₂, w₃]
  let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![p₁, p₂, p₃]
  have henv := (Convex.isConvexEnvelopeOn_univ_convexEnvelopeOf hbdd).1
  have hj := henv.1.map_sum_le (t := Finset.univ) (w := w) (p := p)
    (fun i _ ↦ by fin_cases i <;> simp [w, hw1, hw2, hw3])
    (by simp [Fin.sum_univ_three, w, hsum])
    (fun i _ ↦ Set.mem_univ _)
  have hp_sum : ∑ i : Fin 3, w i • p i = y := by
    rw [Fin.sum_univ_three]
    simpa [w, p, add_assoc] using hcomb
  rw [hp_sum] at hj
  refine hj.trans ?_
  rw [Fin.sum_univ_three]
  simp only [w, p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, smul_eq_mul]
  change w₁ * Convex.convexEnvelopeOf Set.univ f p₁ +
      w₂ * Convex.convexEnvelopeOf Set.univ f p₂ +
      w₃ * Convex.convexEnvelopeOf Set.univ f p₃ ≤
    w₁ * f p₁ + w₂ * f p₂ + w₃ * f p₃
  have h1 := henv.2 p₁ (Set.mem_univ p₁)
  have h2 := henv.2 p₂ (Set.mem_univ p₂)
  have h3 := henv.2 p₃ (Set.mem_univ p₃)
  nlinarith

private lemma bddBelow_condensedEnergy {b : ℝ} {r : ℝ → ℝ} (hb : 0 < b)
    (hr_cont : Continuous r) (hr_nn : ∀ y₁, 0 ≤ r y₁) :
    BddBelow (Set.range (condensedEnergy b r 0)) :=
  Convex.bddBelow_range_of_lowerSemicontinuous_superlinear
    (continuous_condensedEnergy hr_cont 0).lowerSemicontinuous
    (tendsto_condensedEnergy_div_norm_atTop hb hr_nn)

private lemma upperBound_relaxY2_left_pos {y_min y_max b : ℝ} {r : ℝ → ℝ}
    (hymm : y_min < y_max) (hb : 0 < b) (hr : IsAdmissibleDissipation y_min y_max r)
    {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ relaxY2 y_min y_max b) (hy0 : y 0 ≤ yMid y_min y_max) (hy1 : 0 ≤ y 1) :
    Convex.convexEnvelopeOf Set.univ (condensedEnergy b r 0) y ≤
      relaxedEnergy1D y_min y_max b y := by
  have hb_sqrt : 0 < √b := Real.sqrt_pos.mpr hb
  have hb1 : b + 1 ≠ 0 := by linarith
  have hbdd := bddBelow_condensedEnergy hb hr.continuous hr.nonneg
  have hy2_mem := mem_relaxY2_iff.mp hy
  have hr0_eq : rZero y_min y_max b (y 0) = √b * (y 0 - y_min) :=
    rZero_eq_left ⟨hy2_mem.1.1.le, hy0⟩
  have hy1_pos : 0 < y 1 := lt_of_le_of_ne hy1 (ne_zero_snd_of_mem_relaxY2 hymm hb hy).symm
  let s : ℝ := ((y 0 - y_min) + √b * y 1) / (b + 1)
  have hs_pos : 0 < s := by
    dsimp [s]; have : 0 < y 0 - y_min := sub_pos.mpr hy2_mem.1.1; positivity
  have hs_lt : s < halfWidth y_min y_max := by
    dsimp [s]; rw [div_lt_iff₀ (by linarith)]
    have hy2 := hy2_mem.2.2; rw [abs_of_pos hy1_pos, hr0_eq] at hy2
    have hmul := mul_lt_mul_of_pos_left hy2 hb_sqrt
    have heq1 : √b * ((b + 1) / √b * halfWidth y_min y_max - √b * (y 0 - y_min) / b) =
        (b + 1) * halfWidth y_min y_max - (y 0 - y_min) := by
      field_simp [hb.ne', hb_sqrt.ne']; rw [Real.sq_sqrt hb.le]; ring
    linarith
  let t : ℝ := (y 0 - y_min) / s
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy2_mem.1.1.le) hs_pos.le
  have ht1 : t ≤ 1 := by
    dsimp [t]; rw [div_le_one hs_pos]; dsimp [s]; rw [le_div_iff₀ (by linarith)]
    have hy2 := hy2_mem.2.1; rw [abs_of_pos hy1_pos, hr0_eq] at hy2
    have hmul := mul_le_mul_of_nonneg_left hy2 hb_sqrt.le
    have hsq : √b * (√b * (y 0 - y_min)) = b * (y 0 - y_min) := by
      rw [← mul_assoc, Real.mul_self_sqrt hb.le]
    linarith
  have hcomb : t • alphaMin y_min b 1 s + (1 - t) • betaMin y_min b 1 s = y := by
    ext i; fin_cases i
    · dsimp only [t]
      simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        alphaMin_apply_zero, betaMin_apply_zero]
      field_simp [hs_pos.ne']; ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        alphaMin_apply_one, betaMin_apply_one]
      have hs_eq : (b + 1) * s = (y 0 - y_min) + √b * y 1 := by
        dsimp [s]; rw [mul_comm, div_mul_cancel₀ (y 0 - y_min + √b * y 1) hb1]
      dsimp only [t]
      field_simp [hs_pos.ne', hb_sqrt.ne']
      rw [Real.sq_sqrt hb.le, show √b * y 1 = (b + 1) * s - (y 0 - y_min) by linarith]
      ring
  have hfa : condensedEnergy b r 0 (alphaMin y_min b 1 s) ≤
      (1 / 2 : ℝ) * ((y_min + s) ^ 2 + b * s ^ 2) := by
    rw [alphaMin_def, condensedEnergy_pair, sub_zero, one_mul, mul_pow, Real.sq_sqrt hb.le]
    exact sub_le_self _ (by positivity)
  have hfb : condensedEnergy b r 0 (betaMin y_min b 1 s) =
      (1 / 2 : ℝ) * y_min ^ 2 + ((b + 1) / 2) * s ^ 2 := by
    rw [betaMin_def, condensedEnergy_pair, sub_zero, hr.eq_zero_left, sub_zero,
      max_eq_right (abs_nonneg _), sq_abs, one_mul]
    field_simp [hb1, hb_sqrt.ne']; rw [Real.sq_sqrt hb.le]; ring
  have hle : t * condensedEnergy b r 0 (alphaMin y_min b 1 s) +
      (1 - t) * condensedEnergy b r 0 (betaMin y_min b 1 s) ≤
      t * ((1 / 2 : ℝ) * ((y_min + s) ^ 2 + b * s ^ 2)) +
      (1 - t) * ((1 / 2 : ℝ) * y_min ^ 2 + ((b + 1) / 2) * s ^ 2) := by
    rw [hfb]; linarith [mul_le_mul_of_nonneg_left hfa ht0]
  refine ((convexEnvelopeOf_univ_le_two_point hbdd ht0 ht1 hcomb).trans hle).trans_eq ?_
  rw [relaxedEnergy1D_eq_quad_of_mem_relaxY2_left_pos hb hy hy0 hy1]
  have hs_eq : (b + 1) * s = (y 0 - y_min) + √b * y 1 := by
    dsimp [s]; rw [mul_comm, div_mul_cancel₀ (y 0 - y_min + √b * y 1) hb1]
  dsimp only [t]
  field_simp [hs_pos.ne', hb1]
  rw [show √b * y 1 = (b + 1) * s - (y 0 - y_min) by linarith [hs_eq]]; ring

private lemma upperBound_relaxY2_right_pos {y_min y_max b : ℝ} {r : ℝ → ℝ}
    (hymm : y_min < y_max) (hb : 0 < b) (hr : IsAdmissibleDissipation y_min y_max r)
    {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ relaxY2 y_min y_max b) (hy0 : yMid y_min y_max ≤ y 0) (hy1 : 0 ≤ y 1) :
    Convex.convexEnvelopeOf Set.univ (condensedEnergy b r 0) y ≤
      relaxedEnergy1D y_min y_max b y := by
  have hb_sqrt : 0 < √b := Real.sqrt_pos.mpr hb
  have hb1 : b + 1 ≠ 0 := by linarith
  have hbdd := bddBelow_condensedEnergy hb hr.continuous hr.nonneg
  have hy2_mem := mem_relaxY2_iff.mp hy
  have hr0_eq : rZero y_min y_max b (y 0) = √b * (y_max - y 0) :=
    rZero_eq_right ⟨hy0, hy2_mem.1.2.le⟩
  have hy1_pos : 0 < y 1 := lt_of_le_of_ne hy1 (ne_zero_snd_of_mem_relaxY2 hymm hb hy).symm
  let s : ℝ := ((y_max - y 0) + √b * y 1) / (b + 1)
  have hs_pos : 0 < s := by
    dsimp [s]; have : 0 < y_max - y 0 := sub_pos.mpr hy2_mem.1.2; positivity
  have hs_lt : s < halfWidth y_min y_max := by
    dsimp [s]; rw [div_lt_iff₀ (by linarith)]
    have hy2 := hy2_mem.2.2; rw [abs_of_pos hy1_pos, hr0_eq] at hy2
    have hmul := mul_lt_mul_of_pos_left hy2 hb_sqrt
    have heq1 : √b * ((b + 1) / √b * halfWidth y_min y_max - √b * (y_max - y 0) / b) =
        (b + 1) * halfWidth y_min y_max - (y_max - y 0) := by
      field_simp [hb.ne', hb_sqrt.ne']; rw [Real.sq_sqrt hb.le]; ring
    linarith
  let t : ℝ := (y_max - y 0) / s
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy2_mem.1.2.le) hs_pos.le
  have ht1 : t ≤ 1 := by
    dsimp [t]; rw [div_le_one hs_pos]; dsimp [s]; rw [le_div_iff₀ (by linarith)]
    have hy2 := hy2_mem.2.1; rw [abs_of_pos hy1_pos, hr0_eq] at hy2
    have hmul := mul_le_mul_of_nonneg_left hy2 hb_sqrt.le
    have hsq : √b * (√b * (y_max - y 0)) = b * (y_max - y 0) := by
      rw [← mul_assoc, Real.mul_self_sqrt hb.le]
    linarith
  have hcomb : t • alphaMax y_max b 1 s + (1 - t) • betaMax y_max b 1 s = y := by
    ext i; fin_cases i
    · dsimp only [t]
      simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        alphaMax_apply_zero, betaMax_apply_zero]
      field_simp [hs_pos.ne']; ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        alphaMax_apply_one, betaMax_apply_one]
      have hs_eq : (b + 1) * s = (y_max - y 0) + √b * y 1 := by
        dsimp [s]; rw [mul_comm, div_mul_cancel₀ ((y_max - y 0) + √b * y 1) hb1]
      dsimp only [t]
      field_simp [hs_pos.ne', hb_sqrt.ne']
      rw [Real.sq_sqrt hb.le, show √b * y 1 = (b + 1) * s - (y_max - y 0) by linarith]
      ring
  have hfa : condensedEnergy b r 0 (alphaMax y_max b 1 s) ≤
      (1 / 2 : ℝ) * ((y_max - s) ^ 2 + b * s ^ 2) := by
    rw [alphaMax_def, condensedEnergy_pair, sub_zero, one_mul, mul_pow, Real.sq_sqrt hb.le]
    exact sub_le_self _ (by positivity)
  have hfb : condensedEnergy b r 0 (betaMax y_max b 1 s) =
      (1 / 2 : ℝ) * y_max ^ 2 + ((b + 1) / 2) * s ^ 2 := by
    rw [betaMax_def, condensedEnergy_pair, sub_zero, hr.eq_zero_right, sub_zero,
      max_eq_right (abs_nonneg _), sq_abs, one_mul]
    field_simp [hb1, hb_sqrt.ne']; rw [Real.sq_sqrt hb.le]; ring
  have hle : t * condensedEnergy b r 0 (alphaMax y_max b 1 s) +
      (1 - t) * condensedEnergy b r 0 (betaMax y_max b 1 s) ≤
      t * ((1 / 2 : ℝ) * ((y_max - s) ^ 2 + b * s ^ 2)) +
      (1 - t) * ((1 / 2 : ℝ) * y_max ^ 2 + ((b + 1) / 2) * s ^ 2) := by
    rw [hfb]; linarith [mul_le_mul_of_nonneg_left hfa ht0]
  refine ((convexEnvelopeOf_univ_le_two_point hbdd ht0 ht1 hcomb).trans hle).trans_eq ?_
  rw [relaxedEnergy1D_eq_quad_of_mem_relaxY2_right_pos hb hy hy0 hy1]
  have hs_eq : (b + 1) * s = (y_max - y 0) + √b * y 1 := by
    dsimp [s]; rw [mul_comm, div_mul_cancel₀ ((y_max - y 0) + √b * y 1) hb1]
  dsimp only [t]
  field_simp [hs_pos.ne', hb1]
  rw [show √b * y 1 = (b + 1) * s - (y_max - y 0) by linarith [hs_eq]]; ring

private lemma upperBound_relaxY3_pos {y_min y_max b : ℝ} {r : ℝ → ℝ}
    (hymm : y_min < y_max) (hb : 0 < b) (hr : IsAdmissibleDissipation y_min y_max r)
    {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ relaxY3 y_min y_max b) (hy1 : 0 ≤ y 1) :
    Convex.convexEnvelopeOf Set.univ (condensedEnergy b r 0) y ≤
      relaxedEnergy1D y_min y_max b y := by
  have hb_sqrt : 0 < √b := Real.sqrt_pos.mpr hb
  have hb1 : b + 1 ≠ 0 := by linarith
  have hw_pos : 0 < halfWidth y_min y_max := halfWidth_pos hymm
  have hbdd := bddBelow_condensedEnergy hb hr.continuous hr.nonneg
  have hy3 := mem_relaxY3_iff.mp hy
  rw [abs_of_nonneg hy1] at hy3
  let H := halfWidth y_min y_max
  let w₁ : ℝ := b + 1 - √b * y 1 / H
  let w₂ : ℝ := (1 - w₁) / 2 - (y 0 - yMid y_min y_max) / (2 * H)
  let w₃ : ℝ := (1 - w₁) / 2 + (y 0 - yMid y_min y_max) / (2 * H)
  have hw1_nn : 0 ≤ w₁ := by
    dsimp [w₁, H]; rw [sub_nonneg, div_le_iff₀ hw_pos]
    have hmul := mul_le_mul_of_nonneg_left hy3.2.2 hb_sqrt.le
    have hsq : √b * ((b + 1) / √b * halfWidth y_min y_max) = (b + 1) * halfWidth y_min y_max := by
      field_simp [hb_sqrt.ne']
    linarith
  have hw2_nn : 0 ≤ w₂ := by
    dsimp [w₂, w₁, H]
    have h1 : 0 ≤ √b * y 1 / halfWidth y_min y_max - b - (y 0 - yMid y_min y_max) /
        halfWidth y_min y_max := by
      rw [sub_nonneg]
      rcases le_total (y 0) (yMid y_min y_max) with hm | hm
      · have h_lhs : (y 0 - yMid y_min y_max) / halfWidth y_min y_max ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) hw_pos.le
        have h_ge : √b * halfWidth y_min y_max ≤ y 1 :=
          (sqrt_mul_halfWidth_le_upper' hymm.le hb (y 0)).trans hy3.2.1
        have h_rhs : b ≤ √b * y 1 / halfWidth y_min y_max := by
          rw [le_div_iff₀ hw_pos, show b * halfWidth y_min y_max =
            √b * (√b * halfWidth y_min y_max) by rw [← mul_assoc, Real.mul_self_sqrt hb.le]]
          exact mul_le_mul_of_nonneg_left h_ge hb_sqrt.le
        linarith
      · have hr0_r : rZero y_min y_max b (y 0) = √b * (y_max - y 0) :=
          rZero_eq_right ⟨hm, hy3.1.2.le⟩
        have h_ge := hy3.2.1; rw [hr0_r] at h_ge
        rw [le_sub_iff_add_le, div_add' _ _ _ hw_pos.ne', div_le_div_iff_of_pos_right hw_pos]
        have hmul := mul_le_mul_of_nonneg_left h_ge hb_sqrt.le
        have hsq : √b * ((b + 1) / √b * halfWidth y_min y_max -
            √b * (y_max - y 0) / b) =
            (b + 1) * halfWidth y_min y_max - (y_max - y 0) := by
          field_simp [hb.ne', hb_sqrt.ne']; rw [Real.sq_sqrt hb.le]; ring
        have hmid_eq : y 0 - yMid y_min y_max + b * halfWidth y_min y_max =
            (b + 1) * halfWidth y_min y_max - (y_max - y 0) := by
          rw [yMid_def, halfWidth_def]; ring
        linarith
    have heq : (1 - (b + 1 - √b * y 1 / halfWidth y_min y_max)) / 2 -
        (y 0 - yMid y_min y_max) / (2 * halfWidth y_min y_max) =
        (√b * y 1 / halfWidth y_min y_max - b -
          (y 0 - yMid y_min y_max) / halfWidth y_min y_max) / 2 := by ring
    rw [heq]; linarith
  have hw3_nn : 0 ≤ w₃ := by
    dsimp [w₃, w₁, H]
    have h1 : 0 ≤ √b * y 1 / halfWidth y_min y_max - b + (y 0 - yMid y_min y_max) /
        halfWidth y_min y_max := by
      rcases le_total (yMid y_min y_max) (y 0) with hm | hm
      · have h_pos : 0 ≤ (y 0 - yMid y_min y_max) / halfWidth y_min y_max :=
          div_nonneg (sub_nonneg.mpr hm) hw_pos.le
        have h_ge : √b * halfWidth y_min y_max ≤ y 1 :=
          (sqrt_mul_halfWidth_le_upper' hymm.le hb (y 0)).trans hy3.2.1
        have h_rhs : b ≤ √b * y 1 / halfWidth y_min y_max := by
          rw [le_div_iff₀ hw_pos, show b * halfWidth y_min y_max =
            √b * (√b * halfWidth y_min y_max) by rw [← mul_assoc, Real.mul_self_sqrt hb.le]]
          exact mul_le_mul_of_nonneg_left h_ge hb_sqrt.le
        linarith
      · have hr0_l : rZero y_min y_max b (y 0) = √b * (y 0 - y_min) :=
          rZero_eq_left ⟨hy3.1.1.le, hm⟩
        have h_ge := hy3.2.1; rw [hr0_l] at h_ge
        rw [sub_add_eq_add_sub, le_sub_iff_add_le, div_add', zero_add, le_div_iff₀ hw_pos,
          div_mul_cancel₀ _ hw_pos.ne']
        · have hmul := mul_le_mul_of_nonneg_left h_ge hb_sqrt.le
          have hsq : √b * ((b + 1) / √b * halfWidth y_min y_max -
              √b * (y 0 - y_min) / b) =
              (b + 1) * halfWidth y_min y_max - (y 0 - y_min) := by
            field_simp [hb.ne', hb_sqrt.ne']; rw [Real.sq_sqrt hb.le]; ring
          have hmid_eq : b * halfWidth y_min y_max - (y 0 - yMid y_min y_max) =
              (b + 1) * halfWidth y_min y_max - (y 0 - y_min) := by
            rw [yMid_def, halfWidth_def]; ring
          linarith
        · exact hw_pos.ne'
    have heq : (1 - (b + 1 - √b * y 1 / halfWidth y_min y_max)) / 2 +
        (y 0 - yMid y_min y_max) / (2 * halfWidth y_min y_max) =
        (√b * y 1 / halfWidth y_min y_max - b +
          (y 0 - yMid y_min y_max) / halfWidth y_min y_max) / 2 := by ring
    rw [heq]; linarith
  have hsum : w₁ + w₂ + w₃ = 1 := by dsimp [w₂, w₃]; ring
  have hcomb : w₁ • yStar y_min y_max b 1 + w₂ • yStarMin y_min y_max b 1 +
      w₃ • yStarMax y_min y_max b 1 = y := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        yStar_apply_zero, yStarMin_apply_zero, yStarMax_apply_zero]
      dsimp only [w₂, w₃, H]; rw [yMid_def, halfWidth_def]
      field_simp [hw_pos.ne']; ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        yStar_apply_one, yStarMin_apply_one, yStarMax_apply_one]
      dsimp only [w₁, w₂, w₃, H]
      field_simp [hw_pos.ne', hb_sqrt.ne']; rw [Real.sq_sqrt hb.le]; ring
  have hf_star : condensedEnergy b r 0 (yStar y_min y_max b 1) ≤
      (1 / 2 : ℝ) * (yMid y_min y_max ^ 2 + b * H ^ 2) := by
    rw [yStar_def, condensedEnergy_pair, sub_zero, one_mul, mul_pow, Real.sq_sqrt hb.le]
    exact sub_le_self _ (by positivity)
  have hf_min : condensedEnergy b r 0 (yStarMin y_min y_max b 1) =
      (1 / 2 : ℝ) * y_min ^ 2 + ((b + 1) / 2) * H ^ 2 := by
    rw [yStarMin_def, condensedEnergy_pair, sub_zero, hr.eq_zero_left, sub_zero,
      max_eq_right (abs_nonneg _), sq_abs, one_mul]
    field_simp [hb1, hb_sqrt.ne']; rw [Real.sq_sqrt hb.le]; ring
  have hf_max : condensedEnergy b r 0 (yStarMax y_min y_max b 1) =
      (1 / 2 : ℝ) * y_max ^ 2 + ((b + 1) / 2) * H ^ 2 := by
    rw [yStarMax_def, condensedEnergy_pair, sub_zero, hr.eq_zero_right, sub_zero,
      max_eq_right (abs_nonneg _), sq_abs, one_mul]
    field_simp [hb1, hb_sqrt.ne']; rw [Real.sq_sqrt hb.le]; ring
  have hle : w₁ * condensedEnergy b r 0 (yStar y_min y_max b 1) +
      w₂ * condensedEnergy b r 0 (yStarMin y_min y_max b 1) +
      w₃ * condensedEnergy b r 0 (yStarMax y_min y_max b 1) ≤
      w₁ * ((1 / 2 : ℝ) * (yMid y_min y_max ^ 2 + b * H ^ 2)) +
      w₂ * ((1 / 2 : ℝ) * y_min ^ 2 + ((b + 1) / 2) * H ^ 2) +
      w₃ * ((1 / 2 : ℝ) * y_max ^ 2 + ((b + 1) / 2) * H ^ 2) := by
    rw [hf_min, hf_max]; linarith [mul_le_mul_of_nonneg_left hf_star hw1_nn]
  refine ((convexEnvelopeOf_univ_le_three_point hbdd hw1_nn hw2_nn hw3_nn hsum hcomb).trans
    hle).trans_eq ?_
  rw [relaxedEnergy1D_eq_affine_of_mem_relaxY3 hymm hb hy, abs_of_nonneg hy1]
  dsimp only [w₁, w₂, w₃, H]; rw [yMid_def, halfWidth_def]
  field_simp [hb_sqrt.ne', (show y_max - y_min ≠ 0 by linarith)]; ring

private lemma upperBound_relaxY4_pos {y_min y_max b : ℝ} {r : ℝ → ℝ}
    (hymm : y_min < y_max) (hb : 0 < b) (hr : IsAdmissibleDissipation y_min y_max r)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ relaxY4 y_min y_max b) :
    Convex.convexEnvelopeOf Set.univ (condensedEnergy b r 0) y ≤
      relaxedEnergy1D y_min y_max b y := by
  have hb1 : b + 1 ≠ 0 := by linarith
  have hbdd := bddBelow_condensedEnergy hb hr.continuous hr.nonneg
  have hy4 := mem_relaxY4_iff.mp hy
  let t : ℝ := (y 0 - y_min) / (y_max - y_min)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy4.1.1.le) (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hy4.1.2])
  have hcomb : (1 - t) • alphaInfty y_min 1 (y 1) + t • betaInfty y_max 1 (y 1) = y := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        alphaInfty_apply_zero, betaInfty_apply_zero]
      dsimp only [t]; field_simp [(show y_max - y_min ≠ 0 by linarith)]; ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        alphaInfty_apply_one, betaInfty_apply_one]; ring
  have hfa : condensedEnergy b r 0 (alphaInfty y_min 1 (y 1)) =
      (1 / 2 : ℝ) * y_min ^ 2 + (1 / 2 : ℝ) * (b / (b + 1)) * y 1 ^ 2 := by
    rw [alphaInfty_def, one_mul, ← convexLowerBoundG_pair]
    exact condensedEnergy_eqOn_tildeY hb1 hr (mem_tildeY_iff.mpr (Or.inl (by simp)))
  have hfb : condensedEnergy b r 0 (betaInfty y_max 1 (y 1)) =
      (1 / 2 : ℝ) * y_max ^ 2 + (1 / 2 : ℝ) * (b / (b + 1)) * y 1 ^ 2 := by
    rw [betaInfty_def, one_mul, ← convexLowerBoundG_pair]
    exact condensedEnergy_eqOn_tildeY hb1 hr (mem_tildeY_iff.mpr (Or.inr (by simp)))
  refine (convexEnvelopeOf_univ_le_two_point hbdd (sub_nonneg.mpr ht1) (sub_le_self _ ht0)
    (by simpa [sub_sub_cancel] using hcomb)).trans_eq ?_
  rw [hfa, hfb, relaxedEnergy1D_eq_quad_of_mem_relaxY4 hymm hb hy, yMid_def]
  dsimp only [t]; field_simp [(show y_max - y_min ≠ 0 by linarith)]; ring

private lemma even_snd_condensedEnergy (b : ℝ) (r : ℝ → ℝ) (y₁ y₂ : ℝ) :
    condensedEnergy b r 0 (pair y₁ (-y₂)) = condensedEnergy b r 0 (pair y₁ y₂) := by
  simp only [condensedEnergy_pair, sub_zero, abs_neg, neg_sq]

private lemma even_snd_convexEnvelopeOf_condensedEnergy (b : ℝ) (r : ℝ → ℝ) (y₁ y₂ : ℝ) :
    Convex.convexEnvelopeOf Set.univ (condensedEnergy b r 0) (pair y₁ (-y₂)) =
      Convex.convexEnvelopeOf Set.univ (condensedEnergy b r 0) (pair y₁ y₂) := by
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z ↦ pair (z 0) (-z 1)
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun a x ↦ by ext i; fin_cases i <;> simp }
  let refl : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofInvolutive f fun z ↦ by ext i; fin_cases i <;> simp [f]
  have hrefl_apply : ∀ z : EuclideanSpace ℝ (Fin 2), refl z = pair (z 0) (-z 1) := fun _ ↦ rfl
  have hcomp : condensedEnergy b r 0 ∘ refl = condensedEnergy b r 0 := funext fun z ↦ by
    rw [Function.comp_apply, hrefl_apply, even_snd_condensedEnergy, pair_coords_eq]
  have heq := Convex.convexEnvelopeOf_univ_comp_linearEquiv refl (condensedEnergy b r 0)
    (pair y₁ y₂)
  rw [hcomp, hrefl_apply, pair_apply_zero, pair_apply_one] at heq
  exact heq.symm

/-- **Step 2 of Theorem 5.1**: under `IsAdmissibleDissipation`,
`Convex.convexEnvelopeOf Set.univ (condensedEnergy b r 0)` lies pointwise below
`relaxedEnergy1D y_min y_max b` (without requiring `ConditionSmallb`). -/
theorem convexEnvelopeOf_condensedEnergy_le_relaxedEnergy1D {y_min y_max b : ℝ} {r : ℝ → ℝ}
    (hymm : y_min < y_max) (hb : 0 < b) (hr : IsAdmissibleDissipation y_min y_max r)
    (y : EuclideanSpace ℝ (Fin 2)) :
    Convex.convexEnvelopeOf Set.univ (condensedEnergy b r 0) y ≤
      relaxedEnergy1D y_min y_max b y := by
  have hb1 : b + 1 ≠ 0 := by linarith
  have hbdd := bddBelow_condensedEnergy hb hr.continuous hr.nonneg
  have henv := (Convex.isConvexEnvelopeOn_univ_convexEnvelopeOf hbdd).1
  have h_all : y ∈ tildeY y_min y_max ∪ relaxY1 y_min y_max b ∪ relaxY2 y_min y_max b ∪
      relaxY3 y_min y_max b ∪ relaxY4 y_min y_max b := by
    rw [regions5_union_eq_univ]; exact Set.mem_univ y
  rcases h_all with (((hy | hy) | hy) | hy) | hy
  · refine (henv.2 y (Set.mem_univ y)).trans_eq ?_
    rw [condensedEnergy_eqOn_tildeY hb1 hr hy, relaxedEnergy1D_eq_of_mem_tildeY hy,
      convexLowerBoundG_def]
  · refine (henv.2 y (Set.mem_univ y)).trans ?_
    rw [condensedEnergy_def, sub_zero, relaxedEnergy1D_eq_of_mem_relaxY1 hymm.le hy]
    exact sub_le_self _ (by positivity)
  · rcases le_total 0 (y 1) with hy1 | hy1
    · rcases le_total (y 0) (yMid y_min y_max) with hy0 | hy0
      · exact upperBound_relaxY2_left_pos hymm hb hr hy hy0 hy1
      · exact upperBound_relaxY2_right_pos hymm hb hr hy hy0 hy1
    · rw [← pair_coords_eq y, ← even_snd_convexEnvelopeOf_condensedEnergy,
        ← relaxedEnergy1D_pair_neg_right]
      have hy' : pair (y 0) (-y 1) ∈ relaxY2 y_min y_max b := by simpa [mem_relaxY2_iff] using hy
      rcases le_total (y 0) (yMid y_min y_max) with hy0 | hy0
      · exact upperBound_relaxY2_left_pos hymm hb hr hy' (by simpa using hy0)
          (by simpa using neg_nonneg.mpr hy1)
      · exact upperBound_relaxY2_right_pos hymm hb hr hy' (by simpa using hy0)
          (by simpa using neg_nonneg.mpr hy1)
  · rcases le_total 0 (y 1) with hy1 | hy1
    · exact upperBound_relaxY3_pos hymm hb hr hy hy1
    · rw [← pair_coords_eq y, ← even_snd_convexEnvelopeOf_condensedEnergy,
        ← relaxedEnergy1D_pair_neg_right]
      have hy' : pair (y 0) (-y 1) ∈ relaxY3 y_min y_max b := by simpa [mem_relaxY3_iff] using hy
      exact upperBound_relaxY3_pos hymm hb hr hy' (by simpa using neg_nonneg.mpr hy1)
  · exact upperBound_relaxY4_pos hymm hb hr hy

end LaminateUpperBound

/-! ### 3. Step 3, Main Theorem 5.1, Corollary 5.1, and Remark -/

section MainTheoremAndCorollary

/-- **Step 3 of Theorem 5.1**: `relaxedEnergy1D y_min y_max b` is a
pointwise lower bound for `condensedEnergy b (rZero y_min y_max b) 0`. -/
theorem relaxedEnergy1D_le_condensedEnergy_rZero {y_min y_max b : ℝ} (hymm : y_min < y_max)
    (hb : 0 < b) (y : EuclideanSpace ℝ (Fin 2)) :
    relaxedEnergy1D y_min y_max b y ≤ condensedEnergy b (rZero y_min y_max b) 0 y := by
  have hb_sqrt : 0 < √b := Real.sqrt_pos.mpr hb
  have hb1 : b + 1 ≠ 0 := by linarith
  have hw_pos : 0 < halfWidth y_min y_max := halfWidth_pos hymm
  have h_all : y ∈ tildeY y_min y_max ∪ relaxY1 y_min y_max b ∪ relaxY2 y_min y_max b ∪
      relaxY3 y_min y_max b ∪ relaxY4 y_min y_max b := by
    rw [regions5_union_eq_univ]; exact Set.mem_univ y
  rcases h_all with (((hy | hy) | hy) | hy) | hy
  · rw [relaxedEnergy1D_eq_of_mem_tildeY hy,
      condensedEnergy_eqOn_tildeY hb1 (isAdmissibleDissipation_rZero hymm hb) hy,
      convexLowerBoundG_def]
  · rw [relaxedEnergy1D_eq_of_mem_relaxY1 hymm.le hy,
      condensedEnergy_eq_of_mem_regionY0 b
        (mem_regionY0_iff.mpr ⟨mem_relaxY1_imp_mem_Ioo hymm.le hy, mem_relaxY1_iff.mp hy⟩)]
  · rw [relaxedEnergy1D_eq_of_mem_relaxY2 hy, condensedEnergy_def, sub_zero,
      max_eq_right (sub_nonneg.mpr (mem_relaxY2_iff.mp hy).2.1)]
  · rw [relaxedEnergy1D_eq_of_mem_relaxY3 hymm hb hy, condensedEnergy_def, sub_zero]
    have hy3 := mem_relaxY3_iff.mp hy
    have hge : rZero y_min y_max b (y 0) ≤ |y 1| :=
      (rZero_le_upper_sub' hymm.le hb (y 0)).trans hy3.2.1
    rw [max_eq_right (sub_nonneg.mpr hge)]
    have hsq : 0 ≤ (1 / 2 : ℝ) * (b / (b + 1)) *
        (|y 1| - (b + 1) / √b * halfWidth y_min y_max + rZero y_min y_max b (y 0) / b) ^ 2 := by
      positivity
    linarith
  · rw [relaxedEnergy1D_eq_quad_of_mem_relaxY4 hymm hb hy, condensedEnergy_def, sub_zero]
    have hy4 := mem_relaxY4_iff.mp hy
    have hge : rZero y_min y_max b (y 0) ≤ |y 1| :=
      (rZero_le_upper_sub' hymm.le hb (y 0)).trans
        ((sub_le_self _ (div_nonneg (rZero_nonneg _ _ _ _) hb.le)).trans hy4.2.le)
    rw [max_eq_right (sub_nonneg.mpr hge)]
    have hstep1 : (1 / 2 : ℝ) * y 0 ^ 2 + (1 / 2 : ℝ) * (b / (b + 1)) * y 1 ^ 2 +
        (rZero y_min y_max b (y 0) / √b * halfWidth y_min y_max -
          rZero y_min y_max b (y 0) ^ 2 / (2 * (b + 1))) ≤
        (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) -
          (|y 1| - rZero y_min y_max b (y 0)) ^ 2 / (2 * (b + 1)) := by
      have hid : ((1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) -
          (|y 1| - rZero y_min y_max b (y 0)) ^ 2 / (2 * (b + 1))) -
          ((1 / 2 : ℝ) * y 0 ^ 2 + (1 / 2 : ℝ) * (b / (b + 1)) * y 1 ^ 2) =
          (2 * rZero y_min y_max b (y 0) * |y 1| - rZero y_min y_max b (y 0) ^ 2) /
            (2 * (b + 1)) := by
        rw [← sq_abs (y 1)]; field_simp [hb1]; ring
      have hmul := mul_le_mul_of_nonneg_left hy4.2.le
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 2) (rZero_nonneg y_min y_max b (y 0)))
      have hlin : (2 * rZero y_min y_max b (y 0) * ((b + 1) / √b * halfWidth y_min y_max) -
          rZero y_min y_max b (y 0) ^ 2) / (2 * (b + 1)) =
          rZero y_min y_max b (y 0) / √b * halfWidth y_min y_max -
            rZero y_min y_max b (y 0) ^ 2 / (2 * (b + 1)) := by
        field_simp [hb1, hb_sqrt.ne']
      have hdiv := div_le_div_of_nonneg_right
        (sub_le_sub_right hmul (rZero y_min y_max b (y 0) ^ 2))
        (by positivity : (0 : ℝ) ≤ 2 * (b + 1))
      linarith
    have hstep2 : (1 / 2 : ℝ) * (y 0 - y_min) * (y_max - y 0) ≤
        rZero y_min y_max b (y 0) / √b * halfWidth y_min y_max -
          rZero y_min y_max b (y 0) ^ 2 / (2 * (b + 1)) := by
      have hdiv_le : rZero y_min y_max b (y 0) ^ 2 / (2 * (b + 1)) ≤
          rZero y_min y_max b (y 0) ^ 2 / (2 * b) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      have heq_alg : rZero y_min y_max b (y 0) / √b * halfWidth y_min y_max -
          rZero y_min y_max b (y 0) ^ 2 / (2 * b) =
          (1 / 2 : ℝ) * (y 0 - y_min) * (y_max - y 0) := by
        rcases le_total (y 0) (yMid y_min y_max) with hm | hm
        · rw [rZero_eq_left ⟨hy4.1.1.le, hm⟩, halfWidth_def]
          field_simp [hb.ne', hb_sqrt.ne']; rw [Real.sq_sqrt hb.le]; ring
        · rw [rZero_eq_right ⟨hm, hy4.1.2.le⟩, halfWidth_def]
          field_simp [hb.ne', hb_sqrt.ne']; rw [Real.sq_sqrt hb.le]; ring
      linarith
    have hquad_eq : yMid y_min y_max * y 0 - (1 / 2 : ℝ) * y_min * y_max =
        (1 / 2 : ℝ) * y 0 ^ 2 + (1 / 2 : ℝ) * (y 0 - y_min) * (y_max - y 0) := by
      rw [yMid_def]; ring
    linarith

/-- **Theorem 1 (Section 5, `z_n = 0`)**: for `y_min < y_max`, `0 < b`, and
any admissible dissipation function `r` satisfying `ConditionSmallb y_min y_max b r`, the global
convex envelope of `condensedEnergy b r 0` equals `relaxedEnergy1D y_min y_max b`. -/
theorem convexEnvelopeOf_condensedEnergy_eq_relaxedEnergy1D {y_min y_max b : ℝ} {r : ℝ → ℝ}
    (hymm : y_min < y_max) (hb : 0 < b) (hr : IsAdmissibleDissipation y_min y_max r)
    (hsmall : ConditionSmallb y_min y_max b r) :
    Convex.convexEnvelopeOf Set.univ (condensedEnergy b r 0) = relaxedEnergy1D y_min y_max b := by
  ext y
  refine le_antisymm (convexEnvelopeOf_condensedEnergy_le_relaxedEnergy1D hymm hb hr y) ?_
  have hle : ∀ z ∈ Set.univ, relaxedEnergy1D y_min y_max b z ≤ condensedEnergy b r 0 z :=
    fun z _ ↦ (relaxedEnergy1D_le_condensedEnergy_rZero hymm hb z).trans
      (condensedEnergy_mono (by linarith) 0 (rZero_le_of_conditionSmallb hymm hb hr hsmall) z)
  have hmin : Convex.IsConvexMinorantOf Set.univ (condensedEnergy b r 0)
      (relaxedEnergy1D y_min y_max b) :=
    (Convex.isConvexMinorantOf_of_convex convex_univ).mpr
      ⟨convexOn_univ_relaxedEnergy1D hymm hb, hle⟩
  exact Convex.le_convexEnvelopeOf_of_mem hmin (subset_convexHull ℝ Set.univ (Set.mem_univ y))

/-- **Theorem 1 (Section 5, general history `z_n`)**: for arbitrary
`z_n ∈ ℝ`, the global convex envelope of `condensedEnergy b r z_n` equals
`y ↦ relaxedEnergy1D y_min y_max b (pair (y 0) (y 1 - z_n))`. -/
theorem convexEnvelopeOf_condensedEnergy_shift_eq_relaxedEnergy1D {y_min y_max b : ℝ} {r : ℝ → ℝ}
    (hymm : y_min < y_max) (hb : 0 < b) (hr : IsAdmissibleDissipation y_min y_max r)
    (hsmall : ConditionSmallb y_min y_max b r) (z_n : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    Convex.convexEnvelopeOf Set.univ (condensedEnergy b r z_n) y =
      relaxedEnergy1D y_min y_max b (pair (y 0) (y 1 - z_n)) := by
  have hfn : condensedEnergy b r z_n = fun z ↦ condensedEnergy b r 0 (z - pair 0 z_n) :=
    funext (condensedEnergy_shift b r z_n)
  rw [hfn, Convex.convexEnvelopeOf_univ_comp_sub,
    convexEnvelopeOf_condensedEnergy_eq_relaxedEnergy1D hymm hb hr hsmall]
  congr 1; ext i; fin_cases i <;> simp

/-- **Corollary 5.1**: for every admissible dissipation function
`r` satisfying `ConditionSmallb y_min y_max b r` and every `z_n ∈ ℝ`, the relaxed energy
`convexEnvelopeOf Set.univ (condensedEnergy b r z_n)` coincides with
`convexEnvelopeOf Set.univ (condensedEnergy b (rZero y_min y_max b) z_n)`. -/
theorem convexEnvelopeOf_condensedEnergy_eq_rZero {y_min y_max b : ℝ} {r : ℝ → ℝ}
    (hymm : y_min < y_max) (hb : 0 < b) (hr : IsAdmissibleDissipation y_min y_max r)
    (hsmall : ConditionSmallb y_min y_max b r) (z_n : ℝ) :
    Convex.convexEnvelopeOf Set.univ (condensedEnergy b r z_n) =
      Convex.convexEnvelopeOf Set.univ (condensedEnergy b (rZero y_min y_max b) z_n) := by
  have hsmall0 : ConditionSmallb y_min y_max b (rZero y_min y_max b) := by
    rw [conditionSmallb_iff, ← halfWidth_def, ← yMid_def, rZero_mid hymm.le]
  ext y
  rw [convexEnvelopeOf_condensedEnergy_shift_eq_relaxedEnergy1D hymm hb hr hsmall z_n y,
    convexEnvelopeOf_condensedEnergy_shift_eq_relaxedEnergy1D hymm hb
      (isAdmissibleDissipation_rZero hymm hb) hsmall0 z_n y]

/-- **Remark (Section 5, lines 679--681)**: under `ConditionSmallb y_min y_max b r` and concavity
of `r` on `[y_min, y_max]`, `min (r y₁) (rZero y_min y_max b y₁) = rZero y_min y_max b y₁` for
all `y₁ ∈ ℝ`. -/
theorem min_eq_rZero_of_conditionSmallb {y_min y_max b : ℝ} {r : ℝ → ℝ}
    (hymm : y_min < y_max) (hb : 0 < b) (hr : IsAdmissibleDissipation y_min y_max r)
    (hsmall : ConditionSmallb y_min y_max b r) (y₁ : ℝ) :
    min (r y₁) (rZero y_min y_max b y₁) = rZero y_min y_max b y₁ :=
  min_eq_right (rZero_le_of_conditionSmallb hymm hb hr hsmall y₁)

/-- **Remark (Section 5, lines 679--681)**: for every admissible dissipation function `r ∈ ℛ`
(without requiring `ConditionSmallb`), replacing `r` by `min r r₀` leaves the convex envelope
unchanged for every `z_n ∈ ℝ`. -/
theorem convexEnvelopeOf_condensedEnergy_eq_min_rZero {y_min y_max b : ℝ} {r : ℝ → ℝ}
    (hymm : y_min < y_max) (hb : 0 < b) (hr : IsAdmissibleDissipation y_min y_max r)
    (z_n : ℝ) :
    Convex.convexEnvelopeOf Set.univ (condensedEnergy b r z_n) =
      Convex.convexEnvelopeOf Set.univ
        (condensedEnergy b (fun y₁ ↦ min (r y₁) (rZero y_min y_max b y₁)) z_n) := by
  let r' : ℝ → ℝ := fun y₁ ↦ min (r y₁) (rZero y_min y_max b y₁)
  have hr'_cont : Continuous r' := hr.continuous.min (continuous_rZero y_min y_max b)
  have hr'_nn : ∀ y₁, 0 ≤ r' y₁ := fun y₁ ↦ le_min (hr.nonneg y₁) (rZero_nonneg y_min y_max b y₁)
  have henv := (Convex.isConvexEnvelopeOn_univ_convexEnvelopeOf
    (bddBelow_condensedEnergy hb hr.continuous hr.nonneg)).1
  have henv' := (Convex.isConvexEnvelopeOn_univ_convexEnvelopeOf
    (bddBelow_condensedEnergy hb hr'_cont hr'_nn)).1
  have h0 : ∀ y, Convex.convexEnvelopeOf Set.univ (condensedEnergy b r 0) y =
      Convex.convexEnvelopeOf Set.univ (condensedEnergy b r' 0) y := fun y ↦ le_antisymm
    (Convex.le_convexEnvelopeOf_of_mem ((Convex.isConvexMinorantOf_of_convex convex_univ).mpr
      ⟨henv.1, fun z _ ↦ by
        rcases le_total (r (z 0)) (rZero y_min y_max b (z 0)) with hrz | hrz
        · rw [show condensedEnergy b r' 0 z = condensedEnergy b r 0 z by
            simp only [condensedEnergy_def, r', min_eq_left hrz]]
          exact henv.2 z (Set.mem_univ z)
        · rw [show condensedEnergy b r' 0 z = condensedEnergy b (rZero y_min y_max b) 0 z by
            simp only [condensedEnergy_def, r', min_eq_right hrz]]
          exact (convexEnvelopeOf_condensedEnergy_le_relaxedEnergy1D hymm hb hr z).trans
            (relaxedEnergy1D_le_condensedEnergy_rZero hymm hb z)⟩)
      (subset_convexHull ℝ Set.univ (Set.mem_univ y)))
    (Convex.le_convexEnvelopeOf_of_mem ((Convex.isConvexMinorantOf_of_convex convex_univ).mpr
      ⟨henv'.1, fun z _ ↦ (henv'.2 z (Set.mem_univ z)).trans
        (condensedEnergy_mono (by linarith) 0 (fun y₁ ↦ min_le_left _ _) z)⟩)
      (subset_convexHull ℝ Set.univ (Set.mem_univ y)))
  ext y
  have hfn : condensedEnergy b r z_n = fun z ↦ condensedEnergy b r 0 (z - pair 0 z_n) :=
    funext (condensedEnergy_shift b r z_n)
  have hfn' : condensedEnergy b r' z_n = fun z ↦ condensedEnergy b r' 0 (z - pair 0 z_n) :=
    funext (condensedEnergy_shift b r' z_n)
  change Convex.convexEnvelopeOf Set.univ (condensedEnergy b r z_n) y =
    Convex.convexEnvelopeOf Set.univ (condensedEnergy b r' z_n) y
  rw [hfn, hfn', Convex.convexEnvelopeOf_univ_comp_sub, Convex.convexEnvelopeOf_univ_comp_sub, h0]

end MainTheoremAndCorollary

end Papers.arxiv_2212_11783.VariationalPlasticity
