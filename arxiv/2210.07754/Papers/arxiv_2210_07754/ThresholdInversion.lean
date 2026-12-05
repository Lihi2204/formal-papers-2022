module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Zero-Rate Thresholds and New Capacity Bounds for List-Decoding and List-Recovery",
   arXiv:2210.07754, https://arxiv.org/abs/2210.07754, DOI:
   https://doi.org/10.1109/tit.2024.3430842. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_07754.SchurConvexity

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Strict Monotonicity and Unique Inversion of Zero-Rate Threshold Profiles (`arXiv:2210.07754`)

Formalizes polynomial root-counting strict monotonicity of $g_{q,L,\ell}$ and its lower convex
envelope $\underline{g}_{q,L,\ell}$, boundary values at $w = 0$, continuity of `gPolyLowerEnv` and
`thresholdUpperFun` on $[0, 1]$, and unique threshold inversion on $[0, (q - \ell)/q]$ under
standard Lean axioms for `arXiv:2210.07754`.

## Source correspondence

* `sec-list-dec-qary-ub.tex`,
  `sec-list-rec-ub.tex`, and
  `list-dec-qary-and-list-rec.tex`:
  * Strict monotonicity: `strictAntiOn_gPoly`, `strictMonoOn_gPoly`, `strictAntiOn_gPolyLowerEnv`,
    `strictMonoOn_thresholdFun`, `strictMonoOn_thresholdUpperFun`.
  * Boundary values and strict minimization: `gPolyLowerEnv_zero_eq`, `thresholdFun_zero_eq`,
    `thresholdUpperFun_zero_eq`, `gPoly_threshold_lt_gPolyLowerEnv_of_ne`.
  * Continuity and unique inversion: `continuous_gPoly`, `continuous_thresholdFun`,
    `continuousOn_gPolyLowerEnv`, `continuousOn_thresholdUpperFun`,
    `existsUnique_thresholdFun_eq`, `existsUnique_thresholdUpperFun_eq`.
-/

public section

namespace Papers.arxiv_2210_07754

open Finset Function Real Set

private lemma threshold_mem_Icc_unit'' {q ℓ : ℕ} (hℓq : ℓ < q) :
    ((q - ℓ : ℕ) : ℝ) / q ∈ Set.Icc (0 : ℝ) 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hq0.le,
    (div_le_one hq0).mpr (by exact_mod_cast Nat.sub_le q ℓ)⟩

/-! ### 1. Strict Monotonicity and Unique Threshold Inversion -/

section StrictMonotonicity

private noncomputable def twoBlockCoordPoly (q ℓ : ℕ) (a : Fin q) : Polynomial ℝ :=
  if (a : ℕ) < q - ℓ then
    Polynomial.C (((q - ℓ : ℕ) : ℝ)⁻¹) * Polynomial.X
  else
    Polynomial.C ((ℓ : ℝ)⁻¹) * (1 - Polynomial.X)

private lemma eval_twoBlockCoordPoly (q ℓ : ℕ) (a : Fin q) (w : ℝ) :
    (twoBlockCoordPoly q ℓ a).eval w = twoBlockDist q ℓ w a := by
  dsimp only [twoBlockCoordPoly]
  rw [twoBlockDist_apply]
  split_ifs
  · simp [div_eq_inv_mul]
  · simp [div_eq_inv_mul]

private noncomputable def gPolyPoly (q L ℓ : ℕ) : Polynomial ℝ :=
  ∑ x : Fin L → Fin q,
    Polynomial.C (ellPlur ℓ x : ℝ) * ∏ i : Fin L, twoBlockCoordPoly q ℓ (x i)

private lemma eval_gPolyPoly (q L ℓ : ℕ) (w : ℝ) :
    (gPolyPoly q L ℓ).eval w = gPoly q L ℓ w := by
  rw [gPoly_def, fPoly_def]
  dsimp only [gPolyPoly]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, eval_twoBlockCoordPoly]

private lemma not_constOn_gPoly_Icc {q L ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) (hL : ℓ + 1 ≤ L)
    {u v c : ℝ} (huv : u < v) (hconst : ∀ t ∈ Set.Icc u v, gPoly q L ℓ t = c) : False := by
  let Q : Polynomial ℝ := gPolyPoly q L ℓ - Polynomial.C c
  have hsub : Set.Icc u v ⊆ {t : ℝ | Q.IsRoot t} := fun t ht ↦ by
    change Q.eval t = 0
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_C, eval_gPolyPoly, hconst t ht, sub_self]
  have hQ0 : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q ((Set.Icc_infinite huv).mono hsub)
  have hP_eq : gPolyPoly q L ℓ = Polynomial.C c := sub_eq_zero.mp hQ0
  have hev0 : gPoly q L ℓ 0 = c := by
    rw [← eval_gPolyPoly, hP_eq, Polynomial.eval_C]
  have hev_thr : gPoly q L ℓ (((q - ℓ : ℕ) : ℝ) / q) = c := by
    rw [← eval_gPolyPoly, hP_eq, Polynomial.eval_C]
  have hlt := gPoly_threshold_lt_L hℓ1 hℓq hL
  rw [← gPoly_zero (L := L) hℓ1 hℓq.le, hev0, ← hev_thr] at hlt
  exact hlt.false

/-- On `[0, (q - ℓ)/q]`, `gPoly q L ℓ` is strictly decreasing (`1 ≤ ℓ < q`, `ℓ + 1 ≤ L`). -/
theorem strictAntiOn_gPoly {q L ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) (hL : ℓ + 1 ≤ L) :
    StrictAntiOn (gPoly q L ℓ) (Set.Icc 0 (((q - ℓ : ℕ) : ℝ) / q)) := by
  intro u hu v hv huv
  have hle := antitoneOn_gPoly q L ℓ hℓ1 hℓq hu hv huv.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  refine not_constOn_gPoly_Icc hℓ1 hℓq hL huv (c := gPoly q L ℓ u) fun t ht ↦ ?_
  have ht_mem : t ∈ Set.Icc (0 : ℝ) (((q - ℓ : ℕ) : ℝ) / q) :=
    ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
  have h1 := antitoneOn_gPoly q L ℓ hℓ1 hℓq hu ht_mem ht.1
  have h2 := antitoneOn_gPoly q L ℓ hℓ1 hℓq ht_mem hv ht.2
  linarith

/-- On `[(q - ℓ)/q, 1]`, `gPoly q L ℓ` is strictly increasing (`1 ≤ ℓ < q`, `ℓ + 1 ≤ L`). -/
theorem strictMonoOn_gPoly {q L ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) (hL : ℓ + 1 ≤ L) :
    StrictMonoOn (gPoly q L ℓ) (Set.Icc (((q - ℓ : ℕ) : ℝ) / q) 1) := by
  intro u hu v hv huv
  have hle := monotoneOn_gPoly q L ℓ hℓ1 hℓq hu hv huv.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  refine not_constOn_gPoly_Icc hℓ1 hℓq hL huv (c := gPoly q L ℓ u) fun t ht ↦ ?_
  have ht_mem : t ∈ Set.Icc (((q - ℓ : ℕ) : ℝ) / q) 1 :=
    ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
  have h1 := monotoneOn_gPoly q L ℓ hℓ1 hℓq hu ht_mem ht.1
  have h2 := monotoneOn_gPoly q L ℓ hℓ1 hℓq ht_mem hv ht.2
  linarith

/-- At `w = 0`, the lower convex envelope `gPolyLowerEnv q L ℓ 0` equals `L` (`1 ≤ ℓ ≤ q`). -/
@[simp]
theorem gPolyLowerEnv_zero_eq {q L ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ ≤ q) :
    gPolyLowerEnv q L ℓ 0 = L := by
  let h : ℝ → ℝ := fun w ↦ gPoly q L ℓ 0 - lipConstG q L ℓ * w
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) h := by
    refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [h, smul_eq_mul]
    rw [show a * (gPoly q L ℓ 0 - lipConstG q L ℓ * x) +
        b * (gPoly q L ℓ 0 - lipConstG q L ℓ * y) =
      (a + b) * gPoly q L ℓ 0 - lipConstG q L ℓ * (a * x + b * y) by ring, hab, one_mul]
  have hle : ∀ w ∈ Set.Icc (0 : ℝ) 1, h w ≤ gPoly q L ℓ w := fun w hw ↦ by
    have hlip := abs_gPoly_sub_le_lipConstG q L ℓ ⟨le_rfl, zero_le_one⟩ hw
    rw [zero_sub, abs_neg, abs_of_nonneg hw.1, abs_sub_le_iff] at hlip
    dsimp only [h]
    linarith [hlip.1]
  have hminor : Convex.IsConvexMinorantOf (Set.Icc (0 : ℝ) 1) (gPoly q L ℓ) h :=
    (Convex.isConvexMinorantOf_of_convex (convex_Icc (0 : ℝ) 1)).mpr
      ((Convex.isConvexMinorantOn_def (Set.Icc (0 : ℝ) 1) (gPoly q L ℓ) h).mpr ⟨hconv, hle⟩)
  have h0_le : h 0 ≤ gPolyLowerEnv q L ℓ 0 := by
    rw [gPolyLowerEnv_apply]
    exact Convex.le_convexEnvelopeOf_of_mem hminor
      ((convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).convexHull_eq.symm ▸ ⟨le_rfl, zero_le_one⟩)
  have h0_ge : gPolyLowerEnv q L ℓ 0 ≤ gPoly q L ℓ 0 :=
    gPolyLowerEnv_le_gPoly q L ℓ ⟨le_rfl, zero_le_one⟩
  have hh0 : h 0 = gPoly q L ℓ 0 := by simp [h]
  rw [hh0, gPoly_zero hℓ1 hℓq] at h0_le
  rw [gPoly_zero hℓ1 hℓq] at h0_ge
  exact le_antisymm h0_ge h0_le

/-- At `w = 0`, `thresholdFun q ℓ L 0 = 0` (`1 ≤ ℓ ≤ q`, `1 ≤ L`). -/
@[simp]
theorem thresholdFun_zero_eq {q ℓ L : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ ≤ q) (hL : 1 ≤ L) :
    thresholdFun q ℓ L 0 = 0 := by
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  rw [thresholdFun_def, gPoly_zero hℓ1 hℓq, div_self hL0, sub_self]

/-- At `w = 0`, `thresholdUpperFun q ℓ L 0 = 0` (`1 ≤ ℓ ≤ q`, `1 ≤ L`). -/
@[simp]
theorem thresholdUpperFun_zero_eq {q ℓ L : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ ≤ q) (hL : 1 ≤ L) :
    thresholdUpperFun q ℓ L 0 = 0 := by
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  rw [thresholdUpperFun_def, gPolyLowerEnv_zero_eq hℓ1 hℓq, div_self hL0, sub_self]

/-- Away from `(q - ℓ)/q`, the lower convex envelope `gPolyLowerEnv q L ℓ` is strictly greater
than the global minimum `gPoly q L ℓ ((q - ℓ)/q)` (`1 ≤ ℓ < q`, `ℓ + 1 ≤ L`). -/
theorem gPoly_threshold_lt_gPolyLowerEnv_of_ne {q L ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hL : ℓ + 1 ≤ L) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hne : x ≠ ((q - ℓ : ℕ) : ℝ) / q) :
    gPoly q L ℓ (((q - ℓ : ℕ) : ℝ) / q) < gPolyLowerEnv q L ℓ x := by
  let w₀ : ℝ := ((q - ℓ : ℕ) : ℝ) / q
  have hle := gPoly_threshold_le_gPolyLowerEnv (L := L) hℓ1 hℓq hx
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hx_hull : x ∈ convexHull ℝ (Set.Icc (0 : ℝ) 1) := by
    rw [(convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).convexHull_eq]
    exact hx
  obtain ⟨w, p, hw0, hw1, hpS, hcomb, hval⟩ := Convex.exists_caratheodory_convexEnvelopeOf
    isCompact_Icc (contDiff_gPoly q L ℓ).continuous.continuousOn.lowerSemicontinuousOn hx_hull
  rw [← gPolyLowerEnv_apply, ← heq] at hval
  have hex_i : ∃ i, w i ≠ 0 ∧ p i ≠ w₀ := by
    by_contra! hall
    have hsum_eq : ∑ i, w i • p i = w₀ := by
      have hterm : ∀ i, w i • p i = w i • w₀ := fun i ↦ by
        rcases eq_or_ne (w i) 0 with hwi | hwi
        · simp [hwi]
        · rw [hall i hwi]
      simp_rw [hterm, ← Finset.sum_smul, hw1, one_smul]
    exact hne (hcomb.symm.trans hsum_eq)
  obtain ⟨i₀, hwi₀, hpi₀⟩ := hex_i
  have hwi₀_pos : 0 < w i₀ := lt_of_le_of_ne (hw0 i₀) hwi₀.symm
  have hw₀_mem := threshold_mem_Icc_unit'' hℓq
  have hg_lt : gPoly q L ℓ w₀ < gPoly q L ℓ (p i₀) := by
    rcases lt_or_gt_of_ne hpi₀ with hlt | hgt
    · exact strictAntiOn_gPoly hℓ1 hℓq hL ⟨(hpS i₀).1, hlt.le⟩ ⟨hw₀_mem.1, le_rfl⟩ hlt
    · exact strictMonoOn_gPoly hℓ1 hℓq hL ⟨le_rfl, hw₀_mem.2⟩ ⟨hgt.le, (hpS i₀).2⟩ hgt
  have hdiff_sum : 0 < ∑ i, w i * (gPoly q L ℓ (p i) - gPoly q L ℓ w₀) := by
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact mul_nonneg (hw0 i) (sub_nonneg.mpr (gPoly_threshold_le hℓ1 hℓq (hpS i)))
    · exact mul_pos hwi₀_pos (sub_pos.mpr hg_lt)
  have hdiff_eq : ∑ i, w i * (gPoly q L ℓ (p i) - gPoly q L ℓ w₀) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
    linarith [hval]
  linarith

/-- On `[0, (q - ℓ)/q]`, `gPolyLowerEnv q L ℓ` is strictly decreasing (`1 ≤ ℓ < q`, `ℓ + 1 ≤ L`).
-/
theorem strictAntiOn_gPolyLowerEnv {q L ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) (hL : ℓ + 1 ≤ L) :
    StrictAntiOn (gPolyLowerEnv q L ℓ) (Set.Icc 0 (((q - ℓ : ℕ) : ℝ) / q)) := by
  let w₀ : ℝ := ((q - ℓ : ℕ) : ℝ) / q
  have hw₀_mem := threshold_mem_Icc_unit'' hℓq
  intro u hu v hv huv
  have hu_lt : u < w₀ := huv.trans_le hv.2
  let t : ℝ := (v - u) / (w₀ - u)
  have ht_pos : 0 < t := div_pos (sub_pos.mpr huv) (sub_pos.mpr hu_lt)
  have ht_le : t ≤ 1 := (div_le_one (sub_pos.mpr hu_lt)).mpr (sub_le_sub_right hv.2 u)
  have hv_eq : (1 - t) * u + t * w₀ = v := by
    dsimp only [t]; field_simp [(sub_pos.mpr hu_lt).ne']; ring
  have hcv := (convexOn_gPolyLowerEnv q L ℓ).2 ⟨hu.1, hu.2.trans hw₀_mem.2⟩ hw₀_mem
    (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hcv
  rw [hv_eq] at hcv
  have hmin_lt : gPolyLowerEnv q L ℓ w₀ < gPolyLowerEnv q L ℓ u := by
    rw [show gPolyLowerEnv q L ℓ w₀ = gPoly q L ℓ w₀ from gPolyLowerEnv_threshold_eq hℓ1 hℓq]
    exact gPoly_threshold_lt_gPolyLowerEnv_of_ne hℓ1 hℓq hL
      ⟨hu.1, hu.2.trans hw₀_mem.2⟩ hu_lt.ne
  have hmul : t * gPolyLowerEnv q L ℓ w₀ < t * gPolyLowerEnv q L ℓ u :=
    mul_lt_mul_of_pos_left hmin_lt ht_pos
  have hsum : (1 - t) * gPolyLowerEnv q L ℓ u + t * gPolyLowerEnv q L ℓ u =
      gPolyLowerEnv q L ℓ u := by ring
  linarith

/-- On `[0, (q - ℓ)/q]`, `thresholdFun q ℓ L` is strictly increasing (`1 ≤ ℓ < q`, `ℓ + 1 ≤ L`).
-/
theorem strictMonoOn_thresholdFun {q ℓ L : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) (hL : ℓ + 1 ≤ L) :
    StrictMonoOn (thresholdFun q ℓ L) (Set.Icc 0 (((q - ℓ : ℕ) : ℝ) / q)) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  intro u hu v hv huv
  simp only [thresholdFun_def]
  gcongr
  exact strictAntiOn_gPoly hℓ1 hℓq hL hu hv huv

/-- On `[0, (q - ℓ)/q]`, `thresholdUpperFun q ℓ L` is strictly increasing (`1 ≤ ℓ < q`,
`ℓ + 1 ≤ L`). -/
theorem strictMonoOn_thresholdUpperFun {q ℓ L : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hL : ℓ + 1 ≤ L) :
    StrictMonoOn (thresholdUpperFun q ℓ L) (Set.Icc 0 (((q - ℓ : ℕ) : ℝ) / q)) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  intro u hu v hv huv
  simp only [thresholdUpperFun_def]
  gcongr
  exact strictAntiOn_gPolyLowerEnv hℓ1 hℓq hL hu hv huv

/-- Continuity of `gPoly q L ℓ` on `ℝ`. -/
@[fun_prop]
theorem continuous_gPoly (q L ℓ : ℕ) : Continuous (gPoly q L ℓ) :=
  (contDiff_gPoly q L ℓ).continuous

/-- Continuity of `thresholdFun q ℓ L` on `ℝ`. -/
@[fun_prop]
theorem continuous_thresholdFun (q ℓ L : ℕ) : Continuous (thresholdFun q ℓ L) := by
  rw [funext (thresholdFun_def q ℓ L)]
  fun_prop

/-- Continuity of `gPolyLowerEnv q L ℓ` on `[0, 1]`. -/
theorem continuousOn_gPolyLowerEnv (q L ℓ : ℕ) :
    ContinuousOn (gPolyLowerEnv q L ℓ) (Set.Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  let K : ℝ := lipConstG q L ℓ + 1
  have hK_pos : 0 < K := by dsimp only [K]; linarith [lipConstG_nonneg q L ℓ]
  refine ⟨ε / K, div_pos hε hK_pos, fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hlip := abs_gPolyLowerEnv_sub_le_lipConstG q L ℓ hy hx
  have h1 : lipConstG q L ℓ * |y - x| ≤ K * |y - x| :=
    mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (abs_nonneg _)
  have h2 : K * |y - x| < K * (ε / K) := mul_lt_mul_of_pos_left hdist hK_pos
  have h3 : K * (ε / K) = ε := mul_div_cancel₀ _ hK_pos.ne'
  linarith

/-- Continuity of `thresholdUpperFun q ℓ L` on `[0, 1]`. -/
theorem continuousOn_thresholdUpperFun (q ℓ L : ℕ) :
    ContinuousOn (thresholdUpperFun q ℓ L) (Set.Icc (0 : ℝ) 1) := by
  have hfun : thresholdUpperFun q ℓ L = fun w ↦ 1 - gPolyLowerEnv q L ℓ w / L :=
    funext (thresholdUpperFun_def q ℓ L)
  rw [hfun]
  exact continuousOn_const.sub ((continuousOn_gPolyLowerEnv q L ℓ).div_const _)

/-- Unique inversion of `thresholdFun q ℓ L` on `[0, (q - ℓ)/q]` for every
`r ∈ [0, thresholdVal q ℓ L]` (`1 ≤ ℓ < q`, `ℓ + 1 ≤ L`). -/
theorem existsUnique_thresholdFun_eq {q ℓ L : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hL : ℓ + 1 ≤ L) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (thresholdVal q ℓ L)) :
    ∃! w, w ∈ Set.Icc (0 : ℝ) (((q - ℓ : ℕ) : ℝ) / q) ∧ thresholdFun q ℓ L w = r := by
  let w₀ : ℝ := ((q - ℓ : ℕ) : ℝ) / q
  have hw₀_nn : 0 ≤ w₀ := (threshold_mem_Icc_unit'' hℓq).1
  have hr' : r ∈ Set.Icc (thresholdFun q ℓ L 0) (thresholdFun q ℓ L w₀) := by
    rwa [thresholdFun_zero_eq hℓ1 hℓq.le (by omega), ← thresholdVal_def]
  obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc hw₀_nn
    (continuous_thresholdFun q ℓ L).continuousOn hr'
  refine ⟨w, ⟨hw_mem, hw_eq⟩, fun w' ⟨hw'_mem, hw'_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_thresholdFun hℓ1 hℓq hL).injOn hw'_mem hw_mem (hw'_eq.trans hw_eq.symm)

/-- Unique inversion of `thresholdUpperFun q ℓ L` on `[0, (q - ℓ)/q]` for every
`r ∈ [0, thresholdVal q ℓ L]` (`1 ≤ ℓ < q`, `ℓ + 1 ≤ L`). -/
theorem existsUnique_thresholdUpperFun_eq {q ℓ L : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hL : ℓ + 1 ≤ L) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (thresholdVal q ℓ L)) :
    ∃! w, w ∈ Set.Icc (0 : ℝ) (((q - ℓ : ℕ) : ℝ) / q) ∧ thresholdUpperFun q ℓ L w = r := by
  let w₀ : ℝ := ((q - ℓ : ℕ) : ℝ) / q
  have hw₀_mem := threshold_mem_Icc_unit'' hℓq
  have hsub : Set.Icc (0 : ℝ) w₀ ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc_right hw₀_mem.2
  have hr' : r ∈ Set.Icc (thresholdUpperFun q ℓ L 0) (thresholdUpperFun q ℓ L w₀) := by
    rwa [thresholdUpperFun_zero_eq hℓ1 hℓq.le (by omega), thresholdUpperVal_eq hℓ1 hℓq]
  obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc hw₀_mem.1
    ((continuousOn_thresholdUpperFun q ℓ L).mono hsub) hr'
  refine ⟨w, ⟨hw_mem, hw_eq⟩, fun w' ⟨hw'_mem, hw'_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_thresholdUpperFun hℓ1 hℓq hL).injOn hw'_mem hw_mem (hw'_eq.trans hw_eq.symm)

end StrictMonotonicity

end Papers.arxiv_2210_07754
