module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suprova Ghosh, Debdas Ghosh, "Generalized
   Hukuhara Weak Subdifferential and its Application on Identifying Optimality Conditions for
   Nonsmooth Interval-valued Functions", arXiv:2210.01387 (v1), https://arxiv.org/abs/2210.01387.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_01387.Preliminaries

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Properties and Existence of the gH-Weak Subdifferential

Formalization of Section 3 (Part A) of `arXiv:2210.01387v1` (`Version9.tex`), covering concrete
subdifferential computations, the supporting-minorant geometric characterization, convexity and
closedness of `∂^w Φ(u)`, counterexamples and repairs for the relation with the `gH`-Fréchet
lower subdifferential, the `gH`-lower Lipschitz characterization of nonemptiness, and the
sum-rule non-equality counterexample.

## Main declarations

* `exampleRetDomain`, `exampleRetIVF`, `ghWeakSubdiff_exampleRet_zero`,
  `ghWeakSubdiff_exampleRet_one`.
* `supportMinorant`, `ivfEpi`, `ivfGraph`, `mem_ghWeakSubdiff_of_supportMinorant_compLe`,
  `nonempty_closure_ivfEpi_inter_ivfGraph_supportMinorant`,
  `supportMinorant_compLe_of_mem_ghWeakSubdiff`,
  `not_supportMinorant_compLe_of_mem_ghWeakSubdiff`.
* `exampleGeomDomain`, `exampleGeomIVF`, `ghWeakSubdiff_exampleGeom_one`.
* `isConvexWeakSubgradSet_ghWeakSubdiff`, `isClosed_ghWeakSubdiff`, `tendsto_mem_ghWeakSubdiff`.
* `not_mem_ghWeakSubdiff_of_mem_ghFrechetLowerSubdiff`,
  `not_mem_ghWeakSubdiff_unit_of_mem_ghFrechetLowerSubdiff`,
  `mem_ghWeakSubdiff_ball_of_mem_ghFrechetLowerSubdiff`, `mem_ghWeakSubdiff_of_global_support`.
* `exampleLogDomain`, `exampleLogIVF`, `isGHLowerLipschitzAt_exampleLogIVF`,
  `isGHLowerLocallyLipschitzAt_exampleLogIVF`.
* `ghWeakSubdiffExt_nonempty_iff_isGHLowerLipschitzExtAt_and_growth`,
  `ghWeakSubdiff_nonempty_tfae`.
* `sumExDomain`, `sumExPhi1`, `sumExPhi2`, `mem_weakSubgradSetAdd_sumEx_not_mem_sum`,
  `mem_sum_not_mem_weakSubgradSetAdd_sumEx`, `weakSubgradSetAdd_ghWeakSubdiff_ne`.

## Source correspondence

* `Version9.tex`:
  * `\label{ret}` -> `ghWeakSubdiff_exampleRet_zero`, `ghWeakSubdiff_exampleRet_one`
  * Geometric Remark & Example (L519–568) -> `supportMinorant`, `ivfEpi`, `ivfGraph`,
    `nonempty_closure_ivfEpi_inter_ivfGraph_supportMinorant`, `ghWeakSubdiff_exampleGeom_one`
  * `\label{opi}` -> `isConvexWeakSubgradSet_ghWeakSubdiff`
  * `\label{opw}` -> `isClosed_ghWeakSubdiff`, `tendsto_mem_ghWeakSubdiff`
  * `\label{cvb1}` -> counterexamples and local/global repairs
  * `\label{logequ_1}`..`\label{inmulog_2}` -> `isGHLowerLipschitzAt_exampleLogIVF`
  * `\label{alg_1}` / `\label{hgfd}` ->
    `ghWeakSubdiffExt_nonempty_iff_isGHLowerLipschitzExtAt_and_growth`
  * Sum-rule counterexample (L945–987) -> `weakSubgradSetAdd_ghWeakSubdiff_ne`
-/

public section

namespace Papers.arxiv_2210_01387

open Filter Set Topology

/-! ### Private Euclidean and interval helpers -/

private lemma norm_finOne (y : EuclideanSpace ℝ (Fin 1)) : ‖y‖ = |y 0| := by
  have h : y = EuclideanSpace.single (0 : Fin 1) (y 0) := by
    ext i
    fin_cases i
    simp
  conv_lhs => rw [h]
  rw [PiLp.norm_single, Real.norm_eq_abs]

private lemma neg_pure (r : ℝ) : -NonemptyInterval.pure r = NonemptyInterval.pure (-r) := by
  ext <;> simp

private lemma compLe_markovSub_of_add_compLe {a z b : NonemptyInterval ℝ}
    (h : NonemptyInterval.compLe (a + z) b) :
    NonemptyInterval.compLe z (NonemptyInterval.markovSub b a) := by
  rw [NonemptyInterval.compLe_def] at h ⊢
  simp only [NonemptyInterval.toProd_add, Prod.fst_add, Prod.snd_add] at h
  simp only [NonemptyInterval.fst_markovSub, NonemptyInterval.snd_markovSub, le_min_iff,
    le_max_iff]
  refine ⟨⟨by linarith [h.1], by linarith [h.2, z.fst_le_snd]⟩, .inr (by linarith [h.2])⟩

private lemma add_compLe_of_compLe_markovSub {a z b : NonemptyInterval ℝ}
    (hlen : a.length ≤ b.length)
    (h : NonemptyInterval.compLe z (NonemptyInterval.markovSub b a)) :
    NonemptyInterval.compLe (a + z) b := by
  rw [NonemptyInterval.compLe_def] at h ⊢
  rw [fst_markovSub_of_length_le hlen, snd_markovSub_of_length_le hlen] at h
  simp only [NonemptyInterval.toProd_add, Prod.fst_add, Prod.snd_add]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma compLe_markovSub_pure_self {a : NonemptyInterval ℝ} {r : ℝ} (hr : 0 ≤ r) :
    NonemptyInterval.compLe (NonemptyInterval.markovSub a (NonemptyInterval.pure r)) a := by
  rw [NonemptyInterval.compLe_def, fst_markovSub_pure, snd_markovSub_pure]
  exact ⟨by linarith, by linarith⟩

private lemma abs_log_sub_log_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log ha0 hab)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, ← Real.log_div hb0.ne' ha0.ne']
    have hdiv := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    have hsub : b / a - 1 = (b - a) / a := by
      field_simp [ha0.ne']
    rw [hsub] at hdiv
    exact hdiv.trans (div_le_self (sub_nonneg.mpr hab) ha)
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb0 hba)),
      abs_of_nonneg (sub_nonneg.mpr hba), ← Real.log_div ha0.ne' hb0.ne']
    have hdiv := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    have hsub : a / b - 1 = (a - b) / b := by
      field_simp [hb0.ne']
    rw [hsub] at hdiv
    exact hdiv.trans (div_le_self (sub_nonneg.mpr hba) hb)

private lemma markovSub_smul_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (C : NonemptyInterval ℝ) :
    NonemptyInterval.markovSub (a • C) (b • C) = (a - b) • C := by
  rw [NonemptyInterval.smul_of_nonneg ha, NonemptyInterval.smul_of_nonneg hb]
  ext
  · change min (a * C.fst - b * C.fst) (a * C.snd - b * C.snd) = ((a - b) • C).fst
    rw [NonemptyInterval.fst_smul]
    simp only [sub_mul]
  · change max (a * C.fst - b * C.fst) (a * C.snd - b * C.snd) = ((a - b) • C).snd
    rw [NonemptyInterval.snd_smul]
    simp only [sub_mul]

/-! ### Example: `y ↦ [y^2, |y|]` on `[-1, 1]` -/

/-- Closed interval domain `[-1, 1]` in `ℝ¹` for the quadratic/absolute-value example. -/
def exampleRetDomain : Set (EuclideanSpace ℝ (Fin 1)) :=
  {y | y 0 ∈ Set.Icc (-1 : ℝ) 1}

/-- Membership characterization for `exampleRetDomain`. -/
@[simp]
theorem mem_exampleRetDomain {y : EuclideanSpace ℝ (Fin 1)} :
    y ∈ exampleRetDomain ↔ -1 ≤ y 0 ∧ y 0 ≤ 1 := by
  change y 0 ∈ Set.Icc (-1 : ℝ) 1 ↔ _
  exact Set.mem_Icc

/-- Interval-valued function extending `y ↦ [y^2, |y|]` on `[-1, 1]` via
`NonemptyInterval.unordered`. -/
def exampleRetIVF (y : EuclideanSpace ℝ (Fin 1)) : NonemptyInterval ℝ :=
  NonemptyInterval.unordered ((y 0) ^ 2) |y 0|

/-- Definitional expansion of `exampleRetIVF`. -/
theorem exampleRetIVF_def (y : EuclideanSpace ℝ (Fin 1)) :
    exampleRetIVF y = NonemptyInterval.unordered ((y 0) ^ 2) |y 0| := by rfl

private lemma exampleRetIVF_eq_of_mem {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ exampleRetDomain) :
    (exampleRetIVF y).fst = (y 0) ^ 2 ∧ (exampleRetIVF y).snd = |y 0| := by
  rw [mem_exampleRetDomain] at hy
  have hle : (y 0) ^ 2 ≤ |y 0| := by
    have habs : |y 0| ≤ 1 := abs_le.mpr hy
    nlinarith [sq_abs (y 0), abs_nonneg (y 0)]
  rw [exampleRetIVF_def, NonemptyInterval.unordered_of_le hle]
  exact ⟨rfl, rfl⟩

/-- Value of `exampleRetIVF` at `0`. -/
theorem exampleRetIVF_zero : exampleRetIVF 0 = 0 := by
  rw [exampleRetIVF_def]
  simp

/-- Value of `exampleRetIVF` at `1`. -/
theorem exampleRetIVF_one : exampleRetIVF (!₂[(1 : ℝ)]) = NonemptyInterval.pure 1 := by
  rw [exampleRetIVF_def]
  simp

/-- Explicit characterization of the `gH`-weak subdifferential of `exampleRetIVF` at `0`. -/
theorem ghWeakSubdiff_exampleRet_zero (G : Fin 1 → NonemptyInterval ℝ)
    (c : {c : ℝ // 0 ≤ c}) :
    (G, c) ∈ ghWeakSubdiff exampleRetIVF exampleRetDomain 0 ↔
      NonemptyInterval.compLe ⟨(-1 - c.1, -c.1), by linarith⟩ (G 0) ∧
        NonemptyInterval.compLe (G 0) ⟨(c.1, 1 + c.1), by linarith⟩ := by
  rw [mem_ghWeakSubdiff, NonemptyInterval.compLe_def, NonemptyInterval.compLe_def]
  change (∀ y ∈ exampleRetDomain, _) ↔ (-1 - c.1 ≤ (G 0).fst ∧ -c.1 ≤ (G 0).snd) ∧
    ((G 0).fst ≤ c.1 ∧ (G 0).snd ≤ 1 + c.1)
  constructor
  · intro h
    have hneg1 : (!₂[(-1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) ∈ exampleRetDomain := by
      rw [mem_exampleRetDomain]
      simp
    have hpos1 : (!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) ∈ exampleRetDomain := by
      rw [mem_exampleRetDomain]
      simp
    have h1 := h (!₂[(-1 : ℝ)]) hneg1
    have h2 := h (!₂[(1 : ℝ)]) hpos1
    rw [exampleRetIVF_zero, NonemptyInterval.markovSub_zero, NonemptyInterval.compLe_def,
      fst_markovSub_pure, snd_markovSub_pure, sub_zero, ivDot_finOne, norm_finOne,
      (exampleRetIVF_eq_of_mem hneg1).1, (exampleRetIVF_eq_of_mem hneg1).2] at h1
    rw [exampleRetIVF_zero, NonemptyInterval.markovSub_zero, NonemptyInterval.compLe_def,
      fst_markovSub_pure, snd_markovSub_pure, sub_zero, ivDot_finOne, norm_finOne,
      (exampleRetIVF_eq_of_mem hpos1).1, (exampleRetIVF_eq_of_mem hpos1).2] at h2
    have h1_eval : (!₂[(-1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) 0 = -1 := by simp
    have h2_eval : (!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by simp
    rw [h1_eval, NonemptyInterval.smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)] at h1
    rw [h2_eval, NonemptyInterval.smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)] at h2
    have hg1_lower : -1 - c.1 ≤ (G 0).fst := by
      have hsnd := h1.2
      norm_num at hsnd
      linarith
    have hg2_upper : (G 0).snd ≤ 1 + c.1 := by
      have hsnd := h2.2
      norm_num at hsnd
      linarith
    have hg1_upper : (G 0).fst ≤ c.1 := by
      by_contra hlt
      push Not at hlt
      set t : ℝ := min (1 : ℝ) (((G 0).fst - c.1) / 2)
      have ht_pos : 0 < t := lt_min zero_lt_one (half_pos (sub_pos.mpr hlt))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      let yt : EuclideanSpace ℝ (Fin 1) := !₂[t]
      have ht_eval : yt 0 = t := by simp [yt]
      have ht_mem : yt ∈ exampleRetDomain := by
        rw [mem_exampleRetDomain, ht_eval]
        exact ⟨by linarith, ht_le1⟩
      have ht := h yt ht_mem
      rw [exampleRetIVF_zero, NonemptyInterval.markovSub_zero, NonemptyInterval.compLe_def,
        fst_markovSub_pure, sub_zero, ivDot_finOne, norm_finOne,
        (exampleRetIVF_eq_of_mem ht_mem).1] at ht
      rw [ht_eval, NonemptyInterval.smul_of_nonneg ht_pos.le, abs_of_pos ht_pos] at ht
      have hfst : t * (G 0).fst - c.1 * t ≤ t ^ 2 := ht.1
      have hdiv : (G 0).fst - c.1 ≤ t := by nlinarith [ht_pos]
      have ht_half : t ≤ ((G 0).fst - c.1) / 2 := min_le_right _ _
      linarith
    have hg2_lower : -c.1 ≤ (G 0).snd := by
      by_contra hlt
      push Not at hlt
      set t : ℝ := min (1 : ℝ) ((-c.1 - (G 0).snd) / 2)
      have ht_pos : 0 < t := lt_min zero_lt_one (half_pos (by linarith))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      let yt : EuclideanSpace ℝ (Fin 1) := !₂[-t]
      have ht_eval : yt 0 = -t := by simp [yt]
      have ht_mem : yt ∈ exampleRetDomain := by
        rw [mem_exampleRetDomain, ht_eval]
        exact ⟨by linarith, by linarith⟩
      have ht := h yt ht_mem
      rw [exampleRetIVF_zero, NonemptyInterval.markovSub_zero, NonemptyInterval.compLe_def,
        fst_markovSub_pure, sub_zero, ivDot_finOne, norm_finOne,
        (exampleRetIVF_eq_of_mem ht_mem).1] at ht
      rw [ht_eval, NonemptyInterval.smul_of_nonpos (by linarith : -t ≤ 0),
        abs_neg, abs_of_pos ht_pos] at ht
      have hfst : -t * (G 0).snd - c.1 * t ≤ (-t) ^ 2 := ht.1
      have hdiv : -(G 0).snd - c.1 ≤ t := by nlinarith [ht_pos]
      have ht_half : t ≤ (-c.1 - (G 0).snd) / 2 := min_le_right _ _
      linarith
    exact ⟨⟨hg1_lower, hg2_lower⟩, ⟨hg1_upper, hg2_upper⟩⟩
  · rintro ⟨⟨hg1_lo, hg2_lo⟩, ⟨hg1_hi, hg2_hi⟩⟩ y hy
    have hy' := hy
    rw [mem_exampleRetDomain] at hy
    rw [exampleRetIVF_zero, NonemptyInterval.markovSub_zero, NonemptyInterval.compLe_def,
      fst_markovSub_pure, snd_markovSub_pure, sub_zero, ivDot_finOne, norm_finOne,
      (exampleRetIVF_eq_of_mem hy').1, (exampleRetIVF_eq_of_mem hy').2]
    rcases le_total 0 (y 0) with hy0 | hy0
    · rw [NonemptyInterval.smul_of_nonneg hy0, abs_of_nonneg hy0]
      exact ⟨by nlinarith [sq_nonneg (y 0)], by nlinarith⟩
    · rw [NonemptyInterval.smul_of_nonpos hy0, abs_of_nonpos hy0]
      exact ⟨by nlinarith [sq_nonneg (y 0)], by nlinarith⟩

/-- Explicit characterization of the `gH`-weak subdifferential of `exampleRetIVF` at `1`. -/
theorem ghWeakSubdiff_exampleRet_one (G : Fin 1 → NonemptyInterval ℝ)
    (c : {c : ℝ // 0 ≤ c}) :
    (G, c) ∈ ghWeakSubdiff exampleRetIVF exampleRetDomain (!₂[(1 : ℝ)]) ↔
      NonemptyInterval.compLe ⟨(1 - c.1, 2 - c.1), by linarith⟩ (G 0) := by
  rw [mem_ghWeakSubdiff, NonemptyInterval.compLe_def]
  change (∀ y ∈ exampleRetDomain, _) ↔ (1 - c.1 ≤ (G 0).fst ∧ 2 - c.1 ≤ (G 0).snd)
  constructor
  · intro h
    have h0mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ exampleRetDomain := by
      rw [mem_exampleRetDomain]
      simp
    have h0 := h 0 h0mem
    rw [exampleRetIVF_one, exampleRetIVF_zero, NonemptyInterval.zero_markovSub_eq_neg,
      NonemptyInterval.compLe_def, fst_markovSub_pure, snd_markovSub_pure, ivDot_finOne,
      norm_finOne] at h0
    have hsub0 : ((0 : EuclideanSpace ℝ (Fin 1)) - !₂[(1 : ℝ)]) 0 = -1 := by simp
    rw [hsub0, NonemptyInterval.smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)] at h0
    have hg1_lo : 1 - c.1 ≤ (G 0).fst := by
      have hsnd := h0.2
      norm_num at hsnd
      linarith
    have hg2_lo : 2 - c.1 ≤ (G 0).snd := by
      by_contra hlt
      push Not at hlt
      set t : ℝ := min (1 : ℝ) ((2 - c.1 - (G 0).snd) / 2)
      have ht_pos : 0 < t := lt_min zero_lt_one (half_pos (by linarith))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      let yt : EuclideanSpace ℝ (Fin 1) := !₂[1 - t]
      have hy0 : yt 0 = 1 - t := by simp [yt]
      have ht_mem : yt ∈ exampleRetDomain := by
        rw [mem_exampleRetDomain, hy0]
        exact ⟨by linarith, by linarith⟩
      have ht := h yt ht_mem
      rw [exampleRetIVF_one, NonemptyInterval.compLe_def, fst_markovSub_pure,
        NonemptyInterval.fst_markovSub, NonemptyInterval.pure_fst, NonemptyInterval.pure_snd,
        (exampleRetIVF_eq_of_mem ht_mem).1, (exampleRetIVF_eq_of_mem ht_mem).2,
        ivDot_finOne, norm_finOne] at ht
      have hsub : (yt - !₂[(1 : ℝ)]) 0 = -t := by simp [yt]
      rw [hsub, hy0, NonemptyInterval.smul_of_nonpos (by linarith : -t ≤ 0),
        abs_neg, abs_of_pos ht_pos] at ht
      have hfst : -t * (G 0).snd - c.1 * t ≤ (1 - t) ^ 2 - 1 := by
        exact ht.1.trans (min_le_left _ _)
      have hdiv : 2 - c.1 - (G 0).snd ≤ t := by nlinarith [ht_pos]
      have ht_half : t ≤ (2 - c.1 - (G 0).snd) / 2 := min_le_right _ _
      linarith
    exact ⟨hg1_lo, hg2_lo⟩
  · rintro ⟨hg1_lo, hg2_lo⟩ y hy
    have hy' := hy
    rw [mem_exampleRetDomain] at hy
    rw [exampleRetIVF_one, NonemptyInterval.compLe_def, fst_markovSub_pure, snd_markovSub_pure,
      NonemptyInterval.fst_markovSub, NonemptyInterval.snd_markovSub, NonemptyInterval.pure_fst,
      NonemptyInterval.pure_snd, (exampleRetIVF_eq_of_mem hy').1, (exampleRetIVF_eq_of_mem hy').2,
      ivDot_finOne, norm_finOne]
    have hsub : (y - !₂[(1 : ℝ)]) 0 = y 0 - 1 := by simp
    have hle0 : y 0 - 1 ≤ 0 := by linarith [hy.2]
    rw [hsub, NonemptyInterval.smul_of_nonpos hle0, abs_of_nonpos hle0]
    have hyle : (y 0) ^ 2 - 1 ≤ |y 0| - 1 := by
      have habs : |y 0| ≤ 1 := abs_le.mpr hy
      nlinarith [sq_abs (y 0), abs_nonneg (y 0)]
    rw [min_eq_left hyle, max_eq_right hyle]
    constructor
    · nlinarith [sq_nonneg (y 0 - 1)]
    · have h_abs : y 0 ≤ |y 0| := le_abs_self (y 0)
      nlinarith

/-! ### Geometric Remark and Example (L519–568) -/

/-- Supporting lower minorant `H(y) = Φ(u) + (G^T ⊙ (y - u) ⊖_{gH} c ‖y - u‖)` associated to
`(G, c)` at `u`. -/
noncomputable def supportMinorant {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (G : Fin n → NonemptyInterval ℝ) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : NonemptyInterval ℝ :=
  Φ u + NonemptyInterval.markovSub (ivDot (y - u) G) (NonemptyInterval.pure (c * ‖y - u‖))

/-- Definitional expansion of `supportMinorant`. -/
theorem supportMinorant_def {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (G : Fin n → NonemptyInterval ℝ) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    supportMinorant Φ u G c y =
      Φ u + NonemptyInterval.markovSub (ivDot (y - u) G)
        (NonemptyInterval.pure (c * ‖y - u‖)) := by rfl

/-- At the base point `u`, the supporting minorant agrees with `Φ u`. -/
@[simp]
theorem supportMinorant_self {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (G : Fin n → NonemptyInterval ℝ) (c : ℝ) :
    supportMinorant Φ u G c u = Φ u := by
  rw [supportMinorant_def]
  simp

/-- Continuity of the supporting minorant `y ↦ supportMinorant Φ u G c y`. -/
@[continuity, fun_prop]
theorem continuous_supportMinorant {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (G : Fin n → NonemptyInterval ℝ) (c : ℝ) :
    Continuous (supportMinorant Φ u G c) := by
  have hsub : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ y - u) :=
    continuous_id.sub continuous_const
  have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ ivDot (y - u) G) :=
    (continuous_ivDot_left G).comp hsub
  have h2 : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
      NonemptyInterval.pure (c * ‖y - u‖)) :=
    NonemptyInterval.continuous_pure.comp (continuous_const.mul (continuous_norm.comp hsub))
  have h3 : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
      NonemptyInterval.markovSub (ivDot (y - u) G) (NonemptyInterval.pure (c * ‖y - u‖))) :=
    NonemptyInterval.continuous_markovSub.comp (h1.prodMk h2)
  have h4 : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
      Φ u + NonemptyInterval.markovSub (ivDot (y - u) G)
        (NonemptyInterval.pure (c * ‖y - u‖))) :=
    NonemptyInterval.continuous_add.comp (continuous_const.prodMk h3)
  exact h4.congr fun y ↦ (supportMinorant_def Φ u G c y).symm

/-- Epigraph `Epi(Φ) = {(y, A) ∈ Y × I(ℝ) | Φ(y) ≤ᵢ A}` of an interval-valued function. -/
def ivfEpi {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n) × NonemptyInterval ℝ) :=
  {p | p.1 ∈ Y ∧ NonemptyInterval.compLe (Φ p.1) p.2}

/-- Graph `Gr(Φ) = {(y, Φ(y)) | y ∈ Y}` of an interval-valued function. -/
def ivfGraph {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n) × NonemptyInterval ℝ) :=
  {p | p.1 ∈ Y ∧ p.2 = Φ p.1}

/-- Membership characterization for `ivfEpi`. -/
@[simp]
theorem mem_ivfEpi {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) × NonemptyInterval ℝ} :
    p ∈ ivfEpi Φ Y ↔ p.1 ∈ Y ∧ NonemptyInterval.compLe (Φ p.1) p.2 := by rfl

/-- Membership characterization for `ivfGraph`. -/
@[simp]
theorem mem_ivfGraph {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) × NonemptyInterval ℝ} :
    p ∈ ivfGraph Φ Y ↔ p.1 ∈ Y ∧ p.2 = Φ p.1 := by rfl

/-- If the supporting minorant `H` satisfies `H(y) ≤ᵢ Φ(y)` for all `y ∈ Y`, then `(G, c)` is a
`gH`-weak subgradient of `Φ` at `u`. -/
theorem mem_ghWeakSubdiff_of_supportMinorant_compLe {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n)}
    {G : Fin n → NonemptyInterval ℝ} {c : {c : ℝ // 0 ≤ c}}
    (h : ∀ y ∈ Y, NonemptyInterval.compLe (supportMinorant Φ u G c.1 y) (Φ y)) :
    (G, c) ∈ ghWeakSubdiff Φ Y u := by
  rw [mem_ghWeakSubdiff]
  intro y hy
  exact compLe_markovSub_of_add_compLe (h y hy)

/-- Epigraph inclusion `Epi(Φ) ⊆ Epi(H)` whenever `H(y) ≤ᵢ Φ(y)` on `Y`. -/
theorem ivfEpi_subset_supportMinorant {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n)}
    {G : Fin n → NonemptyInterval ℝ} {c : ℝ}
    (h : ∀ y ∈ Y, NonemptyInterval.compLe (supportMinorant Φ u G c y) (Φ y)) :
    ivfEpi Φ Y ⊆ ivfEpi (supportMinorant Φ u G c) Y := by
  rintro ⟨y, A⟩ ⟨hy, hle⟩
  exact ⟨hy, NonemptyInterval.compLe_trans (h y hy) hle⟩

/-- When `u ∈ Y`, `(u, Φ u)` witnesses the intersection of `Epi(Φ)` and the graph of any
supporting minorant at `u`. -/
theorem mem_ivfEpi_inter_ivfGraph_supportMinorant {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Y)
    (G : Fin n → NonemptyInterval ℝ) (c : ℝ) :
    (u, Φ u) ∈ ivfEpi Φ Y ∩ ivfGraph (supportMinorant Φ u G c) Y := by
  rw [Set.mem_inter_iff, mem_ivfEpi, mem_ivfGraph]
  exact ⟨⟨hu, NonemptyInterval.compLe_refl _⟩, ⟨hu, (supportMinorant_self Φ u G c).symm⟩⟩

/-- When `u ∈ Y`, the closure of `Epi(Φ)` has nonempty intersection with the graph of any
supporting minorant at `u`. -/
theorem nonempty_closure_ivfEpi_inter_ivfGraph_supportMinorant {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Y)
    (G : Fin n → NonemptyInterval ℝ) (c : ℝ) :
    (closure (ivfEpi Φ Y) ∩ ivfGraph (supportMinorant Φ u G c) Y).Nonempty := by
  have h := mem_ivfEpi_inter_ivfGraph_supportMinorant (Φ := Φ) hu G c
  exact ⟨(u, Φ u), subset_closure h.1, h.2⟩

/-- Converse supporting-minorant inequality under the interval-width monotonicity condition
`w(Φ(u)) ≤ w(Φ(y))` for all `y ∈ Y`. -/
theorem supportMinorant_compLe_of_mem_ghWeakSubdiff {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n)}
    {G : Fin n → NonemptyInterval ℝ} {c : {c : ℝ // 0 ≤ c}}
    (hmem : (G, c) ∈ ghWeakSubdiff Φ Y u)
    (hlen : ∀ y ∈ Y, (Φ u).length ≤ (Φ y).length) :
    ∀ y ∈ Y, NonemptyInterval.compLe (supportMinorant Φ u G c.1 y) (Φ y) := by
  intro y hy
  rw [mem_ghWeakSubdiff] at hmem
  rw [supportMinorant_def]
  exact add_compLe_of_compLe_markovSub (hlen y hy) (hmem y hy)

/-- Counterexample showing the supporting-minorant inequality `H(y) ≤ᵢ Φ(y)` can fail for a
`gH`-weak subgradient when `(Φ y).length < (Φ u).length`. -/
theorem not_supportMinorant_compLe_of_mem_ghWeakSubdiff :
    ∃ (Φ : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ)
      (Y : Set (EuclideanSpace ℝ (Fin 1))) (u : EuclideanSpace ℝ (Fin 1))
      (G : Fin 1 → NonemptyInterval ℝ) (c : {c : ℝ // 0 ≤ c}),
      u ∈ Y ∧ (G, c) ∈ ghWeakSubdiff Φ Y u ∧
        ¬ ∀ y ∈ Y, NonemptyInterval.compLe (supportMinorant Φ u G c.1 y) (Φ y) := by
  let Φ : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ :=
    fun y ↦ NonemptyInterval.unordered (min 1 |y 0|) 2
  let Y : Set (EuclideanSpace ℝ (Fin 1)) := {y | 0 ≤ y 0 ∧ y 0 ≤ 1}
  let G : Fin 1 → NonemptyInterval ℝ := fun _ ↦ ⟨(0, 1), by norm_num⟩
  let c : {c : ℝ // 0 ≤ c} := ⟨0, le_rfl⟩
  refine ⟨Φ, Y, 0, G, c, ⟨by simp, by simp⟩, ?_, ?_⟩
  · rw [mem_ghWeakSubdiff]
    rintro y ⟨hy0, hy1⟩
    have hΦ0 : Φ 0 = ⟨(0, 2), by norm_num⟩ := by
      simp [Φ]
    have hΦy : Φ y = ⟨(y 0, 2), by linarith⟩ := by
      simp [Φ, abs_of_nonneg hy0, min_eq_right hy1]
    rw [hΦ0, hΦy, sub_zero, ivDot_finOne, norm_finOne, NonemptyInterval.compLe_def]
    simp only [c, zero_mul, NonemptyInterval.pure_zero, NonemptyInterval.markovSub_zero,
      NonemptyInterval.smul_of_nonneg hy0, NonemptyInterval.fst_markovSub,
      NonemptyInterval.snd_markovSub]
    change y 0 * (G 0).fst ≤ min (y 0 - 0) (2 - 2) ∧ y 0 * (G 0).snd ≤ max (y 0 - 0) (2 - 2)
    have hG0 : (G 0).fst = 0 ∧ (G 0).snd = 1 := ⟨rfl, rfl⟩
    rw [hG0.1, hG0.2]
    constructor <;> simp [hy0]
  · intro h
    have hy1 : (!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) ∈ Y := by
      change 0 ≤ (!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) 0 ∧
        (!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) 0 ≤ 1
      simp
    have h1 := h (!₂[(1 : ℝ)]) hy1
    rw [supportMinorant_def, sub_zero, ivDot_finOne, norm_finOne, NonemptyInterval.compLe_def]
      at h1
    have hΦ0 : Φ 0 = ⟨(0, 2), by norm_num⟩ := by simp [Φ]
    have hΦ1 : Φ (!₂[(1 : ℝ)]) = ⟨(1, 2), by norm_num⟩ := by simp [Φ]
    have hsnd := h1.2
    rw [hΦ0, hΦ1] at hsnd
    simp [c, G] at hsnd
    linarith

/-- Domain `[-1, 2]` in `ℝ¹` for the geometric supporting-minorant example. -/
def exampleGeomDomain : Set (EuclideanSpace ℝ (Fin 1)) :=
  {y | y 0 ∈ Set.Icc (-1 : ℝ) 2}

/-- Membership characterization for `exampleGeomDomain`. -/
@[simp]
theorem mem_exampleGeomDomain {y : EuclideanSpace ℝ (Fin 1)} :
    y ∈ exampleGeomDomain ↔ -1 ≤ y 0 ∧ y 0 ≤ 2 := by
  change y 0 ∈ Set.Icc (-1 : ℝ) 2 ↔ _
  exact Set.mem_Icc

/-- Interval-valued function equal to `[y^2 - 1, (y - 1)^2]` on `y ≤ 1` and
`[(y - 1)^2, y^2 - 1]` on `1 < y`. -/
def exampleGeomIVF (y : EuclideanSpace ℝ (Fin 1)) : NonemptyInterval ℝ :=
  NonemptyInterval.unordered ((y 0) ^ 2 - 1) ((y 0 - 1) ^ 2)

/-- Definitional expansion of `exampleGeomIVF`. -/
theorem exampleGeomIVF_def (y : EuclideanSpace ℝ (Fin 1)) :
    exampleGeomIVF y = NonemptyInterval.unordered ((y 0) ^ 2 - 1) ((y 0 - 1) ^ 2) := by rfl

private lemma exampleGeomIVF_le_one {y : EuclideanSpace ℝ (Fin 1)} (hy : y 0 ≤ 1) :
    (exampleGeomIVF y).fst = (y 0) ^ 2 - 1 ∧ (exampleGeomIVF y).snd = (y 0 - 1) ^ 2 := by
  have hle : (y 0) ^ 2 - 1 ≤ (y 0 - 1) ^ 2 := by nlinarith
  rw [exampleGeomIVF_def, NonemptyInterval.unordered_of_le hle]
  exact ⟨rfl, rfl⟩

private lemma exampleGeomIVF_one_le {y : EuclideanSpace ℝ (Fin 1)} (hy : 1 ≤ y 0) :
    (exampleGeomIVF y).fst = (y 0 - 1) ^ 2 ∧ (exampleGeomIVF y).snd = (y 0) ^ 2 - 1 := by
  have hle : (y 0 - 1) ^ 2 ≤ (y 0) ^ 2 - 1 := by nlinarith
  rw [exampleGeomIVF_def, NonemptyInterval.unordered_of_ge hle]
  exact ⟨rfl, rfl⟩

/-- Value of `exampleGeomIVF` at `1`. -/
theorem exampleGeomIVF_one : exampleGeomIVF (!₂[(1 : ℝ)]) = 0 := by
  rw [exampleGeomIVF_def]
  simp

/-- Characterization of the `gH`-weak subdifferential of `exampleGeomIVF` at `1`. -/
theorem ghWeakSubdiff_exampleGeom_one (G : Fin 1 → NonemptyInterval ℝ)
    (c : {c : ℝ // 0 ≤ c}) :
    (G, c) ∈ ghWeakSubdiff exampleGeomIVF exampleGeomDomain (!₂[(1 : ℝ)]) ↔
      NonemptyInterval.compLe ⟨(-c.1, 2 - c.1), by linarith⟩ (G 0) ∧
        NonemptyInterval.compLe (G 0) ⟨(c.1, 2 + c.1), by linarith⟩ := by
  rw [mem_ghWeakSubdiff, NonemptyInterval.compLe_def, NonemptyInterval.compLe_def]
  change (∀ y ∈ exampleGeomDomain, _) ↔ (-c.1 ≤ (G 0).fst ∧ 2 - c.1 ≤ (G 0).snd) ∧
    ((G 0).fst ≤ c.1 ∧ (G 0).snd ≤ 2 + c.1)
  constructor
  · intro h
    have hg1_lo : -c.1 ≤ (G 0).fst := by
      by_contra hlt
      push Not at hlt
      set t : ℝ := min (1 : ℝ) ((-c.1 - (G 0).fst) / 2)
      have ht_pos : 0 < t := lt_min zero_lt_one (half_pos (by linarith))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      let yt : EuclideanSpace ℝ (Fin 1) := !₂[1 - t]
      have hy0 : yt 0 = 1 - t := by simp [yt]
      have ht_mem : yt ∈ exampleGeomDomain := by
        rw [mem_exampleGeomDomain, hy0]
        exact ⟨by linarith, by linarith⟩
      have ht := h yt ht_mem
      rw [exampleGeomIVF_one, NonemptyInterval.markovSub_zero, NonemptyInterval.compLe_def,
        snd_markovSub_pure, (exampleGeomIVF_le_one (by linarith)).2,
        ivDot_finOne, norm_finOne] at ht
      have hsub : (yt - !₂[(1 : ℝ)]) 0 = -t := by simp [yt]
      rw [hsub, hy0, NonemptyInterval.smul_of_nonpos (by linarith : -t ≤ 0),
        abs_neg, abs_of_pos ht_pos] at ht
      have hsnd : -t * (G 0).fst - c.1 * t ≤ (1 - t - 1) ^ 2 := ht.2
      have hdiv : -(G 0).fst - c.1 ≤ t := by nlinarith [ht_pos]
      have ht_half : t ≤ (-c.1 - (G 0).fst) / 2 := min_le_right _ _
      linarith
    have hg2_lo : 2 - c.1 ≤ (G 0).snd := by
      by_contra hlt
      push Not at hlt
      set t : ℝ := min (1 : ℝ) ((2 - c.1 - (G 0).snd) / 2)
      have ht_pos : 0 < t := lt_min zero_lt_one (half_pos (by linarith))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      let yt : EuclideanSpace ℝ (Fin 1) := !₂[1 - t]
      have hy0 : yt 0 = 1 - t := by simp [yt]
      have ht_mem : yt ∈ exampleGeomDomain := by
        rw [mem_exampleGeomDomain, hy0]
        exact ⟨by linarith, by linarith⟩
      have ht := h yt ht_mem
      rw [exampleGeomIVF_one, NonemptyInterval.markovSub_zero, NonemptyInterval.compLe_def,
        fst_markovSub_pure, (exampleGeomIVF_le_one (by linarith)).1,
        ivDot_finOne, norm_finOne] at ht
      have hsub : (yt - !₂[(1 : ℝ)]) 0 = -t := by simp [yt]
      rw [hsub, hy0, NonemptyInterval.smul_of_nonpos (by linarith : -t ≤ 0),
        abs_neg, abs_of_pos ht_pos] at ht
      have hfst : -t * (G 0).snd - c.1 * t ≤ (1 - t) ^ 2 - 1 := ht.1
      have hdiv : 2 - c.1 - (G 0).snd ≤ t := by nlinarith [ht_pos]
      have ht_half : t ≤ (2 - c.1 - (G 0).snd) / 2 := min_le_right _ _
      linarith
    have hg1_hi : (G 0).fst ≤ c.1 := by
      by_contra hlt
      push Not at hlt
      set t : ℝ := min (1 : ℝ) (((G 0).fst - c.1) / 2)
      have ht_pos : 0 < t := lt_min zero_lt_one (half_pos (sub_pos.mpr hlt))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      let yt : EuclideanSpace ℝ (Fin 1) := !₂[1 + t]
      have hy0 : yt 0 = 1 + t := by simp [yt]
      have ht_mem : yt ∈ exampleGeomDomain := by
        rw [mem_exampleGeomDomain, hy0]
        exact ⟨by linarith, by linarith⟩
      have ht := h yt ht_mem
      rw [exampleGeomIVF_one, NonemptyInterval.markovSub_zero, NonemptyInterval.compLe_def,
        fst_markovSub_pure, (exampleGeomIVF_one_le (by linarith)).1,
        ivDot_finOne, norm_finOne] at ht
      have hsub : (yt - !₂[(1 : ℝ)]) 0 = t := by simp [yt]
      rw [hsub, hy0, NonemptyInterval.smul_of_nonneg ht_pos.le, abs_of_pos ht_pos] at ht
      have hfst : t * (G 0).fst - c.1 * t ≤ (1 + t - 1) ^ 2 := ht.1
      have hdiv : (G 0).fst - c.1 ≤ t := by nlinarith [ht_pos]
      have ht_half : t ≤ ((G 0).fst - c.1) / 2 := min_le_right _ _
      linarith
    have hg2_hi : (G 0).snd ≤ 2 + c.1 := by
      by_contra hlt
      push Not at hlt
      set t : ℝ := min (1 : ℝ) (((G 0).snd - (2 + c.1)) / 2)
      have ht_pos : 0 < t := lt_min zero_lt_one (half_pos (by linarith))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      let yt : EuclideanSpace ℝ (Fin 1) := !₂[1 + t]
      have hy0 : yt 0 = 1 + t := by simp [yt]
      have ht_mem : yt ∈ exampleGeomDomain := by
        rw [mem_exampleGeomDomain, hy0]
        exact ⟨by linarith, by linarith⟩
      have ht := h yt ht_mem
      rw [exampleGeomIVF_one, NonemptyInterval.markovSub_zero, NonemptyInterval.compLe_def,
        snd_markovSub_pure, (exampleGeomIVF_one_le (by linarith)).2,
        ivDot_finOne, norm_finOne] at ht
      have hsub : (yt - !₂[(1 : ℝ)]) 0 = t := by simp [yt]
      rw [hsub, hy0, NonemptyInterval.smul_of_nonneg ht_pos.le, abs_of_pos ht_pos] at ht
      have hsnd : t * (G 0).snd - c.1 * t ≤ (1 + t) ^ 2 - 1 := ht.2
      have hdiv : (G 0).snd - (2 + c.1) ≤ t := by nlinarith [ht_pos]
      have ht_half : t ≤ ((G 0).snd - (2 + c.1)) / 2 := min_le_right _ _
      linarith
    exact ⟨⟨hg1_lo, hg2_lo⟩, ⟨hg1_hi, hg2_hi⟩⟩
  · rintro ⟨⟨hg1_lo, hg2_lo⟩, ⟨hg1_hi, hg2_hi⟩⟩ y _
    rw [exampleGeomIVF_one, NonemptyInterval.markovSub_zero, NonemptyInterval.compLe_def,
      fst_markovSub_pure, snd_markovSub_pure, ivDot_finOne, norm_finOne]
    have hsub : (y - !₂[(1 : ℝ)]) 0 = y 0 - 1 := by simp
    rw [hsub]
    rcases le_total (y 0) 1 with hy1 | hy1
    · have hyle : y 0 - 1 ≤ 0 := by linarith
      rw [NonemptyInterval.smul_of_nonpos hyle, abs_of_nonpos hyle,
        (exampleGeomIVF_le_one hy1).1, (exampleGeomIVF_le_one hy1).2]
      exact ⟨by nlinarith [sq_nonneg (y 0 - 1)], by nlinarith [sq_nonneg (y 0 - 1)]⟩
    · have hyle : 0 ≤ y 0 - 1 := by linarith
      rw [NonemptyInterval.smul_of_nonneg hyle, abs_of_nonneg hyle,
        (exampleGeomIVF_one_le hy1).1, (exampleGeomIVF_one_le hy1).2]
      exact ⟨by nlinarith [sq_nonneg (y 0 - 1)], by nlinarith [sq_nonneg (y 0 - 1)]⟩

/-- Concrete witness `(([0.25, 1.5]), 0.5) ∈ ∂^w exampleGeomIVF(1)`. -/
theorem exampleGeom_witness_mem :
    ((fun _ : Fin 1 ↦ (⟨(0.25, 1.5), by norm_num⟩ : NonemptyInterval ℝ)),
      (⟨0.5, by norm_num⟩ : {c : ℝ // 0 ≤ c})) ∈
      ghWeakSubdiff exampleGeomIVF exampleGeomDomain (!₂[(1 : ℝ)]) := by
  rw [ghWeakSubdiff_exampleGeom_one, NonemptyInterval.compLe_def, NonemptyInterval.compLe_def]
  norm_num

/-- Epigraph inclusion and non-empty graph intersection for the `exampleGeomIVF` witness. -/
theorem ivfEpi_exampleGeom_subset_supportMinorant :
    ivfEpi exampleGeomIVF exampleGeomDomain ⊆
        ivfEpi (supportMinorant exampleGeomIVF (!₂[(1 : ℝ)])
          (fun _ ↦ (⟨(0.25, 1.5), by norm_num⟩ : NonemptyInterval ℝ)) 0.5)
          exampleGeomDomain ∧
      (!₂[(1 : ℝ)], exampleGeomIVF (!₂[(1 : ℝ)])) ∈
        ivfEpi exampleGeomIVF exampleGeomDomain ∩
          ivfGraph (supportMinorant exampleGeomIVF (!₂[(1 : ℝ)])
            (fun _ ↦ (⟨(0.25, 1.5), by norm_num⟩ : NonemptyInterval ℝ)) 0.5)
            exampleGeomDomain := by
  have hlen : ∀ y ∈ exampleGeomDomain,
      (exampleGeomIVF (!₂[(1 : ℝ)])).length ≤ (exampleGeomIVF y).length := fun y _ ↦ by
    rw [exampleGeomIVF_one, NonemptyInterval.length_zero]
    exact NonemptyInterval.length_nonneg _
  have hsub := supportMinorant_compLe_of_mem_ghWeakSubdiff exampleGeom_witness_mem hlen
  have hu1 : (!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) ∈ exampleGeomDomain := by
    rw [mem_exampleGeomDomain]
    simp
  exact ⟨ivfEpi_subset_supportMinorant hsub,
    mem_ivfEpi_inter_ivfGraph_supportMinorant hu1 _ _⟩

/-! ### Convexity and closedness of `∂^w Φ(u)` -/

/-- The `gH`-weak subdifferential `ghWeakSubdiff Φ Y u` is a convex weak-subgradient set. -/
theorem isConvexWeakSubgradSet_ghWeakSubdiff {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    IsConvexWeakSubgradSet (ghWeakSubdiff Φ Y u) := by
  rw [isConvexWeakSubgradSet_def]
  rintro ⟨G₁, c₁⟩ hp₁ ⟨G₂, c₂⟩ hp₂ β h0 h1
  rw [mem_ghWeakSubdiff] at hp₁ hp₂ ⊢
  intro y hy
  have h1' : 0 ≤ 1 - β := sub_nonneg.mpr h1
  have hdot :
      ivDot (y - u) (weakSubgradPairAdd (weakSubgradPairSmul h0 (G₁, c₁))
          (weakSubgradPairSmul h1' (G₂, c₂))).1 =
        β • ivDot (y - u) G₁ + (1 - β) • ivDot (y - u) G₂ := by
    simp only [weakSubgradPairAdd_fst, weakSubgradPairSmul_fst, ivDot_def,
      NonemptyInterval.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ivVecAdd_apply, ivVecSmul_apply, ivVecSmul_apply, NonemptyInterval.smul_add_real,
      ← NonemptyInterval.mul_smul_real, ← NonemptyInterval.mul_smul_real,
      ← NonemptyInterval.mul_smul_real, ← NonemptyInterval.mul_smul_real, mul_comm β,
      mul_comm (1 - β)]
  have hnorm_eq :
      (weakSubgradPairAdd (weakSubgradPairSmul h0 (G₁, c₁))
          (weakSubgradPairSmul h1' (G₂, c₂))).2.1 * ‖y - u‖ =
        β * (c₁.1 * ‖y - u‖) + (1 - β) * (c₂.1 * ‖y - u‖) := by
    simp only [weakSubgradPairAdd_snd_val, weakSubgradPairSmul_snd_val]
    ring
  rw [hdot, hnorm_eq, markovSub_pure_add,
    ← NonemptyInterval.smul_pure β (c₁.1 * ‖y - u‖),
    ← NonemptyInterval.smul_pure (1 - β) (c₂.1 * ‖y - u‖),
    ← NonemptyInterval.smul_markovSub β,
    ← NonemptyInterval.smul_markovSub (1 - β)]
  have hcomb := compLe_add_of_compLe (compLe_smul_of_nonneg h0 (hp₁ y hy))
    (compLe_smul_of_nonneg h1' (hp₂ y hy))
  have hrhs : β • NonemptyInterval.markovSub (Φ y) (Φ u) +
      (1 - β) • NonemptyInterval.markovSub (Φ y) (Φ u) =
      NonemptyInterval.markovSub (Φ y) (Φ u) := by
    rw [← NonemptyInterval.add_smul_of_mul_nonneg (mul_nonneg h0 h1')]
    simp
  rwa [hrhs] at hcomb

/-- The `gH`-weak subdifferential `ghWeakSubdiff Φ Y u` is closed in
`(Fin n → NonemptyInterval ℝ) × ℝ≥0`. -/
theorem isClosed_ghWeakSubdiff {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    IsClosed (ghWeakSubdiff Φ Y u) := by
  have heq : ghWeakSubdiff Φ Y u =
      ⋂ y ∈ Y, {p : (Fin n → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c} |
        NonemptyInterval.compLe
          (NonemptyInterval.markovSub (ivDot (y - u) p.1)
            (NonemptyInterval.pure (p.2.1 * ‖y - u‖)))
          (NonemptyInterval.markovSub (Φ y) (Φ u))} := by
    ext p
    simp
  rw [heq]
  refine isClosed_biInter fun y _ ↦ ?_
  let P := (Fin n → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c}
  have h1 : Continuous (fun p : P ↦ ivDot (y - u) p.1) :=
    (continuous_ivDot_right (y - u)).comp (continuous_fst : Continuous (Prod.fst : P → _))
  have h2 : Continuous (fun p : P ↦ NonemptyInterval.pure (p.2.1 * ‖y - u‖)) :=
    NonemptyInterval.continuous_pure.comp
      ((continuous_subtype_val.comp (continuous_snd : Continuous (Prod.snd : P → _))).mul
        continuous_const)
  have hcont : Continuous (fun p : P ↦
      NonemptyInterval.markovSub (ivDot (y - u) p.1)
        (NonemptyInterval.pure (p.2.1 * ‖y - u‖))) :=
    NonemptyInterval.continuous_markovSub.comp (h1.prodMk h2)
  exact (isClosed_compLe_left _).preimage hcont

/-- Limit of a convergent sequence in `ghWeakSubdiff Φ Y u` stays in `ghWeakSubdiff Φ Y u`. -/
theorem tendsto_mem_ghWeakSubdiff {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n)}
    {G : ℕ → Fin n → NonemptyInterval ℝ} {c : ℕ → {c : ℝ // 0 ≤ c}}
    {G₀ : Fin n → NonemptyInterval ℝ} {c₀ : {c : ℝ // 0 ≤ c}}
    (hmem : ∀ k, (G k, c k) ∈ ghWeakSubdiff Φ Y u)
    (hG : Tendsto G atTop (𝓝 G₀))
    (hc : Tendsto (fun k ↦ (c k).1) atTop (𝓝 c₀.1)) :
    (G₀, c₀) ∈ ghWeakSubdiff Φ Y u := by
  have htend : Tendsto (fun k ↦ (G k, c k)) atTop (𝓝 (G₀, c₀)) :=
    hG.prodMk_nhds (tendsto_subtype_rng.mpr hc)
  exact (isClosed_ghWeakSubdiff Φ Y u).mem_of_tendsto htend (Filter.Eventually.of_forall hmem)

/-! ### Relation with `gH`-Fréchet lower subdifferential -/

private lemma zero_mem_ghFrechetLowerSubdiff_neg_sq (Y : Set (EuclideanSpace ℝ (Fin 1))) :
    (0 : Fin 1 → NonemptyInterval ℝ) ∈
      ghFrechetLowerSubdiff (fun y ↦ NonemptyInterval.pure (-((y 0) ^ 2))) Y 0 := by
  rw [mem_ghFrechetLowerSubdiff]
  have heq : ∀ y : EuclideanSpace ℝ (Fin 1),
      ((‖y - 0‖⁻¹ • NonemptyInterval.markovSub
          (NonemptyInterval.markovSub (NonemptyInterval.pure (-((y 0) ^ 2)))
            (NonemptyInterval.pure (-(((0 : EuclideanSpace ℝ (Fin 1)) 0) ^ 2))))
          (ivDot (y - 0) (0 : Fin 1 → NonemptyInterval ℝ))).fst : EReal) =
        ((-|y 0| : ℝ) : EReal) := by
    intro y
    simp only [sub_zero, ivDot_zero_right, NonemptyInterval.markovSub_zero, PiLp.zero_apply,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      NonemptyInterval.pure_zero, NonemptyInterval.smul_pure, NonemptyInterval.pure_fst,
      norm_finOne]
    congr 1
    by_cases hy0 : y 0 = 0
    · simp [hy0]
    · have hpos : 0 < |y 0| := abs_pos.mpr hy0
      rw [← sq_abs (y 0)]
      field_simp [hpos.ne']
  have heq2 : ∀ y : EuclideanSpace ℝ (Fin 1),
      ((‖y - 0‖⁻¹ • NonemptyInterval.markovSub
          (NonemptyInterval.markovSub (NonemptyInterval.pure (-((y 0) ^ 2)))
            (NonemptyInterval.pure (-(((0 : EuclideanSpace ℝ (Fin 1)) 0) ^ 2))))
          (ivDot (y - 0) (0 : Fin 1 → NonemptyInterval ℝ))).snd : EReal) =
        ((-|y 0| : ℝ) : EReal) := by
    intro y
    simp only [sub_zero, ivDot_zero_right, NonemptyInterval.markovSub_zero, PiLp.zero_apply,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      NonemptyInterval.pure_zero, NonemptyInterval.smul_pure, NonemptyInterval.pure_snd,
      norm_finOne]
    congr 1
    by_cases hy0 : y 0 = 0
    · simp [hy0]
    · have hpos : 0 < |y 0| := abs_pos.mpr hy0
      rw [← sq_abs (y 0)]
      field_simp [hpos.ne']
  have hlim : Tendsto (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((-|y 0| : ℝ) : EReal))
      (𝓝[Y \ {0}] 0) (𝓝 (0 : EReal)) := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ -|y 0|) :=
      ((continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)).neg)
    have h0 : Tendsto (fun y : EuclideanSpace ℝ (Fin 1) ↦ -|y 0|) (𝓝 0) (𝓝 0) :=
      hcont.tendsto' 0 0 (by simp)
    have h1 := (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp h0
    exact h1.mono_left nhdsWithin_le_nhds
  simp_rw [heq, heq2]
  by_cases hbot : 𝓝[Y \ {0}] 0 = ⊥
  · simp [hbot]
  · have : NeBot (𝓝[Y \ {0}] 0) := ⟨hbot⟩
    exact ⟨hlim.liminf_eq.ge, hlim.liminf_eq.ge⟩

/-- Counterexample showing `G ∈ ∂^-_F Φ(u)` does not globally imply `(G, c) ∈ ∂^w Φ(u)` for any
`c ≥ 0`: `y ↦ [-(y 0)^2, -(y 0)^2]` has `0 ∈ ∂^-_F Φ(0)` on `ℝ¹`, yet `(0, c) ∉ ∂^w Φ(0)` for
every `c ≥ 0`. -/
theorem not_mem_ghWeakSubdiff_of_mem_ghFrechetLowerSubdiff :
    ∃ Φ : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ,
      0 ∈ ghFrechetLowerSubdiff Φ univ 0 ∧
        ∀ c : {c : ℝ // 0 ≤ c}, (0, c) ∉ ghWeakSubdiff Φ univ 0 := by
  refine ⟨fun y ↦ NonemptyInterval.pure (-((y 0) ^ 2)),
    zero_mem_ghFrechetLowerSubdiff_neg_sq univ, fun c hc ↦ ?_⟩
  rw [mem_ghWeakSubdiff] at hc
  have h1 := hc (!₂[c.1 + 1]) (mem_univ _)
  rw [sub_zero, ivDot_zero_right, NonemptyInterval.zero_markovSub_eq_neg, norm_finOne] at h1
  have h0_eval : (!₂[c.1 + 1] : EuclideanSpace ℝ (Fin 1)) 0 = c.1 + 1 := by simp
  have h0_zero : ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 := by simp
  rw [h0_eval, h0_zero] at h1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    NonemptyInterval.pure_zero, NonemptyInterval.markovSub_zero, neg_pure,
    NonemptyInterval.compLe_pure_iff] at h1
  have habs : |c.1 + 1| = c.1 + 1 := abs_of_pos (by linarith [c.2])
  rw [habs] at h1
  nlinarith [c.2]

/-- Even on the bounded domain `[-1, 1]`, `0 ∈ ∂^-_F Φ(0)` does not imply `(0, 0) ∈ ∂^w Φ(0)`
for `y ↦ [-(y 0)^2, -(y 0)^2]`. -/
theorem not_mem_ghWeakSubdiff_unit_of_mem_ghFrechetLowerSubdiff :
    ∃ Φ : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ,
      0 ∈ ghFrechetLowerSubdiff Φ exampleRetDomain 0 ∧
        (0, (⟨0, le_rfl⟩ : {c : ℝ // 0 ≤ c})) ∉ ghWeakSubdiff Φ exampleRetDomain 0 := by
  refine ⟨fun y ↦ NonemptyInterval.pure (-((y 0) ^ 2)),
    zero_mem_ghFrechetLowerSubdiff_neg_sq exampleRetDomain, fun hc ↦ ?_⟩
  rw [mem_ghWeakSubdiff] at hc
  have hy1 : (!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) ∈ exampleRetDomain := by
    rw [mem_exampleRetDomain]
    simp
  have h1 := hc (!₂[(1 : ℝ)]) hy1
  have he1 : (!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by simp
  have he0 : ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 := by simp
  rw [sub_zero, ivDot_zero_right, he1, he0, NonemptyInterval.compLe_def] at h1
  simp at h1
  linarith

/-- Local Fréchet-to-weak subgradient inclusion: if `G ∈ ∂^-_F Φ(u)` and `ε > 0`, then `(G, ε)`
is a `gH`-weak subgradient of `Φ` at `u` on `Y ∩ B(u, δ)` for some `δ > 0`. -/
theorem mem_ghWeakSubdiff_ball_of_mem_ghFrechetLowerSubdiff {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n)}
    {G : Fin n → NonemptyInterval ℝ} {ε : ℝ}
    (hG : G ∈ ghFrechetLowerSubdiff Φ Y u) (hε : 0 < ε) :
    ∃ δ > 0, (G, ⟨ε, hε.le⟩) ∈ ghWeakSubdiff Φ (Y ∩ Metric.ball u δ) u := by
  rw [mem_ghFrechetLowerSubdiff] at hG
  have hlt : ((-ε : ℝ) : EReal) < (0 : EReal) := by
    exact_mod_cast neg_lt_zero.mpr hε
  have hev := Filter.eventually_lt_of_lt_liminf (lt_of_lt_of_le hlt hG.1)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, ?_⟩
  rw [mem_ghWeakSubdiff]
  rintro y ⟨hyY, hyball⟩
  by_cases hyu : y = u
  · subst hyu
    simp [NonemptyInterval.compLe_refl]
  · have hlt_y := hball hyball ⟨hyY, hyu⟩
    rw [EReal.coe_lt_coe_iff] at hlt_y
    have hnorm_pos : 0 < ‖y - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyu)
    have hinv_nonneg : 0 ≤ ‖y - u‖⁻¹ := inv_nonneg.mpr hnorm_pos.le
    rw [NonemptyInterval.smul_of_nonneg hinv_nonneg] at hlt_y
    change -ε < ‖y - u‖⁻¹ * (NonemptyInterval.markovSub
      (NonemptyInterval.markovSub (Φ y) (Φ u)) (ivDot (y - u) G)).fst at hlt_y
    have hmul : -ε * ‖y - u‖ ≤ (NonemptyInterval.markovSub
        (NonemptyInterval.markovSub (Φ y) (Φ u)) (ivDot (y - u) G)).fst := by
      have h1 := mul_le_mul_of_nonneg_left hlt_y.le hnorm_pos.le
      have hinv : ‖y - u‖ * (‖y - u‖⁻¹ * (NonemptyInterval.markovSub
          (NonemptyInterval.markovSub (Φ y) (Φ u)) (ivDot (y - u) G)).fst) =
          (NonemptyInterval.markovSub (NonemptyInterval.markovSub (Φ y) (Φ u))
            (ivDot (y - u) G)).fst := by
        field_simp [hnorm_pos.ne']
      linarith
    have hcomp : NonemptyInterval.compLe (NonemptyInterval.pure (-(ε * ‖y - u‖)))
        (NonemptyInterval.markovSub (NonemptyInterval.markovSub (Φ y) (Φ u))
          (ivDot (y - u) G)) := by
      rw [pure_compLe_iff]
      linarith
    exact markovSub_pure_compLe_of_pure_neg_compLe hcomp

/-- Global linear-support inclusion: if `G^T ⊙ (y - u) ≤ᵢ Φ(y) ⊖_{gH} Φ(u)` for all `y ∈ Y`,
then `(G, c) ∈ ∂^w Φ(u)` for every `c ≥ 0`. -/
theorem mem_ghWeakSubdiff_of_global_support {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n)}
    {G : Fin n → NonemptyInterval ℝ}
    (hG : ∀ y ∈ Y, NonemptyInterval.compLe (ivDot (y - u) G)
      (NonemptyInterval.markovSub (Φ y) (Φ u)))
    (c : {c : ℝ // 0 ≤ c}) :
    (G, c) ∈ ghWeakSubdiff Φ Y u := by
  rw [mem_ghWeakSubdiff]
  intro y hy
  have hsub := compLe_markovSub_pure_self (a := ivDot (y - u) G)
    (mul_nonneg c.2 (norm_nonneg (y - u)))
  exact NonemptyInterval.compLe_trans hsub (hG y hy)

/-! ### Logarithmic `gH`-lower Lipschitz example (`\label{logequ_1}`..`\label{inmulog_2}`) -/

/-- Domain `[1, ∞)` in `ℝ¹` for the logarithmic `gH`-lower Lipschitz example. -/
def exampleLogDomain : Set (EuclideanSpace ℝ (Fin 1)) :=
  {y | 1 ≤ y 0}

/-- Membership characterization for `exampleLogDomain`. -/
@[simp]
theorem mem_exampleLogDomain {y : EuclideanSpace ℝ (Fin 1)} :
    y ∈ exampleLogDomain ↔ 1 ≤ y 0 :=
  Iff.rfl

/-- Interval-valued function `y ↦ log(max 1 y₀) • C` agreeing with `log(y₀) • C` on `[1, ∞)`. -/
noncomputable def exampleLogIVF (C : NonemptyInterval ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    NonemptyInterval ℝ :=
  Real.log (max 1 (y 0)) • C

/-- Definitional expansion of `exampleLogIVF`. -/
theorem exampleLogIVF_def (C : NonemptyInterval ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    exampleLogIVF C y = Real.log (max 1 (y 0)) • C := by rfl

/-- Explicit lower-Lipschitz inequality with constant `C.snd` for `exampleLogIVF` on `[1, ∞)`. -/
theorem compLe_markovSub_exampleLogIVF {C : NonemptyInterval ℝ}
    (hC : NonemptyInterval.compLe 0 C) {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ exampleLogDomain) {y : EuclideanSpace ℝ (Fin 1)}
    (hy : y ∈ exampleLogDomain) :
    NonemptyInterval.compLe (NonemptyInterval.pure (-C.snd * ‖y - u‖))
      (NonemptyInterval.markovSub (exampleLogIVF C y) (exampleLogIVF C u)) := by
  rw [mem_exampleLogDomain] at hu hy
  have hC0 : 0 ≤ C.fst := (NonemptyInterval.compLe_def 0 C).mp hC |>.1
  have hCsnd : 0 ≤ C.snd := hC0.trans C.fst_le_snd
  have hlog_y : 0 ≤ Real.log (y 0) := Real.log_nonneg hy
  have hlog_u : 0 ≤ Real.log (u 0) := Real.log_nonneg hu
  rw [exampleLogIVF_def, exampleLogIVF_def, max_eq_right hy, max_eq_right hu,
    markovSub_smul_of_nonneg hlog_y hlog_u C, pure_compLe_iff, NonemptyInterval.fst_smul,
    norm_finOne]
  have hsub : (y - u) 0 = y 0 - u 0 := by simp
  rw [hsub]
  have hlog_le : |Real.log (y 0) - Real.log (u 0)| ≤ |y 0 - u 0| := abs_log_sub_log_le hy hu
  have hd_ge : -|y 0 - u 0| ≤ Real.log (y 0) - Real.log (u 0) := (abs_le.mp hlog_le).1
  refine le_min ?_ ?_
  · rcases le_total 0 (Real.log (y 0) - Real.log (u 0)) with hd | hd
    · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hCsnd) (abs_nonneg _)).trans
        (mul_nonneg hd hC0)
    · have h1 : -C.snd * |y 0 - u 0| ≤ (Real.log (y 0) - Real.log (u 0)) * C.snd := by
        nlinarith
      have h2 : (Real.log (y 0) - Real.log (u 0)) * C.snd ≤
          (Real.log (y 0) - Real.log (u 0)) * C.fst :=
        mul_le_mul_of_nonpos_left C.fst_le_snd hd
      exact h1.trans h2
  · have h1 : -C.snd * |y 0 - u 0| = C.snd * (-|y 0 - u 0|) := by ring
    rw [h1, mul_comm (Real.log (y 0) - Real.log (u 0)) C.snd]
    exact mul_le_mul_of_nonneg_left hd_ge hCsnd

/-- `exampleLogIVF C` is `gH`-lower Lipschitz at every `u ∈ [1, ∞)` when `0 ≤ᵢ C`. -/
theorem isGHLowerLipschitzAt_exampleLogIVF {C : NonemptyInterval ℝ}
    (hC : NonemptyInterval.compLe 0 C) {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ exampleLogDomain) :
    IsGHLowerLipschitzAt (exampleLogIVF C) exampleLogDomain u := by
  rw [isGHLowerLipschitzAt_def]
  have hCsnd : 0 ≤ C.snd := (NonemptyInterval.compLe_def 0 C).mp hC |>.2
  exact ⟨C.snd, hCsnd, fun y hy ↦ compLe_markovSub_exampleLogIVF hC hu hy⟩

/-- `exampleLogIVF C` is `gH`-lower locally Lipschitz at every `u ∈ [1, ∞)` when `0 ≤ᵢ C`. -/
theorem isGHLowerLocallyLipschitzAt_exampleLogIVF {C : NonemptyInterval ℝ}
    (hC : NonemptyInterval.compLe 0 C) {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ exampleLogDomain) :
    IsGHLowerLocallyLipschitzAt (exampleLogIVF C) exampleLogDomain u := by
  obtain ⟨L, hL, hlip⟩ :=
    (isGHLowerLipschitzAt_def _ _ _).mp (isGHLowerLipschitzAt_exampleLogIVF hC hu)
  rw [isGHLowerLocallyLipschitzAt_def]
  exact ⟨L, hL, univ, Filter.univ_mem, fun y hy ↦ hlip y hy.1⟩

/-! ### Existence of `gH`-weak subgradients (`\label{alg_1}` / `\label{hgfd}`) -/

/-- Characterization of nonemptiness of the extended-interval `gH`-weak subdifferential `∂^w Φ(u)`:
nonemptiness is equivalent to `gH`-lower Lipschitzness at `u`, and also to `gH`-lower local
Lipschitzness at `u` together with a global affine lower bound `-p ‖y‖ + Q ≤ᵢ Φ(y)`. -/
theorem ghWeakSubdiffExt_nonempty_iff_isGHLowerLipschitzExtAt_and_growth {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → ExtendedInterval)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n))
    (Φu : NonemptyInterval ℝ) :
    ((ghWeakSubdiffExt Φ Y u Φu).Nonempty ↔ IsGHLowerLipschitzExtAt Φ Y u Φu) ∧
      (IsGHLowerLipschitzExtAt Φ Y u Φu ↔
        IsGHLowerLocallyLipschitzExtAt Φ Y u Φu ∧
          ∃ (p : ℝ) (Q : NonemptyInterval ℝ), 0 ≤ p ∧
            ∀ y ∈ Y, compLeExt (.finite (Q + NonemptyInterval.pure (-p * ‖y‖))) (Φ y)) := by
  have hab : (ghWeakSubdiffExt Φ Y u Φu).Nonempty → IsGHLowerLipschitzExtAt Φ Y u Φu := by
    rintro ⟨⟨G, c⟩, hmem⟩
    rw [mem_ghWeakSubdiffExt] at hmem
    rw [isGHLowerLipschitzExtAt_def]
    refine ⟨ivVecNorm G + c.1, add_nonneg (ivVecNorm_nonneg G) c.2, fun y hy ↦ ?_⟩
    have hdot := pure_neg_norm_mul_ivVecNorm_compLe_ivDot (y - u) G
    have hsub := compLe_markovSub_right (c := NonemptyInterval.pure (c.1 * ‖y - u‖)) hdot
    rw [NonemptyInterval.markovSub_pure] at hsub
    have heq : -(‖y - u‖ * ivVecNorm G) - c.1 * ‖y - u‖ = -(ivVecNorm G + c.1) * ‖y - u‖ := by
      ring
    rw [heq] at hsub
    exact compLeExt_trans ((compLeExt_finite_iff _ _).mpr hsub) (hmem y hy)
  have hbc : IsGHLowerLipschitzExtAt Φ Y u Φu →
      IsGHLowerLocallyLipschitzExtAt Φ Y u Φu ∧
        ∃ (p : ℝ) (Q : NonemptyInterval ℝ), 0 ≤ p ∧
          ∀ y ∈ Y, compLeExt (.finite (Q + NonemptyInterval.pure (-p * ‖y‖))) (Φ y) := by
    intro hlip
    rw [isGHLowerLipschitzExtAt_def] at hlip
    obtain ⟨L, hL, hbound⟩ := hlip
    refine ⟨?_, L, NonemptyInterval.markovSub Φu (NonemptyInterval.pure (L * ‖u‖)), hL, ?_⟩
    · rw [isGHLowerLocallyLipschitzExtAt_def]
      exact ⟨L, hL, univ, Filter.univ_mem, fun y hy ↦ hbound y hy.1⟩
    · intro y hy
      have hy_bd := hbound y hy
      have htri : ‖y - u‖ ≤ ‖y‖ + ‖u‖ := norm_sub_le y u
      have hle_pure : NonemptyInterval.compLe
          (NonemptyInterval.pure (-(L * ‖y‖ + L * ‖u‖)))
          (NonemptyInterval.pure (-L * ‖y - u‖)) := by
        rw [NonemptyInterval.compLe_pure_iff]
        nlinarith
      have hcomb := compLeExt_trans ((compLeExt_finite_iff _ _).mpr hle_pure) hy_bd
      cases hΦy : Φ y with
      | negInf =>
        rw [hΦy, markovSubExt_negInf] at hcomb
        exact absurd hcomb (not_compLeExt_finite_negInf _)
      | posInf => exact compLeExt_posInf_right _
      | finite a =>
        rw [hΦy, markovSubExt_finite, compLeExt_finite_iff] at hcomb
        rw [compLeExt_finite_iff]
        have hmark := markovSub_pure_compLe_of_pure_neg_compLe hcomb
        have heq : NonemptyInterval.markovSub Φu (NonemptyInterval.pure (L * ‖y‖ + L * ‖u‖)) =
            NonemptyInterval.markovSub Φu (NonemptyInterval.pure (L * ‖u‖)) +
              NonemptyInterval.pure (-L * ‖y‖) := by
          ext
          · change (NonemptyInterval.markovSub Φu (NonemptyInterval.pure (L * ‖y‖ + L * ‖u‖))).fst =
              (NonemptyInterval.markovSub Φu (NonemptyInterval.pure (L * ‖u‖))).fst + (-L * ‖y‖)
            rw [fst_markovSub_pure, fst_markovSub_pure]
            ring
          · change (NonemptyInterval.markovSub Φu (NonemptyInterval.pure (L * ‖y‖ + L * ‖u‖))).snd =
              (NonemptyInterval.markovSub Φu (NonemptyInterval.pure (L * ‖u‖))).snd + (-L * ‖y‖)
            rw [snd_markovSub_pure, snd_markovSub_pure]
            ring
        rwa [heq] at hmark
  have hca : IsGHLowerLocallyLipschitzExtAt Φ Y u Φu ∧
      (∃ (p : ℝ) (Q : NonemptyInterval ℝ), 0 ≤ p ∧
        ∀ y ∈ Y, compLeExt (.finite (Q + NonemptyInterval.pure (-p * ‖y‖))) (Φ y)) →
      (ghWeakSubdiffExt Φ Y u Φu).Nonempty := by
    rintro ⟨hloc, p, Q, hp, hgrowth⟩
    rw [isGHLowerLocallyLipschitzExtAt_def] at hloc
    obtain ⟨L, hL, N, hN, hloc_bd⟩ := hloc
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hN
    let M : ℝ := max 0 (max (Φu.fst - Q.fst) (Φu.snd - Q.snd) + p * ‖u‖)
    have hM : 0 ≤ M := le_max_left _ _
    let c : ℝ := max L (M / r + p)
    have hc : 0 ≤ c := hL.trans (le_max_left _ _)
    refine ⟨(0, ⟨c, hc⟩), ?_⟩
    rw [mem_ghWeakSubdiffExt]
    intro y hy
    simp only [ivDot_zero_right, NonemptyInterval.zero_markovSub_eq_neg, neg_pure]
    by_cases hyr : ‖y - u‖ < r
    · have hyN : y ∈ Y ∩ N := ⟨hy, hball (by simpa [Metric.mem_ball, dist_eq_norm] using hyr)⟩
      have hloc_y := hloc_bd y hyN
      have hle : NonemptyInterval.compLe (NonemptyInterval.pure (-(c * ‖y - u‖)))
          (NonemptyInterval.pure (-L * ‖y - u‖)) := by
        rw [NonemptyInterval.compLe_pure_iff]
        have hLc : L ≤ c := le_max_left _ _
        nlinarith [norm_nonneg (y - u)]
      exact compLeExt_trans ((compLeExt_finite_iff _ _).mpr hle) hloc_y
    · have hyr_le : r ≤ ‖y - u‖ := not_lt.mp hyr
      have hgy := hgrowth y hy
      cases hΦy : Φ y with
      | negInf =>
        rw [hΦy] at hgy
        exact absurd hgy (not_compLeExt_finite_negInf _)
      | posInf =>
        rw [markovSubExt_posInf]
        exact compLeExt_posInf_right _
      | finite a =>
        rw [hΦy, compLeExt_finite_iff, NonemptyInterval.compLe_def] at hgy
        rw [markovSubExt_finite, compLeExt_finite_iff, pure_compLe_iff,
          NonemptyInterval.fst_markovSub, le_min_iff]
        have hynorm : ‖y‖ ≤ ‖y - u‖ + ‖u‖ := by
          simpa [sub_add_cancel] using norm_add_le (y - u) u
        have hM1 : Φu.fst - Q.fst + p * ‖u‖ ≤ M := by
          have h1 : Φu.fst - Q.fst ≤ max (Φu.fst - Q.fst) (Φu.snd - Q.snd) := le_max_left _ _
          have h2 : max (Φu.fst - Q.fst) (Φu.snd - Q.snd) + p * ‖u‖ ≤ M := le_max_right _ _
          linarith
        have hM2 : Φu.snd - Q.snd + p * ‖u‖ ≤ M := by
          have h1 : Φu.snd - Q.snd ≤ max (Φu.fst - Q.fst) (Φu.snd - Q.snd) := le_max_right _ _
          have h2 : max (Φu.fst - Q.fst) (Φu.snd - Q.snd) + p * ‖u‖ ≤ M := le_max_right _ _
          linarith
        have hM_mul : M ≤ (M / r) * ‖y - u‖ := by
          calc M = (M / r) * r := by field_simp [hr.ne']
            _ ≤ (M / r) * ‖y - u‖ :=
              mul_le_mul_of_nonneg_left hyr_le (div_nonneg hM hr.le)
        have hMc : M / r + p ≤ c := le_max_right _ _
        have hmain : -(c * ‖y - u‖) ≤ -M - p * ‖y - u‖ := by
          nlinarith [norm_nonneg (y - u)]
        have hp_norm : p * ‖y‖ ≤ p * ‖y - u‖ + p * ‖u‖ := by nlinarith
        simp only [NonemptyInterval.toProd_add, Prod.fst_add, Prod.snd_add,
          NonemptyInterval.pure_fst, NonemptyInterval.pure_snd] at hgy
        constructor
        · linarith [hgy.1]
        · linarith [hgy.2]
  have hba : IsGHLowerLipschitzExtAt Φ Y u Φu → (ghWeakSubdiffExt Φ Y u Φu).Nonempty :=
    fun h ↦ hca (hbc h)
  exact ⟨⟨hab, hba⟩, ⟨hbc, fun h ↦ hab (hca h)⟩⟩

/-- Three-way equivalence characterizing nonemptiness of the `gH`-weak subdifferential `∂^w Φ(u)`
for finite-valued interval functions `Φ : ℝ^n → I(ℝ)`. -/
theorem ghWeakSubdiff_nonempty_tfae {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    ((ghWeakSubdiff Φ Y u).Nonempty ↔ IsGHLowerLipschitzAt Φ Y u) ∧
      (IsGHLowerLipschitzAt Φ Y u ↔
        IsGHLowerLocallyLipschitzAt Φ Y u ∧
          ∃ (p : ℝ) (Q : NonemptyInterval ℝ), 0 ≤ p ∧
            ∀ y ∈ Y, NonemptyInterval.compLe (Q + NonemptyInterval.pure (-p * ‖y‖)) (Φ y)) := by
  have h := ghWeakSubdiffExt_nonempty_iff_isGHLowerLipschitzExtAt_and_growth
    (fun y ↦ (Φ y : ExtendedInterval)) Y u (Φ u)
  simpa only [ghWeakSubdiffExt_coe, isGHLowerLipschitzExtAt_coe,
    isGHLowerLocallyLipschitzExtAt_coe, compLeExt_finite_iff] using h

/-! ### Sum-rule non-equality counterexample (L945–987) -/

/-- Domain `[-1, 1]` in `ℝ¹` for the sum-rule counterexample. -/
def sumExDomain : Set (EuclideanSpace ℝ (Fin 1)) :=
  {y | y 0 ∈ Set.Icc (-1 : ℝ) 1}

/-- Membership characterization for `sumExDomain`. -/
@[simp]
theorem mem_sumExDomain {y : EuclideanSpace ℝ (Fin 1)} :
    y ∈ sumExDomain ↔ -1 ≤ y 0 ∧ y 0 ≤ 1 := by
  change y 0 ∈ Set.Icc (-1 : ℝ) 1 ↔ _
  exact Set.mem_Icc

/-- First IVF in the sum-rule counterexample: `[-y, (1/2)y]` on `y ≥ 0` and `[-(1/2)y, -y]`
on `y < 0`. -/
noncomputable def sumExPhi1 (y : EuclideanSpace ℝ (Fin 1)) : NonemptyInterval ℝ :=
  if 0 ≤ y 0 then
    NonemptyInterval.unordered (-(y 0)) ((1 / 2 : ℝ) * y 0)
  else
    NonemptyInterval.unordered (-(1 / 2 : ℝ) * y 0) (-(y 0))

/-- Definitional expansion of `sumExPhi1`. -/
theorem sumExPhi1_def (y : EuclideanSpace ℝ (Fin 1)) :
    sumExPhi1 y =
      if 0 ≤ y 0 then
        NonemptyInterval.unordered (-(y 0)) ((1 / 2 : ℝ) * y 0)
      else
        NonemptyInterval.unordered (-(1 / 2 : ℝ) * y 0) (-(y 0)) := by rfl

/-- Second IVF in the sum-rule counterexample: `[y^2, -y + 3]` on `[-1, 1]`. -/
def sumExPhi2 (y : EuclideanSpace ℝ (Fin 1)) : NonemptyInterval ℝ :=
  NonemptyInterval.unordered ((y 0) ^ 2) (-(y 0) + 3)

/-- Definitional expansion of `sumExPhi2`. -/
theorem sumExPhi2_def (y : EuclideanSpace ℝ (Fin 1)) :
    sumExPhi2 y = NonemptyInterval.unordered ((y 0) ^ 2) (-(y 0) + 3) := by rfl

private lemma sumExPhi1_nonneg {y : EuclideanSpace ℝ (Fin 1)} (hy : 0 ≤ y 0) :
    sumExPhi1 y = ⟨(-(y 0), (1 / 2 : ℝ) * y 0), by linarith⟩ := by
  have hle : -(y 0) ≤ (1 / 2 : ℝ) * y 0 := by linarith
  rw [sumExPhi1_def, ite_eq_left_iff.mpr fun h ↦ absurd hy h,
    NonemptyInterval.unordered_of_le hle]

private lemma sumExPhi1_zero : sumExPhi1 0 = 0 := by
  have h0 : 0 ≤ (0 : EuclideanSpace ℝ (Fin 1)) 0 := by simp
  rw [sumExPhi1_nonneg h0]
  ext <;> simp

private lemma sumExPhi1_one :
    sumExPhi1 (!₂[(1 : ℝ)]) = ⟨(-1, (1 / 2 : ℝ)), by norm_num⟩ := by
  have h1 : 0 ≤ (!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) 0 := by simp
  rw [sumExPhi1_nonneg h1]
  ext <;> simp

private lemma sumExPhi1_nonpos {y : EuclideanSpace ℝ (Fin 1)} (hy : y 0 ≤ 0) :
    (sumExPhi1 y).fst = -(1 / 2 : ℝ) * y 0 ∧ (sumExPhi1 y).snd = -(y 0) := by
  rw [sumExPhi1_def]
  split_ifs with h
  · have hy0 : y 0 = 0 := le_antisymm hy h
    simp [hy0]
  · have hle : -(1 / 2 : ℝ) * y 0 ≤ -(y 0) := by linarith
    rw [NonemptyInterval.unordered_of_le hle]
    exact ⟨rfl, rfl⟩

private lemma sumExPhi2_eq_of_mem {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ sumExDomain) :
    (sumExPhi2 y).fst = (y 0) ^ 2 ∧ (sumExPhi2 y).snd = -(y 0) + 3 := by
  rw [mem_sumExDomain] at hy
  have hle : (y 0) ^ 2 ≤ -(y 0) + 3 := by nlinarith
  rw [sumExPhi2_def, NonemptyInterval.unordered_of_le hle]
  exact ⟨rfl, rfl⟩

/-- `([-2, 0.5], 0)` belongs to `∂^w Φ₁(0) ⊕ ∂^w Φ₂(0)` but not to `∂^w (Φ₁ ⊕ Φ₂)(0)`. -/
theorem mem_weakSubgradSetAdd_sumEx_not_mem_sum :
    ((fun _ : Fin 1 ↦ (⟨(-2, 0.5), by norm_num⟩ : NonemptyInterval ℝ)),
      (⟨0, le_rfl⟩ : {c : ℝ // 0 ≤ c})) ∈
      weakSubgradSetAdd (ghWeakSubdiff sumExPhi1 sumExDomain 0)
          (ghWeakSubdiff sumExPhi2 sumExDomain 0) \
        ghWeakSubdiff (fun y ↦ sumExPhi1 y + sumExPhi2 y) sumExDomain 0 := by
  refine ⟨?_, ?_⟩
  · rw [mem_weakSubgradSetAdd]
    let p₁ : (Fin 1 → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c} :=
      (fun _ ↦ ⟨(-1, 0.5), by norm_num⟩, ⟨0, le_rfl⟩)
    let p₂ : (Fin 1 → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c} :=
      (fun _ ↦ ⟨(-1, 0), by norm_num⟩, ⟨0, le_rfl⟩)
    refine ⟨p₁, ?_, p₂, ?_, ?_⟩
    · rw [mem_ghWeakSubdiff]
      intro y _
      rw [sumExPhi1_zero, NonemptyInterval.markovSub_zero, sub_zero, ivDot_finOne, norm_finOne,
        NonemptyInterval.compLe_def]
      simp only [p₁, zero_mul, NonemptyInterval.pure_zero, NonemptyInterval.markovSub_zero]
      rcases le_total 0 (y 0) with hy0 | hy0
      · rw [NonemptyInterval.smul_of_nonneg hy0, sumExPhi1_nonneg hy0]
        exact ⟨by nlinarith, by nlinarith⟩
      · rw [NonemptyInterval.smul_of_nonpos hy0, (sumExPhi1_nonpos hy0).1,
          (sumExPhi1_nonpos hy0).2]
        exact ⟨by nlinarith, by nlinarith⟩
    · rw [mem_ghWeakSubdiff]
      intro y hy
      have hy' := hy
      rw [mem_sumExDomain] at hy
      have h0mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ sumExDomain := by
        rw [mem_sumExDomain]
        simp
      rw [sub_zero, ivDot_finOne, norm_finOne, NonemptyInterval.compLe_def]
      simp only [p₂, zero_mul, NonemptyInterval.pure_zero, NonemptyInterval.markovSub_zero]
      rw [NonemptyInterval.fst_markovSub, NonemptyInterval.snd_markovSub,
        (sumExPhi2_eq_of_mem hy').1, (sumExPhi2_eq_of_mem hy').2,
        (sumExPhi2_eq_of_mem h0mem).1, (sumExPhi2_eq_of_mem h0mem).2]
      have h0_eval : ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 := by simp
      rw [h0_eval]
      rcases le_total 0 (y 0) with hy0 | hy0
      · rw [NonemptyInterval.smul_of_nonneg hy0]
        refine ⟨le_min (by nlinarith) (by nlinarith), ?_⟩
        exact le_max_of_le_left (by nlinarith [sq_nonneg (y 0)])
      · rw [NonemptyInterval.smul_of_nonpos hy0]
        refine ⟨le_min (by nlinarith [sq_nonneg (y 0)]) (by nlinarith), ?_⟩
        exact le_max_of_le_right (by nlinarith)
    · refine Prod.ext (funext fun i ↦ ?_) (Subtype.ext ?_)
      · fin_cases i
        ext <;> simp [p₁, p₂, weakSubgradPairAdd_fst, ivVecAdd_apply]
        norm_num
      · simp [p₁, p₂, weakSubgradPairAdd_snd_val]
  · intro hmem
    rw [mem_ghWeakSubdiff] at hmem
    have hy1 : (!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) ∈ sumExDomain := by
      rw [mem_sumExDomain]
      simp
    have h1 := hmem (!₂[(1 : ℝ)]) hy1
    have h0mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ sumExDomain := by
      rw [mem_sumExDomain]
      simp
    have h1_eval : (!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by simp
    rw [sub_zero, ivDot_finOne, norm_finOne, h1_eval, NonemptyInterval.compLe_def] at h1
    simp only [zero_mul, NonemptyInterval.pure_zero, NonemptyInterval.markovSub_zero] at h1
    have hsnd := h1.2
    rw [NonemptyInterval.snd_markovSub] at hsnd
    have hsum1 : (sumExPhi1 (!₂[(1 : ℝ)]) + sumExPhi2 (!₂[(1 : ℝ)])).fst = 0 ∧
        (sumExPhi1 (!₂[(1 : ℝ)]) + sumExPhi2 (!₂[(1 : ℝ)])).snd = 2.5 := by
      change (sumExPhi1 (!₂[(1 : ℝ)])).fst + (sumExPhi2 (!₂[(1 : ℝ)])).fst = 0 ∧
        (sumExPhi1 (!₂[(1 : ℝ)])).snd + (sumExPhi2 (!₂[(1 : ℝ)])).snd = 2.5
      rw [sumExPhi1_one, (sumExPhi2_eq_of_mem hy1).1, (sumExPhi2_eq_of_mem hy1).2, h1_eval]
      norm_num
    have hsum0 : (sumExPhi1 0 + sumExPhi2 0).fst = 0 ∧
        (sumExPhi1 0 + sumExPhi2 0).snd = 3 := by
      rw [sumExPhi1_zero, zero_add, (sumExPhi2_eq_of_mem h0mem).1,
        (sumExPhi2_eq_of_mem h0mem).2]
      have h0_eval : ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 := by simp
      rw [h0_eval]
      norm_num
    rw [hsum1.1, hsum1.2, hsum0.1, hsum0.2,
      NonemptyInterval.smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)] at hsnd
    norm_num at hsnd

/-- `([-1, -0.5], 0)` belongs to `∂^w (Φ₁ ⊕ Φ₂)(0)` but not to `∂^w Φ₁(0) ⊕ ∂^w Φ₂(0)`. -/
theorem mem_sum_not_mem_weakSubgradSetAdd_sumEx :
    ((fun _ : Fin 1 ↦ (⟨(-1, -0.5), by norm_num⟩ : NonemptyInterval ℝ)),
      (⟨0, le_rfl⟩ : {c : ℝ // 0 ≤ c})) ∈
      ghWeakSubdiff (fun y ↦ sumExPhi1 y + sumExPhi2 y) sumExDomain 0 \
        weakSubgradSetAdd (ghWeakSubdiff sumExPhi1 sumExDomain 0)
          (ghWeakSubdiff sumExPhi2 sumExDomain 0) := by
  refine ⟨?_, ?_⟩
  · rw [mem_ghWeakSubdiff]
    intro y hy
    have hy' := hy
    rw [mem_sumExDomain] at hy
    have h0mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ sumExDomain := by
      rw [mem_sumExDomain]
      simp
    have h0_eval : ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 := by simp
    have hsum0 : (sumExPhi1 0 + sumExPhi2 0).fst = 0 ∧
        (sumExPhi1 0 + sumExPhi2 0).snd = 3 := by
      rw [sumExPhi1_zero, zero_add, (sumExPhi2_eq_of_mem h0mem).1,
        (sumExPhi2_eq_of_mem h0mem).2, h0_eval]
      norm_num
    rw [sub_zero, ivDot_finOne, norm_finOne, NonemptyInterval.compLe_def]
    simp only [zero_mul, NonemptyInterval.pure_zero, NonemptyInterval.markovSub_zero]
    rw [NonemptyInterval.fst_markovSub, NonemptyInterval.snd_markovSub, hsum0.1, hsum0.2]
    rcases le_total 0 (y 0) with hy0 | hy0
    · have hsumy : (sumExPhi1 y + sumExPhi2 y).fst = (y 0) ^ 2 - y 0 ∧
          (sumExPhi1 y + sumExPhi2 y).snd = -(1 / 2 : ℝ) * y 0 + 3 := by
        simp only [NonemptyInterval.toProd_add, Prod.fst_add, Prod.snd_add,
          (sumExPhi2_eq_of_mem hy').1, (sumExPhi2_eq_of_mem hy').2, sumExPhi1_nonneg hy0]
        constructor <;> ring
      rw [hsumy.1, hsumy.2, NonemptyInterval.smul_of_nonneg hy0]
      refine ⟨le_min (by nlinarith [sq_nonneg (y 0)]) (by nlinarith), ?_⟩
      exact le_max_of_le_right (by nlinarith)
    · have hsumy : (sumExPhi1 y + sumExPhi2 y).fst = (y 0) ^ 2 - (1 / 2 : ℝ) * y 0 ∧
          (sumExPhi1 y + sumExPhi2 y).snd = -2 * y 0 + 3 := by
        simp only [NonemptyInterval.toProd_add, Prod.fst_add, Prod.snd_add,
          (sumExPhi2_eq_of_mem hy').1, (sumExPhi2_eq_of_mem hy').2,
          (sumExPhi1_nonpos hy0).1, (sumExPhi1_nonpos hy0).2]
        constructor <;> ring
      rw [hsumy.1, hsumy.2, NonemptyInterval.smul_of_nonpos hy0]
      refine ⟨le_min (by nlinarith [sq_nonneg (y 0)]) (by nlinarith), ?_⟩
      exact le_max_of_le_right (by nlinarith)
  · rintro hmem
    rw [mem_weakSubgradSetAdd] at hmem
    obtain ⟨⟨G₁, c₁⟩, hp₁, ⟨G₂, c₂⟩, hp₂, heq⟩ := hmem
    have hc_sum : c₁.1 + c₂.1 = 0 := by
      have hs := congrArg (fun p : (Fin 1 → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c} ↦ p.2.1) heq
      simpa using hs.symm
    have hc1 : c₁.1 = 0 := by linarith [c₁.2, c₂.2]
    have hc2 : c₂.1 = 0 := by linarith [c₁.2, c₂.2]
    have hy1 : (!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) ∈ sumExDomain := by
      rw [mem_sumExDomain]
      simp
    have hy_neg1 : (!₂[(-1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) ∈ sumExDomain := by
      rw [mem_sumExDomain]
      simp
    have h0mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ sumExDomain := by
      rw [mem_sumExDomain]
      simp
    rw [mem_ghWeakSubdiff] at hp₁ hp₂
    have hp1_1 := hp₁ (!₂[(1 : ℝ)]) hy1
    have hp1_neg1 := hp₁ (!₂[(-1 : ℝ)]) hy_neg1
    have hp2_1 := hp₂ (!₂[(1 : ℝ)]) hy1
    have hp2_neg1 := hp₂ (!₂[(-1 : ℝ)]) hy_neg1
    have e1 : (!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by simp
    have en1 : (!₂[(-1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) 0 = -1 := by simp
    have h0_eval : ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 := by simp
    have hG1_fst : (G₁ 0).fst = -1 := by
      rw [sumExPhi1_zero, NonemptyInterval.markovSub_zero, sub_zero, ivDot_finOne, norm_finOne,
        hc1, sumExPhi1_one, e1, NonemptyInterval.compLe_def] at hp1_1
      rw [sumExPhi1_zero, NonemptyInterval.markovSub_zero, sub_zero, ivDot_finOne, norm_finOne,
        hc1, en1, NonemptyInterval.compLe_def,
        (sumExPhi1_nonpos (by rw [en1]; norm_num)).2, en1] at hp1_neg1
      simp only [zero_mul, NonemptyInterval.pure_zero, NonemptyInterval.markovSub_zero,
        NonemptyInterval.smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)] at hp1_1
      simp only [zero_mul, NonemptyInterval.pure_zero, NonemptyInterval.markovSub_zero,
        NonemptyInterval.smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)] at hp1_neg1
      linarith [hp1_1.1, hp1_neg1.2]
    have hG2_fst : (G₂ 0).fst = -1 := by
      rw [sub_zero, ivDot_finOne, norm_finOne, hc2, e1, NonemptyInterval.compLe_def] at hp2_1
      rw [sub_zero, ivDot_finOne, norm_finOne, hc2, en1, NonemptyInterval.compLe_def] at hp2_neg1
      simp only [zero_mul, NonemptyInterval.pure_zero, NonemptyInterval.markovSub_zero,
        NonemptyInterval.fst_markovSub, NonemptyInterval.snd_markovSub] at hp2_1 hp2_neg1
      rw [(sumExPhi2_eq_of_mem hy1).1, (sumExPhi2_eq_of_mem hy1).2,
        (sumExPhi2_eq_of_mem h0mem).1, (sumExPhi2_eq_of_mem h0mem).2, e1, h0_eval,
        NonemptyInterval.smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)] at hp2_1
      rw [(sumExPhi2_eq_of_mem hy_neg1).1, (sumExPhi2_eq_of_mem hy_neg1).2,
        (sumExPhi2_eq_of_mem h0mem).1, (sumExPhi2_eq_of_mem h0mem).2, en1, h0_eval,
        NonemptyInterval.smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)] at hp2_neg1
      have hle1 : (G₂ 0).fst ≤ -1 := by
        have := hp2_1.1
        norm_num at this
        linarith
      have hle2 : -1 ≤ (G₂ 0).fst := by
        have := hp2_neg1.2
        norm_num at this
        linarith
      linarith
    have hfst := congrArg (fun p : (Fin 1 → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c} ↦
      (p.1 0).fst) heq
    simp only [weakSubgradPairAdd_fst, ivVecAdd_apply, NonemptyInterval.toProd_add,
      Prod.fst_add] at hfst
    rw [hG1_fst, hG2_fst] at hfst
    norm_num at hfst

/-- The Minkowski sum `∂^w Φ₁(0) ⊕ ∂^w Φ₂(0)` and `∂^w (Φ₁ ⊕ Φ₂)(0)` are incomparable and in
particular unequal for `sumExPhi1` and `sumExPhi2`. -/
theorem weakSubgradSetAdd_ghWeakSubdiff_ne :
    weakSubgradSetAdd (ghWeakSubdiff sumExPhi1 sumExDomain 0)
        (ghWeakSubdiff sumExPhi2 sumExDomain 0) ≠
      ghWeakSubdiff (fun y ↦ sumExPhi1 y + sumExPhi2 y) sumExDomain 0 := by
  intro heq
  have h := mem_weakSubgradSetAdd_sumEx_not_mem_sum
  rw [heq] at h
  exact h.2 h.1

end Papers.arxiv_2210_01387
