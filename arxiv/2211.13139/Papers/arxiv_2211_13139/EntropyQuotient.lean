module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luke Pebody, "Extension of a method of Gilmer", arXiv:2211.13139 (v1),
https://arxiv.org/abs/2211.13139. Original paper copyright (c) 2022 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Quotient of Binary Entropy by Its Argument

Formalization of the quotient `binEntropyDiv x := Real.binEntropy x / x`, its inverse
`binEntropyDivInv`, and the convexity of `x ↦ binEntropyDiv (α * binEntropyDivInv x)`
for `0 < α < 1`, following Section 4 of Luke Pebody's *Extension of a method of Gilmer*
(`arXiv:2211.13139v1`).

## Main declarations

* `Papers.arxiv_2211_13139.binEntropyDiv`: the quotient `Real.binEntropy x / x`, together with
  `binEntropyDiv_def`, `binEntropyDiv_one`, `binEntropyDiv_pos`, and `binEntropyDiv_nonneg`.
* `Papers.arxiv_2211_13139.hasDerivAt_binEntropyDiv`, `continuousOn_binEntropyDiv`,
  `strictAntiOn_binEntropyDiv`, `tendsto_binEntropyDiv_nhdsGT_zero`, `bijOn_binEntropyDiv`, and
  `bijOn_binEntropyDiv_Ioo`: continuity, strict antitonicity, blow-up at `0⁺`, and bijectivity
  of `binEntropyDiv` from `(0, 1]` onto `[0, ∞)` and from `(0, 1)` onto `(0, ∞)`.
* `Papers.arxiv_2211_13139.exists_mem_Ioc_binEntropyDiv_notMem_Ioi`: boundary witness
  `x = 1 ∈ (0, 1]` showing `binEntropyDiv 1 = 0 ∉ (0, ∞)`.
* `Papers.arxiv_2211_13139.binEntropyDivInv`: the inverse function on `[0, ∞)`, with
  `binEntropyDivInv_def`, `binEntropyDivInv_zero`, `binEntropyDivInv_mem`,
  `binEntropyDivInv_mem_Ioo`, `binEntropyDiv_binEntropyDivInv`, `binEntropyDivInv_binEntropyDiv`,
  `binEntropyDivInv_eq_iff`, `strictAntiOn_binEntropyDivInv`, `continuousOn_binEntropyDivInv`, and
  `hasDerivAt_binEntropyDivInv`.
* `Papers.arxiv_2211_13139.strictConvexOn_binEntropyDiv_mul_binEntropyDivInv` and
  `Papers.arxiv_2211_13139.convexOn_binEntropyDiv_mul_binEntropyDivInv`: strict convexity and
  convexity of `x ↦ binEntropyDiv (α * binEntropyDivInv x)` on `[0, ∞)` for `0 < α < 1`.

## Source correspondence

Formalizes Section 4 of `GilmerPaper.tex` (`arXiv:2211.13139v1`):
* `\label{L:kamelion}` (`GilmerPaper.tex:107-109`): `hasDerivAt_binEntropyDiv`,
  `continuousOn_binEntropyDiv`, `strictAntiOn_binEntropyDiv`, `tendsto_binEntropyDiv_nhdsGT_zero`,
  `bijOn_binEntropyDiv`, and `bijOn_binEntropyDiv_Ioo`.
* Inverse `g` (`GilmerPaper.tex:116-118`): `binEntropyDivInv` and its inverse, monotonicity,
  continuity, and derivative lemmas (`hasDerivAt_binEntropyDivInv`).
* `\label{L:peri}` (`GilmerPaper.tex:120-122`):
  `strictConvexOn_binEntropyDiv_mul_binEntropyDivInv` and
  `convexOn_binEntropyDiv_mul_binEntropyDivInv`.

## Formalization notes

* Under `\label{L:kamelion}` (`GilmerPaper.tex:108`), the source states that `f(x) = H(x) / x` is
  onto from `(0, 1]` to `(0, \infty)`. At the endpoint `x = 1`, `f(1) = H(1) / 1 = 0 \notin
  (0, \infty)` (`exists_mem_Ioc_binEntropyDiv_notMem_Ioi`), so the bijection maps `(0, 1]` onto
  `[0, \infty)` (`bijOn_binEntropyDiv`) and restricts to a bijection from `(0, 1)` onto
  `(0, \infty)` (`bijOn_binEntropyDiv_Ioo`).
-/

@[expose] public section

namespace Papers.arxiv_2211_13139

open Filter Set Real
open scoped Topology

/-- The binary entropy quotient `x ↦ Real.binEntropy x / x`. -/
noncomputable def binEntropyDiv (x : ℝ) : ℝ := binEntropy x / x

/-- Definitional unfolding of `binEntropyDiv`. -/
lemma binEntropyDiv_def (x : ℝ) : binEntropyDiv x = binEntropy x / x := rfl

/-- At `x = 1`, `binEntropyDiv 1 = 0`. -/
@[simp]
lemma binEntropyDiv_one : binEntropyDiv 1 = 0 := by
  simp [binEntropyDiv]

/-- On `(0, 1)`, `binEntropyDiv` is strictly positive. -/
lemma binEntropyDiv_pos {x : ℝ} (hx : x ∈ Ioo 0 1) : 0 < binEntropyDiv x :=
  div_pos (binEntropy_pos hx.1 hx.2) hx.1

/-- On `(0, 1]`, `binEntropyDiv` is nonnegative. -/
lemma binEntropyDiv_nonneg {x : ℝ} (hx : x ∈ Ioc 0 1) : 0 ≤ binEntropyDiv x :=
  div_nonneg (binEntropy_nonneg hx.1.le hx.2) hx.1.le

/-- Derivative of `binEntropyDiv` at `x ∉ {0, 1}` is `Real.log (1 - x) / x ^ 2`. -/
lemma hasDerivAt_binEntropyDiv {x : ℝ} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    HasDerivAt binEntropyDiv (log (1 - x) / x ^ 2) x := by
  have hdiv := (hasDerivAt_binEntropy hx₀ hx₁).div (hasDerivAt_id x) hx₀
  have hfun : (binEntropy / id) = binEntropyDiv := funext fun y ↦ rfl
  rw [hfun] at hdiv
  refine hdiv.congr_deriv ?_
  rw [id_eq, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [negMulLog_def]
  ring

/-- `binEntropyDiv` is continuous on `(0, 1]`. -/
lemma continuousOn_binEntropyDiv : ContinuousOn binEntropyDiv (Ioc 0 1) := by
  have hfun : binEntropyDiv = fun x ↦ binEntropy x / x := funext binEntropyDiv_def
  rw [hfun]
  exact binEntropy_continuous.continuousOn.div continuousOn_id fun x hx ↦ hx.1.ne'

/-- `binEntropyDiv` is strictly decreasing on `(0, 1]`. -/
lemma strictAntiOn_binEntropyDiv : StrictAntiOn binEntropyDiv (Ioc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) continuousOn_binEntropyDiv fun x hx ↦ ?_
  rw [interior_Ioc, mem_Ioo] at hx
  rw [(hasDerivAt_binEntropyDiv hx.1.ne' hx.2.ne).deriv]
  exact div_neg_of_neg_of_pos (log_neg (sub_pos.mpr hx.2) (by linarith [hx.1]))
    (sq_pos_of_pos hx.1)

/-- As `x → 0⁺`, `binEntropyDiv x → +∞`, since `Real.binEntropy x / x ≥ -Real.log x` on
`(0, 1)`. -/
lemma tendsto_binEntropyDiv_nhdsGT_zero :
    Tendsto binEntropyDiv (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ (tendsto_neg_atTop_iff.mpr tendsto_log_nhdsGT_zero)
  filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
  have hx1m : 0 < 1 - x := sub_pos.mpr hx.2
  have hlog1m : log (1 - x) < 0 := log_neg hx1m (by linarith [hx.1])
  have hle : x * (-log x) ≤ binEntropy x := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [negMulLog_def]
    nlinarith [hx1m, hlog1m]
  rw [binEntropyDiv_def, le_div_iff₀ hx.1, mul_comm]
  exact hle

/-- `binEntropyDiv` maps `(0, 1]` bijectively onto `[0, ∞)`. -/
lemma bijOn_binEntropyDiv : BijOn binEntropyDiv (Ioc 0 1) (Ici 0) := by
  refine ⟨fun _ hx ↦ binEntropyDiv_nonneg hx, strictAntiOn_binEntropyDiv.injOn, fun y hy ↦ ?_⟩
  rw [mem_Ici] at hy
  rcases hy.eq_or_lt with rfl | hy_pos
  · exact ⟨1, ⟨zero_lt_one, le_rfl⟩, binEntropyDiv_one⟩
  · have hev : ∀ᶠ x in 𝓝[>] 0, y ≤ binEntropyDiv x ∧ x ∈ Ioo (0 : ℝ) 1 :=
      (tendsto_binEntropyDiv_nhdsGT_zero.eventually (eventually_ge_atTop y)).and
        (Ioo_mem_nhdsGT one_pos)
    obtain ⟨a, hya, ha⟩ := hev.exists
    have hivt : y ∈ Icc (binEntropyDiv 1) (binEntropyDiv a) := by
      simpa [binEntropyDiv_one] using ⟨hy_pos.le, hya⟩
    have hsub : Icc a 1 ⊆ Ioc 0 1 := fun z hz ↦ ⟨ha.1.trans_le hz.1, hz.2⟩
    obtain ⟨x, hx, rfl⟩ :=
      intermediate_value_Icc' ha.2.le (continuousOn_binEntropyDiv.mono hsub) hivt
    exact ⟨x, hsub hx, rfl⟩

/-- `binEntropyDiv` maps `(0, 1)` bijectively onto `(0, ∞)`. -/
lemma bijOn_binEntropyDiv_Ioo : BijOn binEntropyDiv (Ioo 0 1) (Ioi 0) := by
  refine ⟨fun _ hx ↦ binEntropyDiv_pos hx,
    strictAntiOn_binEntropyDiv.injOn.mono Ioo_subset_Ioc_self, fun y hy ↦ ?_⟩
  rw [mem_Ioi] at hy
  obtain ⟨x, hx, rfl⟩ := bijOn_binEntropyDiv.surjOn hy.le
  rcases hx.2.eq_or_lt with rfl | hx1
  · simp at hy
  · exact ⟨x, ⟨hx.1, hx1⟩, rfl⟩

/-- Witness at `x = 1 ∈ (0, 1]` that `binEntropyDiv` takes the value `0 ∉ (0, ∞)`. -/
theorem exists_mem_Ioc_binEntropyDiv_notMem_Ioi :
    ∃ x ∈ Ioc (0 : ℝ) 1, binEntropyDiv x ∉ Ioi 0 :=
  ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp⟩

/-- The inverse of `binEntropyDiv` on `[0, ∞)`, taking values in `(0, 1]`, and defaulted to
`1` for negative arguments. -/
noncomputable def binEntropyDivInv (y : ℝ) : ℝ :=
  if hy : 0 ≤ y then Classical.choose (bijOn_binEntropyDiv.surjOn hy) else 1

/-- Definitional unfolding of `binEntropyDivInv`. -/
lemma binEntropyDivInv_def (y : ℝ) :
    binEntropyDivInv y =
      if hy : 0 ≤ y then Classical.choose (bijOn_binEntropyDiv.surjOn hy) else 1 :=
  rfl

/-- For `0 ≤ y`, `binEntropyDivInv y ∈ (0, 1]`. -/
lemma binEntropyDivInv_mem {y : ℝ} (hy : 0 ≤ y) : binEntropyDivInv y ∈ Ioc 0 1 := by
  rw [binEntropyDivInv_def]
  split_ifs
  exact (Classical.choose_spec (bijOn_binEntropyDiv.surjOn hy)).1

/-- For `0 ≤ y`, `binEntropyDiv (binEntropyDivInv y) = y`. -/
lemma binEntropyDiv_binEntropyDivInv {y : ℝ} (hy : 0 ≤ y) :
    binEntropyDiv (binEntropyDivInv y) = y := by
  rw [binEntropyDivInv_def]
  split_ifs
  exact (Classical.choose_spec (bijOn_binEntropyDiv.surjOn hy)).2

/-- For `x ∈ (0, 1]`, `binEntropyDivInv (binEntropyDiv x) = x`. -/
lemma binEntropyDivInv_binEntropyDiv {x : ℝ} (hx : x ∈ Ioc 0 1) :
    binEntropyDivInv (binEntropyDiv x) = x :=
  bijOn_binEntropyDiv.injOn (binEntropyDivInv_mem (binEntropyDiv_nonneg hx)) hx
    (binEntropyDiv_binEntropyDivInv (binEntropyDiv_nonneg hx))

/-- Characterization of `binEntropyDivInv y = x` for `0 ≤ y` and `x ∈ (0, 1]`. -/
lemma binEntropyDivInv_eq_iff {y x : ℝ} (hy : 0 ≤ y) (hx : x ∈ Ioc 0 1) :
    binEntropyDivInv y = x ↔ binEntropyDiv x = y := by
  refine ⟨fun h ↦ h ▸ binEntropyDiv_binEntropyDivInv hy, fun h ↦ ?_⟩
  rw [← h, binEntropyDivInv_binEntropyDiv hx]

/-- At `y = 0`, `binEntropyDivInv 0 = 1`. -/
@[simp]
lemma binEntropyDivInv_zero : binEntropyDivInv 0 = 1 := by
  rw [binEntropyDivInv_eq_iff le_rfl ⟨zero_lt_one, le_rfl⟩, binEntropyDiv_one]

/-- For `0 < y`, `binEntropyDivInv y ∈ (0, 1)`. -/
lemma binEntropyDivInv_mem_Ioo {y : ℝ} (hy : 0 < y) : binEntropyDivInv y ∈ Ioo 0 1 := by
  have hmem := binEntropyDivInv_mem hy.le
  refine ⟨hmem.1, lt_of_le_of_ne hmem.2 ?_⟩
  rintro h1
  have h0 : binEntropyDiv (binEntropyDivInv y) = 0 := by rw [h1, binEntropyDiv_one]
  rw [binEntropyDiv_binEntropyDivInv hy.le] at h0
  linarith

/-- `binEntropyDivInv` is strictly decreasing on `[0, ∞)`. -/
lemma strictAntiOn_binEntropyDivInv : StrictAntiOn binEntropyDivInv (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra! hle
  rcases hle.eq_or_lt with heq | hgt
  · have hEq : binEntropyDiv (binEntropyDivInv y₁) = binEntropyDiv (binEntropyDivInv y₂) :=
      congrArg binEntropyDiv heq
    rw [binEntropyDiv_binEntropyDivInv hy₁, binEntropyDiv_binEntropyDivInv hy₂] at hEq
    linarith
  · have hanti := strictAntiOn_binEntropyDiv (binEntropyDivInv_mem hy₁)
      (binEntropyDivInv_mem hy₂) hgt
    rw [binEntropyDiv_binEntropyDivInv hy₁, binEntropyDiv_binEntropyDivInv hy₂] at hanti
    linarith

/-- `binEntropyDivInv` is continuous on `[0, ∞)`. -/
lemma continuousOn_binEntropyDivInv : ContinuousOn binEntropyDivInv (Ici 0) := by
  intro y hy
  rw [mem_Ici] at hy
  rcases hy.eq_or_lt with rfl | hy_pos
  · have hmono : StrictMonoOn (fun t ↦ OrderDual.toDual (binEntropyDivInv t)) (Ici 0) :=
      strictAntiOn_binEntropyDivInv.dual_right
    have hcont : ContinuousWithinAt (fun t ↦ OrderDual.toDual (binEntropyDivInv t)) (Ici 0) 0 := by
      refine hmono.continuousWithinAt_right_of_exists_between self_mem_nhdsWithin fun b hb ↦ ?_
      rw [binEntropyDivInv_zero] at hb
      have hb' : OrderDual.ofDual b < 1 := OrderDual.toDual_lt.mp hb
      have hc'_pos : 0 < max (OrderDual.ofDual b) (1 / 2) :=
        lt_max_of_lt_right (by norm_num)
      have hc'_lt : max (OrderDual.ofDual b) (1 / 2) < 1 :=
        max_lt hb' (by norm_num)
      have hc'mem : max (OrderDual.ofDual b) (1 / 2) ∈ Ioc (0 : ℝ) 1 :=
        ⟨hc'_pos, hc'_lt.le⟩
      refine ⟨binEntropyDiv (max (OrderDual.ofDual b) (1 / 2)), binEntropyDiv_nonneg hc'mem, ?_⟩
      simp only [binEntropyDivInv_binEntropyDiv hc'mem, binEntropyDivInv_zero]
      exact ⟨OrderDual.toDual_lt_toDual.mpr hc'_lt, OrderDual.le_toDual.mpr (le_max_left _ _)⟩
    exact continuous_ofDual.continuousWithinAt.comp hcont (mapsTo_univ _ _)
  · have hmono : StrictMonoOn (fun t ↦ OrderDual.toDual (binEntropyDivInv t)) (Ioi 0) :=
      (strictAntiOn_binEntropyDivInv.mono Ioi_subset_Ici_self).dual_right
    have himg : (fun t ↦ OrderDual.toDual (binEntropyDivInv t)) '' Ioi 0 =
        Ioo (OrderDual.toDual (1 : ℝ)) (OrderDual.toDual (0 : ℝ)) := by
      ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨OrderDual.toDual_lt_toDual.mpr (binEntropyDivInv_mem_Ioo ht).2,
          OrderDual.toDual_lt_toDual.mpr (binEntropyDivInv_mem_Ioo ht).1⟩
      · rintro ⟨hz1, hz0⟩
        have hzmem : OrderDual.ofDual z ∈ Ioo (0 : ℝ) 1 :=
          ⟨OrderDual.lt_toDual.mp hz0, OrderDual.toDual_lt.mp hz1⟩
        refine ⟨binEntropyDiv (OrderDual.ofDual z), binEntropyDiv_pos hzmem, ?_⟩
        simp only [binEntropyDivInv_binEntropyDiv (Ioo_subset_Ioc_self hzmem),
          OrderDual.toDual_ofDual]
    have hnhds : (fun t ↦ OrderDual.toDual (binEntropyDivInv t)) '' Ioi 0 ∈
        𝓝 (OrderDual.toDual (binEntropyDivInv y)) := by
      rw [himg]
      refine IsOpen.mem_nhds isOpen_Ioo ?_
      exact ⟨OrderDual.toDual_lt_toDual.mpr (binEntropyDivInv_mem_Ioo hy_pos).2,
        OrderDual.toDual_lt_toDual.mpr (binEntropyDivInv_mem_Ioo hy_pos).1⟩
    have hcont : ContinuousAt (fun t ↦ OrderDual.toDual (binEntropyDivInv t)) y :=
      hmono.continuousAt_of_image_mem_nhds (Ioi_mem_nhds hy_pos) hnhds
    exact (continuous_ofDual.continuousAt.comp hcont).continuousWithinAt

/-- Derivative of `binEntropyDivInv` at `y > 0`. -/
lemma hasDerivAt_binEntropyDivInv {y : ℝ} (hy : 0 < y) :
    HasDerivAt binEntropyDivInv ((binEntropyDivInv y) ^ 2 / log (1 - binEntropyDivInv y)) y := by
  have hx : binEntropyDivInv y ∈ Ioo 0 1 := binEntropyDivInv_mem_Ioo hy
  have hf := hasDerivAt_binEntropyDiv hx.1.ne' hx.2.ne
  have hlog : log (1 - binEntropyDivInv y) < 0 :=
    log_neg (sub_pos.mpr hx.2) (by linarith [hx.1])
  have hf' : log (1 - binEntropyDivInv y) / (binEntropyDivInv y) ^ 2 ≠ 0 :=
    div_ne_zero hlog.ne (pow_ne_zero 2 hx.1.ne')
  have hg : ContinuousAt binEntropyDivInv y :=
    (continuousOn_binEntropyDivInv y hy.le).continuousAt (Ici_mem_nhds hy)
  have hfg : ∀ᶠ t in 𝓝 y, binEntropyDiv (binEntropyDivInv t) = t :=
    Filter.Eventually.mono (Ioi_mem_nhds hy) fun t ht ↦ binEntropyDiv_binEntropyDivInv ht.le
  simpa only [inv_div] using hf.of_local_left_inverse hg hf' hfg

private lemma strictAntiOn_negOneSubMulLogDiv :
    StrictAntiOn (fun z : ℝ ↦ -(1 - z) * log (1 - z) / z) (Ioo 0 1) := by
  have hcont : ContinuousOn (fun z : ℝ ↦ -(1 - z) * log (1 - z) / z) (Ioo 0 1) := by
    refine ContinuousOn.div ?_ continuousOn_id fun z hz ↦ hz.1.ne'
    refine (continuousOn_const.sub continuousOn_id).neg.mul ?_
    exact continuousOn_log.comp (continuousOn_const.sub continuousOn_id) fun z hz ↦
      sub_ne_zero.mpr hz.2.ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) hcont fun z hz ↦ ?_
  rw [interior_Ioo, mem_Ioo] at hz
  have h1mz : 0 < 1 - z := sub_pos.mpr hz.2
  have hlog : HasDerivAt (fun t : ℝ ↦ log (1 - t)) (-1 / (1 - z)) z := by
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) z :=
      (hasDerivAt_id z).const_sub (1 : ℝ)
    simpa [div_eq_mul_inv] using hsub.log h1mz.ne'
  have hnum : HasDerivAt (fun t : ℝ ↦ -(1 - t) * log (1 - t)) (log (1 - z) + 1) z := by
    have hsub : HasDerivAt (fun t : ℝ ↦ -(1 - t)) 1 z := by
      simpa using ((hasDerivAt_id z).const_sub (1 : ℝ)).fun_neg
    have hprod := hsub.fun_mul hlog
    refine hprod.congr_deriv ?_
    field_simp [h1mz.ne']
  have hquot :
      HasDerivAt (fun t : ℝ ↦ -(1 - t) * log (1 - t) / t) ((z + log (1 - z)) / z ^ 2) z := by
    refine (hnum.fun_div (hasDerivAt_id z) hz.1.ne').congr_deriv ?_
    simp only [id_eq]
    field_simp [hz.1.ne']
    ring
  rw [hquot.deriv]
  have hlt : log (1 - z) < -z := by
    have h := log_lt_sub_one_of_pos h1mz (by linarith [hz.1] : 1 - z ≠ 1)
    linarith
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hz.1)

private lemma strictAntiOn_logOneSubMulDivLogOneSub {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    StrictAntiOn (fun y : ℝ ↦ log (1 - α * y) / (α * log (1 - y))) (Ioo 0 1) := by
  have hcont : ContinuousOn (fun y : ℝ ↦ log (1 - α * y) / (α * log (1 - y))) (Ioo 0 1) := by
    refine ContinuousOn.div ?_ (continuousOn_const.mul ?_) ?_
    · exact continuousOn_log.comp (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        fun y hy ↦ (by nlinarith [hy.1, hy.2, hα₀, hα₁] : 0 < 1 - α * y).ne'
    · exact continuousOn_log.comp (continuousOn_const.sub continuousOn_id) fun y hy ↦
        sub_ne_zero.mpr hy.2.ne'
    · intro y hy
      have hlog : log (1 - y) < 0 := log_neg (sub_pos.mpr hy.2) (by linarith [hy.1])
      exact mul_ne_zero hα₀.ne' hlog.ne
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) hcont fun y hy ↦ ?_
  rw [interior_Ioo, mem_Ioo] at hy
  have h1my : 0 < 1 - y := sub_pos.mpr hy.2
  have h1mαy : 0 < 1 - α * y := by nlinarith [hy.1, hy.2, hα₀, hα₁]
  have hlogy : log (1 - y) < 0 := log_neg h1my (by linarith [hy.1])
  have hnum : HasDerivAt (fun t : ℝ ↦ log (1 - α * t)) (-α / (1 - α * y)) y := by
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - α * t) (-α) y := by
      simpa using ((hasDerivAt_id y).const_mul α).const_sub (1 : ℝ)
    simpa [div_eq_mul_inv] using hsub.log h1mαy.ne'
  have hden : HasDerivAt (fun t : ℝ ↦ α * log (1 - t)) (-α / (1 - y)) y := by
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y :=
      (hasDerivAt_id y).const_sub (1 : ℝ)
    have hlog := hsub.log h1my.ne'
    simpa [div_eq_mul_inv] using (hlog.const_mul α).congr_deriv (by ring)
  have hquot := hnum.fun_div hden (mul_ne_zero hα₀.ne' hlogy.ne)
  rw [hquot.deriv]
  have hαy_mem : α * y ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hα₀ hy.1, by nlinarith [hy.1, hy.2, hα₀, hα₁]⟩
  have hαy_lt : α * y < y := mul_lt_of_lt_one_left hy.1 hα₁
  have hpsi := strictAntiOn_negOneSubMulLogDiv hαy_mem hy hαy_lt
  have hneg : (1 - α * y) * log (1 - α * y) - α * (1 - y) * log (1 - y) < 0 := by
    have hdiff : 0 < -(1 - α * y) * log (1 - α * y) / (α * y) - -(1 - y) * log (1 - y) / y :=
      sub_pos.mpr hpsi
    have hmul := mul_pos (mul_pos hα₀ hy.1) hdiff
    have heq : α * y * (-(1 - α * y) * log (1 - α * y) / (α * y) -
        -(1 - y) * log (1 - y) / y) =
        -((1 - α * y) * log (1 - α * y) - α * (1 - y) * log (1 - y)) := by
      field_simp [hα₀.ne', hy.1.ne']
      ring
    linarith [hmul]
  have hderiv_eq :
      ((-α / (1 - α * y)) * (α * log (1 - y)) - log (1 - α * y) * (-α / (1 - y))) /
        (α * log (1 - y)) ^ 2 =
      ((1 - α * y) * log (1 - α * y) - α * (1 - y) * log (1 - y)) /
        (α * (1 - α * y) * (1 - y) * (log (1 - y)) ^ 2) := by
    field_simp [hα₀.ne', h1my.ne', h1mαy.ne', hlogy.ne]
    ring
  rw [hderiv_eq]
  exact div_neg_of_neg_of_pos hneg
    (mul_pos (mul_pos (mul_pos hα₀ h1mαy) h1my) (sq_pos_of_ne_zero hlogy.ne))

/-- For `0 < α < 1`, the function `x ↦ binEntropyDiv (α * binEntropyDivInv x)` is
strictly convex on `[0, ∞)`. -/
theorem strictConvexOn_binEntropyDiv_mul_binEntropyDivInv {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    StrictConvexOn ℝ (Ici 0) (fun x ↦ binEntropyDiv (α * binEntropyDivInv x)) := by
  have hcont : ContinuousOn (fun x ↦ binEntropyDiv (α * binEntropyDivInv x)) (Ici 0) := by
    refine continuousOn_binEntropyDiv.comp (continuousOn_const.mul continuousOn_binEntropyDivInv)
      fun x hx ↦ ?_
    have hmem := binEntropyDivInv_mem hx
    exact ⟨mul_pos hα₀ hmem.1, by nlinarith [hmem.1, hmem.2, hα₀, hα₁]⟩
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) hcont ?_
  rw [interior_Ici]
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      deriv (fun t ↦ binEntropyDiv (α * binEntropyDivInv t)) x =
        log (1 - α * binEntropyDivInv x) / (α * log (1 - binEntropyDivInv x)) := by
    intro x hx
    have hmem := binEntropyDivInv_mem_Ioo hx
    have hlog : log (1 - binEntropyDivInv x) < 0 :=
      log_neg (sub_pos.mpr hmem.2) (by linarith [hmem.1])
    have hg := (hasDerivAt_binEntropyDivInv hx).const_mul α
    have hf := hasDerivAt_binEntropyDiv (mul_pos hα₀ hmem.1).ne'
      (by nlinarith [hmem.1, hmem.2, hα₀, hα₁] : α * binEntropyDivInv x ≠ 1)
    have hcomp : HasDerivAt (fun t ↦ binEntropyDiv (α * binEntropyDivInv t))
        (log (1 - α * binEntropyDivInv x) / (α * log (1 - binEntropyDivInv x))) x := by
      refine (hf.comp x hg).congr_deriv ?_
      rw [mul_pow]
      field_simp [hα₀.ne', hmem.1.ne', hlog.ne]
    exact hcomp.deriv
  intro x₁ hx₁ x₂ hx₂ hlt
  rw [hderiv x₁ hx₁, hderiv x₂ hx₂]
  have hinv_lt : binEntropyDivInv x₂ < binEntropyDivInv x₁ :=
    strictAntiOn_binEntropyDivInv hx₁.le hx₂.le hlt
  exact strictAntiOn_logOneSubMulDivLogOneSub hα₀ hα₁
    (binEntropyDivInv_mem_Ioo hx₂) (binEntropyDivInv_mem_Ioo hx₁) hinv_lt

/-- For `0 < α < 1`, the function `x ↦ binEntropyDiv (α * binEntropyDivInv x)` is
convex on `[0, ∞)`. -/
theorem convexOn_binEntropyDiv_mul_binEntropyDivInv {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ConvexOn ℝ (Ici 0) (fun x ↦ binEntropyDiv (α * binEntropyDivInv x)) :=
  (strictConvexOn_binEntropyDiv_mul_binEntropyDivInv hα₀ hα₁).convexOn

end Papers.arxiv_2211_13139
