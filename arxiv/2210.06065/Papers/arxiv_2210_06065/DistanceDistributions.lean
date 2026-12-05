module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Harpreet
   S. Dhillon, "Matern Cluster Process with Holes at the Cluster Centers", arXiv:2210.06065
   (v1), https://arxiv.org/abs/2210.06065. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_06065.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Conditional Distance Distributions for 3D MCP and MCP-H

Formalization of the conditional distance distributions, piecewise radial derivatives, probability
normalization, and closed-form polynomial antiderivatives for the three-dimensional Matérn
cluster process (MCP) and Matérn cluster process with holes at the cluster centers (MCP-H),
proved under standard Lean axioms:

* **Theorem 1 (`mcpCondPdf_nonneg`, `hasDerivAt_mcpCondCdf`, `mcpCondCdf_eq_integral_mcpCondPdf`,
  `integral_Ioi_mcpCondPdf_eq_one`)**: Nonnegativity, piecewise radial derivative, FTC integral
  representation, and unit normalization of the 3D MCP conditional distance PDF and CDF.
* **Theorem 2 (`mcphUpperCondPdf_nonneg`, `hasDerivAt_mcphUpperCondCdf`,
  `mcphUpperCondCdf_eq_integral_mcphUpperCondPdf`, `integral_Ioi_mcphUpperCondPdf_eq_one`)**:
  Nonnegativity, piecewise radial derivative across all six parent-distance regimes, FTC integral
  representation, and unit normalization of the 3D MCP-H self-hole upper-bound PDF and CDF.
* **Closed-form antiderivatives (`integral_cap_poly_eq_mcphAuxP`,
  `mcpInnerIntegral_eq_mcpCondCdf`, `mcphBranchA_eq_mcphUpperCondCdf`–
  `mcphBranchF_eq_mcphUpperCondCdf`)**: Evaluation of the piecewise radial integrals via
  `mcphAuxP`, matching `mcpInnerIntegral` and `mcphBranchA`–`mcphBranchF` to the CDFs.
* **Compiled source erratum (`appendixB_case4_unnormalized_gt_one`)**: Counterexample showing that
  omitting $\frac{4}{3}\pi$ in the Case-4 denominator of Appendix B yields a value $> 1$.

## Source correspondence

* `MCPHole_Arxiv.tex` (`arXiv:2210.06065v1`):
  - Theorem 1 (`\label{thm:MCP}`, lines 205–232) and Appendix A (lines 428–473).
  - Theorem 2 (`\label{thm:MCP-H-UpperBound}`, lines 235–305) and Appendix B
    (`\label{appendix:B}`, lines 475–568).
  - Section IV-A (`Contact Distance Distribution`): Eqs. (13)–(21) (`MCPHole_Arxiv.tex:342–386`).
-/

public section

open Filter Function MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2210_06065

noncomputable section

/-! ### 1. Piecewise FTC Infrastructure and Sphere-Intersection Identities -/

private lemma ite_of_true {α : Sort*} {c : Prop} [Decidable c] (hc : c) (a b : α) :
    (if c then a else b) = a := ite_eq_left_iff.mpr fun h ↦ absurd hc h

private lemma ite_of_false {α : Sort*} {c : Prop} [Decidable c] (hc : ¬ c) (a b : α) :
    (if c then a else b) = b := ite_eq_right_iff.mpr fun h ↦ absurd h hc

private lemma hasDerivAt_of_Ioo {f g : ℝ → ℝ} {g' a b r : ℝ}
    (hr : r ∈ Ioo a b) (hg : HasDerivAt g g' r) (heq : ∀ t ∈ Ioo a b, f t = g t) :
    HasDerivAt f g' r :=
  hg.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr) heq)

private lemma hasDerivAt_const_of_Iio {f : ℝ → ℝ} {c b r : ℝ}
    (hr : r < b) (heq : ∀ t < b, f t = c) : HasDerivAt f 0 r :=
  (hasDerivAt_const r c).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hr) heq)

private lemma hasDerivAt_const_of_Ioi {f : ℝ → ℝ} {c a r : ℝ}
    (hr : a < r) (heq : ∀ t > a, f t = c) : HasDerivAt f 0 r :=
  (hasDerivAt_const r c).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr) heq)

private lemma integral_eq_sub_of_Ioo_hasDerivAt {g g' f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : ∀ x, HasDerivAt g (g' x) x) (hg'_cont : Continuous g')
    (hf_eq : ∀ x ∈ Ioo a b, f x = g' x) :
    ∫ x in a..b, f x = g b - g a := by
  have hcongr : ∫ x in a..b, f x = ∫ x in a..b, g' x := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hab]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with x hx hmem
    exact hf_eq x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩
  rw [hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hg x)
      (hg'_cont.intervalIntegrable a b)]

private lemma intervalIntegrable_of_Ioo_eq_continuous {g' f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg'_cont : Continuous g') (hf_eq : ∀ x ∈ Ioo a b, f x = g' x) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine hg'_cont.integrableOn_Ioc.congr_fun_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    compl_mem_ae_iff.mpr (measure_singleton b)] with x hmem hx
  exact (hf_eq x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩).symm

private lemma integral_five_piece {f g₀ g₁ g₂ g₃ g₀' g₁' g₂' g₃' : ℝ → ℝ}
    {b₁ b₂ b₃ b₄ r : ℝ}
    (hb₁ : 0 ≤ b₁) (hb₂ : b₁ ≤ b₂) (hb₃ : b₂ ≤ b₃) (hb₄ : b₃ ≤ b₄) (hr : 0 ≤ r)
    (hg₀ : ∀ x, HasDerivAt g₀ (g₀' x) x) (hg₀' : Continuous g₀')
    (hg₁ : ∀ x, HasDerivAt g₁ (g₁' x) x) (hg₁' : Continuous g₁')
    (hg₂ : ∀ x, HasDerivAt g₂ (g₂' x) x) (hg₂' : Continuous g₂')
    (hg₃ : ∀ x, HasDerivAt g₃ (g₃' x) x) (hg₃' : Continuous g₃')
    (hf₀ : ∀ x ∈ Ioo 0 b₁, f x = g₀' x) (hf₁ : ∀ x ∈ Ioo b₁ b₂, f x = g₁' x)
    (hf₂ : ∀ x ∈ Ioo b₂ b₃, f x = g₂' x) (hf₃ : ∀ x ∈ Ioo b₃ b₄, f x = g₃' x)
    (hf₄ : ∀ x ∈ Ioi b₄, f x = 0)
    (hj₀ : g₀ 0 = 0) (hj₁ : g₁ b₁ = g₀ b₁) (hj₂ : g₂ b₂ = g₁ b₂)
    (hj₃ : g₃ b₃ = g₂ b₃) (hj₄ : g₃ b₄ = 1) :
    (if r < b₁ then g₀ r else if r < b₂ then g₁ r else if r < b₃ then g₂ r
      else if r < b₄ then g₃ r else 1) = ∫ u in (0 : ℝ)..r, f u := by
  have hi₀ := intervalIntegrable_of_Ioo_eq_continuous hb₁ hg₀' hf₀
  split_ifs with h1 h2 h3 h4
  · rw [integral_eq_sub_of_Ioo_hasDerivAt hr hg₀ hg₀' (fun x hx ↦ hf₀ x ⟨hx.1, hx.2.trans h1⟩),
      hj₀, sub_zero]
  · have h1' : b₁ ≤ r := le_of_not_gt h1
    have hi₁ := intervalIntegrable_of_Ioo_eq_continuous h1' hg₁'
      (fun x hx ↦ hf₁ x ⟨hx.1, hx.2.trans h2⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁,
      integral_eq_sub_of_Ioo_hasDerivAt hb₁ hg₀ hg₀' hf₀,
      integral_eq_sub_of_Ioo_hasDerivAt h1' hg₁ hg₁' (fun x hx ↦ hf₁ x ⟨hx.1, hx.2.trans h2⟩),
      hj₀, hj₁]; ring
  · have h2' : b₂ ≤ r := le_of_not_gt h2
    have hi₁ := intervalIntegrable_of_Ioo_eq_continuous hb₂ hg₁' hf₁
    have hi₂ := intervalIntegrable_of_Ioo_eq_continuous h2' hg₂'
      (fun x hx ↦ hf₂ x ⟨hx.1, hx.2.trans h3⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi₀.trans hi₁) hi₂,
      ← intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁,
      integral_eq_sub_of_Ioo_hasDerivAt hb₁ hg₀ hg₀' hf₀,
      integral_eq_sub_of_Ioo_hasDerivAt hb₂ hg₁ hg₁' hf₁,
      integral_eq_sub_of_Ioo_hasDerivAt h2' hg₂ hg₂' (fun x hx ↦ hf₂ x ⟨hx.1, hx.2.trans h3⟩),
      hj₀, hj₁, hj₂]; ring
  · have h3' : b₃ ≤ r := le_of_not_gt h3
    have hi₁ := intervalIntegrable_of_Ioo_eq_continuous hb₂ hg₁' hf₁
    have hi₂ := intervalIntegrable_of_Ioo_eq_continuous hb₃ hg₂' hf₂
    have hi₃ := intervalIntegrable_of_Ioo_eq_continuous h3' hg₃'
      (fun x hx ↦ hf₃ x ⟨hx.1, hx.2.trans h4⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals ((hi₀.trans hi₁).trans hi₂) hi₃,
      ← intervalIntegral.integral_add_adjacent_intervals (hi₀.trans hi₁) hi₂,
      ← intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁,
      integral_eq_sub_of_Ioo_hasDerivAt hb₁ hg₀ hg₀' hf₀,
      integral_eq_sub_of_Ioo_hasDerivAt hb₂ hg₁ hg₁' hf₁,
      integral_eq_sub_of_Ioo_hasDerivAt hb₃ hg₂ hg₂' hf₂,
      integral_eq_sub_of_Ioo_hasDerivAt h3' hg₃ hg₃' (fun x hx ↦ hf₃ x ⟨hx.1, hx.2.trans h4⟩),
      hj₀, hj₁, hj₂, hj₃]; ring
  · have h4' : b₄ ≤ r := le_of_not_gt h4
    have hi₁ := intervalIntegrable_of_Ioo_eq_continuous hb₂ hg₁' hf₁
    have hi₂ := intervalIntegrable_of_Ioo_eq_continuous hb₃ hg₂' hf₂
    have hi₃ := intervalIntegrable_of_Ioo_eq_continuous hb₄ hg₃' hf₃
    have hi₄ := intervalIntegrable_of_Ioo_eq_continuous h4' continuous_const (fun x hx ↦ hf₄ x hx.1)
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (((hi₀.trans hi₁).trans hi₂).trans hi₃) hi₄,
      ← intervalIntegral.integral_add_adjacent_intervals ((hi₀.trans hi₁).trans hi₂) hi₃,
      ← intervalIntegral.integral_add_adjacent_intervals (hi₀.trans hi₁) hi₂,
      ← intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁,
      integral_eq_sub_of_Ioo_hasDerivAt hb₁ hg₀ hg₀' hf₀,
      integral_eq_sub_of_Ioo_hasDerivAt hb₂ hg₁ hg₁' hf₁,
      integral_eq_sub_of_Ioo_hasDerivAt hb₃ hg₂ hg₂' hf₂,
      integral_eq_sub_of_Ioo_hasDerivAt hb₄ hg₃ hg₃' hf₃,
      integral_eq_sub_of_Ioo_hasDerivAt h4' (fun x ↦ hasDerivAt_const x (1 : ℝ)) continuous_const
        (fun x hx ↦ hf₄ x hx.1),
      hj₀, hj₁, hj₂, hj₃, hj₄]; ring

private lemma sub_cube_ne_zero {r₀ R : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R) : R ^ 3 - r₀ ^ 3 ≠ 0 :=
  (sub_pos.mpr (pow_lt_pow_left₀ hR hr₀.le (by norm_num))).ne'

private lemma sphereInterVol_sub_left {v d : ℝ} (hv : v ≠ 0) :
    sphereInterVol v (d - v) d = (4 / 3) * Real.pi * (d - v) ^ 3 := by
  rw [sphereInterVol_def]; field_simp [hv]; ring

private lemma sphereInterVol_sub_right {v d : ℝ} : sphereInterVol v (v - d) d = 0 := by
  rw [sphereInterVol_def]; ring

private lemma sphereInterVol_add_right {v d : ℝ} (hv : v ≠ 0) :
    sphereInterVol v (d + v) d = (4 / 3) * Real.pi * d ^ 3 := by
  rw [sphereInterVol_def]; field_simp [hv]; ring

private lemma sphereInterVol_add_left {v d : ℝ} (hv : v ≠ 0) :
    sphereInterVol v (v + d) d = (4 / 3) * Real.pi * d ^ 3 := by
  rw [add_comm v d, sphereInterVol_add_right hv]

private abbrev mcphVolAnn (R r₀ : ℝ) : ℝ := (4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3)
private abbrev mcphCdfBall (R r₀ r : ℝ) : ℝ := r ^ 3 / (R ^ 3 - r₀ ^ 3)
private abbrev mcphCdfAnn (R r₀ r : ℝ) : ℝ := (r ^ 3 - r₀ ^ 3) / (R ^ 3 - r₀ ^ 3)
private abbrev mcphCdfDiff (R r₀ v r : ℝ) : ℝ :=
  ((4 / 3) * Real.pi * r ^ 3 - sphereInterVol v r r₀) / mcphVolAnn R r₀
private abbrev mcphCdfCapOut (R r₀ v r : ℝ) : ℝ := sphereInterVol v r R / mcphVolAnn R r₀
private abbrev mcphCdfCapAnn (R r₀ v r : ℝ) : ℝ :=
  (sphereInterVol v r R - (4 / 3) * Real.pi * r₀ ^ 3) / mcphVolAnn R r₀
private abbrev mcphCdfBand (R r₀ v r : ℝ) : ℝ :=
  (sphereInterVol v r R - sphereInterVol v r r₀) / mcphVolAnn R r₀

private abbrev mcphPdfBall (R r₀ r : ℝ) : ℝ := 3 * r ^ 2 / (R ^ 3 - r₀ ^ 3)
private abbrev mcphPdfDiff (R r₀ v r : ℝ) : ℝ :=
  (3 * r ^ 2 - (3 * r / (4 * v)) * (r₀ - v + r) * (r₀ + v - r)) / (R ^ 3 - r₀ ^ 3)
private abbrev mcphPdfCap (R r₀ v r : ℝ) : ℝ :=
  (3 * r * (R - v + r) * (R + v - r)) / (4 * v * (R ^ 3 - r₀ ^ 3))
private abbrev mcphPdfBand (R r₀ v r : ℝ) : ℝ :=
  (3 / 4) * (r * (R ^ 2 - r₀ ^ 2)) / ((R ^ 3 - r₀ ^ 3) * v)

private lemma hasDerivAt_pow3_div (c r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ 3 / c) (3 * r ^ 2 / c) r := by
  simpa using ((hasDerivAt_id r).pow 3).div_const c

private lemma hasDerivAt_mcphCdfAnn (R r₀ r : ℝ) :
    HasDerivAt (mcphCdfAnn R r₀) (mcphPdfBall R r₀ r) r := by
  have h : HasDerivAt (fun t : ℝ ↦ t ^ 3 - r₀ ^ 3) (3 * r ^ 2) r := by
    simpa using ((hasDerivAt_id r).pow 3).sub_const (r₀ ^ 3)
  exact h.div_const (R ^ 3 - r₀ ^ 3)

private lemma hasDerivAt_mcpCap {R v r : ℝ} (hR : R ≠ 0) (hv : v ≠ 0) :
    HasDerivAt (fun t ↦ sphereInterVol v t R / ((4 / 3) * Real.pi * R ^ 3))
      ((3 / 4) * (r * (R - v + r) * (R + v - r)) / (R ^ 3 * v)) r := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  convert (hasDerivAt_sphereInterVol (R := R) (r := r) hv).div_const ((4 / 3) * Real.pi * R ^ 3)
    using 1
  rw [sphereInterVolDeriv_def]; field_simp [hR, hv, hpi]; ring

private lemma hasDerivAt_mcphCdfDiff {R r₀ v r : ℝ} (hRr₀ : R ^ 3 - r₀ ^ 3 ≠ 0) (hv : v ≠ 0) :
    HasDerivAt (mcphCdfDiff R r₀ v) (mcphPdfDiff R r₀ v r) r := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hb : HasDerivAt (fun t : ℝ ↦ (4 / 3) * Real.pi * t ^ 3)
      ((4 / 3) * Real.pi * (3 * r ^ 2)) r := by
    simpa using ((hasDerivAt_id r).pow 3).const_mul ((4 / 3) * Real.pi)
  convert (hb.sub (hasDerivAt_sphereInterVol (R := r₀) (r := r) hv)).div_const
    (mcphVolAnn R r₀) using 1
  rw [sphereInterVolDeriv_def]; field_simp [hRr₀, hv, hpi]; ring

private lemma hasDerivAt_mcphCdfCapOut {R r₀ v r : ℝ} (hRr₀ : R ^ 3 - r₀ ^ 3 ≠ 0) (hv : v ≠ 0) :
    HasDerivAt (mcphCdfCapOut R r₀ v) (mcphPdfCap R r₀ v r) r := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  convert (hasDerivAt_sphereInterVol (R := R) (r := r) hv).div_const (mcphVolAnn R r₀) using 1
  rw [sphereInterVolDeriv_def]; field_simp [hRr₀, hv, hpi]; ring

private lemma hasDerivAt_mcphCdfCapAnn {R r₀ v r : ℝ} (hRr₀ : R ^ 3 - r₀ ^ 3 ≠ 0) (hv : v ≠ 0) :
    HasDerivAt (mcphCdfCapAnn R r₀ v) (mcphPdfCap R r₀ v r) r := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  convert ((hasDerivAt_sphereInterVol (R := R) (r := r) hv).sub
    (hasDerivAt_const r ((4 / 3) * Real.pi * r₀ ^ 3))).div_const (mcphVolAnn R r₀) using 1
  rw [sphereInterVolDeriv_def]; field_simp [hRr₀, hv, hpi]; ring

private lemma hasDerivAt_mcphCdfBand {R r₀ v r : ℝ} (hRr₀ : R ^ 3 - r₀ ^ 3 ≠ 0) (hv : v ≠ 0) :
    HasDerivAt (mcphCdfBand R r₀ v) (mcphPdfBand R r₀ v r) r := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  convert ((hasDerivAt_sphereInterVol (R := R) (r := r) hv).sub
    (hasDerivAt_sphereInterVol (R := r₀) (r := r) hv)).div_const (mcphVolAnn R r₀) using 1
  rw [sphereInterVolDeriv_def, sphereInterVolDeriv_def]; field_simp [hRr₀, hv, hpi]; ring

/-! ### 2. Theorem 1: Conditional Distance Distribution for 3D MCP -/

/-- Nonnegativity of the conditional distance PDF `mcpCondPdf R v r` (Theorem 1). -/
theorem mcpCondPdf_nonneg {R v r : ℝ} (hR : 0 < R) (hv : 0 ≤ v) : 0 ≤ mcpCondPdf R v r := by
  rw [mcpCondPdf_def]
  split_ifs with hvR h1 h2 h3
  · obtain ⟨hr0, _⟩ := h1; positivity
  · obtain ⟨hr1, hr2⟩ := h2
    have hvpos : 0 < v := lt_of_le_of_ne hv (by intro hv0; linarith)
    have hr0 : 0 ≤ r := by linarith
    have ha : 0 ≤ R - v + r := by linarith
    have hb : 0 < R + v - r := by linarith
    positivity
  · exact le_rfl
  · obtain ⟨hr1, hr2⟩ := h3
    have hvpos : 0 < v := by linarith
    have hr0 : 0 < r := by linarith
    have ha : 0 ≤ R - v + r := by linarith
    have hb : 0 < R + v - r := by linarith
    positivity
  · exact le_rfl

/-- Piecewise radial derivative of `mcpCondCdf R v` away from the transition points
`{0, R - v, v - R, R + v}` (Theorem 1 and Appendix A). -/
theorem hasDerivAt_mcpCondCdf {R v r : ℝ} (hR : 0 < R) (hv : 0 ≤ v)
    (hr0 : r ≠ 0) (hr1 : r ≠ R - v) (hr2 : r ≠ v - R) (hr3 : r ≠ R + v) :
    HasDerivAt (mcpCondCdf R v) (mcpCondPdf R v r) r := by
  have hR0 : R ≠ 0 := hR.ne'
  by_cases hvR : v ≤ R
  · rcases lt_or_gt_of_ne hr0 with hlt0 | hgt0
    · rw [mcpCondPdf_def, ite_of_true hvR]; split_ifs <;> try linarith
      exact hasDerivAt_const_of_Iio hlt0 fun t ht ↦ by
        rw [mcpCondCdf_def, ite_of_true hvR, ite_of_true ht]
    · rcases lt_or_gt_of_ne hr1 with hlt1 | hgt1
      · rw [mcpCondPdf_def, ite_of_true hvR, ite_of_true ⟨hgt0.le, hlt1⟩]
        exact hasDerivAt_of_Ioo ⟨hgt0, hlt1⟩ (hasDerivAt_pow3_div (R ^ 3) r) fun t ht ↦ by
          rw [mcpCondCdf_def, ite_of_true hvR, ite_of_false (not_lt.mpr ht.1.le), ite_of_true ht.2]
      · rcases lt_or_gt_of_ne hr3 with hlt3 | hgt3
        · have hv0 : v ≠ 0 := by intro hv0; linarith
          have hvpos : 0 < v := lt_of_le_of_ne hv hv0.symm
          rw [mcpCondPdf_def, ite_of_true hvR, ite_of_false (by rintro ⟨_, h⟩; linarith),
            ite_of_true ⟨hgt1.le, hlt3⟩]
          exact hasDerivAt_of_Ioo ⟨hgt1, hlt3⟩ (hasDerivAt_mcpCap hR0 hv0) fun t ht ↦ by
            rw [mcpCondCdf_def, ite_of_true hvR, ite_of_false (by linarith [ht.1]),
              ite_of_false (not_lt.mpr ht.1.le), ite_of_true ht.2]
        · rw [mcpCondPdf_def, ite_of_true hvR]; split_ifs <;> try linarith
          exact hasDerivAt_const_of_Ioi hgt3 fun t ht ↦ by
            rw [mcpCondCdf_def, ite_of_true hvR, ite_of_false (by linarith),
              ite_of_false (by linarith), ite_of_false (not_lt.mpr ht.le)]
  · have hRv : R < v := lt_of_not_ge hvR
    have hv0 : v ≠ 0 := by intro hv0; linarith
    rcases lt_or_gt_of_ne hr2 with hlt2 | hgt2
    · rw [mcpCondPdf_def, ite_of_false hvR, ite_of_false (by rintro ⟨h, _⟩; linarith)]
      exact hasDerivAt_const_of_Iio hlt2 fun t ht ↦ by
        rw [mcpCondCdf_def, ite_of_false hvR, ite_of_true ht]
    · rcases lt_or_gt_of_ne hr3 with hlt3 | hgt3
      · rw [mcpCondPdf_def, ite_of_false hvR, ite_of_true ⟨hgt2.le, hlt3⟩]
        exact hasDerivAt_of_Ioo ⟨hgt2, hlt3⟩ (hasDerivAt_mcpCap hR0 hv0) fun t ht ↦ by
          rw [mcpCondCdf_def, ite_of_false hvR, ite_of_false (not_lt.mpr ht.1.le), ite_of_true ht.2]
      · rw [mcpCondPdf_def, ite_of_false hvR, ite_of_false (by rintro ⟨_, h⟩; linarith)]
        exact hasDerivAt_const_of_Ioi hgt3 fun t ht ↦ by
          rw [mcpCondCdf_def, ite_of_false hvR, ite_of_false (by linarith),
            ite_of_false (not_lt.mpr ht.le)]

/-- Fundamental Theorem of Calculus relation `mcpCondCdf R v r = ∫ u in 0..r, mcpCondPdf R v u`
for all `R > 0`, `v ≥ 0`, and `r ≥ 0` (Theorem 1 and Appendix A). -/
theorem mcpCondCdf_eq_integral_mcpCondPdf {R v r : ℝ} (hR : 0 < R) (hv : 0 ≤ v) (hr : 0 ≤ r) :
    mcpCondCdf R v r = ∫ u in (0 : ℝ)..r, mcpCondPdf R v u := by
  have hR0 : R ≠ 0 := hR.ne'
  by_cases hvR : v ≤ R
  · rw [mcpCondCdf_def, ite_of_true hvR, ite_of_false (not_lt.mpr hr)]
    by_cases hv0 : v = 0
    · subst hv0; simp only [sub_zero, add_zero]
      have hf₁ : ∀ u ∈ Ioo (0 : ℝ) R, mcpCondPdf R 0 u = 3 * u ^ 2 / R ^ 3 := fun u hu ↦ by
        rw [mcpCondPdf_def, ite_of_true hR.le, ite_of_true ⟨hu.1.le, by linarith [hu.2]⟩]
      have hf₂ : ∀ u ∈ Ioi R, mcpCondPdf R 0 u = 0 := fun u hu ↦ by
        rw [mcpCondPdf_def, ite_of_true hR.le]; split_ifs <;> linarith [hu.out]
      split_ifs with h1
      · rw [integral_eq_sub_of_Ioo_hasDerivAt hr (hasDerivAt_pow3_div (R ^ 3))
          (by fun_prop) (fun u hu ↦ hf₁ u ⟨hu.1, hu.2.trans h1⟩)]; ring
      · have h1' : R ≤ r := le_of_not_gt h1
        rw [← intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_of_Ioo_eq_continuous hR.le (by fun_prop) hf₁)
            (intervalIntegrable_of_Ioo_eq_continuous h1' continuous_const (fun u hu ↦ hf₂ u hu.1)),
          integral_eq_sub_of_Ioo_hasDerivAt hR.le (hasDerivAt_pow3_div (R ^ 3)) (by fun_prop) hf₁,
          integral_eq_sub_of_Ioo_hasDerivAt h1' (fun u ↦ hasDerivAt_const u (1 : ℝ))
            continuous_const (fun u hu ↦ hf₂ u hu.1)]
        field_simp [hR0]; ring
    · have hvpos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
      let gCap := fun t ↦ sphereInterVol v t R / ((4 / 3) * Real.pi * R ^ 3)
      let gCap' := fun t ↦ (3 / 4) * (t * (R - v + t) * (R + v - t)) / (R ^ 3 * v)
      have hj₁ : gCap (R - v) = (R - v) ^ 3 / R ^ 3 := by
        dsimp [gCap]; rw [sphereInterVol_sub_left hv0]; field_simp [hR0, Real.pi_ne_zero]
      have hj₂ : gCap (R + v) = 1 := by
        dsimp [gCap]; rw [sphereInterVol_add_right hv0]; field_simp [hR0, Real.pi_ne_zero]
      have h5 := integral_five_piece (f := mcpCondPdf R v)
        (g₀ := fun _ ↦ (0 : ℝ)) (g₁ := fun t ↦ t ^ 3 / R ^ 3) (g₂ := gCap) (g₃ := gCap)
        (g₀' := fun _ ↦ (0 : ℝ)) (g₁' := fun t ↦ 3 * t ^ 2 / R ^ 3) (g₂' := gCap') (g₃' := gCap')
        le_rfl (sub_nonneg.mpr hvR) (by linarith) le_rfl hr
        (fun x ↦ hasDerivAt_const x (0 : ℝ)) continuous_const
        (hasDerivAt_pow3_div (R ^ 3)) (by fun_prop)
        (fun _ ↦ hasDerivAt_mcpCap hR0 hv0) (by fun_prop)
        (fun _ ↦ hasDerivAt_mcpCap hR0 hv0) (by fun_prop)
        (fun _ hx ↦ False.elim (lt_irrefl _ (hx.1.trans hx.2)))
        (fun u hu ↦ by rw [mcpCondPdf_def, ite_of_true hvR, ite_of_true ⟨hu.1.le, hu.2⟩])
        (fun u hu ↦ by
          rw [mcpCondPdf_def, ite_of_true hvR, ite_of_false (by rintro ⟨_, h⟩; linarith [hu.1]),
            ite_of_true ⟨hu.1.le, hu.2⟩])
        (fun _ hx ↦ False.elim (lt_irrefl _ (hx.1.trans hx.2)))
        (fun u hu ↦ by rw [mcpCondPdf_def, ite_of_true hvR]; split_ifs <;> linarith [hu.out])
        rfl (by ring) hj₁ rfl hj₂
      dsimp only [gCap] at h5
      rw [ite_of_false (not_lt.mpr hr)] at h5
      by_cases hrv : r < R + v
      · simp only [ite_of_true hrv] at h5 ⊢; exact h5
      · simp only [ite_of_false hrv] at h5 ⊢; exact h5
  · have hRv : R < v := lt_of_not_ge hvR
    have hv0 : v ≠ 0 := by intro hv0; linarith
    let gCap := fun t ↦ sphereInterVol v t R / ((4 / 3) * Real.pi * R ^ 3)
    let gCap' := fun t ↦ (3 / 4) * (t * (R - v + t) * (R + v - t)) / (R ^ 3 * v)
    have hj₁ : gCap (v - R) = 0 := by dsimp [gCap]; rw [sphereInterVol_sub_right, zero_div]
    have hj₂ : gCap (R + v) = 1 := by
      dsimp [gCap]; rw [sphereInterVol_add_right hv0]; field_simp [hR0, Real.pi_ne_zero]
    rw [mcpCondCdf_def, ite_of_false hvR]
    have h5 := integral_five_piece (f := mcpCondPdf R v)
      (g₀ := fun _ ↦ (0 : ℝ)) (g₁ := gCap) (g₂ := gCap) (g₃ := gCap)
      (g₀' := fun _ ↦ (0 : ℝ)) (g₁' := gCap') (g₂' := gCap') (g₃' := gCap')
      (b₁ := v - R) (b₂ := R + v) (b₃ := R + v) (b₄ := R + v) (r := r)
      (by linarith) (by linarith) le_rfl le_rfl hr
      (fun x ↦ hasDerivAt_const x (0 : ℝ)) continuous_const
      (fun _ ↦ hasDerivAt_mcpCap hR0 hv0) (by fun_prop)
      (fun _ ↦ hasDerivAt_mcpCap hR0 hv0) (by fun_prop)
      (fun _ ↦ hasDerivAt_mcpCap hR0 hv0) (by fun_prop)
      (fun u hu ↦ by
        rw [mcpCondPdf_def, ite_of_false hvR, ite_of_false (by rintro ⟨_, h⟩; linarith [hu.2])])
      (fun u hu ↦ by rw [mcpCondPdf_def, ite_of_false hvR, ite_of_true ⟨hu.1.le, hu.2⟩])
      (fun _ hx ↦ False.elim (lt_irrefl _ (hx.1.trans hx.2)))
      (fun _ hx ↦ False.elim (lt_irrefl _ (hx.1.trans hx.2)))
      (fun u hu ↦ by
        rw [mcpCondPdf_def, ite_of_false hvR, ite_of_false (by rintro ⟨_, h⟩; linarith [hu.out])])
      rfl hj₁ rfl rfl hj₂
    dsimp only [gCap] at h5
    by_cases hrv : r < R + v
    · simp only [ite_of_true hrv] at h5 ⊢; exact h5
    · simp only [ite_of_false hrv] at h5 ⊢; exact h5

/-- Probability normalization `∫ u in Ioi 0, mcpCondPdf R v u = 1` for `R > 0` and `v ≥ 0`
(Theorem 1). -/
theorem integral_Ioi_mcpCondPdf_eq_one {R v : ℝ} (hR : 0 < R) (hv : 0 ≤ v) :
    ∫ u in Ioi (0 : ℝ), mcpCondPdf R v u = 1 := by
  have hRv : 0 ≤ R + v := by linarith
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self]
  · rw [← intervalIntegral.integral_of_le hRv, ← mcpCondCdf_eq_integral_mcpCondPdf hR hv hRv,
      mcpCondCdf_def]
    split_ifs <;> linarith
  · intro u hu
    have hgt : R + v < u := not_le.mp fun hle ↦ hu.2 ⟨hu.1, hle⟩
    rw [mcpCondPdf_def]; split_ifs <;> linarith

/-! ### 3. Theorem 2: Conditional Distance Distribution for 3D MCP-H (Self-Hole Bound) -/

private lemma mcphUpperCondCdf_case1 {R r₀ v r : ℝ} (hv1 : v < min r₀ ((R - r₀) / 2)) :
    mcphUpperCondCdf R r₀ v r =
      if r < r₀ - v then 0 else if r < r₀ + v then mcphCdfDiff R r₀ v r
      else if r < R - v then mcphCdfAnn R r₀ r
      else if r < R + v then mcphCdfCapAnn R r₀ v r else 1 := by
  rw [mcphUpperCondCdf_def]; dsimp only; rw [ite_of_true hv1]

private lemma mcphUpperCondCdf_case2 {R r₀ v r : ℝ}
    (hv1 : ¬ v < min r₀ ((R - r₀) / 2)) (hv2 : v < r₀) :
    mcphUpperCondCdf R r₀ v r =
      if r < r₀ - v then 0 else if r < R - v then mcphCdfDiff R r₀ v r
      else if r < r₀ + v then mcphCdfBand R r₀ v r
      else if r < R + v then mcphCdfCapAnn R r₀ v r else 1 := by
  rw [mcphUpperCondCdf_def]; dsimp only; rw [ite_of_false hv1, ite_of_true hv2]

private lemma mcphUpperCondCdf_case3 {R r₀ v r : ℝ}
    (hv1 : ¬ v < min r₀ ((R - r₀) / 2)) (hv2 : ¬ v < r₀) (hv3 : v < max r₀ ((R - r₀) / 2)) :
    mcphUpperCondCdf R r₀ v r =
      if r < 0 then 0 else if r < v - r₀ then mcphCdfBall R r₀ r
      else if r < v + r₀ then mcphCdfDiff R r₀ v r
      else if r < R - v then mcphCdfAnn R r₀ r
      else if r < R + v then mcphCdfCapAnn R r₀ v r else 1 := by
  rw [mcphUpperCondCdf_def]; dsimp only; rw [ite_of_false hv1, ite_of_false hv2, ite_of_true hv3]

private lemma mcphUpperCondCdf_case4 {R r₀ v r : ℝ}
    (hv1 : ¬ v < min r₀ ((R - r₀) / 2)) (hv2 : ¬ v < r₀)
    (hv3 : ¬ v < max r₀ ((R - r₀) / 2)) (hv4 : v < (R + r₀) / 2) :
    mcphUpperCondCdf R r₀ v r =
      if r < 0 then 0 else if r < v - r₀ then mcphCdfBall R r₀ r
      else if r < R - v then mcphCdfDiff R r₀ v r
      else if r < v + r₀ then mcphCdfBand R r₀ v r
      else if r < R + v then mcphCdfCapAnn R r₀ v r else 1 := by
  rw [mcphUpperCondCdf_def]; dsimp only
  rw [ite_of_false hv1, ite_of_false hv2, ite_of_false hv3, ite_of_true hv4]

private lemma mcphUpperCondCdf_case5 {R r₀ v r : ℝ}
    (hv1 : ¬ v < min r₀ ((R - r₀) / 2)) (hv2 : ¬ v < r₀)
    (hv3 : ¬ v < max r₀ ((R - r₀) / 2)) (hv4 : ¬ v < (R + r₀) / 2) (hv5 : v < R) :
    mcphUpperCondCdf R r₀ v r =
      if r < 0 then 0 else if r < R - v then mcphCdfBall R r₀ r
      else if r < v - r₀ then mcphCdfCapOut R r₀ v r
      else if r < v + r₀ then mcphCdfBand R r₀ v r
      else if r < R + v then mcphCdfCapAnn R r₀ v r else 1 := by
  rw [mcphUpperCondCdf_def]; dsimp only
  rw [ite_of_false hv1, ite_of_false hv2, ite_of_false hv3, ite_of_false hv4, ite_of_true hv5]

private lemma mcphUpperCondCdf_case6 {R r₀ v r : ℝ}
    (hv1 : ¬ v < min r₀ ((R - r₀) / 2)) (hv2 : ¬ v < r₀)
    (hv3 : ¬ v < max r₀ ((R - r₀) / 2)) (hv4 : ¬ v < (R + r₀) / 2) (hv5 : ¬ v < R) :
    mcphUpperCondCdf R r₀ v r =
      if r < v - R then 0 else if r < v - r₀ then mcphCdfCapOut R r₀ v r
      else if r < v + r₀ then mcphCdfBand R r₀ v r
      else if r < R + v then mcphCdfCapAnn R r₀ v r else 1 := by
  rw [mcphUpperCondCdf_def]; dsimp only
  rw [ite_of_false hv1, ite_of_false hv2, ite_of_false hv3, ite_of_false hv4, ite_of_false hv5]

private lemma mcphUpperCondPdf_case1 {R r₀ v r : ℝ} (hv1 : v < min r₀ ((R - r₀) / 2)) :
    mcphUpperCondPdf R r₀ v r =
      if r₀ - v ≤ r ∧ r < r₀ + v then mcphPdfDiff R r₀ v r
      else if v + r₀ ≤ r ∧ r < R - v then mcphPdfBall R r₀ r
      else if R - v ≤ r ∧ r < R + v then mcphPdfCap R r₀ v r else 0 := by
  rw [mcphUpperCondPdf_def]; dsimp only; rw [ite_of_true hv1]

private lemma mcphUpperCondPdf_case2 {R r₀ v r : ℝ}
    (hv1 : ¬ v < min r₀ ((R - r₀) / 2)) (hv2 : v < r₀) :
    mcphUpperCondPdf R r₀ v r =
      if r₀ - v ≤ r ∧ r < R - v then mcphPdfDiff R r₀ v r
      else if R - v ≤ r ∧ r < r₀ + v then mcphPdfBand R r₀ v r
      else if r₀ + v ≤ r ∧ r < R + v then mcphPdfCap R r₀ v r else 0 := by
  rw [mcphUpperCondPdf_def]; dsimp only; rw [ite_of_false hv1, ite_of_true hv2]

private lemma mcphUpperCondPdf_case3 {R r₀ v r : ℝ}
    (hv1 : ¬ v < min r₀ ((R - r₀) / 2)) (hv2 : ¬ v < r₀) (hv3 : v < max r₀ ((R - r₀) / 2)) :
    mcphUpperCondPdf R r₀ v r =
      if (0 ≤ r ∧ r < v - r₀) ∨ (v + r₀ ≤ r ∧ r < R - v) then mcphPdfBall R r₀ r
      else if v - r₀ ≤ r ∧ r < v + r₀ then mcphPdfDiff R r₀ v r
      else if R - v ≤ r ∧ r < R + v then mcphPdfCap R r₀ v r else 0 := by
  rw [mcphUpperCondPdf_def]; dsimp only; rw [ite_of_false hv1, ite_of_false hv2, ite_of_true hv3]

private lemma mcphUpperCondPdf_case4 {R r₀ v r : ℝ}
    (hv1 : ¬ v < min r₀ ((R - r₀) / 2)) (hv2 : ¬ v < r₀)
    (hv3 : ¬ v < max r₀ ((R - r₀) / 2)) (hv4 : v < (R + r₀) / 2) :
    mcphUpperCondPdf R r₀ v r =
      if 0 ≤ r ∧ r < v - r₀ then mcphPdfBall R r₀ r
      else if v - r₀ ≤ r ∧ r < R - v then mcphPdfDiff R r₀ v r
      else if R - v ≤ r ∧ r < v + r₀ then mcphPdfBand R r₀ v r
      else if v + r₀ ≤ r ∧ r < R + v then mcphPdfCap R r₀ v r else 0 := by
  rw [mcphUpperCondPdf_def]; dsimp only
  rw [ite_of_false hv1, ite_of_false hv2, ite_of_false hv3, ite_of_true hv4]

private lemma mcphUpperCondPdf_case5 {R r₀ v r : ℝ}
    (hv1 : ¬ v < min r₀ ((R - r₀) / 2)) (hv2 : ¬ v < r₀)
    (hv3 : ¬ v < max r₀ ((R - r₀) / 2)) (hv4 : ¬ v < (R + r₀) / 2) (hv5 : v < R) :
    mcphUpperCondPdf R r₀ v r =
      if 0 ≤ r ∧ r < R - v then mcphPdfBall R r₀ r
      else if (R - v ≤ r ∧ r < v - r₀) ∨ (v + r₀ ≤ r ∧ r < R + v) then mcphPdfCap R r₀ v r
      else if v - r₀ ≤ r ∧ r < v + r₀ then mcphPdfBand R r₀ v r else 0 := by
  rw [mcphUpperCondPdf_def]; dsimp only
  rw [ite_of_false hv1, ite_of_false hv2, ite_of_false hv3, ite_of_false hv4, ite_of_true hv5]

private lemma mcphUpperCondPdf_case6 {R r₀ v r : ℝ}
    (hv1 : ¬ v < min r₀ ((R - r₀) / 2)) (hv2 : ¬ v < r₀)
    (hv3 : ¬ v < max r₀ ((R - r₀) / 2)) (hv4 : ¬ v < (R + r₀) / 2) (hv5 : ¬ v < R) :
    mcphUpperCondPdf R r₀ v r =
      if (v - R ≤ r ∧ r < v - r₀) ∨ (v + r₀ ≤ r ∧ r < R + v) then mcphPdfCap R r₀ v r
      else if v - r₀ ≤ r ∧ r < v + r₀ then mcphPdfBand R r₀ v r else 0 := by
  rw [mcphUpperCondPdf_def]; dsimp only
  rw [ite_of_false hv1, ite_of_false hv2, ite_of_false hv3, ite_of_false hv4, ite_of_false hv5]

private lemma pdfDiff_nonneg {R r₀ v r : ℝ} (hr₀ : 0 < r₀) (hRr₀ : 0 < R ^ 3 - r₀ ^ 3)
    (hv : 0 < v) (hr : 0 ≤ r) (hsub : r₀ - v ≤ r) :
    0 ≤ mcphPdfDiff R r₀ v r := by
  have hv0 : v ≠ 0 := hv.ne'
  have heq : 3 * r ^ 2 - (3 * r / (4 * v)) * (r₀ - v + r) * (r₀ + v - r) =
      (3 * r * (r + v - r₀) * (r + v + r₀)) / (4 * v) := by
    field_simp [hv0]; ring
  dsimp [mcphPdfDiff]; rw [heq]
  have ha : 0 ≤ r + v - r₀ := by linarith
  have hb : 0 < r + v + r₀ := by linarith
  positivity

private lemma pdfCap_nonneg {R r₀ v r : ℝ} (hRr₀ : 0 < R ^ 3 - r₀ ^ 3)
    (hv : 0 < v) (hr : 0 ≤ r) (h1 : v - R ≤ r) (h2 : r < R + v) :
    0 ≤ mcphPdfCap R r₀ v r := by
  have ha : 0 ≤ R - v + r := by linarith
  have hb : 0 < R + v - r := by linarith
  dsimp [mcphPdfCap]; positivity

private lemma pdfBand_nonneg {R r₀ v r : ℝ} (hRr₀ : 0 < R ^ 3 - r₀ ^ 3)
    (hR2r₀2 : 0 < R ^ 2 - r₀ ^ 2) (hv : 0 < v) (hr : 0 ≤ r) :
    0 ≤ mcphPdfBand R r₀ v r := by
  dsimp [mcphPdfBand]; positivity

/-- Nonnegativity of the self-hole upper-bound conditional distance PDF
`mcphUpperCondPdf R r₀ v r` across all six regimes (Theorem 2). -/
theorem mcphUpperCondPdf_nonneg {R r₀ v r : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R) (hv : 0 ≤ v) :
    0 ≤ mcphUpperCondPdf R r₀ v r := by
  have hRr₀ : 0 < R ^ 3 - r₀ ^ 3 := sub_pos.mpr (pow_lt_pow_left₀ hR hr₀.le (by norm_num))
  have hR2r₀2 : 0 < R ^ 2 - r₀ ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hR hr₀.le (by norm_num))
  by_cases hv1 : v < min r₀ ((R - r₀) / 2)
  · have hmin1 : v < r₀ := lt_of_lt_of_le hv1 (min_le_left _ _)
    rw [mcphUpperCondPdf_case1 hv1]
    split_ifs with h1 h2 h3
    · exact pdfDiff_nonneg hr₀ hRr₀ (lt_of_le_of_ne hv (by intro hv0; linarith))
        (by linarith [h1.1]) h1.1
    · positivity
    · exact pdfCap_nonneg hRr₀ (lt_of_le_of_ne hv (by intro hv0; linarith))
        (by linarith [h3.1]) (by linarith [h3.1]) h3.2
    · exact le_rfl
  · have hvpos : 0 < v := by
      by_contra hle; have hv0 : v = 0 := le_antisymm (not_lt.mp hle) hv
      exact hv1 (by rw [hv0]; exact lt_min hr₀ (by linarith))
    by_cases hv2 : v < r₀
    · rw [mcphUpperCondPdf_case2 hv1 hv2]
      split_ifs with h1 h2 h3
      · exact pdfDiff_nonneg hr₀ hRr₀ hvpos (by linarith [h1.1]) h1.1
      · exact pdfBand_nonneg hRr₀ hR2r₀2 hvpos (by linarith [h2.1])
      · exact pdfCap_nonneg hRr₀ hvpos (by linarith [h3.1]) (by linarith [h3.1]) h3.2
      · exact le_rfl
    · by_cases hv3 : v < max r₀ ((R - r₀) / 2)
      · have hhalf : v < (R - r₀) / 2 := (lt_max_iff.mp hv3).resolve_left hv2
        rw [mcphUpperCondPdf_case3 hv1 hv2 hv3]
        split_ifs with h1 h2 h3
        · positivity
        · exact pdfDiff_nonneg hr₀ hRr₀ hvpos (by linarith [h2.1]) (by linarith [h2.1])
        · exact pdfCap_nonneg hRr₀ hvpos (by linarith [h3.1]) (by linarith [h3.1]) h3.2
        · exact le_rfl
      · by_cases hv4 : v < (R + r₀) / 2
        · rw [mcphUpperCondPdf_case4 hv1 hv2 hv3 hv4]
          split_ifs with h1 h2 h3 h4
          · positivity
          · exact pdfDiff_nonneg hr₀ hRr₀ hvpos (by linarith [h2.1]) (by linarith [h2.1])
          · exact pdfBand_nonneg hRr₀ hR2r₀2 hvpos (by linarith [h3.1])
          · exact pdfCap_nonneg hRr₀ hvpos (by linarith [h4.1]) (by linarith [h4.1]) h4.2
          · exact le_rfl
        · by_cases hv5 : v < R
          · rw [mcphUpperCondPdf_case5 hv1 hv2 hv3 hv4 hv5]
            split_ifs with h1 h2 h3
            · positivity
            · rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
              · exact pdfCap_nonneg hRr₀ hvpos (by linarith) (by linarith) (by linarith)
              · exact pdfCap_nonneg hRr₀ hvpos (by linarith) (by linarith) h2b
            · exact pdfBand_nonneg hRr₀ hR2r₀2 hvpos (by linarith [h3.1])
            · exact le_rfl
          · have hRv : R ≤ v := le_of_not_gt hv5
            rw [mcphUpperCondPdf_case6 hv1 hv2 hv3 hv4 hv5]
            split_ifs with h1 h2
            · rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
              · exact pdfCap_nonneg hRr₀ hvpos (by linarith) h1a (by linarith)
              · exact pdfCap_nonneg hRr₀ hvpos (by linarith) (by linarith) h1b
            · exact pdfBand_nonneg hRr₀ hR2r₀2 hvpos (by linarith [h2.1])
            · exact le_rfl

/-- Piecewise radial derivative of `mcphUpperCondCdf R r₀ v` away from the transition points
`{0, r₀ - v, v - r₀, R - v, v - R, r₀ + v, R + v}` across all six regimes (Theorem 2). -/
theorem hasDerivAt_mcphUpperCondCdf {R r₀ v r : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R) (hv : 0 ≤ v)
    (hr0 : r ≠ 0) (hr1 : r ≠ r₀ - v) (hr2 : r ≠ v - r₀)
    (hr3 : r ≠ R - v) (hr4 : r ≠ v - R) (hr5 : r ≠ r₀ + v) (hr6 : r ≠ R + v) :
    HasDerivAt (mcphUpperCondCdf R r₀ v) (mcphUpperCondPdf R r₀ v r) r := by
  have hRr₀ := sub_cube_ne_zero hr₀ hR
  by_cases hv1 : v < min r₀ ((R - r₀) / 2)
  · have hmin1 : v < r₀ := lt_of_lt_of_le hv1 (min_le_left _ _)
    have hmin2 : v < (R - r₀) / 2 := lt_of_lt_of_le hv1 (min_le_right _ _)
    rw [mcphUpperCondPdf_case1 hv1]
    rcases lt_or_gt_of_ne hr1 with hlt1 | hgt1
    · split_ifs <;> try linarith
      exact hasDerivAt_const_of_Iio hlt1 fun t ht ↦ by
        rw [mcphUpperCondCdf_case1 hv1, ite_of_true ht]
    · rcases lt_or_gt_of_ne hr5 with hlt5 | hgt5
      · have hv0 : v ≠ 0 := by intro hv0; linarith
        rw [ite_of_true ⟨hgt1.le, hlt5⟩]
        exact hasDerivAt_of_Ioo ⟨hgt1, hlt5⟩ (hasDerivAt_mcphCdfDiff hRr₀ hv0) fun t ht ↦ by
          rw [mcphUpperCondCdf_case1 hv1, ite_of_false (not_lt.mpr ht.1.le), ite_of_true ht.2]
      · rcases lt_or_gt_of_ne hr3 with hlt3 | hgt3
        · rw [ite_of_false (by rintro ⟨_, h⟩; linarith), ite_of_true ⟨by linarith, hlt3⟩]
          exact hasDerivAt_of_Ioo ⟨hgt5, hlt3⟩ (hasDerivAt_mcphCdfAnn R r₀ r) fun t ht ↦ by
            rw [mcphUpperCondCdf_case1 hv1, ite_of_false (by linarith [ht.1]),
              ite_of_false (not_lt.mpr ht.1.le), ite_of_true ht.2]
        · rcases lt_or_gt_of_ne hr6 with hlt6 | hgt6
          · have hv0 : v ≠ 0 := by intro hv0; linarith
            have hvpos : 0 < v := lt_of_le_of_ne hv hv0.symm
            rw [ite_of_false (by rintro ⟨_, h⟩; linarith),
              ite_of_false (by rintro ⟨_, h⟩; linarith), ite_of_true ⟨hgt3.le, hlt6⟩]
            exact hasDerivAt_of_Ioo ⟨hgt3, hlt6⟩ (hasDerivAt_mcphCdfCapAnn hRr₀ hv0)
              fun t ht ↦ by rw [mcphUpperCondCdf_case1 hv1, ite_of_false (by linarith [ht.1]),
                ite_of_false (by linarith [ht.1]), ite_of_false (not_lt.mpr ht.1.le),
                ite_of_true ht.2]
          · split_ifs <;> try linarith
            exact hasDerivAt_const_of_Ioi hgt6 fun t ht ↦ by
              rw [mcphUpperCondCdf_case1 hv1, ite_of_false (by linarith),
                ite_of_false (by linarith), ite_of_false (by linarith),
                ite_of_false (not_lt.mpr ht.le)]
  · by_cases hv2 : v < r₀
    · have hvpos : 0 < v := by
        by_contra hle; have hv0 : v = 0 := le_antisymm (not_lt.mp hle) hv
        exact hv1 (by rw [hv0]; exact lt_min hr₀ (by linarith))
      have hv0 : v ≠ 0 := hvpos.ne'
      have hhalf : (R - r₀) / 2 ≤ v := le_of_not_gt fun hlt ↦ hv1 (lt_min hv2 hlt)
      rw [mcphUpperCondPdf_case2 hv1 hv2]
      rcases lt_or_gt_of_ne hr1 with hlt1 | hgt1
      · split_ifs <;> try linarith
        exact hasDerivAt_const_of_Iio hlt1 fun t ht ↦ by
          rw [mcphUpperCondCdf_case2 hv1 hv2, ite_of_true ht]
      · rcases lt_or_gt_of_ne hr3 with hlt3 | hgt3
        · rw [ite_of_true ⟨hgt1.le, hlt3⟩]
          exact hasDerivAt_of_Ioo ⟨hgt1, hlt3⟩ (hasDerivAt_mcphCdfDiff hRr₀ hv0) fun t ht ↦ by
            rw [mcphUpperCondCdf_case2 hv1 hv2, ite_of_false (not_lt.mpr ht.1.le), ite_of_true ht.2]
        · rcases lt_or_gt_of_ne hr5 with hlt5 | hgt5
          · rw [ite_of_false (by rintro ⟨_, h⟩; linarith), ite_of_true ⟨hgt3.le, hlt5⟩]
            exact hasDerivAt_of_Ioo ⟨hgt3, hlt5⟩ (hasDerivAt_mcphCdfBand hRr₀ hv0) fun t ht ↦ by
              rw [mcphUpperCondCdf_case2 hv1 hv2, ite_of_false (by linarith [ht.1]),
                ite_of_false (not_lt.mpr ht.1.le), ite_of_true ht.2]
          · rcases lt_or_gt_of_ne hr6 with hlt6 | hgt6
            · rw [ite_of_false (by rintro ⟨_, h⟩; linarith),
                ite_of_false (by rintro ⟨_, h⟩; linarith), ite_of_true ⟨hgt5.le, hlt6⟩]
              exact hasDerivAt_of_Ioo ⟨hgt5, hlt6⟩ (hasDerivAt_mcphCdfCapAnn hRr₀ hv0)
                fun t ht ↦ by rw [mcphUpperCondCdf_case2 hv1 hv2,
                  ite_of_false (by linarith [ht.1]), ite_of_false (by linarith [ht.1]),
                  ite_of_false (not_lt.mpr ht.1.le), ite_of_true ht.2]
            · split_ifs <;> try linarith
              exact hasDerivAt_const_of_Ioi hgt6 fun t ht ↦ by
                rw [mcphUpperCondCdf_case2 hv1 hv2, ite_of_false (by linarith),
                  ite_of_false (by linarith), ite_of_false (by linarith),
                  ite_of_false (not_lt.mpr ht.le)]
    · have hr₀v : r₀ ≤ v := le_of_not_gt hv2
      by_cases hv3 : v < max r₀ ((R - r₀) / 2)
      · have hv0 : v ≠ 0 := by intro hv0; linarith
        have hhalf : v < (R - r₀) / 2 := (lt_max_iff.mp hv3).resolve_left hv2
        rw [mcphUpperCondPdf_case3 hv1 hv2 hv3]
        rcases lt_or_gt_of_ne hr0 with hlt0 | hgt0
        · rw [ite_of_false (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith),
            ite_of_false (by rintro ⟨h, _⟩; linarith), ite_of_false (by rintro ⟨h, _⟩; linarith)]
          exact hasDerivAt_const_of_Iio hlt0 fun t ht ↦ by
            rw [mcphUpperCondCdf_case3 hv1 hv2 hv3, ite_of_true ht]
        · rcases lt_or_gt_of_ne hr2 with hlt2 | hgt2
          · rw [ite_of_true (Or.inl ⟨hgt0.le, hlt2⟩)]
            exact hasDerivAt_of_Ioo ⟨hgt0, hlt2⟩ (hasDerivAt_pow3_div (R ^ 3 - r₀ ^ 3) r)
              fun t ht ↦ by rw [mcphUpperCondCdf_case3 hv1 hv2 hv3,
                ite_of_false (not_lt.mpr ht.1.le), ite_of_true ht.2]
          · rcases lt_or_gt_of_ne hr5 with hlt5 | hgt5
            · rw [ite_of_false (by rintro (h | h) <;> linarith), ite_of_true ⟨hgt2.le, by linarith⟩]
              exact hasDerivAt_of_Ioo ⟨hgt2, hlt5⟩ (hasDerivAt_mcphCdfDiff hRr₀ hv0) fun t ht ↦ by
                rw [mcphUpperCondCdf_case3 hv1 hv2 hv3, ite_of_false (by linarith [ht.1]),
                  ite_of_false (not_lt.mpr ht.1.le), ite_of_true (by linarith [ht.2])]
            · rcases lt_or_gt_of_ne hr3 with hlt3 | hgt3
              · rw [ite_of_true (Or.inr ⟨by linarith, hlt3⟩)]
                exact hasDerivAt_of_Ioo ⟨hgt5, hlt3⟩ (hasDerivAt_mcphCdfAnn R r₀ r) fun t ht ↦ by
                  rw [mcphUpperCondCdf_case3 hv1 hv2 hv3, ite_of_false (by linarith [ht.1]),
                    ite_of_false (by linarith [ht.1]), ite_of_false (by linarith [ht.1]),
                    ite_of_true ht.2]
              · rcases lt_or_gt_of_ne hr6 with hlt6 | hgt6
                · rw [ite_of_false (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> linarith),
                    ite_of_false (by rintro ⟨_, h⟩; linarith), ite_of_true ⟨hgt3.le, hlt6⟩]
                  exact hasDerivAt_of_Ioo ⟨hgt3, hlt6⟩ (hasDerivAt_mcphCdfCapAnn hRr₀ hv0)
                    fun t ht ↦ by rw [mcphUpperCondCdf_case3 hv1 hv2 hv3,
                      ite_of_false (by linarith [ht.1]), ite_of_false (by linarith [ht.1]),
                      ite_of_false (by linarith [ht.1]), ite_of_false (not_lt.mpr ht.1.le),
                      ite_of_true ht.2]
                · rw [ite_of_false (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> linarith),
                    ite_of_false (by rintro ⟨_, h⟩; linarith),
                    ite_of_false (by rintro ⟨_, h⟩; linarith)]
                  exact hasDerivAt_const_of_Ioi hgt6 fun t ht ↦ by
                    rw [mcphUpperCondCdf_case3 hv1 hv2 hv3, ite_of_false (by linarith),
                      ite_of_false (by linarith), ite_of_false (by linarith),
                      ite_of_false (by linarith), ite_of_false (not_lt.mpr ht.le)]
      · have hmax : max r₀ ((R - r₀) / 2) ≤ v := le_of_not_gt hv3
        have hhalf : (R - r₀) / 2 ≤ v := le_trans (le_max_right _ _) hmax
        by_cases hv4 : v < (R + r₀) / 2
        · have hv0 : v ≠ 0 := by intro hv0; linarith
          rw [mcphUpperCondPdf_case4 hv1 hv2 hv3 hv4]
          rcases lt_or_gt_of_ne hr0 with hlt0 | hgt0
          · split_ifs <;> try linarith
            exact hasDerivAt_const_of_Iio hlt0 fun t ht ↦ by
              rw [mcphUpperCondCdf_case4 hv1 hv2 hv3 hv4, ite_of_true ht]
          · rcases lt_or_gt_of_ne hr2 with hlt2 | hgt2
            · rw [ite_of_true ⟨hgt0.le, hlt2⟩]
              exact hasDerivAt_of_Ioo ⟨hgt0, hlt2⟩ (hasDerivAt_pow3_div (R ^ 3 - r₀ ^ 3) r)
                fun t ht ↦ by rw [mcphUpperCondCdf_case4 hv1 hv2 hv3 hv4,
                  ite_of_false (not_lt.mpr ht.1.le), ite_of_true ht.2]
            · rcases lt_or_gt_of_ne hr3 with hlt3 | hgt3
              · rw [ite_of_false (by rintro ⟨_, h⟩; linarith), ite_of_true ⟨hgt2.le, hlt3⟩]
                exact hasDerivAt_of_Ioo ⟨hgt2, hlt3⟩ (hasDerivAt_mcphCdfDiff hRr₀ hv0) fun t ht ↦ by
                  rw [mcphUpperCondCdf_case4 hv1 hv2 hv3 hv4, ite_of_false (by linarith [ht.1]),
                    ite_of_false (not_lt.mpr ht.1.le), ite_of_true ht.2]
              · rcases lt_or_gt_of_ne hr5 with hlt5 | hgt5
                · rw [ite_of_false (by rintro ⟨_, h⟩; linarith),
                    ite_of_false (by rintro ⟨_, h⟩; linarith), ite_of_true ⟨hgt3.le, by linarith⟩]
                  exact hasDerivAt_of_Ioo ⟨hgt3, hlt5⟩ (hasDerivAt_mcphCdfBand hRr₀ hv0)
                    fun t ht ↦ by rw [mcphUpperCondCdf_case4 hv1 hv2 hv3 hv4,
                      ite_of_false (by linarith [ht.1]), ite_of_false (by linarith [ht.1]),
                      ite_of_false (not_lt.mpr ht.1.le), ite_of_true (by linarith [ht.2])]
                · rcases lt_or_gt_of_ne hr6 with hlt6 | hgt6
                  · rw [ite_of_false (by rintro ⟨_, h⟩; linarith),
                      ite_of_false (by rintro ⟨_, h⟩; linarith),
                      ite_of_false (by rintro ⟨_, h⟩; linarith), ite_of_true ⟨by linarith, hlt6⟩]
                    exact hasDerivAt_of_Ioo ⟨hgt5, hlt6⟩ (hasDerivAt_mcphCdfCapAnn hRr₀ hv0)
                      fun t ht ↦ by rw [mcphUpperCondCdf_case4 hv1 hv2 hv3 hv4,
                        ite_of_false (by linarith [ht.1]), ite_of_false (by linarith [ht.1]),
                        ite_of_false (by linarith [ht.1]), ite_of_false (by linarith [ht.1]),
                        ite_of_true ht.2]
                  · split_ifs <;> try linarith
                    exact hasDerivAt_const_of_Ioi hgt6 fun t ht ↦ by
                      rw [mcphUpperCondCdf_case4 hv1 hv2 hv3 hv4, ite_of_false (by linarith),
                        ite_of_false (by linarith), ite_of_false (by linarith),
                        ite_of_false (by linarith), ite_of_false (not_lt.mpr ht.le)]
        · have hmid : (R + r₀) / 2 ≤ v := le_of_not_gt hv4
          by_cases hv5 : v < R
          · have hv0 : v ≠ 0 := by intro hv0; linarith
            rw [mcphUpperCondPdf_case5 hv1 hv2 hv3 hv4 hv5]
            rcases lt_or_gt_of_ne hr0 with hlt0 | hgt0
            · rw [ite_of_false (by rintro ⟨h, _⟩; linarith),
                ite_of_false (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith),
                ite_of_false (by rintro ⟨h, _⟩; linarith)]
              exact hasDerivAt_const_of_Iio hlt0 fun t ht ↦ by
                rw [mcphUpperCondCdf_case5 hv1 hv2 hv3 hv4 hv5, ite_of_true ht]
            · rcases lt_or_gt_of_ne hr3 with hlt3 | hgt3
              · rw [ite_of_true ⟨hgt0.le, hlt3⟩]
                exact hasDerivAt_of_Ioo ⟨hgt0, hlt3⟩ (hasDerivAt_pow3_div (R ^ 3 - r₀ ^ 3) r)
                  fun t ht ↦ by rw [mcphUpperCondCdf_case5 hv1 hv2 hv3 hv4 hv5,
                    ite_of_false (not_lt.mpr ht.1.le), ite_of_true ht.2]
              · rcases lt_or_gt_of_ne hr2 with hlt2 | hgt2
                · rw [ite_of_false (by rintro ⟨_, h⟩; linarith),
                    ite_of_true (Or.inl ⟨hgt3.le, hlt2⟩)]
                  exact hasDerivAt_of_Ioo ⟨hgt3, hlt2⟩ (hasDerivAt_mcphCdfCapOut hRr₀ hv0)
                    fun t ht ↦ by rw [mcphUpperCondCdf_case5 hv1 hv2 hv3 hv4 hv5,
                      ite_of_false (by linarith [ht.1, hv5]), ite_of_false (not_lt.mpr ht.1.le),
                      ite_of_true ht.2]
                · rcases lt_or_gt_of_ne hr5 with hlt5 | hgt5
                  · rw [ite_of_false (by rintro ⟨_, h⟩; linarith),
                      ite_of_false (by rintro (h | h) <;> linarith),
                      ite_of_true ⟨hgt2.le, by linarith⟩]
                    exact hasDerivAt_of_Ioo ⟨hgt2, hlt5⟩ (hasDerivAt_mcphCdfBand hRr₀ hv0)
                      fun t ht ↦ by rw [mcphUpperCondCdf_case5 hv1 hv2 hv3 hv4 hv5,
                        ite_of_false (by linarith [ht.1, hv5]),
                        ite_of_false (by linarith [ht.1, hv5]), ite_of_false (not_lt.mpr ht.1.le),
                        ite_of_true (by linarith [ht.2])]
                  · rcases lt_or_gt_of_ne hr6 with hlt6 | hgt6
                    · rw [ite_of_false (by rintro ⟨_, h⟩; linarith [hv5]),
                        ite_of_true (Or.inr ⟨by linarith, hlt6⟩)]
                      exact hasDerivAt_of_Ioo ⟨hgt5, hlt6⟩ (hasDerivAt_mcphCdfCapAnn hRr₀ hv0)
                        fun t ht ↦ by rw [mcphUpperCondCdf_case5 hv1 hv2 hv3 hv4 hv5,
                          ite_of_false (by linarith [ht.1, hv5]),
                          ite_of_false (by linarith [ht.1, hv5]),
                          ite_of_false (by linarith [ht.1]), ite_of_false (by linarith [ht.1]),
                          ite_of_true ht.2]
                    · rw [ite_of_false (by rintro ⟨_, h⟩; linarith [hv5]),
                        ite_of_false (by rintro (h | h) <;> linarith),
                        ite_of_false (by rintro ⟨_, h⟩; linarith)]
                      exact hasDerivAt_const_of_Ioi hgt6 fun t ht ↦ by
                        rw [mcphUpperCondCdf_case5 hv1 hv2 hv3 hv4 hv5,
                          ite_of_false (by linarith [hv5]), ite_of_false (by linarith [hv5]),
                          ite_of_false (by linarith), ite_of_false (by linarith),
                          ite_of_false (not_lt.mpr ht.le)]
          · have hRv : R ≤ v := le_of_not_gt hv5
            have hv0 : v ≠ 0 := by intro hv0; linarith
            rw [mcphUpperCondPdf_case6 hv1 hv2 hv3 hv4 hv5]
            rcases lt_or_gt_of_ne hr4 with hlt4 | hgt4
            · rw [ite_of_false (by rintro (h | h) <;> linarith),
                ite_of_false (by rintro ⟨h, _⟩; linarith)]
              exact hasDerivAt_const_of_Iio hlt4 fun t ht ↦ by
                rw [mcphUpperCondCdf_case6 hv1 hv2 hv3 hv4 hv5, ite_of_true ht]
            · rcases lt_or_gt_of_ne hr2 with hlt2 | hgt2
              · rw [ite_of_true (Or.inl ⟨hgt4.le, hlt2⟩)]
                exact hasDerivAt_of_Ioo ⟨hgt4, hlt2⟩ (hasDerivAt_mcphCdfCapOut hRr₀ hv0)
                  fun t ht ↦ by rw [mcphUpperCondCdf_case6 hv1 hv2 hv3 hv4 hv5,
                    ite_of_false (not_lt.mpr ht.1.le), ite_of_true ht.2]
              · rcases lt_or_gt_of_ne hr5 with hlt5 | hgt5
                · rw [ite_of_false (by rintro (h | h) <;> linarith),
                    ite_of_true ⟨hgt2.le, by linarith⟩]
                  exact hasDerivAt_of_Ioo ⟨hgt2, hlt5⟩ (hasDerivAt_mcphCdfBand hRr₀ hv0)
                    fun t ht ↦ by rw [mcphUpperCondCdf_case6 hv1 hv2 hv3 hv4 hv5,
                      ite_of_false (by linarith [ht.1]), ite_of_false (not_lt.mpr ht.1.le),
                      ite_of_true (by linarith [ht.2])]
                · rcases lt_or_gt_of_ne hr6 with hlt6 | hgt6
                  · rw [ite_of_true (Or.inr ⟨by linarith, hlt6⟩)]
                    exact hasDerivAt_of_Ioo ⟨hgt5, hlt6⟩ (hasDerivAt_mcphCdfCapAnn hRr₀ hv0)
                      fun t ht ↦ by rw [mcphUpperCondCdf_case6 hv1 hv2 hv3 hv4 hv5,
                        ite_of_false (by linarith [ht.1]), ite_of_false (by linarith [ht.1]),
                        ite_of_false (by linarith [ht.1]), ite_of_true ht.2]
                  · rw [ite_of_false (by rintro (h | h) <;> linarith),
                      ite_of_false (by rintro ⟨_, h⟩; linarith)]
                    exact hasDerivAt_const_of_Ioi hgt6 fun t ht ↦ by
                      rw [mcphUpperCondCdf_case6 hv1 hv2 hv3 hv4 hv5, ite_of_false (by linarith),
                        ite_of_false (by linarith), ite_of_false (by linarith),
                        ite_of_false (not_lt.mpr ht.le)]

private lemma mcphCdfDiff_sub_left {R r₀ v : ℝ} (hv : v ≠ 0) :
    mcphCdfDiff R r₀ v (r₀ - v) = 0 := by
  dsimp [mcphCdfDiff]; rw [sphereInterVol_sub_left hv]; ring

private lemma mcphCdfCapAnn_add_right {R r₀ v : ℝ} (hRr₀ : R ^ 3 - r₀ ^ 3 ≠ 0) (hv : v ≠ 0) :
    mcphCdfCapAnn R r₀ v (R + v) = 1 := by
  dsimp [mcphCdfCapAnn]; rw [sphereInterVol_add_right hv]; field_simp [hRr₀, Real.pi_ne_zero]

private lemma mcphCdfDiff_sub_right {R r₀ v : ℝ} (hRr₀ : R ^ 3 - r₀ ^ 3 ≠ 0) :
    mcphCdfDiff R r₀ v (v - r₀) = mcphCdfBall R r₀ (v - r₀) := by
  dsimp [mcphCdfDiff, mcphCdfBall]; rw [sphereInterVol_sub_right]
  field_simp [hRr₀, Real.pi_ne_zero]; ring

private lemma mcphUpperCondCdf_eq_integral_case1 {R r₀ v r : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hv : 0 ≤ v) (hr : 0 ≤ r)
    (hv1 : v < min r₀ ((R - r₀) / 2)) :
    mcphUpperCondCdf R r₀ v r = ∫ u in (0 : ℝ)..r, mcphUpperCondPdf R r₀ v u := by
  have hRr₀ := sub_cube_ne_zero hr₀ hR
  have hmin1 : v < r₀ := lt_of_lt_of_le hv1 (min_le_left _ _)
  have hmin2 : v < (R - r₀) / 2 := lt_of_lt_of_le hv1 (min_le_right _ _)
  by_cases hv0 : v = 0
  · have hv1' : 0 < min r₀ ((R - r₀) / 2) := by rwa [← hv0]
    rw [hv0, mcphUpperCondCdf_case1 hv1']
    have h5 := integral_five_piece (f := mcphUpperCondPdf R r₀ 0)
      (g₀ := fun _ ↦ 0) (g₁ := fun _ ↦ 0) (g₂ := mcphCdfAnn R r₀) (g₃ := mcphCdfAnn R r₀)
      (g₀' := fun _ ↦ 0) (g₁' := fun _ ↦ 0) (g₂' := mcphPdfBall R r₀) (g₃' := mcphPdfBall R r₀)
      (b₁ := r₀) (b₂ := r₀) (b₃ := R) (b₄ := R) (r := r)
      hr₀.le le_rfl hR.le le_rfl hr
      (fun x ↦ hasDerivAt_const x (0 : ℝ)) continuous_const
      (fun x ↦ hasDerivAt_const x (0 : ℝ)) continuous_const
      (hasDerivAt_mcphCdfAnn R r₀) (by fun_prop)
      (hasDerivAt_mcphCdfAnn R r₀) (by fun_prop)
      (fun u hu ↦ by rw [mcphUpperCondPdf_case1 hv1']; split_ifs <;> linarith [hu.2])
      (fun _ hx ↦ False.elim (lt_irrefl _ (hx.1.trans hx.2)))
      (fun u hu ↦ by rw [mcphUpperCondPdf_case1 hv1',
        ite_of_false (by rintro ⟨_, h⟩; linarith [hu.2]),
        ite_of_true ⟨by linarith [hu.1], by linarith [hu.2]⟩])
      (fun _ hx ↦ False.elim (lt_irrefl _ (hx.1.trans hx.2)))
      (fun u hu ↦ by rw [mcphUpperCondPdf_case1 hv1']; split_ifs <;> linarith [hu.out])
      rfl rfl (by dsimp [mcphCdfAnn]; ring) rfl (by dsimp [mcphCdfAnn]; field_simp [hRr₀])
    rw [← h5]; simp only [sub_zero, add_zero]; split_ifs <;> rfl
  · rw [mcphUpperCondCdf_case1 hv1]
    exact integral_five_piece (f := mcphUpperCondPdf R r₀ v)
      (g₀ := fun _ ↦ 0) (g₁ := mcphCdfDiff R r₀ v) (g₂ := mcphCdfAnn R r₀)
      (g₃ := mcphCdfCapAnn R r₀ v) (g₀' := fun _ ↦ 0) (g₁' := mcphPdfDiff R r₀ v)
      (g₂' := mcphPdfBall R r₀) (g₃' := mcphPdfCap R r₀ v)
      (b₁ := r₀ - v) (b₂ := r₀ + v) (b₃ := R - v) (b₄ := R + v) (r := r)
      (by linarith [hmin1]) (by linarith) (by linarith [hmin2]) (by linarith) hr
      (fun x ↦ hasDerivAt_const x (0 : ℝ)) continuous_const
      (fun _ ↦ hasDerivAt_mcphCdfDiff hRr₀ hv0) (by fun_prop)
      (hasDerivAt_mcphCdfAnn R r₀) (by fun_prop)
      (fun _ ↦ hasDerivAt_mcphCdfCapAnn hRr₀ hv0) (by fun_prop)
      (fun u hu ↦ by rw [mcphUpperCondPdf_case1 hv1]; split_ifs <;> linarith [hu.2])
      (fun u hu ↦ by rw [mcphUpperCondPdf_case1 hv1, ite_of_true ⟨hu.1.le, hu.2⟩])
      (fun u hu ↦ by rw [mcphUpperCondPdf_case1 hv1,
        ite_of_false (by rintro ⟨_, h⟩; linarith [hu.1]),
        ite_of_true ⟨by linarith [hu.1], hu.2⟩])
      (fun u hu ↦ by rw [mcphUpperCondPdf_case1 hv1,
        ite_of_false (by rintro ⟨_, h⟩; linarith [hu.1, hmin1, hmin2]),
        ite_of_false (by rintro ⟨_, h⟩; linarith [hu.1, hmin1, hmin2]),
        ite_of_true ⟨hu.1.le, hu.2⟩])
      (fun u hu ↦ by rw [mcphUpperCondPdf_case1 hv1]; split_ifs <;> linarith [hu.out])
      rfl (mcphCdfDiff_sub_left hv0)
      (by dsimp [mcphCdfAnn, mcphCdfDiff]; rw [sphereInterVol_add_right hv0]
          field_simp [hRr₀, Real.pi_ne_zero])
      (by dsimp [mcphCdfCapAnn, mcphCdfAnn]; rw [sphereInterVol_sub_left hv0]
          field_simp [hRr₀, Real.pi_ne_zero])
      (mcphCdfCapAnn_add_right hRr₀ hv0)

private lemma mcphUpperCondCdf_eq_integral_case2 {R r₀ v r : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hv : 0 ≤ v) (hr : 0 ≤ r)
    (hv1 : ¬ v < min r₀ ((R - r₀) / 2)) (hv2 : v < r₀) :
    mcphUpperCondCdf R r₀ v r = ∫ u in (0 : ℝ)..r, mcphUpperCondPdf R r₀ v u := by
  have hRr₀ := sub_cube_ne_zero hr₀ hR
  have hvpos : 0 < v := by
    by_contra hle; have hv0 : v = 0 := le_antisymm (not_lt.mp hle) hv
    exact hv1 (by rw [hv0]; exact lt_min hr₀ (by linarith))
  have hv0 : v ≠ 0 := hvpos.ne'
  have hhalf : (R - r₀) / 2 ≤ v := le_of_not_gt fun hlt ↦ hv1 (lt_min hv2 hlt)
  rw [mcphUpperCondCdf_case2 hv1 hv2]
  exact integral_five_piece (f := mcphUpperCondPdf R r₀ v)
    (g₀ := fun _ ↦ 0) (g₁ := mcphCdfDiff R r₀ v) (g₂ := mcphCdfBand R r₀ v)
    (g₃ := mcphCdfCapAnn R r₀ v) (g₀' := fun _ ↦ 0) (g₁' := mcphPdfDiff R r₀ v)
    (g₂' := mcphPdfBand R r₀ v) (g₃' := mcphPdfCap R r₀ v)
    (b₁ := r₀ - v) (b₂ := R - v) (b₃ := r₀ + v) (b₄ := R + v) (r := r)
    (by linarith) (by linarith) (by linarith) (by linarith) hr
    (fun x ↦ hasDerivAt_const x (0 : ℝ)) continuous_const
    (fun _ ↦ hasDerivAt_mcphCdfDiff hRr₀ hv0) (by fun_prop)
    (fun _ ↦ hasDerivAt_mcphCdfBand hRr₀ hv0) (by fun_prop)
    (fun _ ↦ hasDerivAt_mcphCdfCapAnn hRr₀ hv0) (by fun_prop)
    (fun u hu ↦ by rw [mcphUpperCondPdf_case2 hv1 hv2]; split_ifs <;> linarith [hu.2])
    (fun u hu ↦ by rw [mcphUpperCondPdf_case2 hv1 hv2, ite_of_true ⟨hu.1.le, hu.2⟩])
    (fun u hu ↦ by rw [mcphUpperCondPdf_case2 hv1 hv2,
      ite_of_false (by rintro ⟨_, h⟩; linarith [hu.1]), ite_of_true ⟨hu.1.le, hu.2⟩])
    (fun u hu ↦ by rw [mcphUpperCondPdf_case2 hv1 hv2,
      ite_of_false (by rintro ⟨_, h⟩; linarith [hu.1]),
      ite_of_false (by rintro ⟨_, h⟩; linarith [hu.1]), ite_of_true ⟨hu.1.le, hu.2⟩])
    (fun u hu ↦ by rw [mcphUpperCondPdf_case2 hv1 hv2]; split_ifs <;> linarith [hu.out])
    rfl (mcphCdfDiff_sub_left hv0)
    (by dsimp [mcphCdfBand, mcphCdfDiff]; rw [sphereInterVol_sub_left hv0])
    (by dsimp [mcphCdfCapAnn, mcphCdfBand]; rw [sphereInterVol_add_right hv0])
    (mcphCdfCapAnn_add_right hRr₀ hv0)

private lemma mcphUpperCondCdf_eq_integral_case3 {R r₀ v r : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hr : 0 ≤ r)
    (hv1 : ¬ v < min r₀ ((R - r₀) / 2)) (hv2 : ¬ v < r₀) (hv3 : v < max r₀ ((R - r₀) / 2)) :
    mcphUpperCondCdf R r₀ v r = ∫ u in (0 : ℝ)..r, mcphUpperCondPdf R r₀ v u := by
  have hRr₀ := sub_cube_ne_zero hr₀ hR
  have hr₀v : r₀ ≤ v := le_of_not_gt hv2
  have hv0 : v ≠ 0 := by intro hv0; linarith
  have hhalf : v < (R - r₀) / 2 := (lt_max_iff.mp hv3).resolve_left hv2
  rw [mcphUpperCondCdf_case3 hv1 hv2 hv3, ite_of_false (not_lt.mpr hr)]
  exact integral_five_piece (f := mcphUpperCondPdf R r₀ v)
    (g₀ := mcphCdfBall R r₀) (g₁ := mcphCdfDiff R r₀ v) (g₂ := mcphCdfAnn R r₀)
    (g₃ := mcphCdfCapAnn R r₀ v) (g₀' := mcphPdfBall R r₀) (g₁' := mcphPdfDiff R r₀ v)
    (g₂' := mcphPdfBall R r₀) (g₃' := mcphPdfCap R r₀ v)
    (b₁ := v - r₀) (b₂ := v + r₀) (b₃ := R - v) (b₄ := R + v) (r := r)
    (by linarith) (by linarith) (by linarith) (by linarith) hr
    (hasDerivAt_pow3_div (R ^ 3 - r₀ ^ 3)) (by fun_prop)
    (fun _ ↦ hasDerivAt_mcphCdfDiff hRr₀ hv0) (by fun_prop)
    (hasDerivAt_mcphCdfAnn R r₀) (by fun_prop)
    (fun _ ↦ hasDerivAt_mcphCdfCapAnn hRr₀ hv0) (by fun_prop)
    (fun u hu ↦ by rw [mcphUpperCondPdf_case3 hv1 hv2 hv3, ite_of_true (Or.inl ⟨hu.1.le, hu.2⟩)])
    (fun u hu ↦ by rw [mcphUpperCondPdf_case3 hv1 hv2 hv3,
      ite_of_false (by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith [hu.1, hu.2]),
      ite_of_true ⟨hu.1.le, by linarith [hu.2]⟩])
    (fun u hu ↦ by
      rw [mcphUpperCondPdf_case3 hv1 hv2 hv3, ite_of_true (Or.inr ⟨by linarith [hu.1], hu.2⟩)])
    (fun u hu ↦ by rw [mcphUpperCondPdf_case3 hv1 hv2 hv3,
      ite_of_false (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> linarith [hu.1]),
      ite_of_false (by rintro ⟨_, h⟩; linarith [hu.1]), ite_of_true ⟨hu.1.le, hu.2⟩])
    (fun u hu ↦ by rw [mcphUpperCondPdf_case3 hv1 hv2 hv3,
      ite_of_false (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> linarith [hu.out]),
      ite_of_false (by rintro ⟨_, h⟩; linarith [hu.out]),
      ite_of_false (by rintro ⟨_, h⟩; linarith [hu.out])])
    (by dsimp [mcphCdfBall]; ring) (mcphCdfDiff_sub_right hRr₀)
    (by dsimp [mcphCdfAnn, mcphCdfDiff]; rw [sphereInterVol_add_left hv0]
        field_simp [hRr₀, Real.pi_ne_zero])
    (by dsimp [mcphCdfCapAnn, mcphCdfAnn]; rw [sphereInterVol_sub_left hv0]
        field_simp [hRr₀, Real.pi_ne_zero])
    (mcphCdfCapAnn_add_right hRr₀ hv0)

private lemma mcphUpperCondCdf_eq_integral_case4 {R r₀ v r : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hr : 0 ≤ r)
    (hv1 : ¬ v < min r₀ ((R - r₀) / 2)) (hv2 : ¬ v < r₀)
    (hv3 : ¬ v < max r₀ ((R - r₀) / 2)) (hv4 : v < (R + r₀) / 2) :
    mcphUpperCondCdf R r₀ v r = ∫ u in (0 : ℝ)..r, mcphUpperCondPdf R r₀ v u := by
  have hRr₀ := sub_cube_ne_zero hr₀ hR
  have hr₀v : r₀ ≤ v := le_of_not_gt hv2
  have hmax : max r₀ ((R - r₀) / 2) ≤ v := le_of_not_gt hv3
  have hhalf : (R - r₀) / 2 ≤ v := le_trans (le_max_right _ _) hmax
  have hv0 : v ≠ 0 := by intro hv0; linarith
  rw [mcphUpperCondCdf_case4 hv1 hv2 hv3 hv4, ite_of_false (not_lt.mpr hr)]
  exact integral_five_piece (f := mcphUpperCondPdf R r₀ v)
    (g₀ := mcphCdfBall R r₀) (g₁ := mcphCdfDiff R r₀ v) (g₂ := mcphCdfBand R r₀ v)
    (g₃ := mcphCdfCapAnn R r₀ v) (g₀' := mcphPdfBall R r₀) (g₁' := mcphPdfDiff R r₀ v)
    (g₂' := mcphPdfBand R r₀ v) (g₃' := mcphPdfCap R r₀ v)
    (b₁ := v - r₀) (b₂ := R - v) (b₃ := v + r₀) (b₄ := R + v) (r := r)
    (by linarith) (by linarith) (by linarith) (by linarith) hr
    (hasDerivAt_pow3_div (R ^ 3 - r₀ ^ 3)) (by fun_prop)
    (fun _ ↦ hasDerivAt_mcphCdfDiff hRr₀ hv0) (by fun_prop)
    (fun _ ↦ hasDerivAt_mcphCdfBand hRr₀ hv0) (by fun_prop)
    (fun _ ↦ hasDerivAt_mcphCdfCapAnn hRr₀ hv0) (by fun_prop)
    (fun u hu ↦ by rw [mcphUpperCondPdf_case4 hv1 hv2 hv3 hv4, ite_of_true ⟨hu.1.le, hu.2⟩])
    (fun u hu ↦ by rw [mcphUpperCondPdf_case4 hv1 hv2 hv3 hv4,
      ite_of_false (by rintro ⟨_, h⟩; linarith [hu.1]), ite_of_true ⟨hu.1.le, hu.2⟩])
    (fun u hu ↦ by rw [mcphUpperCondPdf_case4 hv1 hv2 hv3 hv4,
      ite_of_false (by rintro ⟨_, h⟩; linarith [hu.1]),
      ite_of_false (by rintro ⟨_, h⟩; linarith [hu.1]),
      ite_of_true ⟨hu.1.le, by linarith [hu.2]⟩])
    (fun u hu ↦ by rw [mcphUpperCondPdf_case4 hv1 hv2 hv3 hv4,
      ite_of_false (by rintro ⟨_, h⟩; linarith [hu.1]),
      ite_of_false (by rintro ⟨_, h⟩; linarith [hu.1]),
      ite_of_false (by rintro ⟨_, h⟩; linarith [hu.1]), ite_of_true ⟨by linarith [hu.1], hu.2⟩])
    (fun u hu ↦ by rw [mcphUpperCondPdf_case4 hv1 hv2 hv3 hv4]; split_ifs <;> linarith [hu.out])
    (by dsimp [mcphCdfBall]; ring) (mcphCdfDiff_sub_right hRr₀)
    (by dsimp [mcphCdfBand, mcphCdfDiff]; rw [sphereInterVol_sub_left hv0])
    (by dsimp [mcphCdfCapAnn, mcphCdfBand]; rw [sphereInterVol_add_left hv0])
    (mcphCdfCapAnn_add_right hRr₀ hv0)

private lemma mcphUpperCondCdf_eq_integral_case5 {R r₀ v r : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hr : 0 ≤ r)
    (hv1 : ¬ v < min r₀ ((R - r₀) / 2)) (hv2 : ¬ v < r₀)
    (hv3 : ¬ v < max r₀ ((R - r₀) / 2)) (hv4 : ¬ v < (R + r₀) / 2) (hv5 : v < R) :
    mcphUpperCondCdf R r₀ v r = ∫ u in (0 : ℝ)..r, mcphUpperCondPdf R r₀ v u := by
  have hRr₀ := sub_cube_ne_zero hr₀ hR
  have hr₀v : r₀ ≤ v := le_of_not_gt hv2
  have hmid : (R + r₀) / 2 ≤ v := le_of_not_gt hv4
  have hv0 : v ≠ 0 := by intro hv0; linarith
  rw [mcphUpperCondCdf_case5 hv1 hv2 hv3 hv4 hv5, ite_of_false (not_lt.mpr hr)]
  exact integral_five_piece (f := mcphUpperCondPdf R r₀ v)
    (g₀ := mcphCdfBall R r₀) (g₁ := mcphCdfCapOut R r₀ v) (g₂ := mcphCdfBand R r₀ v)
    (g₃ := mcphCdfCapAnn R r₀ v) (g₀' := mcphPdfBall R r₀) (g₁' := mcphPdfCap R r₀ v)
    (g₂' := mcphPdfBand R r₀ v) (g₃' := mcphPdfCap R r₀ v)
    (b₁ := R - v) (b₂ := v - r₀) (b₃ := v + r₀) (b₄ := R + v) (r := r)
    (by linarith) (by linarith) (by linarith) (by linarith) hr
    (hasDerivAt_pow3_div (R ^ 3 - r₀ ^ 3)) (by fun_prop)
    (fun _ ↦ hasDerivAt_mcphCdfCapOut hRr₀ hv0) (by fun_prop)
    (fun _ ↦ hasDerivAt_mcphCdfBand hRr₀ hv0) (by fun_prop)
    (fun _ ↦ hasDerivAt_mcphCdfCapAnn hRr₀ hv0) (by fun_prop)
    (fun u hu ↦ by rw [mcphUpperCondPdf_case5 hv1 hv2 hv3 hv4 hv5, ite_of_true ⟨hu.1.le, hu.2⟩])
    (fun u hu ↦ by rw [mcphUpperCondPdf_case5 hv1 hv2 hv3 hv4 hv5,
      ite_of_false (by rintro ⟨_, h⟩; linarith [hu.1]), ite_of_true (Or.inl ⟨hu.1.le, hu.2⟩)])
    (fun u hu ↦ by rw [mcphUpperCondPdf_case5 hv1 hv2 hv3 hv4 hv5,
      ite_of_false (by rintro ⟨_, h⟩; linarith [hu.1]),
      ite_of_false (by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith [hu.1, hu.2]),
      ite_of_true ⟨hu.1.le, by linarith [hu.2]⟩])
    (fun u hu ↦ by rw [mcphUpperCondPdf_case5 hv1 hv2 hv3 hv4 hv5,
      ite_of_false (by rintro ⟨_, h⟩; linarith [hu.1, hv5]),
      ite_of_true (Or.inr ⟨by linarith [hu.1], hu.2⟩)])
    (fun u hu ↦ by rw [mcphUpperCondPdf_case5 hv1 hv2 hv3 hv4 hv5,
      ite_of_false (by rintro ⟨_, h⟩; linarith [hu.out, hv5]),
      ite_of_false (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> linarith [hu.out]),
      ite_of_false (by rintro ⟨_, h⟩; linarith [hu.out])])
    (by dsimp [mcphCdfBall]; ring)
    (by dsimp [mcphCdfCapOut, mcphCdfBall]; rw [sphereInterVol_sub_left hv0]
        field_simp [hRr₀, Real.pi_ne_zero])
    (by dsimp [mcphCdfBand, mcphCdfCapOut]; rw [sphereInterVol_sub_right]; ring)
    (by dsimp [mcphCdfCapAnn, mcphCdfBand]; rw [sphereInterVol_add_left hv0])
    (mcphCdfCapAnn_add_right hRr₀ hv0)

private lemma mcphUpperCondCdf_eq_integral_case6 {R r₀ v r : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hr : 0 ≤ r)
    (hv1 : ¬ v < min r₀ ((R - r₀) / 2)) (hv2 : ¬ v < r₀)
    (hv3 : ¬ v < max r₀ ((R - r₀) / 2)) (hv4 : ¬ v < (R + r₀) / 2) (hv5 : ¬ v < R) :
    mcphUpperCondCdf R r₀ v r = ∫ u in (0 : ℝ)..r, mcphUpperCondPdf R r₀ v u := by
  have hRr₀ := sub_cube_ne_zero hr₀ hR
  have hr₀v : r₀ ≤ v := le_of_not_gt hv2
  have hmid : (R + r₀) / 2 ≤ v := le_of_not_gt hv4
  have hRv : R ≤ v := le_of_not_gt hv5
  have hv0 : v ≠ 0 := by intro hv0; linarith
  rw [mcphUpperCondCdf_case6 hv1 hv2 hv3 hv4 hv5]
  exact integral_five_piece (f := mcphUpperCondPdf R r₀ v)
    (g₀ := fun _ ↦ 0) (g₁ := mcphCdfCapOut R r₀ v) (g₂ := mcphCdfBand R r₀ v)
    (g₃ := mcphCdfCapAnn R r₀ v) (g₀' := fun _ ↦ 0) (g₁' := mcphPdfCap R r₀ v)
    (g₂' := mcphPdfBand R r₀ v) (g₃' := mcphPdfCap R r₀ v)
    (b₁ := v - R) (b₂ := v - r₀) (b₃ := v + r₀) (b₄ := R + v) (r := r)
    (by linarith) (by linarith) (by linarith) (by linarith) hr
    (fun x ↦ hasDerivAt_const x (0 : ℝ)) continuous_const
    (fun _ ↦ hasDerivAt_mcphCdfCapOut hRr₀ hv0) (by fun_prop)
    (fun _ ↦ hasDerivAt_mcphCdfBand hRr₀ hv0) (by fun_prop)
    (fun _ ↦ hasDerivAt_mcphCdfCapAnn hRr₀ hv0) (by fun_prop)
    (fun u hu ↦ by rw [mcphUpperCondPdf_case6 hv1 hv2 hv3 hv4 hv5,
      ite_of_false (by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith [hu.2]),
      ite_of_false (by rintro ⟨h, _⟩; linarith [hu.2])])
    (fun u hu ↦ by rw [mcphUpperCondPdf_case6 hv1 hv2 hv3 hv4 hv5,
      ite_of_true (Or.inl ⟨hu.1.le, hu.2⟩)])
    (fun u hu ↦ by rw [mcphUpperCondPdf_case6 hv1 hv2 hv3 hv4 hv5,
      ite_of_false (by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith [hu.1, hu.2]),
      ite_of_true ⟨hu.1.le, by linarith [hu.2]⟩])
    (fun u hu ↦ by rw [mcphUpperCondPdf_case6 hv1 hv2 hv3 hv4 hv5,
      ite_of_true (Or.inr ⟨by linarith [hu.1], hu.2⟩)])
    (fun u hu ↦ by rw [mcphUpperCondPdf_case6 hv1 hv2 hv3 hv4 hv5,
      ite_of_false (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> linarith [hu.out]),
      ite_of_false (by rintro ⟨_, h⟩; linarith [hu.out])])
    rfl (by dsimp [mcphCdfCapOut]; rw [sphereInterVol_sub_right, zero_div])
    (by dsimp [mcphCdfBand, mcphCdfCapOut]; rw [sphereInterVol_sub_right]; ring)
    (by dsimp [mcphCdfCapAnn, mcphCdfBand]; rw [sphereInterVol_add_left hv0])
    (mcphCdfCapAnn_add_right hRr₀ hv0)

/-- Fundamental Theorem of Calculus relation
`mcphUpperCondCdf R r₀ v r = ∫ u in 0..r, mcphUpperCondPdf R r₀ v u` across all six cases of
Theorem 2 and Appendix B. -/
theorem mcphUpperCondCdf_eq_integral_mcphUpperCondPdf {R r₀ v r : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hv : 0 ≤ v) (hr : 0 ≤ r) :
    mcphUpperCondCdf R r₀ v r = ∫ u in (0 : ℝ)..r, mcphUpperCondPdf R r₀ v u := by
  by_cases hv1 : v < min r₀ ((R - r₀) / 2)
  · exact mcphUpperCondCdf_eq_integral_case1 hr₀ hR hv hr hv1
  · by_cases hv2 : v < r₀
    · exact mcphUpperCondCdf_eq_integral_case2 hr₀ hR hv hr hv1 hv2
    · by_cases hv3 : v < max r₀ ((R - r₀) / 2)
      · exact mcphUpperCondCdf_eq_integral_case3 hr₀ hR hr hv1 hv2 hv3
      · by_cases hv4 : v < (R + r₀) / 2
        · exact mcphUpperCondCdf_eq_integral_case4 hr₀ hR hr hv1 hv2 hv3 hv4
        · by_cases hv5 : v < R
          · exact mcphUpperCondCdf_eq_integral_case5 hr₀ hR hr hv1 hv2 hv3 hv4 hv5
          · exact mcphUpperCondCdf_eq_integral_case6 hr₀ hR hr hv1 hv2 hv3 hv4 hv5

/-- Probability normalization `∫ u in Ioi 0, mcphUpperCondPdf R r₀ v u = 1` for
`0 < r₀ < R` and `v ≥ 0` (Theorem 2). -/
theorem integral_Ioi_mcphUpperCondPdf_eq_one {R r₀ v : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hv : 0 ≤ v) :
    ∫ u in Ioi (0 : ℝ), mcphUpperCondPdf R r₀ v u = 1 := by
  have hRv : 0 ≤ R + v := by linarith
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self]
  · rw [← intervalIntegral.integral_of_le hRv,
      ← mcphUpperCondCdf_eq_integral_mcphUpperCondPdf hr₀ hR hv hRv]
    by_cases hv1 : v < min r₀ ((R - r₀) / 2)
    · rw [mcphUpperCondCdf_case1 hv1]; split_ifs <;> linarith
    · by_cases hv2 : v < r₀
      · rw [mcphUpperCondCdf_case2 hv1 hv2]; split_ifs <;> linarith
      · by_cases hv3 : v < max r₀ ((R - r₀) / 2)
        · rw [mcphUpperCondCdf_case3 hv1 hv2 hv3]; split_ifs <;> linarith
        · by_cases hv4 : v < (R + r₀) / 2
          · rw [mcphUpperCondCdf_case4 hv1 hv2 hv3 hv4]; split_ifs <;> linarith
          · by_cases hv5 : v < R
            · rw [mcphUpperCondCdf_case5 hv1 hv2 hv3 hv4 hv5]; split_ifs <;> linarith
            · rw [mcphUpperCondCdf_case6 hv1 hv2 hv3 hv4 hv5]; split_ifs <;> linarith
  · intro u hu
    have hgt : R + v < u := not_le.mp fun hle ↦ hu.2 ⟨hu.1, hle⟩
    by_cases hv1 : v < min r₀ ((R - r₀) / 2)
    · rw [mcphUpperCondPdf_case1 hv1]; split_ifs <;> linarith
    · by_cases hv2 : v < r₀
      · rw [mcphUpperCondPdf_case2 hv1 hv2]; split_ifs <;> linarith
      · by_cases hv3 : v < max r₀ ((R - r₀) / 2)
        · rw [mcphUpperCondPdf_case3 hv1 hv2 hv3,
            ite_of_false (by rintro (h | h) <;> linarith),
            ite_of_false (by rintro ⟨_, h⟩; linarith),
            ite_of_false (by rintro ⟨_, h⟩; linarith)]
        · by_cases hv4 : v < (R + r₀) / 2
          · rw [mcphUpperCondPdf_case4 hv1 hv2 hv3 hv4]; split_ifs <;> linarith
          · by_cases hv5 : v < R
            · rw [mcphUpperCondPdf_case5 hv1 hv2 hv3 hv4 hv5,
                ite_of_false (by rintro ⟨_, h⟩; linarith [hv5]),
                ite_of_false (by rintro (h | h) <;> linarith),
                ite_of_false (by rintro ⟨_, h⟩; linarith)]
            · rw [mcphUpperCondPdf_case6 hv1 hv2 hv3 hv4 hv5,
                ite_of_false (by rintro (h | h) <;> linarith),
                ite_of_false (by rintro ⟨_, h⟩; linarith)]

/-! ### 4. Closed-Form Antiderivative Identities (Section IV-A, Eqs. (13)–(21)) -/

private lemma hasDerivAt_mcphAuxP_prim {v c d x : ℝ} (hv : v ≠ 0) (hc : c ≠ 0) :
    HasDerivAt
      (fun u : ℝ ↦ (3 / (4 * c * v)) *
        ((d ^ 2 - v ^ 2) * u ^ 2 / 2 + 2 * v * u ^ 3 / 3 - u ^ 4 / 4))
      ((3 * x * (d - v + x) * (d + v - x)) / (4 * c * v)) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (d ^ 2 - v ^ 2) * u ^ 2 / 2)
      ((d ^ 2 - v ^ 2) * (2 * x ^ 1 * 1) / 2) x :=
    (((hasDerivAt_id x).pow 2).const_mul (d ^ 2 - v ^ 2)).div_const 2
  have h2 : HasDerivAt (fun u : ℝ ↦ 2 * v * u ^ 3 / 3)
      (2 * v * (3 * x ^ 2 * 1) / 3) x :=
    (((hasDerivAt_id x).pow 3).const_mul (2 * v)).div_const 3
  have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 4 / 4) (4 * x ^ 3 * 1 / 4) x :=
    ((hasDerivAt_id x).pow 4).div_const 4
  convert ((h1.add h2).sub h3).const_mul (3 / (4 * c * v)) using 1
  field_simp [hv, hc]; ring

/-- Exact closed-form evaluation of the spherical-cap polynomial integral in terms of
`mcphAuxP` (Section IV-A, Eq. (14), `MCPHole_Arxiv.tex:357`). -/
theorem integral_cap_poly_eq_mcphAuxP {v r a b c d : ℝ} (hv : v ≠ 0) (hc : c ≠ 0) :
    ∫ u in (min r b)..(min r a), (3 * u * (d - v + u) * (d + v - u)) / (4 * c * v) =
      mcphAuxP v r a b c d := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_mcphAuxP_prim hv hc)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), mcphAuxP_def]
  ring

private lemma mcphAuxP_eq_sphereInterVol_sub {v r a b c d : ℝ} (hv : v ≠ 0) (hc : c ≠ 0) :
    mcphAuxP v r a b c d =
      (sphereInterVol v (min r a) d - sphereInterVol v (min r b) d) /
        ((4 / 3) * Real.pi * c) := by
  rw [mcphAuxP_def, sphereInterVol_def, sphereInterVol_def]
  field_simp [hv, hc, Real.pi_ne_zero]; ring

private lemma mcphAuxP_le_low {v r a b c d : ℝ} (hv : v ≠ 0) (hc : c ≠ 0)
    (hb : r ≤ b) (ha : r ≤ a) :
    mcphAuxP v r a b c d = 0 := by
  rw [mcphAuxP_eq_sphereInterVol_sub hv hc, min_eq_left ha, min_eq_left hb, sub_self, zero_div]

private lemma mcphAuxP_mem {v r a b c d : ℝ} (hv : v ≠ 0) (hc : c ≠ 0)
    (hb : b ≤ r) (ha : r ≤ a) :
    mcphAuxP v r a b c d =
      (sphereInterVol v r d - sphereInterVol v b d) / ((4 / 3) * Real.pi * c) := by
  rw [mcphAuxP_eq_sphereInterVol_sub hv hc, min_eq_left ha, min_eq_right hb]

private lemma mcphAuxP_ge_high {v r a b c d : ℝ} (hv : v ≠ 0) (hc : c ≠ 0)
    (hb : b ≤ r) (ha : a ≤ r) :
    mcphAuxP v r a b c d =
      (sphereInterVol v a d - sphereInterVol v b d) / ((4 / 3) * Real.pi * c) := by
  rw [mcphAuxP_eq_sphereInterVol_sub hv hc, min_eq_right ha, min_eq_right hb]

/-- Closed-form inner radial integral `mcpInnerIntegral R v r` equals `mcpCondCdf R v r`
(Section IV-A, Eq. (13), `MCPHole_Arxiv.tex:350`). -/
theorem mcpInnerIntegral_eq_mcpCondCdf {R v r : ℝ} (hR : 0 < R) (hv : 0 < v) (hr : 0 ≤ r) :
    mcpInnerIntegral R v r = mcpCondCdf R v r := by
  have hv0 : v ≠ 0 := hv.ne'
  have hR0 : R ≠ 0 := hR.ne'
  have hR3 : R ^ 3 ≠ 0 := pow_ne_zero 3 hR0
  rw [mcpInnerIntegral_def, mcpCondCdf_def, mcphAuxP_eq_sphereInterVol_sub hv0 hR3,
    mcphAuxP_eq_sphereInterVol_sub hv0 hR3]
  split_ifs with hvR h1 h2 h3 h4 h5
  · linarith
  · rw [min_eq_left h2.le, min_eq_left (by linarith)]; ring
  · rw [min_eq_right (le_of_not_gt h2), min_eq_left h3.le, sphereInterVol_sub_left hv0]
    field_simp [hR0, Real.pi_ne_zero]; ring
  · rw [min_eq_right (le_of_not_gt h2), min_eq_right (le_of_not_gt h3),
      sphereInterVol_sub_left hv0, sphereInterVol_add_right hv0]
    field_simp [hR0, Real.pi_ne_zero]; ring
  · rw [min_eq_left h4.le, min_eq_left (by linarith)]; ring
  · rw [min_eq_right (le_of_not_gt h4), min_eq_left h5.le, sphereInterVol_sub_right]; ring
  · rw [min_eq_right (le_of_not_gt h4), min_eq_right (le_of_not_gt h5),
      sphereInterVol_sub_right, sphereInterVol_add_right hv0]
    field_simp [hR0, Real.pi_ne_zero]; ring

private lemma five_branch_eq {b₁ b₂ b₃ b₄ r g₀ g₁ g₂ g₃ g₄ rhs : ℝ}
    (h₀ : r < b₁ → g₀ = rhs) (h₁ : b₁ ≤ r → r < b₂ → g₁ = rhs)
    (h₂ : b₂ ≤ r → r < b₃ → g₂ = rhs) (h₃ : b₃ ≤ r → r < b₄ → g₃ = rhs)
    (h₄ : b₄ ≤ r → g₄ = rhs) :
    (if r < b₁ then g₀ else if r < b₂ then g₁ else if r < b₃ then g₂
      else if r < b₄ then g₃ else g₄) = rhs := by
  split_ifs with h1 h2 h3 h4
  · exact h₀ h1
  · exact h₁ (le_of_not_gt h1) h2
  · exact h₂ (le_of_not_gt h2) h3
  · exact h₃ (le_of_not_gt h3) h4
  · exact h₄ (le_of_not_gt h4)

/-- Case-1 inner radial integral `mcphBranchA` equals `mcphUpperCondCdf`
(Section IV-A, Eq. (16), `MCPHole_Arxiv.tex:367`). -/
theorem mcphBranchA_eq_mcphUpperCondCdf {R r₀ v r : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R)
    (hv0 : 0 < v) (hv : v < min r₀ ((R - r₀) / 2)) :
    mcphBranchA R r₀ v r = mcphUpperCondCdf R r₀ v r := by
  have hvne : v ≠ 0 := hv0.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hRr₀ := sub_cube_ne_zero hr₀ hR
  have hmin1 : v < r₀ := lt_of_lt_of_le hv (min_le_left _ _)
  have hmin2 : v < (R - r₀) / 2 := lt_of_lt_of_le hv (min_le_right _ _)
  rw [mcphBranchA_def, mcphUpperCondCdf_case1 hv]; symm
  refine five_branch_eq ?_ ?_ ?_ ?_ ?_
  · intro h1; rw [min_eq_left (by linarith), min_eq_left h1.le,
      mcphAuxP_le_low hvne hRr₀ h1.le (by linarith),
      mcphAuxP_le_low hvne hRr₀ (by linarith) (by linarith)]; ring
  · intro h1 h2; dsimp only [mcphCdfDiff]; rw [min_eq_left (by linarith), min_eq_right h1,
      mcphAuxP_mem hvne hRr₀ h1 (by linarith),
      mcphAuxP_le_low hvne hRr₀ (by linarith) (by linarith),
      sphereInterVol_sub_left hvne]; field_simp [hRr₀, hpi]; ring
  · intro h2 h3; dsimp only [mcphCdfAnn]; rw [min_eq_left h3.le, min_eq_right (by linarith),
      mcphAuxP_ge_high hvne hRr₀ (by linarith) (by linarith),
      mcphAuxP_le_low hvne hRr₀ h3.le (by linarith), sphereInterVol_sub_left hvne,
      sphereInterVol_add_left hvne]; field_simp [hRr₀, hpi]; ring
  · intro h3 h4; dsimp only [mcphCdfCapAnn]; rw [min_eq_right h3, min_eq_right (by linarith),
      mcphAuxP_ge_high hvne hRr₀ (by linarith) (by linarith), mcphAuxP_mem hvne hRr₀ h3 h4.le,
      sphereInterVol_sub_left hvne, sphereInterVol_sub_left hvne, sphereInterVol_add_left hvne]
    field_simp [hRr₀, hpi]; ring
  · intro h4; rw [min_eq_right (by linarith), min_eq_right (by linarith),
      mcphAuxP_ge_high hvne hRr₀ (by linarith) (by linarith),
      mcphAuxP_ge_high hvne hRr₀ (by linarith) h4, sphereInterVol_sub_left hvne,
      sphereInterVol_sub_left hvne, sphereInterVol_add_left hvne, sphereInterVol_add_right hvne]
    field_simp [hRr₀, hpi]; ring

/-- Case-2 inner radial integral `mcphBranchB` equals `mcphUpperCondCdf`
(Section IV-A, Eq. (17), `MCPHole_Arxiv.tex:370`). -/
theorem mcphBranchB_eq_mcphUpperCondCdf {R r₀ v r : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R)
    (hv1 : min r₀ ((R - r₀) / 2) ≤ v) (hv2 : v < r₀) :
    mcphBranchB R r₀ v r = mcphUpperCondCdf R r₀ v r := by
  have hvpos : 0 < v := lt_of_lt_of_le (lt_min hr₀ (by linarith)) hv1
  have hvne : v ≠ 0 := hvpos.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hRr₀ := sub_cube_ne_zero hr₀ hR
  have hnv1 : ¬ v < min r₀ ((R - r₀) / 2) := not_lt.mpr hv1
  have hhalf : (R - r₀) / 2 ≤ v := le_of_not_gt fun hlt ↦ hnv1 (lt_min hv2 hlt)
  rw [mcphBranchB_def, mcphUpperCondCdf_case2 hnv1 hv2]; symm
  refine five_branch_eq ?_ ?_ ?_ ?_ ?_
  · intro h1; rw [min_eq_left (by linarith), min_eq_left h1.le,
      mcphAuxP_le_low hvne hRr₀ h1.le (by linarith),
      mcphAuxP_le_low hvne hRr₀ (by linarith) (by linarith),
      min_eq_right (by linarith), min_eq_right (by linarith)]; ring
  · intro h1 h2; dsimp only [mcphCdfDiff]; rw [min_eq_left h2.le, min_eq_right h1,
      mcphAuxP_mem hvne hRr₀ h1 h2.le,
      mcphAuxP_le_low hvne hRr₀ (by linarith) (by linarith),
      min_eq_right (by linarith), min_eq_right h2.le, sphereInterVol_sub_left hvne]
    field_simp [hRr₀, hpi]; ring
  · intro h2 h3; dsimp only [mcphCdfBand]; rw [min_eq_right h2, min_eq_right (by linarith),
      mcphAuxP_ge_high hvne hRr₀ (by linarith) h2,
      mcphAuxP_le_low hvne hRr₀ (by linarith) (by linarith), min_eq_right (by linarith),
      min_eq_left h2, sphereInterVol_sub_left hvne, sphereInterVol_def v (R - v) r₀,
      sphereInterVol_def v r R, sphereInterVol_def v r r₀]; field_simp [hRr₀, hpi, hvne]; ring
  · intro h3 h4; dsimp only [mcphCdfCapAnn]; rw [min_eq_right (by linarith),
      min_eq_right (by linarith), mcphAuxP_ge_high hvne hRr₀ (by linarith) (by linarith),
      mcphAuxP_mem hvne hRr₀ (by linarith) h4.le, min_eq_left (by linarith),
      min_eq_left (by linarith), sphereInterVol_sub_left hvne, sphereInterVol_def v (R - v) r₀,
      sphereInterVol_def v (v + r₀) R]; field_simp [hRr₀, hpi, hvne]; ring
  · intro h4; rw [min_eq_right (by linarith), min_eq_right (by linarith),
      mcphAuxP_ge_high hvne hRr₀ (by linarith) (by linarith),
      mcphAuxP_ge_high hvne hRr₀ (by linarith) h4, min_eq_left (by linarith),
      min_eq_left (by linarith), sphereInterVol_sub_left hvne, sphereInterVol_add_right hvne,
      sphereInterVol_def v (R - v) r₀, sphereInterVol_def v (v + r₀) R]
    field_simp [hRr₀, hpi, hvne]; ring

/-- Case-3 inner radial integral `mcphBranchC` equals `mcphUpperCondCdf`
(Section IV-A, Eq. (18), `MCPHole_Arxiv.tex:374`). -/
theorem mcphBranchC_eq_mcphUpperCondCdf {R r₀ v r : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R)
    (hv1 : r₀ ≤ v) (hv2 : v < max r₀ ((R - r₀) / 2)) (hr : 0 ≤ r) :
    mcphBranchC R r₀ v r = mcphUpperCondCdf R r₀ v r := by
  have hvne : v ≠ 0 := by intro hv0; linarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hRr₀ := sub_cube_ne_zero hr₀ hR
  have hnv1 : ¬ v < min r₀ ((R - r₀) / 2) := not_lt.mpr (le_trans (min_le_left _ _) hv1)
  have hnv2 : ¬ v < r₀ := not_lt.mpr hv1
  have hhalf : v < (R - r₀) / 2 := (lt_max_iff.mp hv2).resolve_left hnv2
  rw [mcphBranchC_def, mcphUpperCondCdf_case3 hnv1 hnv2 hv2, ite_of_false (not_lt.mpr hr)]
  symm; refine five_branch_eq ?_ ?_ ?_ ?_ ?_
  · intro h1; rw [min_eq_left (by linarith), mcphAuxP_le_low hvne hRr₀ h1.le (by linarith),
      mcphAuxP_le_low hvne hRr₀ (by linarith) (by linarith)]; ring
  · intro h1 h2; dsimp only [mcphCdfDiff]; rw [min_eq_left (by linarith),
      mcphAuxP_mem hvne hRr₀ h1 (by linarith),
      mcphAuxP_le_low hvne hRr₀ (by linarith) (by linarith),
      sphereInterVol_sub_right]; field_simp [hRr₀, hpi]; ring
  · intro h2 h3; dsimp only [mcphCdfAnn]; rw [min_eq_left h3.le,
      mcphAuxP_ge_high hvne hRr₀ (by linarith) (by linarith),
      mcphAuxP_le_low hvne hRr₀ h3.le (by linarith), sphereInterVol_sub_right,
      sphereInterVol_add_left hvne]; field_simp [hRr₀, hpi]; ring
  · intro h3 h4; dsimp only [mcphCdfCapAnn]; rw [min_eq_right h3,
      mcphAuxP_ge_high hvne hRr₀ (by linarith) (by linarith), mcphAuxP_mem hvne hRr₀ h3 h4.le,
      sphereInterVol_sub_right, sphereInterVol_sub_left hvne, sphereInterVol_add_left hvne]
    field_simp [hRr₀, hpi]; ring
  · intro h4; rw [min_eq_right (by linarith),
      mcphAuxP_ge_high hvne hRr₀ (by linarith) (by linarith),
      mcphAuxP_ge_high hvne hRr₀ (by linarith) h4, sphereInterVol_sub_right,
      sphereInterVol_sub_left hvne, sphereInterVol_add_left hvne, sphereInterVol_add_right hvne]
    field_simp [hRr₀, hpi]; ring

/-- Case-4 inner radial integral `mcphBranchD` equals `mcphUpperCondCdf`
(Section IV-A, Eq. (19), `MCPHole_Arxiv.tex:378`). -/
theorem mcphBranchD_eq_mcphUpperCondCdf {R r₀ v r : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R)
    (hv1 : max r₀ ((R - r₀) / 2) ≤ v) (hv2 : v < (R + r₀) / 2) (hr : 0 ≤ r) :
    mcphBranchD R r₀ v r = mcphUpperCondCdf R r₀ v r := by
  have hr₀v : r₀ ≤ v := le_trans (le_max_left _ _) hv1
  have hhalf : (R - r₀) / 2 ≤ v := le_trans (le_max_right _ _) hv1
  have hvne : v ≠ 0 := by intro hv0; linarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hRr₀ := sub_cube_ne_zero hr₀ hR
  have hnv1 : ¬ v < min r₀ ((R - r₀) / 2) := not_lt.mpr (le_trans (min_le_left _ _) hr₀v)
  have hnv2 : ¬ v < r₀ := not_lt.mpr hr₀v
  have hnv3 : ¬ v < max r₀ ((R - r₀) / 2) := not_lt.mpr hv1
  rw [mcphBranchD_def, mcphUpperCondCdf_case4 hnv1 hnv2 hnv3 hv2, ite_of_false (not_lt.mpr hr)]
  symm; refine five_branch_eq ?_ ?_ ?_ ?_ ?_
  · intro h1; rw [min_eq_left (by linarith), mcphAuxP_le_low hvne hRr₀ h1.le (by linarith),
      mcphAuxP_le_low hvne hRr₀ (by linarith) (by linarith),
      min_eq_right (by linarith), min_eq_right (by linarith)]; ring
  · intro h1 h2; dsimp only [mcphCdfDiff]; rw [min_eq_left h2.le, mcphAuxP_mem hvne hRr₀ h1 h2.le,
      mcphAuxP_le_low hvne hRr₀ (by linarith) (by linarith), min_eq_right (by linarith),
      min_eq_right h2.le, sphereInterVol_sub_right]; field_simp [hRr₀, hpi]; ring
  · intro h2 h3; dsimp only [mcphCdfBand]; rw [min_eq_right h2,
      mcphAuxP_ge_high hvne hRr₀ (by linarith) h2,
      mcphAuxP_le_low hvne hRr₀ h3.le (by linarith), min_eq_right h3.le, min_eq_left h2,
      sphereInterVol_sub_right, sphereInterVol_def v (R - v) r₀, sphereInterVol_def v r R,
      sphereInterVol_def v r r₀]; field_simp [hRr₀, hpi, hvne]; ring
  · intro h3 h4; dsimp only [mcphCdfCapAnn]; rw [min_eq_right (by linarith),
      mcphAuxP_ge_high hvne hRr₀ (by linarith) (by linarith), mcphAuxP_mem hvne hRr₀ h3 h4.le,
      min_eq_left h3, min_eq_left (by linarith), sphereInterVol_sub_right,
      sphereInterVol_def v (R - v) r₀, sphereInterVol_def v (v + r₀) R]
    field_simp [hRr₀, hpi, hvne]; ring
  · intro h4; rw [min_eq_right (by linarith),
      mcphAuxP_ge_high hvne hRr₀ (by linarith) (by linarith),
      mcphAuxP_ge_high hvne hRr₀ (by linarith) h4, min_eq_left (by linarith),
      min_eq_left (by linarith), sphereInterVol_sub_right, sphereInterVol_add_right hvne,
      sphereInterVol_def v (R - v) r₀, sphereInterVol_def v (v + r₀) R]
    field_simp [hRr₀, hpi, hvne]; ring

/-- Case-5 inner radial integral `mcphBranchE` equals `mcphUpperCondCdf`
(Section IV-A, Eq. (20), `MCPHole_Arxiv.tex:381`). -/
theorem mcphBranchE_eq_mcphUpperCondCdf {R r₀ v r : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R)
    (hv1 : (R + r₀) / 2 ≤ v) (hv2 : v < R) (hr : 0 ≤ r) :
    mcphBranchE R r₀ v r = mcphUpperCondCdf R r₀ v r := by
  have hvne : v ≠ 0 := by intro hv0; linarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hRr₀ := sub_cube_ne_zero hr₀ hR
  have hnv1 : ¬ v < min r₀ ((R - r₀) / 2) := not_lt.mpr (le_trans (min_le_left _ _) (by linarith))
  have hnv2 : ¬ v < r₀ := not_lt.mpr (by linarith)
  have hnv3 : ¬ v < max r₀ ((R - r₀) / 2) := not_lt.mpr (max_le (by linarith) (by linarith))
  have hnv4 : ¬ v < (R + r₀) / 2 := not_lt.mpr hv1
  rw [mcphBranchE_def, mcphUpperCondCdf_case5 hnv1 hnv2 hnv3 hnv4 hv2, ite_of_false (not_lt.mpr hr)]
  symm; refine five_branch_eq ?_ ?_ ?_ ?_ ?_
  · intro h1; rw [min_eq_left h1.le, mcphAuxP_le_low hvne hRr₀ h1.le (by linarith),
      mcphAuxP_le_low hvne hRr₀ (by linarith) (by linarith),
      min_eq_right (by linarith), min_eq_right (by linarith)]; ring
  · intro h1 h2; dsimp only [mcphCdfCapOut]; rw [min_eq_right h1,
      mcphAuxP_mem hvne hRr₀ h1 h2.le,
      mcphAuxP_le_low hvne hRr₀ (by linarith) (by linarith), min_eq_right (by linarith),
      min_eq_right h2.le, sphereInterVol_sub_left hvne]; field_simp [hRr₀, hpi]; ring
  · intro h2 h3; dsimp only [mcphCdfBand]; rw [min_eq_right (by linarith),
      mcphAuxP_ge_high hvne hRr₀ (by linarith) h2, mcphAuxP_le_low hvne hRr₀ h3.le (by linarith),
      min_eq_right h3.le, min_eq_left h2, sphereInterVol_sub_left hvne,
      sphereInterVol_def v (v - r₀) R, sphereInterVol_def v r R, sphereInterVol_def v r r₀]
    field_simp [hRr₀, hpi, hvne]; ring
  · intro h3 h4; dsimp only [mcphCdfCapAnn]; rw [min_eq_right (by linarith),
      mcphAuxP_ge_high hvne hRr₀ (by linarith) (by linarith), mcphAuxP_mem hvne hRr₀ h3 h4.le,
      min_eq_left h3, min_eq_left (by linarith), sphereInterVol_sub_left hvne,
      sphereInterVol_def v (v - r₀) R, sphereInterVol_def v (v + r₀) R]
    field_simp [hRr₀, hpi, hvne]; ring
  · intro h4; rw [min_eq_right (by linarith),
      mcphAuxP_ge_high hvne hRr₀ (by linarith) (by linarith),
      mcphAuxP_ge_high hvne hRr₀ (by linarith) h4, min_eq_left (by linarith),
      min_eq_left (by linarith), sphereInterVol_sub_left hvne, sphereInterVol_add_right hvne,
      sphereInterVol_def v (v - r₀) R, sphereInterVol_def v (v + r₀) R]
    field_simp [hRr₀, hpi, hvne]; ring

/-- Case-6 inner radial integral `mcphBranchF` equals `mcphUpperCondCdf`
(Section IV-A, Eq. (21), `MCPHole_Arxiv.tex:384`). -/
theorem mcphBranchF_eq_mcphUpperCondCdf {R r₀ v r : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R)
    (hv1 : R ≤ v) :
    mcphBranchF R r₀ v r = mcphUpperCondCdf R r₀ v r := by
  have hvne : v ≠ 0 := by intro hv0; linarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hRr₀ := sub_cube_ne_zero hr₀ hR
  have hnv1 : ¬ v < min r₀ ((R - r₀) / 2) := not_lt.mpr (le_trans (min_le_left _ _) (by linarith))
  have hnv2 : ¬ v < r₀ := not_lt.mpr (by linarith)
  have hnv3 : ¬ v < max r₀ ((R - r₀) / 2) := not_lt.mpr (max_le (by linarith) (by linarith))
  have hnv4 : ¬ v < (R + r₀) / 2 := not_lt.mpr (by linarith)
  have hnv5 : ¬ v < R := not_lt.mpr hv1
  rw [mcphBranchF_def, mcphUpperCondCdf_case6 hnv1 hnv2 hnv3 hnv4 hnv5]; symm
  refine five_branch_eq ?_ ?_ ?_ ?_ ?_
  · intro h1; rw [mcphAuxP_le_low hvne hRr₀ h1.le (by linarith),
      mcphAuxP_le_low hvne hRr₀ (by linarith) (by linarith),
      min_eq_right (by linarith), min_eq_right (by linarith)]; ring
  · intro h1 h2; dsimp only [mcphCdfCapOut]; rw [mcphAuxP_mem hvne hRr₀ h1 h2.le,
      mcphAuxP_le_low hvne hRr₀ (by linarith) (by linarith), min_eq_right (by linarith),
      min_eq_right h2.le, sphereInterVol_sub_right]; field_simp [hRr₀, hpi]; ring
  · intro h2 h3; dsimp only [mcphCdfBand]; rw [mcphAuxP_ge_high hvne hRr₀ (by linarith) h2,
      mcphAuxP_le_low hvne hRr₀ h3.le (by linarith), min_eq_right h3.le, min_eq_left h2,
      sphereInterVol_sub_right, sphereInterVol_def v (v - r₀) R, sphereInterVol_def v r R,
      sphereInterVol_def v r r₀]; field_simp [hRr₀, hpi, hvne]; ring
  · intro h3 h4; dsimp only [mcphCdfCapAnn]; rw [min_eq_left h3,
      mcphAuxP_ge_high hvne hRr₀ (by linarith) (by linarith), mcphAuxP_mem hvne hRr₀ h3 h4.le,
      min_eq_left (by linarith), sphereInterVol_sub_right, sphereInterVol_def v (v - r₀) R,
      sphereInterVol_def v (v + r₀) R]; field_simp [hRr₀, hpi, hvne]; ring
  · intro h4; rw [mcphAuxP_ge_high hvne hRr₀ (by linarith) (by linarith),
      mcphAuxP_ge_high hvne hRr₀ (by linarith) h4, min_eq_left (by linarith),
      min_eq_left (by linarith), sphereInterVol_sub_right, sphereInterVol_add_right hvne,
      sphereInterVol_def v (v - r₀) R, sphereInterVol_def v (v + r₀) R]
    field_simp [hRr₀, hpi, hvne]; ring

/-! ### 5. Compiled Source Erratum Verification (Appendix B, Case 4) -/

/-- Disproof of the unnormalized denominator in Appendix B Case 4 of the compiled source:
for `R = 3`, `r₀ = 1`, `v = 1.9`, and `r = 2.8` (which lies strictly inside the Case-4 band
`max 1 ((3 - 1) / 2) ≤ 1.9 < (3 + 1) / 2` and `3 - 1.9 ≤ 2.8 < 1.9 + 1`), omitting the factor
`(4 / 3) * π` yields a value strictly greater than `1`. -/
theorem appendixB_case4_unnormalized_gt_one :
    max (1 : ℝ) ((3 - 1) / 2) ≤ 1.9 ∧ (1.9 : ℝ) < (3 + 1) / 2 ∧
      (3 : ℝ) - 1.9 ≤ 2.8 ∧ (2.8 : ℝ) < 1.9 + 1 ∧
      1 < (sphereInterVol 1.9 2.8 3 - sphereInterVol 1.9 2.8 1) / (3 ^ 3 - 1 ^ 3) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hval : (sphereInterVol 1.9 2.8 3 - sphereInterVol 1.9 2.8 1) / (3 ^ 3 - 1 ^ 3) =
      Real.pi * (2239 / 3705) := by
    rw [sphereInterVol_def, sphereInterVol_def]; ring
  rw [hval]; linarith [Real.two_le_pi]

end

end Papers.arxiv_2210_06065
