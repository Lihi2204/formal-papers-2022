/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Hu, Zhengce Zhang, "Liouville--type
   Theorems for Steady MHD and Hall--MHD Equations in $\R^2 \times \T$", arXiv:2212.05809,
   https://arxiv.org/abs/2212.05809. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05809.CutoffEnergyPolar

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Box Integration by Parts for the Radial Cutoff (`CutoffEnergyBoxIBP`)

Provides the 3D piecewise-smooth radial cutoff `cutoff3D`, its weak gradient `weakGradCutoff3D`,
box integration by parts on `[0, 1] × [-(R + 1), R + 1]²`, and identification of the box
integrals with integrals over `slabDisk R` and `slabAnnulus R`.

## Main declarations

* `Papers.arxiv_2212_05809.cutoff3D`,
  `Papers.arxiv_2212_05809.weakGradCutoff3D`:
  3D cutoff `φ_R` and its piecewise weak partial derivatives.
* `Papers.arxiv_2212_05809.integral_box_ibp_cutoff`:
  box integration by parts for `z`-periodic smooth functions tested against `φ_R`.
* `Papers.arxiv_2212_05809.integral_box_support_eq_slabDisk`,
  `Papers.arxiv_2212_05809.integral_box_weakGrad_eq_slabAnnulus`:
  coordinate-change identifications from the enclosing box to `slabDisk R` and `slabAnnulus R`.

## Source correspondence

Supports `main.tex` (arXiv:2212.05809) Section 3:
* Equations `\eqref{eq: |Du+Db|L2}` and lines 277--292.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_05809

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Real Interval

section CutoffEnergyBoxIBP

private def coordLine (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  x + (t - x i) • EuclideanSpace.single i 1

private lemma hasDerivAt_coordLine {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Differentiable ℝ f) (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s ↦ f (coordLine i x s)) (partialDeriv i f (coordLine i x t)) t := by
  have hline : HasDerivAt (coordLine i x) (EuclideanSpace.single i 1) t := by
    have hfun : coordLine i x =
        fun s ↦ (x - x i • EuclideanSpace.single i 1) + s • EuclideanSpace.single i 1 := by
      ext s; simp only [coordLine, sub_smul]; abel_nf
    rw [hfun]
    simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i 1)).const_add
      (x - x i • EuclideanSpace.single i 1)
  exact (hf (coordLine i x t)).hasFDerivAt.comp_hasDerivAt t hline

private lemma intervalIntegral_swap_cont' {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    (∫ x in a..b, ∫ y in c..d, F (x, y)) = ∫ y in c..d, ∫ x in a..b, F (x, y) := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  simp_rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hab]
  have hint : Integrable F ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

private lemma continuous_param_int' {α : Type*} [TopologicalSpace α]
    {F : α × ℝ → ℝ} (hF : Continuous F) (a b : ℝ) :
    Continuous (fun x : α ↦ ∫ y in a..b, F (x, y)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y ↦ F (x, y)) hF a b

/-- Continuity of the coordinate embedding `(z, x₂, x₁) ↦ vec3 x₁ x₂ z`. -/
lemma continuous_vec3_triple :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ vec3 q.2.2 q.2.1 q.1) := by
  have heq : (fun q : ℝ × ℝ × ℝ ↦ vec3 q.2.2 q.2.1 q.1) =
      fun q ↦ q.2.2 • EuclideanSpace.single 0 1 + q.2.1 • EuclideanSpace.single 1 1 +
        q.1 • EuclideanSpace.single 2 1 := by
    ext q i; fin_cases i <;> simp [vec3_apply, EuclideanSpace.single]
  rw [heq]; fun_prop

private lemma continuous_coordLine_r2 (i : Fin 3) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun s : ℝ ↦ (coordLine i x₀ s) 0 ^ 2 + (coordLine i x₀ s) 1 ^ 2) := by
  have h0 : Continuous (fun s : ℝ ↦ (coordLine i x₀ s) 0) := by
    have heq : (fun s : ℝ ↦ (coordLine i x₀ s) 0) =
        fun s ↦ x₀ 0 + (s - x₀ i) * (EuclideanSpace.single i (1 : ℝ)) 0 := by
      ext s; simp [coordLine]
    rw [heq]; fun_prop
  have h1 : Continuous (fun s : ℝ ↦ (coordLine i x₀ s) 1) := by
    have heq : (fun s : ℝ ↦ (coordLine i x₀ s) 1) =
        fun s ↦ x₀ 1 + (s - x₀ i) * (EuclideanSpace.single i (1 : ℝ)) 1 := by
      ext s; simp [coordLine]
    rw [heq]; fun_prop
  exact (h0.pow 2).add (h1.pow 2)

private lemma integral_sub_eq_of_piecewise_hasDerivAt :
    ∀ (n : ℕ) {a b : ℝ} (_hab : a ≤ b) {f g : ℝ → ℝ}
      (_hf : ContinuousOn f (Icc a b)) (_hg : IntervalIntegrable g volume a b)
      {S : Finset ℝ} (_hS_card : S.card ≤ n)
      (_hderiv : ∀ t ∈ Ioo a b \ (S : Set ℝ), HasDerivAt f (g t) t),
      ∫ t in a..b, g t = f b - f a
  | 0, a, b, hab, f, g, hf, hg, S, hS_card, hderiv => by
    have hS_emp : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS_card)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf
      (fun t ht ↦ hderiv t ⟨ht, by simp [hS_emp]⟩) hg
  | n + 1, a, b, hab, f, g, hf, hg, S, hS_card, hderiv => by
    by_cases hbreak : ∃ c ∈ S, c ∈ Ioo a b
    · rcases hbreak with ⟨c, hcS, hc_ioo⟩
      let S' := S.erase c
      have hS'_card : S'.card ≤ n := by
        have hc_lt : S'.card < S.card := Finset.card_erase_lt_of_mem hcS
        omega
      have hac : a ≤ c := hc_ioo.1.le
      have hcb : c ≤ b := hc_ioo.2.le
      have h1 := integral_sub_eq_of_piecewise_hasDerivAt n hac
        (hf.mono (Icc_subset_Icc_right hcb))
        (hg.mono_set (uIcc_of_le hac ▸ uIcc_of_le hab ▸ Icc_subset_Icc_right hcb))
        hS'_card fun t ht ↦ by
          refine hderiv t ⟨⟨ht.1.1, lt_of_lt_of_le ht.1.2 hcb⟩, ?_⟩
          simp only [S', Finset.coe_erase, mem_sdiff, mem_singleton_iff] at ht
          intro htS
          by_cases htc : t = c
          · linarith [ht.1.2]
          · exact ht.2 ⟨htS, htc⟩
      have h2 := integral_sub_eq_of_piecewise_hasDerivAt n hcb
        (hf.mono (Icc_subset_Icc_left hac))
        (hg.mono_set (uIcc_of_le hcb ▸ uIcc_of_le hab ▸ Icc_subset_Icc_left hac))
        hS'_card fun t ht ↦ by
          refine hderiv t ⟨⟨lt_of_le_of_lt hac ht.1.1, ht.1.2⟩, ?_⟩
          simp only [S', Finset.coe_erase, mem_sdiff, mem_singleton_iff] at ht
          intro htS
          by_cases htc : t = c
          · linarith [ht.1.1]
          · exact ht.2 ⟨htS, htc⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg.mono_set (uIcc_of_le hac ▸ uIcc_of_le hab ▸ Icc_subset_Icc_right hcb))
        (hg.mono_set (uIcc_of_le hcb ▸ uIcc_of_le hab ▸ Icc_subset_Icc_left hac)), h1, h2]
      ring
    · push Not at hbreak
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf
        (fun t ht ↦ hderiv t ⟨ht, fun htS ↦ hbreak t htS ht⟩) hg

/-- Radial cutoff function `φ_R` evaluated on `ℝ³`. -/
@[expose] def cutoff3D (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  radialCutoff R (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))

theorem cutoff3D_def (R : ℝ) :
    cutoff3D R = fun x : EuclideanSpace ℝ (Fin 3) ↦
      radialCutoff R (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) := rfl

@[simp]
theorem cutoff3D_apply (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    cutoff3D R x = radialCutoff R (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) := rfl

/-- Piecewise weak partial derivative `∂_i φ_R` of the radial cutoff on `ℝ³`. -/
@[expose] def weakGradCutoff3D (R : ℝ) (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if i = 2 then 0
  else if R - 1 < Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ∧ Real.sqrt (x 0 ^ 2 + x 1 ^ 2) < R then
    -x i / Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
  else 0

theorem weakGradCutoff3D_def (R : ℝ) (i : Fin 3) :
    weakGradCutoff3D R i = fun x : EuclideanSpace ℝ (Fin 3) ↦
      if i = 2 then 0
      else if R - 1 < Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ∧ Real.sqrt (x 0 ^ 2 + x 1 ^ 2) < R then
        -x i / Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
      else 0 := rfl

@[simp]
theorem weakGradCutoff3D_apply (R : ℝ) (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    weakGradCutoff3D R i x =
      if i = 2 then 0
      else if R - 1 < Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ∧ Real.sqrt (x 0 ^ 2 + x 1 ^ 2) < R then
        -x i / Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
      else 0 := rfl

private lemma hasDerivAt_cutoff3D_line {R : ℝ} (hR : 2 ≤ R) (i : Fin 3)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hnot_eq : (coordLine i x₀ t) 0 ^ 2 + (coordLine i x₀ t) 1 ^ 2 ≠ (R - 1) ^ 2 ∧
      (coordLine i x₀ t) 0 ^ 2 + (coordLine i x₀ t) 1 ^ 2 ≠ R ^ 2) :
    HasDerivAt (fun s ↦ cutoff3D R (coordLine i x₀ s))
      (weakGradCutoff3D R i (coordLine i x₀ t)) t := by
  let x := coordLine i x₀ t
  let r2 := x 0 ^ 2 + x 1 ^ 2
  by_cases hi2 : i = 2
  · subst hi2
    have hc : (fun s ↦ cutoff3D R (coordLine 2 x₀ s)) = fun _ ↦ cutoff3D R (coordLine 2 x₀ t) := by
      funext s; simp [cutoff3D, coordLine, EuclideanSpace.single]
    rw [hc]
    simpa [weakGradCutoff3D] using hasDerivAt_const t (cutoff3D R (coordLine 2 x₀ t))
  · have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp_all
    by_cases hlt1 : r2 < (R - 1) ^ 2
    · have hopen :
          IsOpen {s : ℝ | (coordLine i x₀ s) 0 ^ 2 + (coordLine i x₀ s) 1 ^ 2 < (R - 1) ^ 2} :=
        isOpen_lt (continuous_coordLine_r2 i x₀) continuous_const
      have hev : (fun s ↦ cutoff3D R (coordLine i x₀ s)) =ᶠ[nhds t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hopen.mem_nhds hlt1] with s hs
        have hsqrt : Real.sqrt ((coordLine i x₀ s) 0 ^ 2 + (coordLine i x₀ s) 1 ^ 2) < R - 1 :=
          Real.sqrt_lt' (by linarith) |>.mpr hs
        simp [cutoff3D, radialCutoff_def, hsqrt]
      have hd : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 t := hasDerivAt_const t 1
      have hnot_mem : ¬(R - 1 < Real.sqrt ((coordLine i x₀ t) 0 ^ 2 +
          (coordLine i x₀ t) 1 ^ 2)) := by
        have hsqrt : Real.sqrt r2 < R - 1 := Real.sqrt_lt' (by linarith) |>.mpr hlt1
        exact not_lt_of_ge hsqrt.le
      have hzero : weakGradCutoff3D R i (coordLine i x₀ t) = 0 := by
        simp [weakGradCutoff3D, hi2, hnot_mem]
      rw [hzero]; exact hd.congr_of_eventuallyEq hev
    · by_cases hgt2 : R ^ 2 < r2
      · have hopen : IsOpen {s : ℝ | R ^ 2 < (coordLine i x₀ s) 0 ^ 2 + (coordLine i x₀ s) 1 ^ 2} :=
          isOpen_lt continuous_const (continuous_coordLine_r2 i x₀)
        have hev : (fun s ↦ cutoff3D R (coordLine i x₀ s)) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hgt2] with s hs
          have hsqrt : R < Real.sqrt ((coordLine i x₀ s) 0 ^ 2 + (coordLine i x₀ s) 1 ^ 2) :=
            Real.lt_sqrt_of_sq_lt hs
          have hn1 : ¬Real.sqrt ((coordLine i x₀ s) 0 ^ 2 +
              (coordLine i x₀ s) 1 ^ 2) < R - 1 := by linarith
          have hn2 : ¬Real.sqrt ((coordLine i x₀ s) 0 ^ 2 +
              (coordLine i x₀ s) 1 ^ 2) ≤ R := by linarith
          simp [cutoff3D, radialCutoff_def, hn1, hn2]
        have hd : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t 0
        have hnot_mem : ¬(Real.sqrt ((coordLine i x₀ t) 0 ^ 2 +
            (coordLine i x₀ t) 1 ^ 2) < R) := by
          have hsqrt : R < Real.sqrt r2 := Real.lt_sqrt_of_sq_lt hgt2
          exact not_lt_of_ge hsqrt.le
        have hzero : weakGradCutoff3D R i (coordLine i x₀ t) = 0 := by
          simp [weakGradCutoff3D, hi2, hnot_mem]
        rw [hzero]; exact hd.congr_of_eventuallyEq hev
      · have hbetween : (R - 1) ^ 2 < r2 ∧ r2 < R ^ 2 :=
          ⟨lt_of_le_of_ne (not_lt.mp hlt1) hnot_eq.1.symm,
           lt_of_le_of_ne (not_lt.mp hgt2) hnot_eq.2⟩
        have hopen : IsOpen {s : ℝ |
            (R - 1) ^ 2 < (coordLine i x₀ s) 0 ^ 2 + (coordLine i x₀ s) 1 ^ 2 ∧
            (coordLine i x₀ s) 0 ^ 2 + (coordLine i x₀ s) 1 ^ 2 < R ^ 2} :=
          (isOpen_lt continuous_const (continuous_coordLine_r2 i x₀)).inter
            (isOpen_lt (continuous_coordLine_r2 i x₀) continuous_const)
        have hev : (fun s ↦ cutoff3D R (coordLine i x₀ s)) =ᶠ[nhds t]
            fun s ↦ R - Real.sqrt ((coordLine i x₀ s) 0 ^ 2 + (coordLine i x₀ s) 1 ^ 2) := by
          filter_upwards [hopen.mem_nhds hbetween] with s hs
          have hs1 : R - 1 < Real.sqrt ((coordLine i x₀ s) 0 ^ 2 + (coordLine i x₀ s) 1 ^ 2) :=
            Real.lt_sqrt_of_sq_lt hs.1
          have hs2 : Real.sqrt ((coordLine i x₀ s) 0 ^ 2 + (coordLine i x₀ s) 1 ^ 2) < R :=
            Real.sqrt_lt' (by linarith) |>.mpr hs.2
          simp [cutoff3D, radialCutoff_def, show ¬Real.sqrt ((coordLine i x₀ s) 0 ^ 2 +
            (coordLine i x₀ s) 1 ^ 2) < R - 1 by linarith, hs2.le]
        have hr2_pos : 0 < r2 := by nlinarith [hbetween.1]
        have hsq_id : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
          convert (hasDerivAt_id t).mul (hasDerivAt_id t) using 1
          · ext s; simp [sq]
          · simp [two_mul]
        have hline_r2 : HasDerivAt
            (fun s ↦ (coordLine i x₀ s) 0 ^ 2 + (coordLine i x₀ s) 1 ^ 2) (2 * x i) t := by
          rcases hi01 with rfl | rfl
          · have h0 : (fun s ↦ (coordLine 0 x₀ s) 0 ^ 2 + (coordLine 0 x₀ s) 1 ^ 2) =
                fun s ↦ s ^ 2 + x₀ 1 ^ 2 := by
              funext s; simp [coordLine, EuclideanSpace.single]
            rw [h0]
            simpa [x, coordLine, EuclideanSpace.single] using hsq_id.add_const (x₀ 1 ^ 2)
          · have h1 : (fun s ↦ (coordLine 1 x₀ s) 0 ^ 2 + (coordLine 1 x₀ s) 1 ^ 2) =
                fun s ↦ x₀ 0 ^ 2 + s ^ 2 := by
              funext s; simp [coordLine, EuclideanSpace.single]
            rw [h1]
            simpa [x, coordLine, EuclideanSpace.single] using hsq_id.const_add (x₀ 0 ^ 2)
        have hsqrt_d : HasDerivAt
            (fun s ↦ R - Real.sqrt ((coordLine i x₀ s) 0 ^ 2 + (coordLine i x₀ s) 1 ^ 2))
            (-x i / Real.sqrt r2) t :=
          (((Real.hasDerivAt_sqrt hr2_pos.ne').comp t hline_r2).const_sub R).congr_deriv (by
            field_simp [hr2_pos.ne', (Real.sqrt_pos.mpr hr2_pos).ne'])
        have hs1 : R - 1 < Real.sqrt r2 := Real.lt_sqrt_of_sq_lt hbetween.1
        have hs2 : Real.sqrt r2 < R := Real.sqrt_lt' (by linarith) |>.mpr hbetween.2
        have hval : weakGradCutoff3D R i (coordLine i x₀ t) = -x i / Real.sqrt r2 := by
          simp [weakGradCutoff3D, hi2, hs1, hs2, x, r2]
        rw [hval]; exact hsqrt_d.congr_of_eventuallyEq hev

/-- Integration by parts over `[0, 1] × [-(R + 1), R + 1]²` against the cutoff `φ_R`. -/
theorem integral_box_ibp_cutoff {R : ℝ} (hR : 2 ≤ R) {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF : ContDiff ℝ ∞ F) (hF_per : IsPeriodicInZ F) (i : Fin 3) :
    (∫ q in Icc (0 : ℝ) 1 ×ˢ (Icc (-(R + 1)) (R + 1) ×ˢ Icc (-(R + 1)) (R + 1)),
        (partialDeriv i F (vec3 q.2.2 q.2.1 q.1) * cutoff3D R (vec3 q.2.2 q.2.1 q.1) +
          F (vec3 q.2.2 q.2.1 q.1) * weakGradCutoff3D R i (vec3 q.2.2 q.2.1 q.1))) = 0 := by
  let R1 := R + 1
  have hnegR1 : -R1 ≤ R1 := by dsimp [R1]; linarith
  let box := Icc (0 : ℝ) 1 ×ˢ (Icc (-R1) R1 ×ˢ Icc (-R1) R1)
  have hbox_comp : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let Φ_pt : ℝ × ℝ × ℝ → ℝ := fun q ↦ cutoff3D R (vec3 q.2.2 q.2.1 q.1)
  let dΦ_pt : ℝ × ℝ × ℝ → ℝ := fun q ↦ weakGradCutoff3D R i (vec3 q.2.2 q.2.1 q.1)
  let H : ℝ × ℝ × ℝ → ℝ := fun q ↦
    partialDeriv i F (vec3 q.2.2 q.2.1 q.1) * Φ_pt q + F (vec3 q.2.2 q.2.1 q.1) * dΦ_pt q
  have hΦ_cont : Continuous Φ_pt :=
    (continuous_radialCutoff R).comp
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
          continuous_vec3_triple).pow 2).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
          continuous_vec3_triple).pow 2)).sqrt
  have hr2_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦
      (vec3 q.2.2 q.2.1 q.1) 0 ^ 2 + (vec3 q.2.2 q.2.1 q.1) 1 ^ 2) := by
    have heq : (fun q : ℝ × ℝ × ℝ ↦
        (vec3 q.2.2 q.2.1 q.1) 0 ^ 2 + (vec3 q.2.2 q.2.1 q.1) 1 ^ 2) =
        fun q ↦ q.2.2 ^ 2 + q.2.1 ^ 2 := by ext q; simp
    rw [heq]; fun_prop
  have hdΦ_meas : Measurable dΦ_pt := by
    dsimp [dΦ_pt, weakGradCutoff3D]
    split_ifs with hi2
    · exact measurable_const
    · refine Measurable.ite ?_ ?_ measurable_const
      · exact (measurableSet_lt measurable_const hr2_cont.sqrt.measurable).inter
          (measurableSet_lt hr2_cont.sqrt.measurable measurable_const)
      · exact Measurable.div
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_vec3_triple).neg.measurable
          hr2_cont.sqrt.measurable
  have hdΦ_ae : AEStronglyMeasurable dΦ_pt (volume.restrict box) := hdΦ_meas.aestronglyMeasurable
  have hdΦ_bdd : ∀ q : ℝ × ℝ × ℝ, ‖dΦ_pt q‖ ≤ 1 := fun q ↦ by
    by_cases hi2 : i = 2
    · simp only [dΦ_pt, weakGradCutoff3D, hi2, ↓reduceIte, norm_zero]; exact zero_le_one
    · simp only [dΦ_pt, weakGradCutoff3D, hi2, ↓reduceIte]
      split_ifs with hmem
      · have hden_pos : 0 < Real.sqrt
            ((vec3 q.2.2 q.2.1 q.1) 0 ^ 2 + (vec3 q.2.2 q.2.1 q.1) 1 ^ 2) :=
          lt_trans (by linarith : (0 : ℝ) < R - 1) hmem.1
        rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hden_pos]
        refine div_le_one_of_le₀ ?_ hden_pos.le
        rcases (by fin_cases i <;> simp_all : i = 0 ∨ i = 1) with rfl | rfl
        · exact (Real.sqrt_sq (abs_nonneg _)).symm.trans_le
            (by rw [sq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
        · exact (Real.sqrt_sq (abs_nonneg _)).symm.trans_le
            (by rw [sq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
      · rw [norm_zero]; exact zero_le_one
  have hpd_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ partialDeriv i F (vec3 q.2.2 q.2.1 q.1)) :=
    ((hF.continuous_fderiv (by simp)).clm_apply continuous_const).comp continuous_vec3_triple
  have hF_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ F (vec3 q.2.2 q.2.1 q.1)) :=
    hF.continuous.comp continuous_vec3_triple
  have hmH : Measurable H :=
    (hpd_cont.mul hΦ_cont).measurable.add (hF_cont.measurable.mul hdΦ_meas)
  have hH_int : IntegrableOn H box := by
    refine ((hpd_cont.mul hΦ_cont).continuousOn.integrableOn_compact hbox_comp).add ?_
    obtain ⟨M_F, hM_F⟩ := hbox_comp.exists_bound_of_continuousOn hF_cont.continuousOn
    refine Integrable.mono' (integrableOn_const (hs := hbox_comp.measure_lt_top.ne)
      (C := max 0 M_F)) (hF_cont.aestronglyMeasurable.mul hdΦ_ae) ?_
    rw [ae_restrict_iff' hbox_comp.measurableSet]
    filter_upwards with q hq
    rw [norm_mul]
    exact (mul_le_mul (hM_F q hq) (hdΦ_bdd q) (norm_nonneg _)
      ((norm_nonneg _).trans (hM_F q hq))).trans (by simp)
  have hbox_it : (∫ q in box, H q) =
      ∫ x₃ in (0 : ℝ)..1, ∫ x₂ in (-R1)..R1, ∫ x₁ in (-R1)..R1, H (x₃, x₂, x₁) := by
    refine (setIntegral_prod _ hH_int).trans ?_
    rw [intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_set (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1))]
    refine setIntegral_congr_fun measurableSet_Icc fun x₃ _ ↦ ?_
    have hint21 : IntegrableOn (fun p : ℝ × ℝ ↦ H (x₃, p.1, p.2))
        (Icc (-R1) R1 ×ˢ Icc (-R1) R1) := by
      have hm21 : Measurable (fun p : ℝ × ℝ ↦ H (x₃, p.1, p.2)) :=
        hmH.comp (measurable_const.prodMk measurable_id)
      obtain ⟨M_H, hM_H⟩ : ∃ C, ∀ q ∈ box, ‖H q‖ ≤ C := by
        obtain ⟨M1, hM1⟩ := hbox_comp.exists_bound_of_continuousOn
          (hpd_cont.mul hΦ_cont).continuousOn
        obtain ⟨M2, hM2⟩ := hbox_comp.exists_bound_of_continuousOn hF_cont.continuousOn
        refine ⟨max 0 M1 + max 0 M2, fun q hq ↦ (norm_add_le _ _).trans ?_⟩
        have h1 := hM1 q hq
        dsimp only [Pi.mul_apply] at h1
        have h2 : ‖F (vec3 q.2.2 q.2.1 q.1) * dΦ_pt q‖ ≤ max 0 M2 := by
          rw [norm_mul]
          exact (mul_le_mul (hM2 q hq) (hdΦ_bdd q) (norm_nonneg _)
            ((norm_nonneg _).trans (hM2 q hq))).trans (by simp)
        have hm1 : M1 ≤ max 0 M1 := le_max_right 0 M1
        linarith
      refine Integrable.mono' (integrableOn_const
        (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne) (C := M_H))
        hm21.aestronglyMeasurable ?_
      rw [ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
      filter_upwards with p hp
      exact hM_H (x₃, p.1, p.2) ⟨by assumption, hp⟩
    refine (setIntegral_prod _ hint21).trans ?_
    rw [intervalIntegral.integral_of_le hnegR1,
      setIntegral_congr_set (Ioc_ae_eq_Icc (a := -R1) (b := R1))]
    refine setIntegral_congr_fun measurableSet_Icc fun x₂ _ ↦ ?_
    rw [intervalIntegral.integral_of_le hnegR1,
      setIntegral_congr_set (Ioc_ae_eq_Icc (a := -R1) (b := R1))]
  rw [hbox_it]
  fin_cases i
  · have hinner (x₂ x₃ : ℝ) : (∫ x₁ in (-R1)..R1, H (x₃, x₂, x₁)) = 0 := by
      let f1 : ℝ → ℝ := fun t ↦ F (vec3 t x₂ x₃) * cutoff3D R (vec3 t x₂ x₃)
      have hf1_cont : Continuous f1 :=
        hF_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)) |>.mul
          (hΦ_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      have hint_g1 : IntervalIntegrable (fun t ↦ H (x₃, x₂, t)) volume (-R1) R1 := by
        have hm1 : Measurable (fun t ↦ H (x₃, x₂, t)) :=
          hmH.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := -R1) (b := R1)).exists_bound_of_continuousOn
          ((hpd_cont.mul hΦ_cont).comp
            ((continuous_const (y := x₃)).prodMk
              ((continuous_const (y := x₂)).prodMk continuous_id))).continuousOn
        obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := -R1) (b := R1)).exists_bound_of_continuousOn
          (hF_cont.comp
            ((continuous_const (y := x₃)).prodMk
              ((continuous_const (y := x₂)).prodMk continuous_id))).continuousOn
        refine IntegrableOn.intervalIntegrable (μ := volume) ?_
        rw [Set.uIcc_of_le hnegR1]
        refine Integrable.mono' (integrableOn_const
          (hs := isCompact_Icc.measure_lt_top.ne) (C := max 0 M1 + max 0 M2))
          hm1.aestronglyMeasurable ?_
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards with t ht
        refine (norm_add_le _ _).trans ?_
        have h1 := hM1 t ht
        have h2 : ‖F (vec3 t x₂ x₃) * dΦ_pt (x₃, x₂, t)‖ ≤ max 0 M2 := by
          rw [norm_mul]
          exact (mul_le_mul (hM2 t ht) (hdΦ_bdd (x₃, x₂, t)) (norm_nonneg _)
            ((norm_nonneg _).trans (hM2 t ht))).trans (by simp)
        have hm1 : M1 ≤ max 0 M1 := le_max_right 0 M1
        dsimp only [Pi.mul_apply, Function.comp_apply, id_eq] at h1
        linarith
      let a1 := Real.sqrt (max 0 ((R - 1) ^ 2 - x₂ ^ 2))
      let a2 := Real.sqrt (max 0 (R ^ 2 - x₂ ^ 2))
      let S : Finset ℝ := {-a1, a1, -a2, a2}
      have hftc := integral_sub_eq_of_piecewise_hasDerivAt 4 hnegR1
        hf1_cont.continuousOn hint_g1 (S := S) (by
          calc S.card ≤ ({a1, -a2, a2} : Finset ℝ).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({-a2, a2} : Finset ℝ).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
            _ ≤ ({a2} : Finset ℝ).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
            _ ≤ 4 := by simp)
        fun t ht ↦ by
          have hnot_eq : (coordLine 0 (vec3 0 x₂ x₃) t) 0 ^ 2 +
              (coordLine 0 (vec3 0 x₂ x₃) t) 1 ^ 2 ≠ (R - 1) ^ 2 ∧
              (coordLine 0 (vec3 0 x₂ x₃) t) 0 ^ 2 +
              (coordLine 0 (vec3 0 x₂ x₃) t) 1 ^ 2 ≠ R ^ 2 := by
            have hc0 : (coordLine 0 (vec3 0 x₂ x₃) t) 0 = t := by
              simp [coordLine, vec3_apply, EuclideanSpace.single]
            have hc1 : (coordLine 0 (vec3 0 x₂ x₃) t) 1 = x₂ := by
              simp [coordLine, vec3_apply, EuclideanSpace.single]
            rw [hc0, hc1]
            refine ⟨fun heq1 ↦ ht.2 ?_, fun heq2 ↦ ht.2 ?_⟩
            · have ha1 : a1 = |t| := by
                have hnn1 : (0 : ℝ) ≤ (R - 1) ^ 2 - x₂ ^ 2 :=
                  sub_nonneg.mpr (by rw [← heq1]; exact le_add_of_nonneg_left (sq_nonneg t))
                have hmax : max 0 ((R - 1) ^ 2 - x₂ ^ 2) = t ^ 2 :=
                  (max_eq_right hnn1).trans (by linarith)
                simp [a1, hmax, Real.sqrt_sq_eq_abs]
              simp only [S, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
                mem_singleton_iff]
              rcases le_total 0 t with ht0 | ht0
              · right; left; linarith [abs_of_nonneg ht0]
              · left; linarith [abs_of_nonpos ht0]
            · have ha2 : a2 = |t| := by
                have hnn2 : (0 : ℝ) ≤ R ^ 2 - x₂ ^ 2 :=
                  sub_nonneg.mpr (by rw [← heq2]; exact le_add_of_nonneg_left (sq_nonneg t))
                have hmax : max 0 (R ^ 2 - x₂ ^ 2) = t ^ 2 :=
                  (max_eq_right hnn2).trans (by linarith)
                simp [a2, hmax, Real.sqrt_sq_eq_abs]
              simp only [S, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
                mem_singleton_iff]
              rcases le_total 0 t with ht0 | ht0
              · right; right; right; linarith [abs_of_nonneg ht0]
              · right; right; left; linarith [abs_of_nonpos ht0]
          have hdF : HasDerivAt (fun s ↦ F (vec3 s x₂ x₃))
              (partialDeriv 0 F (vec3 t x₂ x₃)) t := by
            have hcl : ∀ s, vec3 s x₂ x₃ = coordLine 0 (vec3 0 x₂ x₃) s := fun s ↦ by
              ext j; fin_cases j <;> simp [coordLine, vec3_apply, EuclideanSpace.single]
            rw [show (fun s ↦ F (vec3 s x₂ x₃)) = fun s ↦ F (coordLine 0 (vec3 0 x₂ x₃) s) from
              funext fun s ↦ congrArg F (hcl s), hcl t]
            exact hasDerivAt_coordLine (hF.differentiable (by simp)) 0 _ t
          have hdΦ : HasDerivAt (fun s ↦ cutoff3D R (vec3 s x₂ x₃))
              (weakGradCutoff3D R 0 (vec3 t x₂ x₃)) t := by
            have hcl : ∀ s, vec3 s x₂ x₃ = coordLine 0 (vec3 0 x₂ x₃) s := fun s ↦ by
              ext j; fin_cases j <;> simp [coordLine, vec3_apply, EuclideanSpace.single]
            rw [show (fun s ↦ cutoff3D R (vec3 s x₂ x₃)) =
              fun s ↦ cutoff3D R (coordLine 0 (vec3 0 x₂ x₃) s) from
              funext fun s ↦ congrArg (cutoff3D R) (hcl s), hcl t]
            exact hasDerivAt_cutoff3D_line hR 0 _ t hnot_eq
          exact hdF.mul hdΦ
      rw [hftc]
      have hb1 : cutoff3D R (vec3 R1 x₂ x₃) = 0 := by
        have hsqrt : R < Real.sqrt (R1 ^ 2 + x₂ ^ 2) :=
          Real.lt_sqrt_of_sq_lt (by dsimp [R1]; nlinarith [sq_nonneg x₂])
        have hn1 : ¬Real.sqrt (R1 ^ 2 + x₂ ^ 2) < R - 1 := by linarith
        have hn2 : ¬Real.sqrt (R1 ^ 2 + x₂ ^ 2) ≤ R := by linarith
        simp only [cutoff3D, radialCutoff_def, vec3_zero, vec3_one]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hn2]
      have hb2 : cutoff3D R (vec3 (-R1) x₂ x₃) = 0 := by
        have hsqrt : R < Real.sqrt ((-R1) ^ 2 + x₂ ^ 2) :=
          Real.lt_sqrt_of_sq_lt (by dsimp [R1]; nlinarith [sq_nonneg x₂])
        have hn1 : ¬Real.sqrt ((-R1) ^ 2 + x₂ ^ 2) < R - 1 := by linarith
        have hn2 : ¬Real.sqrt ((-R1) ^ 2 + x₂ ^ 2) ≤ R := by linarith
        simp only [cutoff3D, radialCutoff_def, vec3_zero, vec3_one]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hn2]
      dsimp only [f1]
      rw [hb1, hb2]
      ring
    simp [hinner]
  · have hinner (x₁ x₃ : ℝ) : (∫ x₂ in (-R1)..R1, H (x₃, x₂, x₁)) = 0 := by
      let f2 : ℝ → ℝ := fun t ↦ F (vec3 x₁ t x₃) * cutoff3D R (vec3 x₁ t x₃)
      have hf2_cont : Continuous f2 :=
        hF_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)) |>.mul
          (hΦ_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      have hint_g2 : IntervalIntegrable (fun t ↦ H (x₃, t, x₁)) volume (-R1) R1 := by
        have hm2 : Measurable (fun t ↦ H (x₃, t, x₁)) :=
          hmH.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
        obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := -R1) (b := R1)).exists_bound_of_continuousOn
          ((hpd_cont.mul hΦ_cont).comp
            ((continuous_const (y := x₃)).prodMk
              (continuous_id.prodMk (continuous_const (y := x₁))))).continuousOn
        obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := -R1) (b := R1)).exists_bound_of_continuousOn
          (hF_cont.comp
            ((continuous_const (y := x₃)).prodMk
              (continuous_id.prodMk (continuous_const (y := x₁))))).continuousOn
        refine IntegrableOn.intervalIntegrable (μ := volume) ?_
        rw [Set.uIcc_of_le hnegR1]
        refine Integrable.mono' (integrableOn_const
          (hs := isCompact_Icc.measure_lt_top.ne) (C := max 0 M1 + max 0 M2))
          hm2.aestronglyMeasurable ?_
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards with t ht
        refine (norm_add_le _ _).trans ?_
        have h1 := hM1 t ht
        have h2 : ‖F (vec3 x₁ t x₃) * dΦ_pt (x₃, t, x₁)‖ ≤ max 0 M2 := by
          rw [norm_mul]
          exact (mul_le_mul (hM2 t ht) (hdΦ_bdd (x₃, t, x₁)) (norm_nonneg _)
            ((norm_nonneg _).trans (hM2 t ht))).trans (by simp)
        have hm1 : M1 ≤ max 0 M1 := le_max_right 0 M1
        dsimp only [Pi.mul_apply, Function.comp_apply, id_eq] at h1
        linarith
      let b1 := Real.sqrt (max 0 ((R - 1) ^ 2 - x₁ ^ 2))
      let b2 := Real.sqrt (max 0 (R ^ 2 - x₁ ^ 2))
      let S : Finset ℝ := {-b1, b1, -b2, b2}
      have hftc := integral_sub_eq_of_piecewise_hasDerivAt 4 hnegR1
        hf2_cont.continuousOn hint_g2 (S := S) (by
          calc S.card ≤ ({b1, -b2, b2} : Finset ℝ).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({-b2, b2} : Finset ℝ).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
            _ ≤ ({b2} : Finset ℝ).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
            _ ≤ 4 := by simp)
        fun t ht ↦ by
          have hnot_eq : (coordLine 1 (vec3 x₁ 0 x₃) t) 0 ^ 2 +
              (coordLine 1 (vec3 x₁ 0 x₃) t) 1 ^ 2 ≠ (R - 1) ^ 2 ∧
              (coordLine 1 (vec3 x₁ 0 x₃) t) 0 ^ 2 +
              (coordLine 1 (vec3 x₁ 0 x₃) t) 1 ^ 2 ≠ R ^ 2 := by
            have hc0 : (coordLine 1 (vec3 x₁ 0 x₃) t) 0 = x₁ := by
              simp [coordLine, vec3_apply, EuclideanSpace.single]
            have hc1 : (coordLine 1 (vec3 x₁ 0 x₃) t) 1 = t := by
              simp [coordLine, vec3_apply, EuclideanSpace.single]
            rw [hc0, hc1]
            refine ⟨fun heq1 ↦ ht.2 ?_, fun heq2 ↦ ht.2 ?_⟩
            · have hb1 : b1 = |t| := by
                have hnn1 : (0 : ℝ) ≤ (R - 1) ^ 2 - x₁ ^ 2 :=
                  sub_nonneg.mpr (by rw [← heq1]; exact le_add_of_nonneg_right (sq_nonneg t))
                have hmax : max 0 ((R - 1) ^ 2 - x₁ ^ 2) = t ^ 2 :=
                  (max_eq_right hnn1).trans (by linarith)
                simp [b1, hmax, Real.sqrt_sq_eq_abs]
              simp only [S, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
                mem_singleton_iff]
              rcases le_total 0 t with ht0 | ht0
              · right; left; linarith [abs_of_nonneg ht0]
              · left; linarith [abs_of_nonpos ht0]
            · have hb2 : b2 = |t| := by
                have hnn2 : (0 : ℝ) ≤ R ^ 2 - x₁ ^ 2 :=
                  sub_nonneg.mpr (by rw [← heq2]; exact le_add_of_nonneg_right (sq_nonneg t))
                have hmax : max 0 (R ^ 2 - x₁ ^ 2) = t ^ 2 :=
                  (max_eq_right hnn2).trans (by linarith)
                simp [b2, hmax, Real.sqrt_sq_eq_abs]
              simp only [S, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
                mem_singleton_iff]
              rcases le_total 0 t with ht0 | ht0
              · right; right; right; linarith [abs_of_nonneg ht0]
              · right; right; left; linarith [abs_of_nonpos ht0]
          have hdF : HasDerivAt (fun s ↦ F (vec3 x₁ s x₃))
              (partialDeriv 1 F (vec3 x₁ t x₃)) t := by
            have hcl : ∀ s, vec3 x₁ s x₃ = coordLine 1 (vec3 x₁ 0 x₃) s := fun s ↦ by
              ext j; fin_cases j <;> simp [coordLine, vec3_apply, EuclideanSpace.single]
            rw [show (fun s ↦ F (vec3 x₁ s x₃)) = fun s ↦ F (coordLine 1 (vec3 x₁ 0 x₃) s) from
              funext fun s ↦ congrArg F (hcl s), hcl t]
            exact hasDerivAt_coordLine (hF.differentiable (by simp)) 1 _ t
          have hdΦ : HasDerivAt (fun s ↦ cutoff3D R (vec3 x₁ s x₃))
              (weakGradCutoff3D R 1 (vec3 x₁ t x₃)) t := by
            have hcl : ∀ s, vec3 x₁ s x₃ = coordLine 1 (vec3 x₁ 0 x₃) s := fun s ↦ by
              ext j; fin_cases j <;> simp [coordLine, vec3_apply, EuclideanSpace.single]
            rw [show (fun s ↦ cutoff3D R (vec3 x₁ s x₃)) =
              fun s ↦ cutoff3D R (coordLine 1 (vec3 x₁ 0 x₃) s) from
              funext fun s ↦ congrArg (cutoff3D R) (hcl s), hcl t]
            exact hasDerivAt_cutoff3D_line hR 1 _ t hnot_eq
          exact hdF.mul hdΦ
      rw [hftc]
      have hb1 : cutoff3D R (vec3 x₁ R1 x₃) = 0 := by
        have hsqrt : R < Real.sqrt (x₁ ^ 2 + R1 ^ 2) :=
          Real.lt_sqrt_of_sq_lt (by dsimp [R1]; nlinarith [sq_nonneg x₁])
        have hn1 : ¬Real.sqrt (x₁ ^ 2 + R1 ^ 2) < R - 1 := by linarith
        have hn2 : ¬Real.sqrt (x₁ ^ 2 + R1 ^ 2) ≤ R := by linarith
        simp only [cutoff3D, radialCutoff_def, vec3_zero, vec3_one]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hn2]
      have hb2 : cutoff3D R (vec3 x₁ (-R1) x₃) = 0 := by
        have hsqrt : R < Real.sqrt (x₁ ^ 2 + (-R1) ^ 2) :=
          Real.lt_sqrt_of_sq_lt (by dsimp [R1]; nlinarith [sq_nonneg x₁])
        have hn1 : ¬Real.sqrt (x₁ ^ 2 + (-R1) ^ 2) < R - 1 := by linarith
        have hn2 : ¬Real.sqrt (x₁ ^ 2 + (-R1) ^ 2) ≤ R := by linarith
        simp only [cutoff3D, radialCutoff_def, vec3_zero, vec3_one]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hn2]
      dsimp only [f2]
      rw [hb1, hb2]
      ring
    refine (intervalIntegral.integral_congr fun x₃ hx3 ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [Set.uIcc_of_le zero_le_one] at hx3
    have hint21 : IntegrableOn (fun p : ℝ × ℝ ↦ H (x₃, p.1, p.2))
        (Icc (-R1) R1 ×ˢ Icc (-R1) R1) volume := by
      have hm21 : Measurable (fun p : ℝ × ℝ ↦ H (x₃, p.1, p.2)) :=
        hmH.comp (measurable_const.prodMk measurable_id)
      obtain ⟨M_H, hM_H⟩ : ∃ C, ∀ q ∈ box, ‖H q‖ ≤ C := by
        obtain ⟨M1, hM1⟩ := hbox_comp.exists_bound_of_continuousOn
          (hpd_cont.mul hΦ_cont).continuousOn
        obtain ⟨M2, hM2⟩ := hbox_comp.exists_bound_of_continuousOn hF_cont.continuousOn
        refine ⟨max 0 M1 + max 0 M2, fun q hq ↦ (norm_add_le _ _).trans ?_⟩
        have h1 := hM1 q hq
        dsimp only [Pi.mul_apply] at h1
        have h2 : ‖F (vec3 q.2.2 q.2.1 q.1) * dΦ_pt q‖ ≤ max 0 M2 := by
          rw [norm_mul]
          exact (mul_le_mul (hM2 q hq) (hdΦ_bdd q) (norm_nonneg _)
            ((norm_nonneg _).trans (hM2 q hq))).trans (by simp)
        have hm1 : M1 ≤ max 0 M1 := le_max_right 0 M1
        linarith
      refine Integrable.mono' (integrableOn_const
        (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne) (C := M_H))
        hm21.aestronglyMeasurable ?_
      rw [ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
      filter_upwards with p hp
      exact hM_H (x₃, p.1, p.2) ⟨hx3, hp⟩
    have hint_ioc : Integrable (fun p : ℝ × ℝ ↦ H (x₃, p.1, p.2))
        ((volume.restrict (Ioc (-R1) R1)).prod (volume.restrict (Ioc (-R1) R1))) := by
      rw [Measure.prod_restrict]
      exact hint21.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hswap : (∫ x₂ in (-R1)..R1, ∫ x₁ in (-R1)..R1, H (x₃, x₂, x₁)) =
        ∫ x₁ in (-R1)..R1, ∫ x₂ in (-R1)..R1, H (x₃, x₂, x₁) := by
      rw [intervalIntegral.integral_of_le hnegR1]
      simp_rw [intervalIntegral.integral_of_le hnegR1]
      exact MeasureTheory.integral_integral_swap hint_ioc
    rw [hswap,
      show (∫ x₁ in (-R1)..R1, ∫ x₂ in (-R1)..R1, H (x₃, x₂, x₁)) =
        ∫ x₁ in (-R1)..R1, (0 : ℝ) from
      intervalIntegral.integral_congr fun x₁ _ ↦ hinner x₁ x₃]
    exact intervalIntegral.integral_zero
  · have hH2 (x₃ x₂ x₁ : ℝ) : H (x₃, x₂, x₁) =
        partialDeriv 2 F (vec3 x₁ x₂ x₃) * cutoff3D R (vec3 x₁ x₂ 0) := by
      simp [H, dΦ_pt, weakGradCutoff3D, Φ_pt, cutoff3D]
    rw [show (∫ x₃ in (0 : ℝ)..1, ∫ x₂ in (-R1)..R1, ∫ x₁ in (-R1)..R1, H (x₃, x₂, x₁)) =
        ∫ x₃ in (0 : ℝ)..1, ∫ x₂ in (-R1)..R1, ∫ x₁ in (-R1)..R1,
          partialDeriv 2 F (vec3 x₁ x₂ x₃) * cutoff3D R (vec3 x₁ x₂ 0) from
      intervalIntegral.integral_congr fun x₃ _ ↦
        intervalIntegral.integral_congr fun x₂ _ ↦
          intervalIntegral.integral_congr fun x₁ _ ↦ hH2 x₃ x₂ x₁]
    have hcont2 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
        partialDeriv 2 F (vec3 q.2 q.1.2 q.1.1) * cutoff3D R (vec3 q.2 q.1.2 0)) := by
      have hvec1 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ vec3 q.2 q.1.2 q.1.1) := by
        change Continuous ((fun q : ℝ × ℝ × ℝ ↦ vec3 q.2.2 q.2.1 q.1) ∘
          fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2, q.2))
        exact continuous_vec3_triple.comp
          (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
      have hvec0 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ vec3 q.2 q.1.2 0) := by
        change Continuous ((fun q : ℝ × ℝ × ℝ ↦ vec3 q.2.2 q.2.1 q.1) ∘
          fun q : (ℝ × ℝ) × ℝ ↦ ((0 : ℝ), q.1.2, q.2))
        exact continuous_vec3_triple.comp
          ((continuous_const (y := (0 : ℝ))).prodMk
            (continuous_fst.snd.prodMk continuous_snd))
      have h1 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ partialDeriv 2 F (vec3 q.2 q.1.2 q.1.1)) :=
        ((hF.continuous_fderiv (by simp)).clm_apply continuous_const).comp hvec1
      have h2 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ cutoff3D R (vec3 q.2 q.1.2 0)) :=
        (continuous_radialCutoff R).comp
          ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hvec0).pow 2).add
            (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hvec0).pow 2)).sqrt
      exact h1.mul h2
    refine (intervalIntegral_swap_cont' zero_le_one hnegR1
      (F := fun p : ℝ × ℝ ↦ ∫ x₁ in (-R1)..R1,
        partialDeriv 2 F (vec3 x₁ p.2 p.1) * cutoff3D R (vec3 x₁ p.2 0))
      (continuous_param_int' (α := ℝ × ℝ) hcont2 (-R1) R1)).trans ?_
    have hinner3 (x₁ x₂ : ℝ) :
        (∫ x₃ in (0 : ℝ)..1, partialDeriv 2 F (vec3 x₁ x₂ x₃) * cutoff3D R (vec3 x₁ x₂ 0)) = 0 := by
      rw [intervalIntegral.integral_mul_const]
      have hcont3 : Continuous (fun t : ℝ ↦ partialDeriv 2 F (vec3 x₁ x₂ t)) :=
        ((hF.continuous_fderiv (by simp)).clm_apply continuous_const).comp
          (continuous_vec3_triple.comp
            (continuous_id.prodMk (continuous_const.prodMk continuous_const)))
      have hftc : ∫ x₃ in (0 : ℝ)..1, partialDeriv 2 F (vec3 x₁ x₂ x₃) =
          F (vec3 x₁ x₂ 1) - F (vec3 x₁ x₂ 0) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t ↦ F (vec3 x₁ x₂ t)) (fun t _ ↦ ?_)
          (hcont3.intervalIntegrable 0 1)
        have hcl : ∀ s, vec3 x₁ x₂ s = coordLine 2 (vec3 x₁ x₂ 0) s := fun s ↦ by
          ext j; fin_cases j <;> simp [coordLine, vec3_apply, EuclideanSpace.single]
        rw [show (fun s ↦ F (vec3 x₁ x₂ s)) = fun s ↦ F (coordLine 2 (vec3 x₁ x₂ 0) s) from
          funext fun s ↦ congrArg F (hcl s), hcl t]
        exact hasDerivAt_coordLine (hF.differentiable (by simp)) 2 _ t
      rw [hftc, show (1 : ℝ) = 0 + 1 by norm_num, hF_per x₁ x₂ 0, sub_self, zero_mul]
    refine (intervalIntegral.integral_congr fun y _ ↦ ?_).trans
      intervalIntegral.integral_zero
    have hcont2y : Continuous (fun p : ℝ × ℝ ↦
        partialDeriv 2 F (vec3 p.2 y p.1) * cutoff3D R (vec3 p.2 y 0)) :=
      hcont2.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
    refine (intervalIntegral_swap_cont' zero_le_one hnegR1 hcont2y).trans ?_
    rw [show (∫ x₁ in (-R1)..R1, ∫ x₃ in (0 : ℝ)..1,
        partialDeriv 2 F (vec3 x₁ y x₃) * cutoff3D R (vec3 x₁ y 0)) =
        ∫ x₁ in (-R1)..R1, (0 : ℝ) from
      intervalIntegral.integral_congr fun x₁ _ ↦ hinner3 x₁ y]
    exact intervalIntegral.integral_zero

private lemma integral_box_swap_x1_x2 (R1 : ℝ) (f : ℝ × ℝ × ℝ → ℝ) :
    (∫ q in Icc (0 : ℝ) 1 ×ˢ (Icc (-R1) R1 ×ˢ Icc (-R1) R1), f (q.1, q.2.2, q.2.1)) =
      ∫ q in Icc (0 : ℝ) 1 ×ˢ (Icc (-R1) R1 ×ˢ Icc (-R1) R1), f q := by
  let box := Icc (0 : ℝ) 1 ×ˢ (Icc (-R1) R1 ×ˢ Icc (-R1) R1)
  let sw : ℝ × (ℝ × ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
    (MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodComm
  have hcomm_mp : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ)
      (volume.prod volume) (volume.prod volume) :=
    ⟨MeasurableEquiv.prodComm.measurable, Measure.prod_swap⟩
  have hsw_mp : MeasurePreserving sw volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod hcomm_mp
  have hpre : sw ⁻¹' box = box := by
    ext ⟨z, x₁, x₂⟩
    simp only [sw, box, mem_preimage, mem_prod]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩⟩
  have hbox_eq : Icc (0 : ℝ) 1 ×ˢ (Icc (-R1) R1 ×ˢ Icc (-R1) R1) = box := rfl
  rw [hbox_eq]
  conv_lhs => rw [← hpre]
  exact hsw_mp.setIntegral_preimage_emb sw.measurableEmbedding f box

private lemma measurableSet_slabDisk (R : ℝ) : MeasurableSet (slabDisk R) := by
  have heq : slabDisk R = {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2} ∩
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ⁻¹' Icc (0 : ℝ) 1 := by
    ext x; simp [slabDisk_def]
  rw [heq]
  exact (isClosed_le (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ 2 + x 1 ^ 2)
    continuous_const).measurableSet.inter
    (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).measurableSet

private lemma measurableSet_slabAnnulus (R : ℝ) : MeasurableSet (slabAnnulus R) := by
  have heq : slabAnnulus R = {x : EuclideanSpace ℝ (Fin 3) | (R - 1) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2} ∩
      ({x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2} ∩
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ⁻¹' Icc (0 : ℝ) 1) := by
    ext x; simp [slabAnnulus_def]
  rw [heq]
  have hr2_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ 2 + x 1 ^ 2) := by
    fun_prop
  exact (isClosed_le continuous_const hr2_cont).measurableSet.inter
    ((isClosed_le hr2_cont continuous_const).measurableSet.inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).measurableSet)

/-- Identifies a cutoff-weighted box integral with the corresponding integral over `slabDisk R`. -/
theorem integral_box_support_eq_slabDisk {R : ℝ} (hR : 2 ≤ R)
    {G : EuclideanSpace ℝ (Fin 3) → ℝ} (_hG : Continuous G) :
    (∫ q in Icc (0 : ℝ) 1 ×ˢ (Icc (-(R + 1)) (R + 1) ×ˢ Icc (-(R + 1)) (R + 1)),
        G (vec3 q.2.2 q.2.1 q.1) * cutoff3D R (vec3 q.2.2 q.2.1 q.1)) =
      ∫ x in slabDisk R, G x * cutoff3D R x := by
  let R1 := R + 1
  let box := Icc (0 : ℝ) 1 ×ˢ (Icc (-R1) R1 ×ˢ Icc (-R1) R1)
  have hbox_swap : (∫ q in box, G (vec3 q.2.2 q.2.1 q.1) * cutoff3D R (vec3 q.2.2 q.2.1 q.1)) =
      ∫ q in box, G (slabCoordEquiv q) * cutoff3D R (slabCoordEquiv q) := by
    have h1 := integral_box_swap_x1_x2 R1
      (fun q ↦ G (slabCoordEquiv q) * cutoff3D R (slabCoordEquiv q))
    refine (Eq.trans ?_ h1)
    refine setIntegral_congr_fun (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
      fun q _ ↦ ?_
    rw [slabCoordEquiv_apply]
  have hmp : MeasurePreserving slabCoordEquiv volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact slabCoordEquiv_measurePreserving
  rw [hbox_swap, ← slabCoordEquiv.preimage_image box,
    hmp.setIntegral_preimage_emb
      slabCoordEquiv.measurableEmbedding (fun x ↦ G x * cutoff3D R x) (slabCoordEquiv '' box)]
  have hmeas_img : MeasurableSet (slabCoordEquiv '' box) :=
    slabCoordEquiv.measurableEmbedding.measurableSet_image.mpr
      (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
  rw [← integral_indicator hmeas_img, ← integral_indicator (measurableSet_slabDisk R)]
  congr 1; ext x
  simp only [Set.indicator]
  by_cases hx_disk : x ∈ slabDisk R
  · have hx_img : x ∈ slabCoordEquiv '' box := by
      refine ⟨(x 2, x 0, x 1), ⟨hx_disk.2, ?_, ?_⟩, ?_⟩
      · dsimp only
        have : x 0 ^ 2 ≤ R ^ 2 := by nlinarith [hx_disk.1, sq_nonneg (x 1)]
        exact ⟨by dsimp [R1]; nlinarith, by dsimp [R1]; nlinarith⟩
      · dsimp only
        have : x 1 ^ 2 ≤ R ^ 2 := by nlinarith [hx_disk.1, sq_nonneg (x 0)]
        exact ⟨by dsimp [R1]; nlinarith, by dsimp [R1]; nlinarith⟩
      · rw [slabCoordEquiv_apply, vec3_eta]
    simp [hx_disk, hx_img]
  · simp only [hx_disk, ↓reduceIte]
    split_ifs with hx_img
    · rcases hx_img with ⟨⟨z, x₁, x₂⟩, ⟨hz, _, _⟩, rfl⟩
      rw [slabCoordEquiv_apply] at hx_disk ⊢
      have hnot_r : ¬(x₁ ^ 2 + x₂ ^ 2 ≤ R ^ 2) := fun h ↦ hx_disk ⟨h, hz⟩
      have hsqrt : R < Real.sqrt (x₁ ^ 2 + x₂ ^ 2) := Real.lt_sqrt_of_sq_lt (not_le.mp hnot_r)
      have hn1 : ¬Real.sqrt (x₁ ^ 2 + x₂ ^ 2) < R - 1 := by linarith
      have hn2 : ¬Real.sqrt (x₁ ^ 2 + x₂ ^ 2) ≤ R := by linarith
      simp only [cutoff3D, radialCutoff_def, vec3_zero, vec3_one]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hn2, mul_zero]
    · rfl

private lemma volume_circle_cylinder_zero (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 = c ^ 2} = 0 := by
  let S := {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 = c ^ 2}
  have hS_meas : MeasurableSet S :=
    isClosed_eq (by fun_prop) continuous_const |>.measurableSet
  rw [← slabCoordEquiv_measurePreserving.measure_preimage hS_meas.nullMeasurableSet,
    Measure.prod_apply (slabCoordEquiv.measurable hS_meas)]
  have hz_zero : ∀ z : ℝ, (volume.prod volume) (Prod.mk z ⁻¹' (slabCoordEquiv ⁻¹' S)) = 0 := by
    intro z
    rw [Measure.prod_apply (measurable_prodMk_left (slabCoordEquiv.measurable hS_meas))]
    have hx1_zero : ∀ x₁ : ℝ,
        volume (Prod.mk x₁ ⁻¹' (Prod.mk z ⁻¹' (slabCoordEquiv ⁻¹' S))) = 0 := by
      intro x₁
      have hsub : Prod.mk x₁ ⁻¹' (Prod.mk z ⁻¹' (slabCoordEquiv ⁻¹' S)) ⊆
          ({Real.sqrt (c ^ 2 - x₁ ^ 2), -Real.sqrt (c ^ 2 - x₁ ^ 2)} : Set ℝ) := by
        intro x₂ hx₂
        dsimp only [S] at hx₂
        simp only [mem_preimage, slabCoordEquiv_apply, mem_ofPred_eq, vec3_zero, vec3_one] at hx₂
        have hsq : x₂ ^ 2 = c ^ 2 - x₁ ^ 2 := by linarith
        have hnn : 0 ≤ c ^ 2 - x₁ ^ 2 := hsq ▸ sq_nonneg x₂
        have habs : |x₂| = Real.sqrt (c ^ 2 - x₁ ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs, hsq]
        simp only [mem_insert_iff, mem_singleton_iff]
        rcases le_total 0 x₂ with h0 | h0
        · left; linarith [abs_of_nonneg h0]
        · right; linarith [abs_of_nonpos h0]
      exact measure_mono_null hsub ((Set.toFinite _).measure_zero volume)
    simp [hx1_zero]
  simp [hz_zero]

/-- Identifies a `weakGradCutoff3D`-weighted box integral with the `slabAnnulus R` integral. -/
theorem integral_box_weakGrad_eq_slabAnnulus {R : ℝ} (hR : 2 ≤ R)
    {G : EuclideanSpace ℝ (Fin 3) → ℝ} (_hG : Continuous G) (i : Fin 3) :
    (∫ q in Icc (0 : ℝ) 1 ×ˢ (Icc (-(R + 1)) (R + 1) ×ˢ Icc (-(R + 1)) (R + 1)),
        G (vec3 q.2.2 q.2.1 q.1) * weakGradCutoff3D R i (vec3 q.2.2 q.2.1 q.1)) =
      ∫ x in slabAnnulus R, G x * gradRadialCutoffAt x i := by
  let R1 := R + 1
  let box := Icc (0 : ℝ) 1 ×ˢ (Icc (-R1) R1 ×ˢ Icc (-R1) R1)
  have hbox_swap : (∫ q in box, G (vec3 q.2.2 q.2.1 q.1) *
        weakGradCutoff3D R i (vec3 q.2.2 q.2.1 q.1)) =
      ∫ q in box, G (slabCoordEquiv q) * weakGradCutoff3D R i (slabCoordEquiv q) := by
    have h1 := integral_box_swap_x1_x2 R1
      (fun q ↦ G (slabCoordEquiv q) * weakGradCutoff3D R i (slabCoordEquiv q))
    refine (Eq.trans ?_ h1)
    refine setIntegral_congr_fun (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
      fun q _ ↦ ?_
    rw [slabCoordEquiv_apply]
  have hmp : MeasurePreserving slabCoordEquiv volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact slabCoordEquiv_measurePreserving
  rw [hbox_swap, ← slabCoordEquiv.preimage_image box,
    hmp.setIntegral_preimage_emb
      slabCoordEquiv.measurableEmbedding
      (fun x ↦ G x * weakGradCutoff3D R i x) (slabCoordEquiv '' box)]
  have hmeas_img : MeasurableSet (slabCoordEquiv '' box) :=
    slabCoordEquiv.measurableEmbedding.measurableSet_image.mpr
      (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
  rw [← integral_indicator hmeas_img, ← integral_indicator (measurableSet_slabAnnulus R)]
  refine integral_congr_ae ?_
  have hnull1 : ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂volume, x 0 ^ 2 + x 1 ^ 2 ≠ (R - 1) ^ 2 :=
    compl_mem_ae_iff.mpr (by simpa [Set.compl_ofPred] using volume_circle_cylinder_zero (R - 1))
  have hnull2 : ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂volume, x 0 ^ 2 + x 1 ^ 2 ≠ R ^ 2 :=
    compl_mem_ae_iff.mpr (by simpa [Set.compl_ofPred] using volume_circle_cylinder_zero R)
  filter_upwards [hnull1, hnull2] with x hne1 hne2
  simp only [Set.indicator]
  by_cases hx_ann : x ∈ slabAnnulus R
  · have hx_img : x ∈ slabCoordEquiv '' box := by
      refine ⟨(x 2, x 0, x 1), ⟨hx_ann.2.2, ?_, ?_⟩, ?_⟩
      · dsimp only
        have : x 0 ^ 2 ≤ R ^ 2 := by nlinarith [hx_ann.2.1, sq_nonneg (x 1)]
        exact ⟨by dsimp [R1]; nlinarith, by dsimp [R1]; nlinarith⟩
      · dsimp only
        have : x 1 ^ 2 ≤ R ^ 2 := by nlinarith [hx_ann.2.1, sq_nonneg (x 0)]
        exact ⟨by dsimp [R1]; nlinarith, by dsimp [R1]; nlinarith⟩
      · rw [slabCoordEquiv_apply, vec3_eta]
    simp only [hx_img, hx_ann, ↓reduceIte]
    have hgt1 : (R - 1) ^ 2 < x 0 ^ 2 + x 1 ^ 2 := lt_of_le_of_ne hx_ann.1 hne1.symm
    have hlt2 : x 0 ^ 2 + x 1 ^ 2 < R ^ 2 := lt_of_le_of_ne hx_ann.2.1 hne2
    have hs1 : R - 1 < Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := Real.lt_sqrt_of_sq_lt hgt1
    have hs2 : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) < R := Real.sqrt_lt' (by linarith) |>.mpr hlt2
    congr 1
    fin_cases i <;> simp [weakGradCutoff3D, gradRadialCutoffAt_def, vec3_apply, hs1, hs2]
  · simp only [hx_ann, ↓reduceIte]
    split_ifs with hx_img
    · rcases hx_img with ⟨⟨z, x₁, x₂⟩, ⟨hz, _, _⟩, rfl⟩
      rw [slabCoordEquiv_apply] at hx_ann ⊢
      have hnot_betw : ¬((R - 1) ^ 2 ≤ x₁ ^ 2 + x₂ ^ 2 ∧ x₁ ^ 2 + x₂ ^ 2 ≤ R ^ 2) :=
        fun h ↦ hx_ann ⟨h.1, h.2, hz⟩
      have hnot_s : ¬(R - 1 < Real.sqrt (x₁ ^ 2 + x₂ ^ 2) ∧ Real.sqrt (x₁ ^ 2 + x₂ ^ 2) < R) := by
        intro ⟨h1, h2⟩
        apply hnot_betw
        refine ⟨?_, ?_⟩
        · have := Real.sq_sqrt (by positivity : 0 ≤ x₁ ^ 2 + x₂ ^ 2)
          nlinarith [sq_nonneg (Real.sqrt (x₁ ^ 2 + x₂ ^ 2) - (R - 1))]
        · have := Real.sq_sqrt (by positivity : 0 ≤ x₁ ^ 2 + x₂ ^ 2)
          nlinarith [sq_nonneg (R - Real.sqrt (x₁ ^ 2 + x₂ ^ 2))]
      simp [weakGradCutoff3D, vec3_apply, hnot_s]
    · rfl

end CutoffEnergyBoxIBP

end Papers.arxiv_2212_05809
