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
public import Papers.arxiv_2212_05809.PressurePeriodicity

import Papers.arxiv_2212_05809.CutoffEnergyBoxIBP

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
# Cutoff Energy Identity (`\eqref{eq: |Du+Db|L2}`)

Formalizes the cutoff energy identity (`\eqref{eq: |Du+Db|L2}`) obtained by testing the steady
MHD / Hall--MHD system with `φ_R u` and `φ_R b` and integrating by parts over `ℝ² × 𝕋`.

## Main declarations

* `Papers.arxiv_2212_05809.cutoff_energy_identity`:
  cutoff energy identity `Y(R) = I₁ + I₂ + I₃ + I₄ + I₅ + I₆` (`\eqref{eq: |Du+Db|L2}`).

## Source correspondence

Corresponds to `main.tex` (arXiv:2212.05809) Section 3:
* Equations `\eqref{eq: |Du+Db|L2}` and lines 277--292: `cutoff_energy_identity`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_05809

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Real Interval

section CutoffEnergyIdentity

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

/-- **Cutoff energy identity (`\eqref{eq: |Du+Db|L2}`)**: for any smooth, `z`-periodic solution
`(u, b, p)` to the steady MHD / Hall--MHD system (`\eqref{eq: MHD_Hall-MHD}`) on `ℝ² × 𝕋`, any
`pR : ℝ`, and every `R ≥ 2`,
`Y(R) = I₁ + I₂ + I₃ + I₄ + I₅ + I₆`. -/
theorem cutoff_energy_identity
    {δ : ℝ} {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsStationaryHallMHDSolution δ u b p)
    (pR : ℝ) {R : ℝ} (hR : 2 ≤ R) :
    weightedDirichletEnergy u b R =
      energyFluxI1 u R + energyFluxI2 u b R + energyFluxI3 u p pR R +
        energyFluxI4 u b R + energyFluxI5 b R + energyFluxI6 δ b R := by
  have hp_per : IsPeriodicInZ p := isPeriodicInZ_pressure_of_solution hsol
  obtain ⟨hu, hb, hp, _, _, hu_per, hb_per, hmom, hmag, hdiv⟩ := hsol
  let R1 := R + 1
  let box := Icc (0 : ℝ) 1 ×ˢ (Icc (-R1) R1 ×ˢ Icc (-R1) R1)
  have hbox_comp : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hibp : ∀ {F : EuclideanSpace ℝ (Fin 3) → ℝ},
      ContDiff ℝ ∞ F → IsPeriodicInZ F → ∀ i : Fin 3,
      (∫ q in box, partialDeriv i F (vec3 q.2.2 q.2.1 q.1) *
          cutoff3D R (vec3 q.2.2 q.2.1 q.1)) =
        -(∫ q in box, F (vec3 q.2.2 q.2.1 q.1) *
          weakGradCutoff3D R i (vec3 q.2.2 q.2.1 q.1)) := by
    intro F hF hF_per i
    have h0 := integral_box_ibp_cutoff hR hF hF_per i
    have hr2_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦
        (vec3 q.2.2 q.2.1 q.1) 0 ^ 2 + (vec3 q.2.2 q.2.1 q.1) 1 ^ 2) := by
      have heq : (fun q : ℝ × ℝ × ℝ ↦
          (vec3 q.2.2 q.2.1 q.1) 0 ^ 2 + (vec3 q.2.2 q.2.1 q.1) 1 ^ 2) =
          fun q ↦ q.2.2 ^ 2 + q.2.1 ^ 2 := by ext q; simp
      rw [heq]; fun_prop
    have hpd_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦
        partialDeriv i F (vec3 q.2.2 q.2.1 q.1) * cutoff3D R (vec3 q.2.2 q.2.1 q.1)) :=
      (((hF.continuous_fderiv (by simp)).clm_apply continuous_const).comp
        continuous_vec3_triple).mul ((continuous_radialCutoff R).comp hr2_cont.sqrt)
    have hF_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ F (vec3 q.2.2 q.2.1 q.1)) :=
      hF.continuous.comp continuous_vec3_triple
    have hdΦ_int : IntegrableOn (fun q : ℝ × ℝ × ℝ ↦
        F (vec3 q.2.2 q.2.1 q.1) * weakGradCutoff3D R i (vec3 q.2.2 q.2.1 q.1)) box := by
      have hm : Measurable (fun q : ℝ × ℝ × ℝ ↦
          weakGradCutoff3D R i (vec3 q.2.2 q.2.1 q.1)) := by
        simp_rw [weakGradCutoff3D_apply]
        split_ifs with hi2
        · exact measurable_const
        · exact Measurable.ite ((measurableSet_lt measurable_const hr2_cont.sqrt.measurable).inter
            (measurableSet_lt hr2_cont.sqrt.measurable measurable_const))
            (Measurable.div
              ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
                continuous_vec3_triple).neg.measurable
              hr2_cont.sqrt.measurable) measurable_const
      obtain ⟨MF, hMF⟩ := hbox_comp.exists_bound_of_continuousOn hF_cont.continuousOn
      refine Integrable.mono' (integrableOn_const (hs := hbox_comp.measure_lt_top.ne)
        (C := max 0 MF)) (hF_cont.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
      rw [ae_restrict_iff' hbox_comp.measurableSet]
      filter_upwards with q hq
      rw [norm_mul]
      have hbd : ‖weakGradCutoff3D R i (vec3 q.2.2 q.2.1 q.1)‖ ≤ 1 := by
        by_cases hi2 : i = 2
        · simp only [weakGradCutoff3D_apply, hi2, ↓reduceIte, norm_zero]; exact zero_le_one
        · simp only [weakGradCutoff3D_apply, hi2, ↓reduceIte]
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
      exact (mul_le_mul (hMF q hq) hbd (norm_nonneg _)
        ((norm_nonneg _).trans (hMF q hq))).trans (by simp)
    rw [integral_add (hpd_cont.continuousOn.integrableOn_compact hbox_comp) hdΦ_int] at h0
    linarith
  have hu_comp : ∀ j : Fin 3, ContDiff ℝ ∞ (fun x ↦ u x j) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hu
  have hb_comp : ∀ j : Fin 3, ContDiff ℝ ∞ (fun x ↦ b x j) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hb
  have hu_comp_per : ∀ j : Fin 3, IsPeriodicInZ (fun x ↦ u x j) := fun j x₁ x₂ x₃ ↦
    congrArg (fun v ↦ v j) (hu_per x₁ x₂ x₃)
  have hb_comp_per : ∀ j : Fin 3, IsPeriodicInZ (fun x ↦ b x j) := fun j x₁ x₂ x₃ ↦
    congrArg (fun v ↦ v j) (hb_per x₁ x₂ x₃)
  have hpd_u_sm : ∀ i j : Fin 3, ContDiff ℝ ∞ (partialDeriv i (fun x ↦ u x j)) := fun i j ↦
    ((hu_comp j).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hpd_b_sm : ∀ i j : Fin 3, ContDiff ℝ ∞ (partialDeriv i (fun x ↦ b x j)) := fun i j ↦
    ((hb_comp j).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hpd_u_per : ∀ i j : Fin 3, IsPeriodicInZ (partialDeriv i (fun x ↦ u x j)) := by
    intro i j x₁ x₂ x₃
    have hz_eq : ∀ x, x + vec3 0 0 1 = vec3 (x 0) (x 1) (x 2 + 1) := fun x ↦ by
      ext k; fin_cases k <;> simp [vec3_apply]
    have hcomp : (fun x ↦ u (x + vec3 0 0 1) j) = fun x ↦ u x j := by
      ext x
      have h1 := hu_comp_per j (x 0) (x 1) (x 2)
      dsimp only at h1
      rw [hz_eq]
      simpa [vec3_eta] using h1
    have hfd := ((hu_comp j).differentiable (by simp)
      (vec3 x₁ x₂ x₃ + vec3 0 0 1)).hasFDerivAt.comp
      (vec3 x₁ x₂ x₃) ((hasFDerivAt_id (vec3 x₁ x₂ x₃)).add_const (vec3 0 0 1))
    have hfd_eq : fderiv ℝ (fun x ↦ (u (x + vec3 0 0 1)).ofLp j) (vec3 x₁ x₂ x₃) =
        fderiv ℝ (fun x ↦ (u x).ofLp j) (vec3 x₁ x₂ x₃ + vec3 0 0 1) ∘SL
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := hfd.fderiv
    calc partialDeriv i (fun x ↦ u x j) (vec3 x₁ x₂ (x₃ + 1))
        = fderiv ℝ (fun x ↦ u x j) (vec3 x₁ x₂ x₃ + vec3 0 0 1)
            (EuclideanSpace.single i 1) := by
          have : vec3 x₁ x₂ (x₃ + 1) = vec3 x₁ x₂ x₃ + vec3 0 0 1 := by
            ext k; fin_cases k <;> simp [vec3_apply]
          rw [this]; rfl
      _ = fderiv ℝ (fun x ↦ u (x + vec3 0 0 1) j) (vec3 x₁ x₂ x₃)
            (EuclideanSpace.single i 1) := by
          rw [hfd_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      _ = partialDeriv i (fun x ↦ u x j) (vec3 x₁ x₂ x₃) := by rw [hcomp]; rfl
  have hpd_b_per : ∀ i j : Fin 3, IsPeriodicInZ (partialDeriv i (fun x ↦ b x j)) := by
    intro i j x₁ x₂ x₃
    have hz_eq : ∀ x, x + vec3 0 0 1 = vec3 (x 0) (x 1) (x 2 + 1) := fun x ↦ by
      ext k; fin_cases k <;> simp [vec3_apply]
    have hcomp : (fun x ↦ b (x + vec3 0 0 1) j) = fun x ↦ b x j := by
      ext x
      have h1 := hb_comp_per j (x 0) (x 1) (x 2)
      dsimp only at h1
      rw [hz_eq]
      simpa [vec3_eta] using h1
    have hfd := ((hb_comp j).differentiable (by simp)
      (vec3 x₁ x₂ x₃ + vec3 0 0 1)).hasFDerivAt.comp
      (vec3 x₁ x₂ x₃) ((hasFDerivAt_id (vec3 x₁ x₂ x₃)).add_const (vec3 0 0 1))
    have hfd_eq : fderiv ℝ (fun x ↦ (b (x + vec3 0 0 1)).ofLp j) (vec3 x₁ x₂ x₃) =
        fderiv ℝ (fun x ↦ (b x).ofLp j) (vec3 x₁ x₂ x₃ + vec3 0 0 1) ∘SL
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := hfd.fderiv
    calc partialDeriv i (fun x ↦ b x j) (vec3 x₁ x₂ (x₃ + 1))
        = fderiv ℝ (fun x ↦ b x j) (vec3 x₁ x₂ x₃ + vec3 0 0 1)
            (EuclideanSpace.single i 1) := by
          have : vec3 x₁ x₂ (x₃ + 1) = vec3 x₁ x₂ x₃ + vec3 0 0 1 := by
            ext k; fin_cases k <;> simp [vec3_apply]
          rw [this]; rfl
      _ = fderiv ℝ (fun x ↦ b (x + vec3 0 0 1) j) (vec3 x₁ x₂ x₃)
            (EuclideanSpace.single i 1) := by
          rw [hfd_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      _ = partialDeriv i (fun x ↦ b x j) (vec3 x₁ x₂ x₃) := by rw [hcomp]; rfl
  have hpd_mul : ∀ {f g : EuclideanSpace ℝ (Fin 3) → ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      partialDeriv i (fun y ↦ f y * g y) x =
        partialDeriv i f x * g x + f x * partialDeriv i g x := by
    intro f g hf hg i x
    have hcl : coordLine i x (x.ofLp i) = x := by
      unfold coordLine; rw [sub_self, zero_smul, add_zero]
    have hdf : HasDerivAt (fun t ↦ f (coordLine i x t)) (partialDeriv i f x) (x.ofLp i) := by
      simpa [hcl] using hasDerivAt_coordLine (hf.differentiable (by simp)) i x (x.ofLp i)
    have hdg : HasDerivAt (fun t ↦ g (coordLine i x t)) (partialDeriv i g x) (x.ofLp i) := by
      simpa [hcl] using hasDerivAt_coordLine (hg.differentiable (by simp)) i x (x.ofLp i)
    have hd_fg : HasDerivAt (fun t ↦ (fun y ↦ f y * g y) (coordLine i x t))
        (partialDeriv i (fun y ↦ f y * g y) x) (x.ofLp i) := by
      simpa [hcl] using
        hasDerivAt_coordLine ((hf.mul hg).differentiable (by simp)) i x (x.ofLp i)
    exact hd_fg.unique (by convert hdf.mul hdg using 1; rw [hcl])
  have hpd_sum3 : ∀ (F : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ),
      (∀ j, ContDiff ℝ ∞ (F j)) → ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      partialDeriv i (fun y ↦ ∑ j : Fin 3, F j y) x = ∑ j : Fin 3, partialDeriv i (F j) x := by
    intro F hF i x
    have hcl : coordLine i x (x.ofLp i) = x := by
      unfold coordLine; rw [sub_self, zero_smul, add_zero]
    simp only [Fin.sum_univ_three]
    have hd0 : HasDerivAt (fun t ↦ F 0 (coordLine i x t)) (partialDeriv i (F 0) x) (x.ofLp i) := by
      simpa [hcl] using hasDerivAt_coordLine ((hF 0).differentiable (by simp)) i x (x.ofLp i)
    have hd1 : HasDerivAt (fun t ↦ F 1 (coordLine i x t)) (partialDeriv i (F 1) x) (x.ofLp i) := by
      simpa [hcl] using hasDerivAt_coordLine ((hF 1).differentiable (by simp)) i x (x.ofLp i)
    have hd2 : HasDerivAt (fun t ↦ F 2 (coordLine i x t)) (partialDeriv i (F 2) x) (x.ofLp i) := by
      simpa [hcl] using hasDerivAt_coordLine ((hF 2).differentiable (by simp)) i x (x.ofLp i)
    have hd_s : HasDerivAt (fun t ↦ (fun y ↦ F 0 y + F 1 y + F 2 y) (coordLine i x t))
        (partialDeriv i (fun y ↦ F 0 y + F 1 y + F 2 y) x) (x.ofLp i) := by
      simpa [hcl] using hasDerivAt_coordLine
        ((((hF 0).add (hF 1)).add (hF 2)).differentiable (by simp)) i x (x.ofLp i)
    exact hd_s.unique ((hd0.add hd1).add hd2)
  let flux : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun i y ↦
    (∑ j : Fin 3, partialDeriv i (fun z ↦ u z j) y * u y j) +
    (∑ j : Fin 3, partialDeriv i (fun z ↦ b z j) y * b y j) -
    (1 / 2 : ℝ) * (‖u y‖ ^ 2 + ‖b y‖ ^ 2) * u y i -
    (p y - pR) * u y i +
    ⟪u y, b y⟫_ℝ * b y i +
    δ * cross3 (cross3 (curl3 b y) (b y)) (b y) i
  have hnorm_u_sm : ContDiff ℝ ∞ (fun y ↦ ‖u y‖ ^ 2) := by
    have heq : (fun y ↦ ‖u y‖ ^ 2) =
        fun y ↦ u y 0 * u y 0 + u y 1 * u y 1 + u y 2 * u y 2 := by
      funext y; conv_lhs => rw [← vec3_eta (u y), norm_sq_vec3]
      ring
    rw [heq]
    exact (((hu_comp 0).mul (hu_comp 0)).add ((hu_comp 1).mul (hu_comp 1))).add
      ((hu_comp 2).mul (hu_comp 2))
  have hnorm_b_sm : ContDiff ℝ ∞ (fun y ↦ ‖b y‖ ^ 2) := by
    have heq : (fun y ↦ ‖b y‖ ^ 2) =
        fun y ↦ b y 0 * b y 0 + b y 1 * b y 1 + b y 2 * b y 2 := by
      funext y; conv_lhs => rw [← vec3_eta (b y), norm_sq_vec3]
      ring
    rw [heq]
    exact (((hb_comp 0).mul (hb_comp 0)).add ((hb_comp 1).mul (hb_comp 1))).add
      ((hb_comp 2).mul (hb_comp 2))
  have hinner_ub_sm : ContDiff ℝ ∞ (fun y ↦ ⟪u y, b y⟫_ℝ) := by
    have heq : (fun y ↦ ⟪u y, b y⟫_ℝ) =
        fun y ↦ u y 0 * b y 0 + u y 1 * b y 1 + u y 2 * b y 2 := by
      funext y; conv_lhs => rw [← vec3_eta (u y), ← vec3_eta (b y), inner_vec3]
    rw [heq]
    exact (((hu_comp 0).mul (hb_comp 0)).add ((hu_comp 1).mul (hb_comp 1))).add
      ((hu_comp 2).mul (hb_comp 2))
  have hcurl_b_sm : ∀ k : Fin 3, ContDiff ℝ ∞ (fun y ↦ curl3 b y k) := fun k ↦ by
    fin_cases k
    · simpa [curl3_def, vec3_apply] using (hpd_b_sm 1 2).sub (hpd_b_sm 2 1)
    · simpa [curl3_def, vec3_apply] using (hpd_b_sm 2 0).sub (hpd_b_sm 0 2)
    · simpa [curl3_def, vec3_apply] using (hpd_b_sm 0 1).sub (hpd_b_sm 1 0)
  have hhall_sm : ∀ i : Fin 3,
      ContDiff ℝ ∞ (fun y ↦ cross3 (cross3 (curl3 b y) (b y)) (b y) i) := by
    intro i; fin_cases i
    · simpa [cross3_def, vec3_apply] using
        ((((hcurl_b_sm 2).mul (hb_comp 0)).sub ((hcurl_b_sm 0).mul (hb_comp 2))).mul
          (hb_comp 2)).sub
        ((((hcurl_b_sm 0).mul (hb_comp 1)).sub ((hcurl_b_sm 1).mul (hb_comp 0))).mul
          (hb_comp 1))
    · simpa [cross3_def, vec3_apply] using
        ((((hcurl_b_sm 0).mul (hb_comp 1)).sub ((hcurl_b_sm 1).mul (hb_comp 0))).mul
          (hb_comp 0)).sub
        ((((hcurl_b_sm 1).mul (hb_comp 2)).sub ((hcurl_b_sm 2).mul (hb_comp 1))).mul
          (hb_comp 2))
    · simpa [cross3_def, vec3_apply] using
        ((((hcurl_b_sm 1).mul (hb_comp 2)).sub ((hcurl_b_sm 2).mul (hb_comp 1))).mul
          (hb_comp 1)).sub
        ((((hcurl_b_sm 2).mul (hb_comp 0)).sub ((hcurl_b_sm 0).mul (hb_comp 2))).mul
          (hb_comp 0))
  have hflux_u_sm : ∀ i : Fin 3,
      ContDiff ℝ ∞ (fun y ↦ ∑ j : Fin 3, partialDeriv i (fun z ↦ u z j) y * u y j) := by
    intro i
    have heq : (fun y ↦ ∑ j : Fin 3, partialDeriv i (fun z ↦ u z j) y * u y j) =
        fun y ↦ partialDeriv i (fun z ↦ u z 0) y * u y 0 +
          partialDeriv i (fun z ↦ u z 1) y * u y 1 +
          partialDeriv i (fun z ↦ u z 2) y * u y 2 := by
      funext y; simp only [Fin.sum_univ_three]
    rw [heq]
    exact (((hpd_u_sm i 0).mul (hu_comp 0)).add ((hpd_u_sm i 1).mul (hu_comp 1))).add
      ((hpd_u_sm i 2).mul (hu_comp 2))
  have hflux_b_sm : ∀ i : Fin 3,
      ContDiff ℝ ∞ (fun y ↦ ∑ j : Fin 3, partialDeriv i (fun z ↦ b z j) y * b y j) := by
    intro i
    have heq : (fun y ↦ ∑ j : Fin 3, partialDeriv i (fun z ↦ b z j) y * b y j) =
        fun y ↦ partialDeriv i (fun z ↦ b z 0) y * b y 0 +
          partialDeriv i (fun z ↦ b z 1) y * b y 1 +
          partialDeriv i (fun z ↦ b z 2) y * b y 2 := by
      funext y; simp only [Fin.sum_univ_three]
    rw [heq]
    exact (((hpd_b_sm i 0).mul (hb_comp 0)).add ((hpd_b_sm i 1).mul (hb_comp 1))).add
      ((hpd_b_sm i 2).mul (hb_comp 2))
  have hflux_sm : ∀ i : Fin 3, ContDiff ℝ ∞ (flux i) := fun i ↦ by
    dsimp [flux]
    exact (((((hflux_u_sm i).add (hflux_b_sm i)).sub
      ((contDiff_const.mul (hnorm_u_sm.add hnorm_b_sm)).mul (hu_comp i))).sub
      ((hp.sub contDiff_const).mul (hu_comp i))).add
      (hinner_ub_sm.mul (hb_comp i))).add
      (contDiff_const.mul (hhall_sm i))
  have hflux_per : ∀ i : Fin 3, IsPeriodicInZ (flux i) := fun i x₁ x₂ x₃ ↦ by
    dsimp [flux]
    have hu_z : u (vec3 x₁ x₂ (x₃ + 1)) = u (vec3 x₁ x₂ x₃) := hu_per x₁ x₂ x₃
    have hb_z : b (vec3 x₁ x₂ (x₃ + 1)) = b (vec3 x₁ x₂ x₃) := hb_per x₁ x₂ x₃
    have hp_z : p (vec3 x₁ x₂ (x₃ + 1)) = p (vec3 x₁ x₂ x₃) := hp_per x₁ x₂ x₃
    have hcurl_z : curl3 b (vec3 x₁ x₂ (x₃ + 1)) = curl3 b (vec3 x₁ x₂ x₃) := by
      ext k; fin_cases k <;>
        simp only [curl3_def, vec3_apply, hpd_b_per _ _ x₁ x₂ x₃]
    simp only [hpd_u_per _ _ x₁ x₂ x₃, hpd_b_per _ _ x₁ x₂ x₃, hu_z, hb_z, hp_z, hcurl_z]
  have hpde_pt : ∀ x,
      gradNormSq3 u x + gradNormSq3 b x = ∑ i : Fin 3, partialDeriv i (flux i) x := by
    intro x
    have h1 := congrArg (fun v ↦ ⟪v, u x⟫_ℝ) (hmom x)
    have h2 := congrArg (fun v ↦ ⟪v, b x⟫_ℝ) (hmag x)
    have hdiv_u := (hdiv x).1
    have hdiv_b := (hdiv x).2
    simp only [inner_zero_left] at h1
    have hexp (i : Fin 3) : partialDeriv i (flux i) x =
        (∑ j : Fin 3, (partialDeriv i (partialDeriv i (fun z ↦ u z j)) x * u x j +
          partialDeriv i (fun z ↦ u z j) x ^ 2)) +
        (∑ j : Fin 3, (partialDeriv i (partialDeriv i (fun z ↦ b z j)) x * b x j +
          partialDeriv i (fun z ↦ b z j) x ^ 2)) -
        ((∑ j : Fin 3, (u x j * partialDeriv i (fun z ↦ u z j) x +
          b x j * partialDeriv i (fun z ↦ b z j) x)) * u x i +
          (1 / 2 : ℝ) * (‖u x‖ ^ 2 + ‖b x‖ ^ 2) * partialDeriv i (fun z ↦ u z i) x) -
        (partialDeriv i p x * u x i + (p x - pR) * partialDeriv i (fun z ↦ u z i) x) +
        ((∑ j : Fin 3, (partialDeriv i (fun z ↦ u z j) x * b x j +
          u x j * partialDeriv i (fun z ↦ b z j) x)) * b x i +
          ⟪u x, b x⟫_ℝ * partialDeriv i (fun z ↦ b z i) x) +
        δ * partialDeriv i (fun y ↦ cross3 (cross3 (curl3 b y) (b y)) (b y) i) x := by
      have hf1 := hflux_u_sm i
      have hf2 := hflux_b_sm i
      have hf3 :=
        (contDiff_const (c := (1 / 2 : ℝ)).mul (hnorm_u_sm.add hnorm_b_sm)).mul (hu_comp i)
      have hf4 := (hp.sub (contDiff_const (c := pR))).mul (hu_comp i)
      have hf5 := hinner_ub_sm.mul (hb_comp i)
      have hf6 := contDiff_const (c := δ).mul (hhall_sm i)
      have hlin_sub : ∀ {A B : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ ∞ A → ContDiff ℝ ∞ B →
          partialDeriv i (fun y ↦ A y - B y) x = partialDeriv i A x - partialDeriv i B x := by
        intro A B hA hB
        have hcl : coordLine i x (x.ofLp i) = x := by
          unfold coordLine; rw [sub_self, zero_smul, add_zero]
        have hdA : HasDerivAt (fun t ↦ A (coordLine i x t)) (partialDeriv i A x) (x.ofLp i) := by
          simpa [hcl] using hasDerivAt_coordLine (hA.differentiable (by simp)) i x (x.ofLp i)
        have hdB : HasDerivAt (fun t ↦ B (coordLine i x t)) (partialDeriv i B x) (x.ofLp i) := by
          simpa [hcl] using hasDerivAt_coordLine (hB.differentiable (by simp)) i x (x.ofLp i)
        have hdAB : HasDerivAt (fun t ↦ (fun y ↦ A y - B y) (coordLine i x t))
            (partialDeriv i (fun y ↦ A y - B y) x) (x.ofLp i) := by
          simpa [hcl] using
            hasDerivAt_coordLine ((hA.sub hB).differentiable (by simp)) i x (x.ofLp i)
        exact hdAB.unique (hdA.sub hdB)
      have hlin_add : ∀ {A B : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ ∞ A → ContDiff ℝ ∞ B →
          partialDeriv i (fun y ↦ A y + B y) x = partialDeriv i A x + partialDeriv i B x := by
        intro A B hA hB
        have hcl : coordLine i x (x.ofLp i) = x := by
          unfold coordLine; rw [sub_self, zero_smul, add_zero]
        have hdA : HasDerivAt (fun t ↦ A (coordLine i x t)) (partialDeriv i A x) (x.ofLp i) := by
          simpa [hcl] using hasDerivAt_coordLine (hA.differentiable (by simp)) i x (x.ofLp i)
        have hdB : HasDerivAt (fun t ↦ B (coordLine i x t)) (partialDeriv i B x) (x.ofLp i) := by
          simpa [hcl] using hasDerivAt_coordLine (hB.differentiable (by simp)) i x (x.ofLp i)
        have hdAB : HasDerivAt (fun t ↦ (fun y ↦ A y + B y) (coordLine i x t))
            (partialDeriv i (fun y ↦ A y + B y) x) (x.ofLp i) := by
          simpa [hcl] using
            hasDerivAt_coordLine ((hA.add hB).differentiable (by simp)) i x (x.ofLp i)
        exact hdAB.unique (hdA.add hdB)
      change partialDeriv i (fun y ↦
        ((∑ j : Fin 3, partialDeriv i (fun z ↦ u z j) y * u y j) +
         (∑ j : Fin 3, partialDeriv i (fun z ↦ b z j) y * b y j) -
         (1 / 2 : ℝ) * (‖u y‖ ^ 2 + ‖b y‖ ^ 2) * u y i -
         (p y - pR) * u y i +
         ⟪u y, b y⟫_ℝ * b y i) +
        δ * cross3 (cross3 (curl3 b y) (b y)) (b y) i) x = _
      rw [hlin_add (((hf1.add hf2).sub hf3 |>.sub hf4).add hf5) hf6,
        hlin_add (((hf1.add hf2).sub hf3).sub hf4) hf5,
        hlin_sub ((hf1.add hf2).sub hf3) hf4,
        hlin_sub (hf1.add hf2) hf3,
        hlin_add hf1 hf2]
      have ht1 : partialDeriv i
          (fun y ↦ ∑ j : Fin 3, partialDeriv i (fun z ↦ u z j) y * u y j) x =
          ∑ j : Fin 3, (partialDeriv i (partialDeriv i (fun z ↦ u z j)) x * u x j +
            partialDeriv i (fun z ↦ u z j) x ^ 2) := by
        rw [hpd_sum3 _ (fun j ↦ (hpd_u_sm i j).mul (hu_comp j)) i x]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hpd_mul (hpd_u_sm i j) (hu_comp j) i x]; ring
      have ht2 : partialDeriv i
          (fun y ↦ ∑ j : Fin 3, partialDeriv i (fun z ↦ b z j) y * b y j) x =
          ∑ j : Fin 3, (partialDeriv i (partialDeriv i (fun z ↦ b z j)) x * b x j +
            partialDeriv i (fun z ↦ b z j) x ^ 2) := by
        rw [hpd_sum3 _ (fun j ↦ (hpd_b_sm i j).mul (hb_comp j)) i x]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hpd_mul (hpd_b_sm i j) (hb_comp j) i x]; ring
      have ht3 : partialDeriv i
          (fun y ↦ (1 / 2 : ℝ) * (‖u y‖ ^ 2 + ‖b y‖ ^ 2) * u y i) x =
          (∑ j : Fin 3, (u x j * partialDeriv i (fun z ↦ u z j) x +
            b x j * partialDeriv i (fun z ↦ b z j) x)) * u x i +
          (1 / 2 : ℝ) * (‖u x‖ ^ 2 + ‖b x‖ ^ 2) * partialDeriv i (fun z ↦ u z i) x := by
        rw [hpd_mul (contDiff_const.mul (hnorm_u_sm.add hnorm_b_sm)) (hu_comp i) i x]
        congr 1
        have heq : (fun y ↦ (1 / 2 : ℝ) * (‖u y‖ ^ 2 + ‖b y‖ ^ 2)) =
            fun y ↦ ∑ j : Fin 3, (1 / 2 : ℝ) * (u y j * u y j + b y j * b y j) := by
          funext y; conv_lhs => rw [← vec3_eta (u y), ← vec3_eta (b y), norm_sq_vec3, norm_sq_vec3]
          simp only [Fin.sum_univ_three]; ring
        rw [heq, hpd_sum3 _ (fun j ↦ contDiff_const.mul
          (((hu_comp j).mul (hu_comp j)).add ((hb_comp j).mul (hb_comp j)))) i x]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h12 : partialDeriv i (fun y ↦ (1 / 2 : ℝ) * (u y j * u y j + b y j * b y j)) x =
            u x j * partialDeriv i (fun z ↦ u z j) x +
              b x j * partialDeriv i (fun z ↦ b z j) x := by
          rw [hpd_mul contDiff_const
              (((hu_comp j).mul (hu_comp j)).add ((hb_comp j).mul (hb_comp j))) i x,
            hlin_add ((hu_comp j).mul (hu_comp j)) ((hb_comp j).mul (hb_comp j)),
            hpd_mul (hu_comp j) (hu_comp j) i x,
            hpd_mul (hb_comp j) (hb_comp j) i x]
          have h0 : partialDeriv i (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ)) x = 0 := by
            simp [partialDeriv_def]
          rw [h0]
          ring
        rw [h12]
      have ht4 : partialDeriv i (fun y ↦ (p y - pR) * u y i) x =
          partialDeriv i p x * u x i + (p x - pR) * partialDeriv i (fun z ↦ u z i) x := by
        rw [hpd_mul (hp.sub contDiff_const) (hu_comp i) i x,
          hlin_sub hp contDiff_const]
        simp [partialDeriv_def]
      have ht5 : partialDeriv i (fun y ↦ ⟪u y, b y⟫_ℝ * b y i) x =
          (∑ j : Fin 3, (partialDeriv i (fun z ↦ u z j) x * b x j +
            u x j * partialDeriv i (fun z ↦ b z j) x)) * b x i +
          ⟪u x, b x⟫_ℝ * partialDeriv i (fun z ↦ b z i) x := by
        rw [hpd_mul hinner_ub_sm (hb_comp i) i x]
        congr 1
        have heq : (fun y ↦ ⟪u y, b y⟫_ℝ) = fun y ↦ ∑ j : Fin 3, u y j * b y j := by
          funext y
          rw [Fin.sum_univ_three]
          conv_lhs => rw [← vec3_eta (u y), ← vec3_eta (b y), inner_vec3]
        rw [heq, hpd_sum3 _ (fun j ↦ (hu_comp j).mul (hb_comp j)) i x]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hpd_mul (hu_comp j) (hb_comp j) i x]
      have ht6 : partialDeriv i
          (fun y ↦ δ * cross3 (cross3 (curl3 b y) (b y)) (b y) i) x =
          δ * partialDeriv i (fun y ↦ cross3 (cross3 (curl3 b y) (b y)) (b y) i) x := by
        rw [hpd_mul contDiff_const (hhall_sm i) i x]
        simp [partialDeriv_def]
      rw [ht1, ht2, ht3, ht4, ht5, ht6]
    have hhall_div : (∑ i : Fin 3,
        partialDeriv i (fun y ↦ cross3 (cross3 (curl3 b y) (b y)) (b y) i) x) =
        ⟪curl3 (fun y ↦ cross3 (curl3 b y) (b y)) x, b x⟫_ℝ := by
      let W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
        fun y ↦ cross3 (curl3 b y) (b y)
      have hW_sm : ∀ k : Fin 3, ContDiff ℝ ∞ (fun y ↦ W y k) := fun k ↦ by
        fin_cases k
        · simpa [W, cross3_def, vec3_apply] using
            ((hcurl_b_sm 1).mul (hb_comp 2)).sub ((hcurl_b_sm 2).mul (hb_comp 1))
        · simpa [W, cross3_def, vec3_apply] using
            ((hcurl_b_sm 2).mul (hb_comp 0)).sub ((hcurl_b_sm 0).mul (hb_comp 2))
        · simpa [W, cross3_def, vec3_apply] using
            ((hcurl_b_sm 0).mul (hb_comp 1)).sub ((hcurl_b_sm 1).mul (hb_comp 0))
      have h0 := hpd_mul (hW_sm 1) (hb_comp 2) 0 x
      have h0' := hpd_mul (hW_sm 2) (hb_comp 1) 0 x
      have h1' := hpd_mul (hW_sm 2) (hb_comp 0) 1 x
      have h1'' := hpd_mul (hW_sm 0) (hb_comp 2) 1 x
      have h2' := hpd_mul (hW_sm 0) (hb_comp 1) 2 x
      have h2'' := hpd_mul (hW_sm 1) (hb_comp 0) 2 x
      have hd0 : partialDeriv 0 (fun y ↦ cross3 (W y) (b y) 0) x =
          partialDeriv 0 (fun y ↦ W y 1 * b y 2 - W y 2 * b y 1) x := rfl
      have hd1 : partialDeriv 1 (fun y ↦ cross3 (W y) (b y) 1) x =
          partialDeriv 1 (fun y ↦ W y 2 * b y 0 - W y 0 * b y 2) x := rfl
      have hd2 : partialDeriv 2 (fun y ↦ cross3 (W y) (b y) 2) x =
          partialDeriv 2 (fun y ↦ W y 0 * b y 1 - W y 1 * b y 0) x := rfl
      have hsub_pd : ∀ {A B : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ ∞ A → ContDiff ℝ ∞ B →
          ∀ k : Fin 3,
          partialDeriv k (fun y ↦ A y - B y) x = partialDeriv k A x - partialDeriv k B x := by
        intro A B hA hB k
        have hcl : coordLine k x (x.ofLp k) = x := by
          unfold coordLine; rw [sub_self, zero_smul, add_zero]
        have hdA : HasDerivAt (fun t ↦ A (coordLine k x t)) (partialDeriv k A x) (x.ofLp k) := by
          simpa [hcl] using hasDerivAt_coordLine (hA.differentiable (by simp)) k x (x.ofLp k)
        have hdB : HasDerivAt (fun t ↦ B (coordLine k x t)) (partialDeriv k B x) (x.ofLp k) := by
          simpa [hcl] using hasDerivAt_coordLine (hB.differentiable (by simp)) k x (x.ofLp k)
        have hdAB : HasDerivAt (fun t ↦ (fun y ↦ A y - B y) (coordLine k x t))
            (partialDeriv k (fun y ↦ A y - B y) x) (x.ofLp k) := by
          simpa [hcl] using
            hasDerivAt_coordLine ((hA.sub hB).differentiable (by simp)) k x (x.ofLp k)
        exact hdAB.unique (hdA.sub hdB)
      rw [Fin.sum_univ_three, hd0, hd1, hd2,
        hsub_pd ((hW_sm 1).mul (hb_comp 2)) ((hW_sm 2).mul (hb_comp 1)) 0,
        hsub_pd ((hW_sm 2).mul (hb_comp 0)) ((hW_sm 0).mul (hb_comp 2)) 1,
        hsub_pd ((hW_sm 0).mul (hb_comp 1)) ((hW_sm 1).mul (hb_comp 0)) 2,
        h0, h0', h1', h1'', h2', h2'',
        ← vec3_eta (curl3 W x), ← vec3_eta (b x), inner_vec3]
      simp only [W, curl3_def, cross3_def, vec3_zero, vec3_one, vec3_two]
      ring
    rw [Fin.sum_univ_three, hexp 0, hexp 1, hexp 2]
    rw [← vec3_eta (convective3 u u x + gradient3 p x - convective3 b b x - vecLaplacian3 u x),
      ← vec3_eta (u x), inner_vec3] at h1
    rw [← vec3_eta (convective3 u b x - convective3 b u x - vecLaplacian3 b x),
      ← vec3_eta (δ • curl3 (fun y ↦ cross3 (curl3 b y) (b y)) x),
      ← vec3_eta (b x), inner_vec3, inner_vec3] at h2
    have hh3 := hhall_div
    rw [Fin.sum_univ_three, ← vec3_eta (curl3 (fun y ↦ cross3 (curl3 b y) (b y)) x),
      ← vec3_eta (b x), inner_vec3] at hh3
    simp only [convective3_def, gradient3_def, vecLaplacian3_def, laplacian3_def,
      gradNormSq3_def, divergence3_def,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      vecPartialDeriv_coord (hu.differentiable (by simp) x),
      vecPartialDeriv_coord (hb.differentiable (by simp) x),
      vec3_zero, vec3_one, vec3_two, Fin.sum_univ_three] at h1 h2 hdiv_u hdiv_b hh3 ⊢
    linear_combination h1 + h2 - δ * hh3 + (1 / 2 : ℝ) * (‖u x‖ ^ 2 + ‖b x‖ ^ 2) * hdiv_u +
      (p x - pR) * hdiv_u - ⟪u x, b x⟫_ℝ * hdiv_b
  have hgn_cont : Continuous (fun x ↦ gradNormSq3 u x + gradNormSq3 b x) := by
    have ht : ∀ (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        ContDiff ℝ ∞ v → Continuous (gradNormSq3 v) := fun v hv ↦ by
      have hvp : ∀ i j : Fin 3, Continuous (fun x ↦ vecPartialDeriv i v x j) := fun i j ↦
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
          (((hv.continuous_fderiv (by simp)).clm_apply continuous_const))
      have hc : Continuous
          (((fun x ↦ vecPartialDeriv 0 v x 0) ^ 2 + (fun x ↦ vecPartialDeriv 0 v x 1) ^ 2 +
              (fun x ↦ vecPartialDeriv 0 v x 2) ^ 2) +
            (((fun x ↦ vecPartialDeriv 1 v x 0) ^ 2 + (fun x ↦ vecPartialDeriv 1 v x 1) ^ 2 +
                (fun x ↦ vecPartialDeriv 1 v x 2) ^ 2) +
              ((fun x ↦ vecPartialDeriv 2 v x 0) ^ 2 + (fun x ↦ vecPartialDeriv 2 v x 1) ^ 2 +
                (fun x ↦ vecPartialDeriv 2 v x 2) ^ 2))) :=
        ((((hvp 0 0).pow 2).add ((hvp 0 1).pow 2)).add ((hvp 0 2).pow 2)).add
          (((((hvp 1 0).pow 2).add ((hvp 1 1).pow 2)).add ((hvp 1 2).pow 2)).add
            ((((hvp 2 0).pow 2).add ((hvp 2 1).pow 2)).add ((hvp 2 2).pow 2)))
      have heq : gradNormSq3 v =
          (((fun x ↦ vecPartialDeriv 0 v x 0) ^ 2 + (fun x ↦ vecPartialDeriv 0 v x 1) ^ 2 +
              (fun x ↦ vecPartialDeriv 0 v x 2) ^ 2) +
            (((fun x ↦ vecPartialDeriv 1 v x 0) ^ 2 + (fun x ↦ vecPartialDeriv 1 v x 1) ^ 2 +
                (fun x ↦ vecPartialDeriv 1 v x 2) ^ 2) +
              ((fun x ↦ vecPartialDeriv 2 v x 0) ^ 2 + (fun x ↦ vecPartialDeriv 2 v x 1) ^ 2 +
                (fun x ↦ vecPartialDeriv 2 v x 2) ^ 2))) := by
        funext x; simp only [gradNormSq3_def, Pi.add_apply, Pi.pow_apply, Fin.sum_univ_three]; ring
      rwa [heq]
    exact (ht u hu).add (ht b hb)
  have hY_eq : weightedDirichletEnergy u b R =
      ∫ q in box, (gradNormSq3 u (vec3 q.2.2 q.2.1 q.1) + gradNormSq3 b (vec3 q.2.2 q.2.1 q.1)) *
        cutoff3D R (vec3 q.2.2 q.2.1 q.1) := by
    rw [weightedDirichletEnergy_def]
    exact (integral_box_support_eq_slabDisk hR hgn_cont).symm
  rw [hY_eq]
  have hint_flux_i : ∀ i : Fin 3, IntegrableOn (fun q : ℝ × ℝ × ℝ ↦
      partialDeriv i (flux i) (vec3 q.2.2 q.2.1 q.1) *
        cutoff3D R (vec3 q.2.2 q.2.1 q.1)) box := by
    intro i
    have hr2_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦
        (vec3 q.2.2 q.2.1 q.1) 0 ^ 2 + (vec3 q.2.2 q.2.1 q.1) 1 ^ 2) := by
      have heq : (fun q : ℝ × ℝ × ℝ ↦
          (vec3 q.2.2 q.2.1 q.1) 0 ^ 2 + (vec3 q.2.2 q.2.1 q.1) 1 ^ 2) =
          fun q ↦ q.2.2 ^ 2 + q.2.1 ^ 2 := by ext q; simp
      rw [heq]; fun_prop
    exact ((((hflux_sm i).continuous_fderiv (by simp)).clm_apply continuous_const).comp
      continuous_vec3_triple |>.mul
      ((continuous_radialCutoff R).comp hr2_cont.sqrt)).continuousOn.integrableOn_compact
      hbox_comp
  have hsum_box : (∫ q in box,
      (gradNormSq3 u (vec3 q.2.2 q.2.1 q.1) + gradNormSq3 b (vec3 q.2.2 q.2.1 q.1)) *
        cutoff3D R (vec3 q.2.2 q.2.1 q.1)) =
      ∑ i : Fin 3, -(∫ x in slabAnnulus R, flux i x * gradRadialCutoffAt x i) := by
    let f0 : ℝ × ℝ × ℝ → ℝ := fun q ↦
      partialDeriv 0 (flux 0) (vec3 q.2.2 q.2.1 q.1) * cutoff3D R (vec3 q.2.2 q.2.1 q.1)
    let f1 : ℝ × ℝ × ℝ → ℝ := fun q ↦
      partialDeriv 1 (flux 1) (vec3 q.2.2 q.2.1 q.1) * cutoff3D R (vec3 q.2.2 q.2.1 q.1)
    let f2 : ℝ × ℝ × ℝ → ℝ := fun q ↦
      partialDeriv 2 (flux 2) (vec3 q.2.2 q.2.1 q.1) * cutoff3D R (vec3 q.2.2 q.2.1 q.1)
    have hint_f01 : IntegrableOn (f0 + f1) box := (hint_flux_i 0).add (hint_flux_i 1)
    have heq_fn : (fun q : ℝ × ℝ × ℝ ↦
        (gradNormSq3 u (vec3 q.2.2 q.2.1 q.1) + gradNormSq3 b (vec3 q.2.2 q.2.1 q.1)) *
          cutoff3D R (vec3 q.2.2 q.2.1 q.1)) =
        fun q ↦ (f0 + f1) q + f2 q := by
      funext q; simp only [Pi.add_apply, f0, f1, f2]; rw [hpde_pt, Fin.sum_univ_three]; ring
    rw [heq_fn, integral_add hint_f01 (hint_flux_i 2)]
    dsimp only [f0, f1, f2, Pi.add_apply]
    rw [integral_add (hint_flux_i 0) (hint_flux_i 1), Fin.sum_univ_three]
    rw [hibp (hflux_sm 0) (hflux_per 0) 0, hibp (hflux_sm 1) (hflux_per 1) 1,
      hibp (hflux_sm 2) (hflux_per 2) 2,
      integral_box_weakGrad_eq_slabAnnulus hR (hflux_sm 0).continuous 0,
      integral_box_weakGrad_eq_slabAnnulus hR (hflux_sm 1).continuous 1,
      integral_box_weakGrad_eq_slabAnnulus hR (hflux_sm 2).continuous 2]
  rw [hsum_box]
  have hann_closed : IsClosed (slabAnnulus R) := by
    have heq : slabAnnulus R = {x : EuclideanSpace ℝ (Fin 3) | (R - 1) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2} ∩
        ({x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2} ∩
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ⁻¹' Icc (0 : ℝ) 1) := by
      ext x; simp [slabAnnulus_def]
    rw [heq]
    exact (isClosed_le continuous_const
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ 2 + x 1 ^ 2)).inter
      ((isClosed_le (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ 2 + x 1 ^ 2)
        continuous_const).inter
        (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
  have hann_comp : IsCompact (slabAnnulus R) := by
    refine (hbox_comp.image continuous_vec3_triple).of_isClosed_subset hann_closed ?_
    intro x hx
    refine ⟨(x 2, x 1, x 0), ⟨hx.2.2, ?_, ?_⟩, vec3_eta x⟩
    · refine ⟨?_, ?_⟩ <;> dsimp [R1] <;> nlinarith [hx.2.1, sq_nonneg (x 0), sq_nonneg (x 1)]
    · refine ⟨?_, ?_⟩ <;> dsimp [R1] <;> nlinarith [hx.2.1, sq_nonneg (x 0), sq_nonneg (x 1)]
  have h_ann_rew : (∑ i : Fin 3, -(∫ x in slabAnnulus R, flux i x * gradRadialCutoffAt x i)) =
      ∫ x in slabAnnulus R,
        (⟪radialDerivVecAt u x, u x⟫_ℝ +
         (-(1 / 2 : ℝ) * ((‖u x‖ ^ 2 + ‖b x‖ ^ 2) * radialCompAt u x)) +
         (-(p x - pR) * radialCompAt u x) +
         ⟪u x, b x⟫_ℝ * radialCompAt b x +
         ⟪radialDerivVecAt b x, b x⟫_ℝ +
         δ * ⟪cross3 (curl3 b x) (b x), cross3 (gradRadialCutoffAt x) (b x)⟫_ℝ) := by
    have hcont_ann : ∀ i : Fin 3,
        ContinuousOn (fun x ↦ -(flux i x * gradRadialCutoffAt x i)) (slabAnnulus R) := by
      intro i
      refine ((hflux_sm i).continuous.continuousOn.mul ?_).neg
      fin_cases i <;>
        simp only [gradRadialCutoffAt_def, vec3_apply, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact (continuous_neg.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).continuousOn.div
          (by fun_prop) fun x hx ↦ by
            have : 0 < x 0 ^ 2 + x 1 ^ 2 := by nlinarith [hx.1]
            exact (Real.sqrt_pos.mpr this).ne'
      · exact (continuous_neg.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).continuousOn.div
          (by fun_prop) fun x hx ↦ by
            have : 0 < x 0 ^ 2 + x 1 ^ 2 := by nlinarith [hx.1]
            exact (Real.sqrt_pos.mpr this).ne'
      · exact continuousOn_const
    have hint_ann : ∀ i : Fin 3,
        IntegrableOn (fun x ↦ -(flux i x * gradRadialCutoffAt x i)) (slabAnnulus R) := fun i ↦
      (hcont_ann i).integrableOn_compact hann_comp
    have hneg_sum : (∑ i : Fin 3, -(∫ x in slabAnnulus R, flux i x * gradRadialCutoffAt x i)) =
        ∫ x in slabAnnulus R, -(∑ i : Fin 3, flux i x * gradRadialCutoffAt x i) := by
      let g0 : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ -(flux 0 x * gradRadialCutoffAt x 0)
      let g1 : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ -(flux 1 x * gradRadialCutoffAt x 1)
      let g2 : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ -(flux 2 x * gradRadialCutoffAt x 2)
      have hint_g01 : IntegrableOn (g0 + g1) (slabAnnulus R) := (hint_ann 0).add (hint_ann 1)
      have hrew : (fun x ↦ -(∑ i : Fin 3, flux i x * gradRadialCutoffAt x i)) =
          fun x ↦ (g0 + g1) x + g2 x := by
        funext x; simp only [Pi.add_apply, g0, g1, g2, Fin.sum_univ_three]; ring
      rw [hrew, integral_add hint_g01 (hint_ann 2)]
      dsimp [g0, g1, g2]
      rw [integral_add (hint_ann 0) (hint_ann 1), Fin.sum_univ_three]
      simp only [integral_neg]
    rw [hneg_sum]
    refine setIntegral_congr_fun hann_comp.measurableSet fun x _ ↦ ?_
    rw [Fin.sum_univ_three]
    dsimp [flux]
    have hu0 : vecPartialDeriv 0 u x =
        vec3 (partialDeriv 0 (fun z ↦ u z 0) x) (partialDeriv 0 (fun z ↦ u z 1) x)
          (partialDeriv 0 (fun z ↦ u z 2) x) := by
      ext j; fin_cases j <;>
        simp [vecPartialDeriv_coord (hu.differentiable (by simp) x) 0, vec3_apply]
    have hu1 : vecPartialDeriv 1 u x =
        vec3 (partialDeriv 1 (fun z ↦ u z 0) x) (partialDeriv 1 (fun z ↦ u z 1) x)
          (partialDeriv 1 (fun z ↦ u z 2) x) := by
      ext j; fin_cases j <;>
        simp [vecPartialDeriv_coord (hu.differentiable (by simp) x) 1, vec3_apply]
    have hb0 : vecPartialDeriv 0 b x =
        vec3 (partialDeriv 0 (fun z ↦ b z 0) x) (partialDeriv 0 (fun z ↦ b z 1) x)
          (partialDeriv 0 (fun z ↦ b z 2) x) := by
      ext j; fin_cases j <;>
        simp [vecPartialDeriv_coord (hb.differentiable (by simp) x) 0, vec3_apply]
    have hb1 : vecPartialDeriv 1 b x =
        vec3 (partialDeriv 1 (fun z ↦ b z 0) x) (partialDeriv 1 (fun z ↦ b z 1) x)
          (partialDeriv 1 (fun z ↦ b z 2) x) := by
      ext j; fin_cases j <;>
        simp [vecPartialDeriv_coord (hb.differentiable (by simp) x) 1, vec3_apply]
    simp only [radialDerivVecAt_def, radialCompAt_def, gradRadialCutoffAt_def, hu0, hu1, hb0, hb1]
    rw [← vec3_eta (u x), ← vec3_eta (b x), ← vec3_eta (curl3 b x)]
    simp only [smul_vec3, vec3_add, inner_vec3, cross3_def, norm_sq_vec3,
      vec3_zero, vec3_one, vec3_two, Fin.sum_univ_three]
    ring
  rw [h_ann_rew]
  exact energyFlux_sum_eq_integral hu hb hp pR R hR

end CutoffEnergyIdentity

end Papers.arxiv_2212_05809
