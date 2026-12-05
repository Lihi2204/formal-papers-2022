module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Kitamura, "Semilinear wave
   equations of derivative type with characteristic weights in one space dimension",
   arXiv:2211.12295 (v2), https://arxiv.org/abs/2211.12295v2. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12295.SolutionEquiv

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Finite Speed of Propagation for Classical Solutions (`arXiv:2211.12295`, eq. `(2.2)`)

This module proves finite speed of propagation (`\label{support_sol}`, eq. `(2.2)` in
`arXiv:2211.12295`) directly from the classical wave equation `IsClassicalWaveSol` and the
initial-data support hypothesis `tsupport f, tsupport g ⊆ [-R, R]` via a local $L^2$ energy
estimate on backward characteristic cones, and deduces the unconditional classical-to-integral
equivalence `integralDerivSol_of_classicalSolution'`.

## Main declarations

* `Papers.arxiv_2211_12295.classicalSolution_support`: any `C²` classical solution
  `IsClassicalWaveSol p a b eps T f g u` (`1 < p`, `0 < T`) with initial data supported in
  `[-R, R]` vanishes outside the forward light-cone `|x| ≤ t + R`.
* `Papers.arxiv_2211_12295.classicalSolution_tsupport_subset`: topological support formulation
  of eq. `(2.2)`.
* `Papers.arxiv_2211_12295.integralDerivSol_of_classicalSolution'`: derives
  `IsIntegralDerivSol` from `IsClassicalWaveSol` and initial-data support alone.

## Source correspondence

* Shunsuke Kitamura, "Semilinear wave equations of derivative type with characteristic weights
  in one space dimension", `arXiv:2211.12295v2`, Section 2, eq. `(2.2)`
  and Proposition 2.1.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_12295

open Filter Function MeasureTheory Set Topology intervalIntegral
open scoped ContDiff

/-! ### 1. Backward light-cone energy dissipation and finite propagation speed -/

section ClassicalFiniteSpeed

private def partialX (T : ℝ) (F : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  fderivWithin ℝ (Function.uncurry F) (Set.univ ×ˢ Set.Icc 0 T) (x, t) (1, 0)

private def partialT (T : ℝ) (F : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  fderivWithin ℝ (Function.uncurry F) (Set.univ ×ˢ Set.Icc 0 T) (x, t) (0, 1)

private lemma fderivWithin_prod_univ_Icc_partials {T : ℝ} (hT : 0 < T)
    {F : ℝ → ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (Set.univ ×ˢ Set.Icc 0 T)) :
    ContinuousOn (Function.uncurry (partialX T F)) (Set.univ ×ˢ Set.Icc 0 T) ∧
      ContinuousOn (Function.uncurry (partialT T F)) (Set.univ ×ˢ Set.Icc 0 T) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun y ↦ F y t) (partialX T F x t) x) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun r ↦ F x r) (partialT T F x t) (Set.Icc 0 T) t) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, deriv (fun y ↦ F y t) x = partialX T F x t) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        derivWithin (fun r ↦ F x r) (Set.Icc 0 T) t = partialT T F x t) := by
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc 0 T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hF_diff : DifferentiableOn ℝ (Function.uncurry F) S := hF.differentiableOn one_ne_zero
  have hDF_cont : ContinuousOn (fderivWithin ℝ (Function.uncurry F) S) S :=
    hF.continuousOn_fderivWithin hS le_rfl
  have hdx : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun y ↦ F y t) (partialX T F x t) x := by
    intro x t ht
    have hline : HasFDerivWithinAt (fun y : ℝ ↦ (y, t))
        ((ContinuousLinearMap.id ℝ ℝ).prod 0) Set.univ x :=
      HasFDerivWithinAt.prodMk (hasFDerivWithinAt_id x Set.univ)
        (hasFDerivWithinAt_const t x Set.univ)
    have hcomp := HasFDerivWithinAt.comp x
      (hF_diff (x, t) ⟨Set.mem_univ x, ht⟩).hasFDerivWithinAt hline
      (fun y _ ↦ show (y, t) ∈ S from ⟨Set.mem_univ y, ht⟩)
    simpa [partialX, S, Function.comp_def] using hcomp.hasDerivWithinAt
  have hdt : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ F x r) (partialT T F x t) (Set.Icc 0 T) t := by
    intro x t ht
    have hline : HasFDerivWithinAt (fun r : ℝ ↦ (x, r))
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) (Set.Icc 0 T) t :=
      HasFDerivWithinAt.prodMk (hasFDerivWithinAt_const x t (Set.Icc 0 T))
        (hasFDerivWithinAt_id t (Set.Icc 0 T))
    have hcomp := HasFDerivWithinAt.comp t
      (hF_diff (x, t) ⟨Set.mem_univ x, ht⟩).hasFDerivWithinAt hline
      (fun r hr ↦ show (x, r) ∈ S from ⟨Set.mem_univ x, hr⟩)
    simpa [partialT, S, Function.comp_def] using hcomp.hasDerivWithinAt
  refine ⟨?_, ?_, hdx, hdt, ?_, ?_⟩
  · exact hDF_cont.clm_apply (continuousOn_const (c := ((1, 0) : ℝ × ℝ)))
  · exact hDF_cont.clm_apply (continuousOn_const (c := ((0, 1) : ℝ × ℝ)))
  · exact fun x t ht ↦ (hdx x t ht).deriv
  · exact fun x t ht ↦ (hdt x t ht).derivWithin (uniqueDiffOn_Icc hT t ht)

private lemma classicalSolution_cone_vanishing {p a b eps R T : ℝ}
    (hp : 1 < p) (hT : 0 < T)
    {f g : ℝ → ℝ} (hf_supp : tsupport f ⊆ Set.Icc (-R) R)
    (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    {u : ℝ → ℝ → ℝ} (hu : IsClassicalWaveSol p a b eps T f g u)
    {x₀ t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (hx₀ : t₀ + R < |x₀|) :
    u x₀ t₀ = 0 := by
  have hf_zero : ∀ y : ℝ, R < |y| → f y = 0 := by
    intro y hy
    have hnot : y ∉ tsupport f := fun hm ↦ by
      have hIcc := hf_supp hm
      linarith [abs_le.mpr hIcc]
    exact Function.notMem_support.mp fun hs ↦ hnot (subset_tsupport f hs)
  have hg_zero : ∀ y : ℝ, R < |y| → g y = 0 := by
    intro y hy
    have hnot : y ∉ tsupport g := fun hm ↦ by
      have hIcc := hg_supp hm
      linarith [abs_le.mpr hIcc]
    exact Function.notMem_support.mp fun hs ↦ hnot (subset_tsupport g hs)
  rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
  · rw [(hu.2.2 x₀).1, hf_zero x₀ (by linarith), mul_zero]
  · let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc 0 T
    have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
    have hU1 : ContDiffOn ℝ 1 (Function.uncurry u) S := hu.1.of_le one_le_two
    have hDU1 : ContDiffOn ℝ 1 (fderivWithin ℝ (Function.uncurry u) S) S :=
      hu.1.fderivWithin hS le_rfl
    let ux : ℝ → ℝ → ℝ := partialX T u
    let ut : ℝ → ℝ → ℝ := partialT T u
    have hux_cd1 : ContDiffOn ℝ 1 (Function.uncurry ux) S :=
      hDU1.clm_apply contDiffOn_const
    have hut_cd1 : ContDiffOn ℝ 1 (Function.uncurry ut) S :=
      hDU1.clm_apply contDiffOn_const
    obtain ⟨hux_cont, hut_cont, hux_d, hut_d, hux_eq, hut_eq⟩ :=
      fderivWithin_prod_univ_Icc_partials hT hU1
    let uxx : ℝ → ℝ → ℝ := partialX T ux
    let uxt : ℝ → ℝ → ℝ := partialT T ux
    let utx : ℝ → ℝ → ℝ := partialX T ut
    let utt : ℝ → ℝ → ℝ := partialT T ut
    obtain ⟨huxx_cont, huxt_cont, huxx_d, huxt_d, huxx_eq, _⟩ :=
      fderivWithin_prod_univ_Icc_partials hT hux_cd1
    obtain ⟨hutx_cont, hutt_cont, hutx_d, hutt_d, _, hutt_eq⟩ :=
      fderivWithin_prod_univ_Icc_partials hT hut_cd1
    have hmix : ∀ y : ℝ, ∀ τ ∈ Set.Ioo 0 T, uxt y τ = utx y τ := by
      intro y τ hτ
      have hopen : IsOpen (Set.univ ×ˢ Set.Ioo (0 : ℝ) T) :=
        (isOpen_univ (X := ℝ)).prod (isOpen_Ioo (a := (0 : ℝ)) (b := T))
      have hmem : (y, τ) ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) T := ⟨Set.mem_univ y, hτ⟩
      have hsub : Set.univ ×ˢ Set.Ioo (0 : ℝ) T ⊆ S :=
        Set.prod_mono Subset.rfl Set.Ioo_subset_Icc_self
      have hU2_at : ContDiffAt ℝ 2 (Function.uncurry u) (y, τ) :=
        (hu.1.mono hsub).contDiffAt (hopen.mem_nhds hmem)
      have hsymm := (hU2_at.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
      have hDF_eq : fderivWithin ℝ (Function.uncurry u) S =ᶠ[𝓝 (y, τ)]
          fderiv ℝ (Function.uncurry u) := by
        filter_upwards [hopen.mem_nhds hmem] with q hq
        rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (hopen.mem_nhds hq) hsub)]
      have hux_at : Function.uncurry ux =ᶠ[𝓝 (y, τ)]
          fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) q (1, 0) := by
        filter_upwards [hDF_eq] with q hq
        dsimp only [Function.uncurry, ux, partialX]
        rw [hq]
      have hut_at : Function.uncurry ut =ᶠ[𝓝 (y, τ)]
          fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) q (0, 1) := by
        filter_upwards [hDF_eq] with q hq
        dsimp only [Function.uncurry, ut, partialT]
        rw [hq]
      have h1 : uxt y τ = fderiv ℝ (fderiv ℝ (Function.uncurry u)) (y, τ) (0, 1) (1, 0) := by
        have hd1 : HasFDerivAt (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) q (1, 0))
            (fderiv ℝ (Function.uncurry u) (y, τ) ∘SL 0 +
              (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (y, τ)).flip (1, 0)) (y, τ) :=
          ((hU2_at.fderiv_right (by decide)).differentiableAt
            one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const (1, 0) (y, τ))
        have hd2 := hd1.congr_of_eventuallyEq hux_at
        have hline : HasFDerivAt (fun r : ℝ ↦ (y, r))
            ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) τ :=
          HasFDerivAt.prodMk (hasFDerivAt_const y τ) (hasFDerivAt_id τ)
        have hcomp := (hd2.comp τ hline).hasDerivAt
        have hd_within : HasDerivAt (fun r ↦ ux y r) (uxt y τ) τ :=
          (huxt_d y τ ⟨hτ.1.le, hτ.2.le⟩).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
        have heq := hd_within.unique hcomp
        simpa [Function.comp_def] using heq
      have h2 : utx y τ = fderiv ℝ (fderiv ℝ (Function.uncurry u)) (y, τ) (1, 0) (0, 1) := by
        have hd1 : HasFDerivAt (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) q (0, 1))
            (fderiv ℝ (Function.uncurry u) (y, τ) ∘SL 0 +
              (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (y, τ)).flip (0, 1)) (y, τ) :=
          ((hU2_at.fderiv_right (by decide)).differentiableAt
            one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const (0, 1) (y, τ))
        have hd2 := hd1.congr_of_eventuallyEq hut_at
        have hline : HasFDerivAt (fun z : ℝ ↦ (z, τ))
            ((ContinuousLinearMap.id ℝ ℝ).prod 0) y :=
          HasFDerivAt.prodMk (hasFDerivAt_id y) (hasFDerivAt_const τ y)
        have hcomp := (hd2.comp y hline).hasDerivAt
        have hd_within : HasDerivAt (fun z ↦ ut z τ) (utx y τ) y :=
          hutx_d y τ ⟨hτ.1.le, hτ.2.le⟩
        have heq := hd_within.unique hcomp
        simpa [Function.comp_def] using heq
      rw [h1, h2, hsymm]
    have hpde : ∀ y : ℝ, ∀ τ ∈ Set.Ioo 0 T,
        utt y τ - uxx y τ = |ut y τ| ^ p * charKernel a b y τ := by
      intro y τ hτ
      have hτ_Icc : τ ∈ Set.Icc 0 T := ⟨hτ.1.le, hτ.2.le⟩
      have hut_nhds : (fun s ↦ deriv (fun r ↦ u y r) s) =ᶠ[𝓝 τ] fun s ↦ ut y s := by
        filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs
        exact ((hut_d y s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv
      have hutt_eq' : deriv (fun s ↦ deriv (fun r ↦ u y r) s) τ = utt y τ := by
        rw [hut_nhds.deriv_eq]
        exact ((hutt_d y τ hτ_Icc).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)).deriv
      have hux_fn : deriv (fun z ↦ u z τ) = fun z ↦ ux z τ := funext fun z ↦ hux_eq z τ hτ_Icc
      have huxx_eq' : deriv (deriv (fun z ↦ u z τ)) y = uxx y τ := by
        rw [hux_fn, huxx_eq y τ hτ_Icc]
      have hut_val : deriv (fun s ↦ u y s) τ = ut y τ :=
        ((hut_d y τ hτ_Icc).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)).deriv
      have hraw := hu.2.1 y τ hτ
      rwa [hutt_eq', huxx_eq', hut_val] at hraw
    let A : ℝ := x₀ - t₀
    let B : ℝ := x₀ + t₀
    have hAB : A ≤ B := by dsimp [A, B]; linarith
    let r : ℝ → ℝ := fun τ ↦ x₀ - t₀ + τ
    let s : ℝ → ℝ := fun τ ↦ x₀ + t₀ - τ
    have hrs : ∀ τ ∈ Set.Icc 0 t₀, r τ ≤ s τ := fun τ hτ ↦ by dsimp [r, s]; linarith [hτ.2]
    have hr_mem : ∀ τ ∈ Set.Icc 0 t₀, r τ ∈ Set.Icc A B :=
      fun τ hτ ↦ ⟨by dsimp [r, A]; linarith [hτ.1], by dsimp [r, B]; linarith [hτ.2]⟩
    have hs_mem : ∀ τ ∈ Set.Icc 0 t₀, s τ ∈ Set.Icc A B :=
      fun τ hτ ↦ ⟨by dsimp [s, A]; linarith [hτ.2], by dsimp [s, B]; linarith [hτ.1]⟩
    let E : ℝ → ℝ := fun τ ↦
      (1 / 2 : ℝ) * ∫ y in (r τ)..(s τ), (ut y τ ^ 2 + ux y τ ^ 2)
    have hE_nonneg : ∀ τ ∈ Set.Icc 0 t₀, 0 ≤ E τ := by
      intro τ hτ
      refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (hrs τ hτ) fun y _ ↦ ?_)
      positivity
    have hE_zero : E 0 = 0 := by
      dsimp [E, r, s]
      simp only [add_zero, sub_zero]
      have h0 : ∀ y ∈ Set.uIcc (x₀ - t₀) (x₀ + t₀), ut y 0 ^ 2 + ux y 0 ^ 2 = 0 := by
        intro y hy
        rw [Set.uIcc_of_le (by linarith)] at hy
        have hy_gt : R < |y| := by
          have htri : |x₀| ≤ |y| + |x₀ - y| := by
            calc |x₀| = |y + (x₀ - y)| := by ring_nf
              _ ≤ |y| + |x₀ - y| := abs_add_le _ _
          have hyx : |x₀ - y| ≤ t₀ := abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
          linarith
        have hut0 : ut y 0 = 0 := by
          dsimp only [ut, S]
          rw [← hut_eq y 0 ⟨le_rfl, hT.le⟩, (hu.2.2 y).2, hg_zero y hy_gt, mul_zero]
        have hux0 : ux y 0 = 0 := by
          have hd0 : HasDerivAt (fun z ↦ u z 0) 0 y := by
            have hconst : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 y := hasDerivAt_const y 0
            refine hconst.congr_of_eventuallyEq ?_
            filter_upwards [(isOpen_Ioi.preimage continuous_abs).mem_nhds hy_gt] with z hz
            rw [(hu.2.2 z).1, hf_zero z hz, mul_zero]
          dsimp only [ux, S]
          rw [← hux_eq y 0 ⟨le_rfl, hT.le⟩, hd0.deriv]
        rw [hut0, hux0]
        ring
      rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero, mul_zero]
    have hBox_sub : Set.Icc A B ×ˢ Set.Icc 0 t₀ ⊆ S :=
      Set.prod_mono (Set.subset_univ _) (Set.Icc_subset_Icc_right ht₀.2)
    have hE_cont : ContinuousOn E (Set.Icc 0 t₀) := by
      have hdens_c : ContinuousOn (Function.uncurry fun y τ ↦ ut y τ ^ 2 + ux y τ ^ 2)
          (Set.Icc A B ×ˢ Set.Icc 0 t₀) :=
        ((hut_cont.pow 2).add (hux_cont.pow 2)).mono hBox_sub
      exact continuousOn_const.mul
        (intervalIntegral.continuousOn_integral_of_continuousOn hdens_c
          (continuousOn_const.add continuousOn_id)
          (continuousOn_const.sub continuousOn_id) hr_mem hs_mem)
    let K : ℝ := 2 * (sSup ((fun q : ℝ × ℝ ↦ |ut q.1 q.2| ^ (p - 1) * charKernel a b q.1 q.2) ''
      (Set.Icc A B ×ˢ Set.Icc 0 t₀)))
    have hK_nonneg : 0 ≤ K := by
      refine mul_nonneg (by norm_num) (Real.sSup_nonneg ?_)
      rintro _ ⟨q, _, rfl⟩
      exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (charKernel_nonneg _ _ _ _)
    have hK_bound : ∀ y ∈ Set.Icc A B, ∀ τ ∈ Set.Icc 0 t₀,
        |ut y τ| ^ (p - 1) * charKernel a b y τ ≤ K / 2 := by
      have hcomp : IsCompact (Set.Icc A B ×ˢ Set.Icc 0 t₀) := isCompact_Icc.prod isCompact_Icc
      have hcont_g : ContinuousOn
          (fun q : ℝ × ℝ ↦ |ut q.1 q.2| ^ (p - 1) * charKernel a b q.1 q.2)
          (Set.Icc A B ×ˢ Set.Icc 0 t₀) :=
        ((continuous_abs.rpow_const (fun _ ↦ Or.inr (by linarith))).continuousOn.comp
          (hut_cont.mono hBox_sub) (fun _ _ ↦ Set.mem_univ _)).mul
          ((contDiff_charKernel a b (n := 0)).continuous.continuousOn)
      have hbdd : BddAbove ((fun q : ℝ × ℝ ↦ |ut q.1 q.2| ^ (p - 1) * charKernel a b q.1 q.2) ''
          (Set.Icc A B ×ˢ Set.Icc 0 t₀)) := (hcomp.image_of_continuousOn hcont_g).bddAbove
      intro y hy τ hτ
      have hle := le_csSup hbdd ⟨(y, τ), ⟨hy, hτ⟩, rfl⟩
      dsimp [K]
      linarith
    have hE_deriv : ∀ τ ∈ Set.Ioo 0 t₀,
        ∃ E' : ℝ, HasDerivAt E E' τ ∧ E' ≤ K * E τ := by
      intro τ hτ
      have hτ_Icc : τ ∈ Set.Icc 0 t₀ := ⟨hτ.1.le, hτ.2.le⟩
      have hτ_T : τ ∈ Set.Ioo 0 T := ⟨hτ.1, hτ.2.trans_le ht₀.2⟩
      have hτ_TIcc : τ ∈ Set.Icc 0 T := ⟨hτ.1.le, hτ.2.le.trans ht₀.2⟩
      let δ : ℝ := min (τ / 2) ((t₀ - τ) / 2)
      have hδ : 0 < δ := lt_min (half_pos hτ.1) (half_pos (sub_pos.mpr hτ.2))
      have hδ1 : δ ≤ τ / 2 := min_le_left _ _
      have hδ2 : δ ≤ (t₀ - τ) / 2 := min_le_right _ _
      have hδ_sub : Set.Icc A B ×ˢ Set.Icc (τ - δ) (τ + δ) ⊆ S := by
        refine Set.prod_mono (Set.subset_univ _) fun σ hσ ↦ ?_
        have h1 : 0 ≤ τ - δ := by linarith [hτ.1, hδ1]
        have h2 : τ + δ ≤ t₀ := by linarith [hτ.2, hδ2]
        exact ⟨h1.trans hσ.1, (hσ.2.trans h2).trans ht₀.2⟩
      let F : ℝ → ℝ → ℝ := fun y σ ↦ ut y σ ^ 2 + ux y σ ^ 2
      let Ft : ℝ → ℝ → ℝ := fun y σ ↦ 2 * (ut y σ * utt y σ + ux y σ * uxt y σ)
      have hF_c : ContinuousOn (Function.uncurry F)
          (Set.Icc A B ×ˢ Set.Icc (τ - δ) (τ + δ)) :=
        ((hut_cont.pow 2).add (hux_cont.pow 2)).mono hδ_sub
      have hFt_c : ContinuousOn (Function.uncurry Ft)
          (Set.Icc A B ×ˢ Set.Icc (τ - δ) (τ + δ)) :=
        (continuousOn_const.mul
          ((hut_cont.mul hutt_cont).add (hux_cont.mul huxt_cont))).mono hδ_sub
      have hd_F : ∀ y ∈ Set.Icc A B, ∀ σ ∈ Set.Icc (τ - δ) (τ + δ),
          HasDerivAt (fun ρ ↦ F y ρ) (Ft y σ) σ := by
        intro y hy σ hσ
        have hσ_mem : (y, σ) ∈ S := hδ_sub ⟨hy, hσ⟩
        have hσ_Ioo : σ ∈ Set.Ioo 0 T := by
          have h1 : 0 < τ - δ := by linarith [hτ.1, hδ1]
          have h2 : τ + δ < T := by linarith [hτ.2, ht₀.2, hδ2]
          exact ⟨h1.trans_le hσ.1, hσ.2.trans_lt h2⟩
        have hd_ut : HasDerivAt (fun ρ ↦ ut y ρ) (utt y σ) σ :=
          (hutt_d y σ hσ_mem.2).hasDerivAt (Icc_mem_nhds hσ_Ioo.1 hσ_Ioo.2)
        have hd_ux : HasDerivAt (fun ρ ↦ ux y ρ) (uxt y σ) σ :=
          (huxt_d y σ hσ_mem.2).hasDerivAt (Icc_mem_nhds hσ_Ioo.1 hσ_Ioo.2)
        refine (((hd_ut.pow 2).add (hd_ux.pow 2))).congr_deriv ?_
        dsimp [Ft]
        ring
      have hr_nhds : ∀ᶠ σ in 𝓝 τ, r σ ∈ Set.Icc A B := by
        filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with σ hσ
        exact hr_mem σ ⟨hσ.1.le, hσ.2.le⟩
      have hs_nhds : ∀ᶠ σ in 𝓝 τ, s σ ∈ Set.Icc A B := by
        filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with σ hσ
        exact hs_mem σ ⟨hσ.1.le, hσ.2.le⟩
      have hr_d : HasDerivAt r 1 τ := by
        simpa using (hasDerivAt_id τ).const_add (x₀ - t₀)
      have hs_d : HasDerivAt s (-1) τ := by
        simpa using (hasDerivAt_id τ).const_sub (x₀ + t₀)
      have hint_d := (intervalIntegral.hasDerivAt_integral_of_continuousOn hδ hF_c hFt_c hd_F
        hr_nhds hs_nhds hr_d hs_d).const_mul (1 / 2 : ℝ)
      let E' : ℝ := (1 / 2 : ℝ) * (F (s τ) τ * (-1) - F (r τ) τ * 1 +
        ∫ y in (r τ)..(s τ), Ft y τ)
      refine ⟨E', hint_d, ?_⟩
      have hrs_τ : r τ ≤ s τ := hrs τ hτ_Icc
      have hSub_S : Set.Icc (r τ) (s τ) ×ˢ {τ} ⊆ S := by
        rintro ⟨y, _⟩ ⟨_, rfl⟩
        exact ⟨Set.mem_univ y, hτ_TIcc⟩
      have hux_slice : ContinuousOn (fun y ↦ ux y τ) (Set.uIcc (r τ) (s τ)) := by
        rw [Set.uIcc_of_le hrs_τ]
        exact hux_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun y hy ↦ ⟨Set.mem_univ y, hτ_TIcc⟩
      have hut_slice : ContinuousOn (fun y ↦ ut y τ) (Set.uIcc (r τ) (s τ)) := by
        rw [Set.uIcc_of_le hrs_τ]
        exact hut_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun y hy ↦ ⟨Set.mem_univ y, hτ_TIcc⟩
      have huxx_slice : ContinuousOn (fun y ↦ uxx y τ) (Set.Icc (r τ) (s τ)) :=
        huxx_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun y _ ↦ ⟨Set.mem_univ y, hτ_TIcc⟩
      have hutx_slice : ContinuousOn (fun y ↦ hutx_d y τ hτ_TIcc |> fun _ ↦ utx y τ)
          (Set.Icc (r τ) (s τ)) :=
        hutx_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun y _ ↦ ⟨Set.mem_univ y, hτ_TIcc⟩
      have hibp : ∫ y in (r τ)..(s τ), ux y τ * utx y τ =
          ux (s τ) τ * ut (s τ) τ - ux (r τ) τ * ut (r τ) τ -
            ∫ y in (r τ)..(s τ), uxx y τ * ut y τ := by
        refine intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
          hux_slice hut_slice
          (fun y _ ↦ huxx_d y τ hτ_TIcc)
          (fun y _ ↦ hutx_d y τ hτ_TIcc)
          (huxx_slice.intervalIntegrable_of_Icc hrs_τ)
          (hutx_slice.intervalIntegrable_of_Icc hrs_τ)
      have hFt_eq : ∫ y in (r τ)..(s τ), Ft y τ =
          2 * (∫ y in (r τ)..(s τ), ut y τ * utt y τ) +
            2 * (∫ y in (r τ)..(s τ), ux y τ * utx y τ) := by
        have hcongr : ∫ y in (r τ)..(s τ), Ft y τ =
            ∫ y in (r τ)..(s τ), (2 * (ut y τ * utt y τ) + 2 * (ux y τ * utx y τ)) := by
          refine intervalIntegral.integral_congr fun y _ ↦ ?_
          dsimp [Ft]
          rw [hmix y τ hτ_T]
          ring
        have hi1 : IntervalIntegrable (fun y ↦ 2 * (ut y τ * utt y τ)) volume (r τ) (s τ) := by
          have hc : ContinuousOn (fun y ↦ 2 * (ut y τ * utt y τ)) (Set.Icc (r τ) (s τ)) :=
            continuousOn_const.mul ((hut_cont.mul hutt_cont).comp
              (continuousOn_id.prodMk continuousOn_const) fun y _ ↦ ⟨Set.mem_univ y, hτ_TIcc⟩)
          exact hc.intervalIntegrable_of_Icc hrs_τ
        have hi2 : IntervalIntegrable (fun y ↦ 2 * (ux y τ * utx y τ)) volume (r τ) (s τ) := by
          have hux_Icc : ContinuousOn (fun y ↦ ux y τ) (Set.Icc (r τ) (s τ)) := by
            simpa [Set.uIcc_of_le hrs_τ] using hux_slice
          exact ((hutx_slice.mul hux_Icc).congr (fun y _ ↦ mul_comm _ _) |>.const_mul 2
            ).intervalIntegrable_of_Icc hrs_τ
        rw [hcongr, intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hnonlin_int : ∫ y in (r τ)..(s τ), ut y τ * (utt y τ - uxx y τ) ≤
          (K / 2) * ∫ y in (r τ)..(s τ), (ut y τ ^ 2 + ux y τ ^ 2) := by
        have hc1 : ContinuousOn (fun y ↦ ut y τ * (utt y τ - uxx y τ)) (Set.Icc (r τ) (s τ)) :=
          ((hut_cont.mul (hutt_cont.sub huxx_cont)).comp
            (continuousOn_id.prodMk continuousOn_const) fun y _ ↦ ⟨Set.mem_univ y, hτ_TIcc⟩)
        have hc2 : ContinuousOn (fun y ↦ (K / 2) * (ut y τ ^ 2 + ux y τ ^ 2))
            (Set.Icc (r τ) (s τ)) :=
          continuousOn_const.mul (((hut_cont.pow 2).add (hux_cont.pow 2)).comp
            (continuousOn_id.prodMk continuousOn_const) fun y _ ↦ ⟨Set.mem_univ y, hτ_TIcc⟩)
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hrs_τ
          (hc1.intervalIntegrable_of_Icc hrs_τ) (hc2.intervalIntegrable_of_Icc hrs_τ) fun y hy ↦ ?_
        have hy_AB : y ∈ Set.Icc A B :=
          ⟨(hr_mem τ hτ_Icc).1.trans hy.1, hy.2.trans (hs_mem τ hτ_Icc).2⟩
        rw [hpde y τ hτ_T]
        have h1 : ut y τ * (|ut y τ| ^ p * charKernel a b y τ) ≤
            |ut y τ| * (|ut y τ| ^ p * charKernel a b y τ) :=
          mul_le_mul_of_nonneg_right (le_abs_self _)
            (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (charKernel_nonneg _ _ _ _))
        have hpow : |ut y τ| * |ut y τ| ^ p = |ut y τ| ^ (p - 1) * ut y τ ^ 2 := by
          rcases eq_or_ne (ut y τ) 0 with h0 | h0
          · simp [h0, Real.zero_rpow (by linarith : p ≠ 0)]
          · have habs_pos : 0 < |ut y τ| := abs_pos.mpr h0
            calc
              |ut y τ| * |ut y τ| ^ p = |ut y τ| ^ ((1 : ℝ) + p) := by
                rw [Real.rpow_add habs_pos, Real.rpow_one]
              _ = |ut y τ| ^ ((p - 1) + 2) := by ring_nf
              _ = |ut y τ| ^ (p - 1) * |ut y τ| ^ (2 : ℝ) := Real.rpow_add habs_pos _ _
              _ = |ut y τ| ^ (p - 1) * ut y τ ^ 2 := by
                rw [Real.rpow_two, sq_abs]
        have h2 : |ut y τ| * (|ut y τ| ^ p * charKernel a b y τ) =
            (|ut y τ| ^ (p - 1) * charKernel a b y τ) * ut y τ ^ 2 := by
          calc
            |ut y τ| * (|ut y τ| ^ p * charKernel a b y τ)
              = (|ut y τ| * |ut y τ| ^ p) * charKernel a b y τ := by ring
            _ = (|ut y τ| ^ (p - 1) * ut y τ ^ 2) * charKernel a b y τ := by rw [hpow]
            _ = (|ut y τ| ^ (p - 1) * charKernel a b y τ) * ut y τ ^ 2 := by ring
        have h3 : (|ut y τ| ^ (p - 1) * charKernel a b y τ) * ut y τ ^ 2 ≤
            (K / 2) * ut y τ ^ 2 :=
          mul_le_mul_of_nonneg_right (hK_bound y hy_AB τ hτ_Icc) (sq_nonneg _)
        have h4 : (K / 2) * ut y τ ^ 2 ≤ (K / 2) * (ut y τ ^ 2 + ux y τ ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by linarith)
        linarith
      have hi_tt : IntervalIntegrable (fun y ↦ ut y τ * utt y τ) volume (r τ) (s τ) :=
        ((hut_cont.mul hutt_cont).comp
          (continuousOn_id.prodMk continuousOn_const)
          fun y _ ↦ ⟨Set.mem_univ y, hτ_TIcc⟩).intervalIntegrable_of_Icc hrs_τ
      have hi_xx : IntervalIntegrable (fun y ↦ ut y τ * uxx y τ) volume (r τ) (s τ) :=
        ((hut_cont.mul huxx_cont).comp
          (continuousOn_id.prodMk continuousOn_const)
          fun y _ ↦ ⟨Set.mem_univ y, hτ_TIcc⟩).intervalIntegrable_of_Icc hrs_τ
      have hdiff_int : (∫ y in (r τ)..(s τ), ut y τ * utt y τ) -
          (∫ y in (r τ)..(s τ), uxx y τ * ut y τ) =
          ∫ y in (r τ)..(s τ), ut y τ * (utt y τ - uxx y τ) := by
        have hcomm : (∫ y in (r τ)..(s τ), uxx y τ * ut y τ) =
            ∫ y in (r τ)..(s τ), ut y τ * uxx y τ :=
          intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
        rw [hcomm, ← intervalIntegral.integral_sub hi_tt hi_xx]
        refine intervalIntegral.integral_congr fun y _ ↦ by ring
      have hbnd_s : -(1 / 2 : ℝ) * F (s τ) τ + ux (s τ) τ * ut (s τ) τ ≤ 0 := by
        dsimp [F]
        nlinarith [sq_nonneg (ut (s τ) τ - ux (s τ) τ)]
      have hbnd_r : -(1 / 2 : ℝ) * F (r τ) τ - ux (r τ) τ * ut (r τ) τ ≤ 0 := by
        dsimp [F]
        nlinarith [sq_nonneg (ut (r τ) τ + ux (r τ) τ)]
      have hE'_eq : E' = (-(1 / 2 : ℝ) * F (s τ) τ + ux (s τ) τ * ut (s τ) τ) +
          (-(1 / 2 : ℝ) * F (r τ) τ - ux (r τ) τ * ut (r τ) τ) +
          ∫ y in (r τ)..(s τ), ut y τ * (utt y τ - uxx y τ) := by
        dsimp [E']
        rw [hFt_eq, hibp, ← hdiff_int]
        ring
      have hKE : (K / 2) * ∫ y in (r τ)..(s τ), (ut y τ ^ 2 + ux y τ ^ 2) = K * E τ := by
        dsimp [E]
        ring
      linarith
    let Φ : ℝ → ℝ := fun τ ↦ Real.exp (-K * τ) * E τ
    have hΦ_cont : ContinuousOn Φ (Set.Icc 0 t₀) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hE_cont
    have hΦ_anti : AntitoneOn Φ (Set.Icc 0 t₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t₀) hΦ_cont ?_ ?_
      · rw [interior_Icc]
        intro τ hτ
        obtain ⟨E', hEd, _⟩ := hE_deriv τ hτ
        have hexp_d : HasDerivAt (fun σ : ℝ ↦ Real.exp (-K * σ))
            (Real.exp (-K * τ) * (-K)) τ := by
          simpa using ((hasDerivAt_id τ).const_mul (-K)).exp
        have hprod_d : HasDerivAt Φ
            (Real.exp (-K * τ) * (-K) * E τ + Real.exp (-K * τ) * E') τ :=
          hexp_d.mul hEd
        exact hprod_d.differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro τ hτ
        obtain ⟨E', hEd, hE'_le⟩ := hE_deriv τ hτ
        have hexp_d : HasDerivAt (fun σ : ℝ ↦ Real.exp (-K * σ))
            (Real.exp (-K * τ) * (-K)) τ := by
          simpa using ((hasDerivAt_id τ).const_mul (-K)).exp
        have hprod_d : HasDerivAt Φ
            (Real.exp (-K * τ) * (-K) * E τ + Real.exp (-K * τ) * E') τ :=
          hexp_d.mul hEd
        rw [hprod_d.deriv]
        have hexp_pos : 0 < Real.exp (-K * τ) := Real.exp_pos _
        nlinarith
    have hE_all_zero : ∀ τ ∈ Set.Icc 0 t₀, E τ = 0 := by
      intro τ hτ
      have hΦ_le : Φ τ ≤ Φ 0 := hΦ_anti ⟨le_rfl, ht₀_pos.le⟩ hτ hτ.1
      have hΦ0 : Φ 0 = 0 := by simp [Φ, hE_zero]
      have hexp_pos : 0 < Real.exp (-K * τ) := Real.exp_pos _
      have hE_le : E τ ≤ 0 := by
        have hmul : Real.exp (-K * τ) * E τ ≤ 0 := hΦ0 ▸ hΦ_le
        exact nonpos_of_mul_nonpos_right hmul hexp_pos
      exact le_antisymm hE_le (hE_nonneg τ hτ)
    have hut_x0_zero : ∀ τ ∈ Set.Icc 0 t₀, ut x₀ τ = 0 := by
      have hut_open : ∀ τ ∈ Set.Ico 0 t₀, ut x₀ τ = 0 := by
        intro τ hτ
        have hτ_Icc : τ ∈ Set.Icc 0 t₀ := ⟨hτ.1, hτ.2.le⟩
        have hEτ := hE_all_zero τ hτ_Icc
        have hrs_lt : r τ < s τ := by dsimp [r, s]; linarith [hτ.2]
        have hint0 : ∫ y in (r τ)..(s τ), (ut y τ ^ 2 + ux y τ ^ 2) = 0 := by
          dsimp [E] at hEτ
          linarith
        have hcont_y : ContinuousOn (fun y ↦ ut y τ ^ 2 + ux y τ ^ 2) (Set.Icc (r τ) (s τ)) :=
          ((hut_cont.pow 2).add (hux_cont.pow 2)).comp
            (continuousOn_id.prodMk continuousOn_const)
            fun y _ ↦ ⟨Set.mem_univ y, ⟨hτ.1, hτ.2.le.trans ht₀.2⟩⟩
        rw [intervalIntegral.integral_of_le hrs_lt.le, ← integral_Icc_eq_integral_Ioc] at hint0
        have hae : (fun y ↦ ut y τ ^ 2 + ux y τ ^ 2) =ᵐ[volume.restrict (Set.Icc (r τ) (s τ))] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae
            (Filter.Eventually.of_forall fun _ ↦ by positivity)
            hcont_y.integrableOn_Icc).mp hint0
        have hx₀_Ioo : x₀ ∈ Set.Ioo (r τ) (s τ) :=
          ⟨by dsimp [r]; linarith [hτ.2], by dsimp [s]; linarith [hτ.2]⟩
        have hsq0 : ut x₀ τ ^ 2 + ux x₀ τ ^ 2 = 0 := by
          by_contra hne
          have hpos : 0 < ut x₀ τ ^ 2 + ux x₀ τ ^ 2 :=
            lt_of_le_of_ne (by positivity) (Ne.symm hne)
          have hcat : ContinuousAt (fun y ↦ ut y τ ^ 2 + ux y τ ^ 2) x₀ :=
            hcont_y.continuousAt (Icc_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2)
          obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp hcat
            ((ut x₀ τ ^ 2 + ux x₀ τ ^ 2) / 2) (half_pos hpos)
          let η : ℝ := min δ₀ (min (x₀ - r τ) (s τ - x₀))
          have hη : 0 < η := lt_min hδ₀ (lt_min (sub_pos.mpr hx₀_Ioo.1) (sub_pos.mpr hx₀_Ioo.2))
          have hη_δ : η ≤ δ₀ := min_le_left _ _
          have hη_l : η ≤ x₀ - r τ := (min_le_right _ _).trans (min_le_left _ _)
          have hη_r : η ≤ s τ - x₀ := (min_le_right _ _).trans (min_le_right _ _)
          let U₀ : Set ℝ := Set.Ioo (x₀ - η) (x₀ + η)
          have hU₀_sub : U₀ ⊆ Set.Icc (r τ) (s τ) := fun y hy ↦
            ⟨by linarith [hy.1], by linarith [hy.2]⟩
          have hU₀_pos : ∀ y ∈ U₀, (fun z ↦ ut z τ ^ 2 + ux z τ ^ 2) y ≠ 0 := by
            intro y hy
            have hdist : dist y x₀ < δ₀ := by
              rw [Real.dist_eq, abs_lt]
              exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
            have hclose := hball hdist
            rw [Real.dist_eq, abs_lt] at hclose
            linarith
          have hmeas_pos : 0 < volume.restrict (Set.Icc (r τ) (s τ)) U₀ := by
            rw [Measure.restrict_apply isOpen_Ioo.measurableSet, Set.inter_eq_left.mpr hU₀_sub,
              Real.volume_Ioo]
            exact ENNReal.ofReal_pos.mpr (by linarith)
          exact hmeas_pos.ne' (measure_mono_null (fun y hy ↦ hU₀_pos y hy) hae)
        nlinarith [sq_nonneg (ut x₀ τ), sq_nonneg (ux x₀ τ)]
      have hut_c_t : ContinuousOn (fun τ ↦ ut x₀ τ) (Set.Icc 0 t₀) :=
        hut_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun τ (hτ : τ ∈ Set.Icc 0 t₀) ↦ ⟨Set.mem_univ x₀, ⟨hτ.1, hτ.2.trans ht₀.2⟩⟩
      have hclos : Set.Icc (0 : ℝ) t₀ ⊆ closure (Set.Ico (0 : ℝ) t₀) := by
        rw [closure_Ico ht₀_pos.ne]
      exact Set.EqOn.of_subset_closure hut_open hut_c_t continuousOn_const
        Set.Ico_subset_Icc_self hclos
    have hftc : ∫ τ in (0 : ℝ)..t₀, ut x₀ τ = u x₀ t₀ - u x₀ 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₀_pos.le
        (hU1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun τ (hτ : τ ∈ Set.Icc 0 t₀) ↦ ⟨Set.mem_univ x₀, ⟨hτ.1, hτ.2.trans ht₀.2⟩⟩)
        (fun τ (hτ : τ ∈ Set.Ioo 0 t₀) ↦
          (hut_d x₀ τ ⟨hτ.1.le, hτ.2.le.trans ht₀.2⟩).hasDerivAt
            (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht₀.2)))
        ((hut_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun τ (hτ : τ ∈ Set.Icc 0 t₀) ↦
            ⟨Set.mem_univ x₀, ⟨hτ.1, hτ.2.trans ht₀.2⟩⟩).intervalIntegrable_of_Icc
          ht₀_pos.le)
    have hint_ut0 : ∫ τ in (0 : ℝ)..t₀, ut x₀ τ = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun τ hτ ↦ ?_,
        intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le ht₀_pos.le] at hτ
      exact hut_x0_zero τ hτ
    have hu0 : u x₀ 0 = 0 := by
      rw [(hu.2.2 x₀).1, hf_zero x₀ (by linarith), mul_zero]
    linarith

/-- **Finite speed of propagation (`arXiv:2211.12295`, eq. `(2.2)`)**:
for `1 < p` and `0 < T`, any `C²` classical solution `u` of the characteristic-weighted
semilinear wave Cauchy problem with initial data `(f, g)` supported in `[-R, R]` satisfies
`u(x, t) = 0` outside the forward cone `|x| ≤ t + R`. -/
theorem classicalSolution_support {p a b eps R T : ℝ}
    (hp : 1 < p) (hT : 0 < T)
    {f g : ℝ → ℝ} (hf_supp : tsupport f ⊆ Set.Icc (-R) R)
    (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    {u : ℝ → ℝ → ℝ} (hu : IsClassicalWaveSol p a b eps T f g u) :
    ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → u x t = 0 :=
  fun _ _ ht hx ↦ classicalSolution_cone_vanishing hp hT hf_supp hg_supp hu ht hx

/-- Topological support formulation of eq. `(2.2)`:
`\mathrm{supp}\,u \subset \{(x, t) \in \mathbb{R} \times [0, T] : |x| \le t + R\}`. -/
theorem classicalSolution_tsupport_subset {p a b eps R T : ℝ}
    (hp : 1 < p) (hT : 0 < T)
    {f g : ℝ → ℝ} (hf_supp : tsupport f ⊆ Set.Icc (-R) R)
    (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    {u : ℝ → ℝ → ℝ} (hu : IsClassicalWaveSol p a b eps T f g u) :
    tsupport (fun q : ℝ × ℝ ↦ if q.2 ∈ Set.Icc 0 T then u q.1 q.2 else 0) ⊆
      {q : ℝ × ℝ | q.2 ∈ Set.Icc 0 T ∧ |q.1| ≤ q.2 + R} := by
  let W : ℝ × ℝ → ℝ := fun q ↦ if q.2 ∈ Set.Icc 0 T then u q.1 q.2 else 0
  let K : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 ∈ Set.Icc 0 T ∧ |q.1| ≤ q.2 + R}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed (Prod.snd ⁻¹' Set.Icc (0 : ℝ) T) :=
      IsClosed.preimage (continuous_snd : Continuous fun q : ℝ × ℝ ↦ q.2) isClosed_Icc
    have h2 : IsClosed {q : ℝ × ℝ | |q.1| - q.2 ≤ R} :=
      isClosed_le (continuous_fst.abs.sub continuous_snd) continuous_const
    convert h1.inter h2 using 1
    ext q
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, sub_le_iff_le_add,
      add_comm R q.2, K]
  refine closure_minimal (fun q hq ↦ ?_) hK_closed
  have hne : W q ≠ 0 := Function.mem_support.mp hq
  by_cases hqt : q.2 ∈ Set.Icc 0 T
  · refine ⟨hqt, ?_⟩
    by_contra hlt
    push Not at hlt
    have huq : u q.1 q.2 = 0 := classicalSolution_support hp hT hf_supp hg_supp hu q.1 q.2 hqt hlt
    simp only [W, hqt, ↓reduceIte, huq] at hne
    exact hne rfl
  · simp only [W, hqt, ↓reduceIte] at hne
    exact absurd rfl hne

/-- Unconditional classical-to-integral equivalence: every `C²` classical solution `u` on
`ℝ × [0, T]` with initial data `(f, g)` supported in `[-R, R]` automatically satisfies finite
propagation speed (`classicalSolution_support`), so `U(x, t) := ∂_t u(x, t)` satisfies
`IsIntegralDerivSol p a b eps R T f g U` without an extra support assumption on `u`. -/
theorem integralDerivSol_of_classicalSolution' {p a b eps R T : ℝ} (hp : 1 < p) (hT : 0 < T)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    {u : ℝ → ℝ → ℝ} (hu : IsClassicalWaveSol p a b eps T f g u) :
    IsIntegralDerivSol p a b eps R T f g
      (fun x t ↦ derivWithin (fun s ↦ u x s) (Set.Icc 0 T) t) :=
  integralDerivSol_of_classicalSolution hp hT hf hg hu
    (classicalSolution_support hp hT hf_supp hg_supp hu)

end ClassicalFiniteSpeed

end Papers.arxiv_2211_12295

end
