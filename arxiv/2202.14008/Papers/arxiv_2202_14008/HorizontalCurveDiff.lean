module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Pinamonti, Simone Verzellesi, and Changyou Wang, "The Aronsson Equation for Absolute
Minimizers of Supremal Functionals in Carnot-Carathéodory Spaces", arXiv:2202.14008,
https://arxiv.org/abs/2202.14008 (DOI: https://doi.org/10.1112/blms.12773). Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2202_14008.HorizontalSobolev
public import Papers.arxiv_2202_14008.Subgradient
public import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous

import PaperLib.Analysis.Variational.WeakStarCompactness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Friedrichs Commutator for Locally Lipschitz Vector Fields and Curve Differentiability

Uniform Friedrichs commutator estimate for locally Lipschitz vector fields `X₁, ..., Xₘ` and
differentiability of `W^{1,∞}_{X,loc}(U)` and `C¹_X(U)` functions along horizontal curves,
following Section 2.3 of Pinamonti, Verzellesi, and Wang (`arXiv:2202.14008`).

## Main declarations

- `exists_friedrichs_commutator_modulus_of_locallyLipschitzOn`: uniform Friedrichs
  commutator modulus for radial mollifications when each `X_j` is only locally Lipschitz on `U`.
- `proposition_derivabilitaac`: for `u ∈ W^{1,∞}_{X,loc}(U)` continuous on `U` and a
  horizontal curve `γ` with `A ∈ L^p((-β, β), ℝᵐ)`, `u ∘ γ ∈ W^{1,p}(-β, β)` and
  `(u ∘ γ)' = ⟪g_γ, A⟫` a.e. with `g_γ(t) ∈ ∂_{X, N} u(γ(t))` a.e.
- `proposition_derivabilitaacc1`: for `u ∈ C¹_X(U)` and a `C¹` horizontal curve `γ` with
  continuous control `A`, `u ∘ γ ∈ C¹(-β, β)` and `(u ∘ γ)'(t) = ⟪Xu(γ(t)), A(t)⟫` everywhere on
  `(-β, β)`.

## Source correspondence

- `main.tex` (`arXiv:2202.14008v2`), Section 2.3:
  - Lines 537–546 (`\eqref{stimadelta}`):
    `exists_friedrichs_commutator_modulus_of_locallyLipschitzOn`.
  - Lines 520–611 (Proposition 2.5, `\label{derivabilitaac}`):
    `proposition_derivabilitaac`.
  - Lines 613–624 (Proposition 2.6, `\label{derivabilitaacc1}`):
    `proposition_derivabilitaacc1`.
-/

@[expose] public section

open scoped ENNReal NNReal InnerProductSpace Topology ContDiff Distributions Interval
open MeasureTheory Set Filter

namespace Papers.arxiv_2202_14008

variable {m n : ℕ}

/-! ### 1. Friedrichs commutator for locally Lipschitz vector fields -/

section LocallyLipschitzCommutator

variable {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {U V W : Set (EuclideanSpace ℝ (Fin n))}

private lemma integral_rescaled_bump_eq_one {δ : ℝ} (hδ : 0 < δ) :
    ∫ y : EuclideanSpace ℝ (Fin n), rescaledMollifier normalizedRadialBump δ y = 1 :=
  (integral_rescaledMollifier hδ).trans integral_normalizedRadialBump

private lemma integrable_rescaled_bump {δ : ℝ} (hδ : 0 < δ) :
    Integrable (rescaledMollifier (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) δ)
      volume :=
  integrable_rescaledMollifier hδ integrable_normalizedRadialBump

private lemma rescaled_bump_eq_zero {δ : ℝ} (hδ : 0 < δ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : δ ≤ ‖y‖) :
    rescaledMollifier normalizedRadialBump δ y = 0 :=
  rescaledMollifier_eq_zero_of_le_norm hδ (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm) hy

private lemma rescaled_bump_nonneg {δ : ℝ} (hδ : 0 ≤ δ)
    (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ rescaledMollifier normalizedRadialBump δ y :=
  rescaledMollifier_nonneg hδ normalizedRadialBump_nonneg y

private lemma rescaled_bump_props {δ : ℝ} (hδ : 0 < δ) :
    let ρδ := rescaledMollifier (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) δ
    ContDiff ℝ (⊤ : ℕ∞) ρδ ∧ HasCompactSupport ρδ ∧ tsupport ρδ ⊆ Metric.closedBall 0 δ := by
  dsimp only
  have hρ_supp : ∀ y : EuclideanSpace ℝ (Fin n), 1 ≤ ‖y‖ → normalizedRadialBump y = 0 :=
    fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm
  exact ⟨contDiff_rescaledMollifier δ contDiff_normalizedRadialBump,
    hasCompactSupport_rescaledMollifier hδ hρ_supp,
    closure_minimal ((support_rescaledMollifier_subset_ball hδ hρ_supp).trans
      Metric.ball_subset_closedBall) Metric.isClosed_closedBall⟩

private lemma fderiv_rescaled_bump_integral_eq (δ : ℝ) (hδ : 0 < δ) :
    ∫ y : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (rescaledMollifier normalizedRadialBump δ) y‖ =
      δ⁻¹ * mollifierFirstDerivConst (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) := by
  have h_pt : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (rescaledMollifier (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) δ) y‖ =
      (δ ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)) * δ⁻¹) *
        ‖fderiv ℝ (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) (δ⁻¹ • y)‖ := fun y ↦ by
    have h_eq : rescaledMollifier (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) δ =
        fun z ↦ δ ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)) *
          normalizedRadialBump (δ⁻¹ • z) := by ext z; simp [rescaledMollifier_apply]
    have hcd : DifferentiableAt ℝ (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ)
        (δ⁻¹ • y) :=
      (contDiff_normalizedRadialBump (n := 1)).differentiable one_ne_zero _
    have hcomp : fderiv ℝ (fun z ↦ normalizedRadialBump (δ⁻¹ • z)) y =
        δ⁻¹ • fderiv ℝ (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) (δ⁻¹ • y) := by
      have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ δ⁻¹ • z)
          (δ⁻¹ • ContinuousLinearMap.id ℝ _) y :=
        (hasFDerivAt_id y).const_smul δ⁻¹
      have h2 := hcd.hasFDerivAt.comp y h1
      change fderiv ℝ (normalizedRadialBump ∘ fun z ↦ δ⁻¹ • z) y = _
      rw [h2.fderiv]; ext v; simp
    have h_const : fderiv ℝ (fun z ↦ δ ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)) *
          normalizedRadialBump (δ⁻¹ • z)) y =
        δ ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)) •
          fderiv ℝ (fun z ↦ normalizedRadialBump (δ⁻¹ • z)) y :=
      fderiv_const_mul (hcd.comp y (differentiableAt_id.const_smul δ⁻¹))
        (δ ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)))
    rw [h_eq, h_const, hcomp, smul_smul, norm_smul, Real.norm_of_nonneg
        (mul_nonneg (Real.rpow_nonneg hδ.le _) (inv_nonneg.mpr hδ.le))]
  simp_rw [h_pt]
  rw [integral_const_mul]
  have hscale := Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖fderiv ℝ normalizedRadialBump y‖) δ⁻¹
    (hR := inv_nonneg.mpr hδ.le)
  rw [hscale, smul_eq_mul, inv_pow, inv_inv, Real.rpow_neg hδ.le, Real.rpow_natCast,
    ← mollifierFirstDerivConst_def]
  have hne : δ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≠ 0 := pow_ne_zero _ hδ.ne'
  calc ((δ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹ * δ⁻¹) *
        (δ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) *
          mollifierFirstDerivConst (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ))
      = ((δ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹ *
          δ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) *
          (δ⁻¹ * mollifierFirstDerivConst
            (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ)) := by ring
    _ = δ⁻¹ * mollifierFirstDerivConst
          (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) := by
        rw [inv_mul_cancel₀ hne, one_mul]

private lemma locallyIntegrable_indicator_of_continuousOn
    (hWU : CompactlyContained W U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContinuousOn u U) :
    LocallyIntegrable (W.indicator u) volume := by
  have hint : IntegrableOn u W volume :=
    ((hu.mono hWU.closure_subset).integrableOn_compact hWU.isCompact_closure).mono_set
      subset_closure
  exact (hint.integrable_indicator hWU.isOpen.measurableSet).locallyIntegrable

private lemma locallyLipschitzOn_coord
    {Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hY : LocallyLipschitzOn U Y) (i : Fin n) :
    LocallyLipschitzOn U (fun z ↦ Y z i) := by
  intro z hz
  obtain ⟨K, t, ht, hK⟩ := hY hz
  refine ⟨‖(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)‖₊ * K, t, ht, ?_⟩
  exact (EuclideanSpace.proj i :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).lipschitzWith.comp_lipschitzOnWith hK

private lemma exists_lip_and_div_bound_of_locallyLipschitzOn
    (hX : ∀ j, LocallyLipschitzOn U (X j)) (hWU : CompactlyContained W U) :
    ∃ LX : Fin m → ℝ≥0,
      (∀ j, ∀ y ∈ closure W, ∀ z ∈ closure W, ‖X j y - X j z‖ ≤ LX j * ‖y - z‖) ∧
      (∀ j, ∀ y ∈ W,
        |∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) y (EuclideanSpace.single i 1)| ≤
          (n : ℝ) * (LX j : ℝ)) := by
  have h_lip : ∀ j : Fin m, ∃ L : ℝ≥0,
      LipschitzOnWith L (X j) (closure W) := fun j ↦
    ((hX j).mono hWU.closure_subset).exists_lipschitzOnWith_of_compact hWU.isCompact_closure
  choose LX hLX using h_lip
  refine ⟨LX, fun j y hy z hz ↦ ?_, fun j y hy ↦ ?_⟩
  · simpa [dist_eq_norm] using (hLX j).dist_le_mul y hy z hz
  · have hnhds : closure W ∈ 𝓝 y := mem_of_superset (hWU.isOpen.mem_nhds hy) subset_closure
    have hcoord : ∀ i : Fin n,
        |fderiv ℝ (fun w ↦ X j w i) y (EuclideanSpace.single i 1)| ≤ (LX j : ℝ) := by
      intro i
      have hlip_i : LipschitzOnWith (LX j) (fun w ↦ X j w i) (closure W) :=
        LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
          have ha_le : dist (X j a i) (X j b i) ≤ dist (X j a) (X j b) := by
            rw [Real.dist_eq, dist_eq_norm, ← PiLp.sub_apply]
            exact PiLp.norm_apply_le (X j a - X j b) i
          exact ha_le.trans ((hLX j).dist_le_mul a ha b hb)
      have hfd_le : ‖fderiv ℝ (fun w ↦ X j w i) y‖ ≤ (LX j : ℝ) :=
        norm_fderiv_le_of_lipschitzOn ℝ hnhds hlip_i
      have hsingle : ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by
        rw [PiLp.norm_single, norm_one]
      calc |fderiv ℝ (fun w ↦ X j w i) y (EuclideanSpace.single i 1)|
          ≤ ‖fderiv ℝ (fun w ↦ X j w i) y‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
            (fderiv ℝ (fun w ↦ X j w i) y).le_opNorm _
        _ ≤ (LX j : ℝ) * 1 := mul_le_mul hfd_le hsingle (norm_nonneg _) (LX j).coe_nonneg
        _ = (LX j : ℝ) := mul_one _
    calc |∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) y (EuclideanSpace.single i 1)|
        ≤ ∑ i : Fin n, |fderiv ℝ (fun w ↦ X j w i) y (EuclideanSpace.single i 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (LX j : ℝ) := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (n : ℝ) * (LX j : ℝ) := by simp

private lemma integral_div_rescaled_bump_X_eq_zero
    (hU : IsOpen U) {Xj : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX : LocallyLipschitzOn U Xj) (hWU : CompactlyContained W U)
    {δ : ℝ} (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin n)}
    (hball_W : Metric.closedBall x δ ⊆ W) :
    let ρδ := rescaledMollifier (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) δ
    Integrable (fun y ↦ -(fderiv ℝ ρδ y (Xj (x - y))) +
        ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ Xj w i) (x - y) (EuclideanSpace.single i 1))
      volume ∧
      ∫ y : EuclideanSpace ℝ (Fin n),
        (-(fderiv ℝ ρδ y (Xj (x - y))) +
          ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ Xj w i) (x - y)
            (EuclideanSpace.single i 1)) = 0 := by
  intro ρδ
  obtain ⟨hρ_cd, hρ_cs, htsupp_ρ⟩ := rescaled_bump_props hδ
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ρδ (x - z)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := hρ_cd.comp (contDiff_const.sub contDiff_id)
  have hψ_cs : HasCompactSupport ψ := hρ_cs.comp_homeomorph (Homeomorph.subLeft x)
  have hψ_supp : tsupport ψ ⊆ U := fun z hz ↦ by
    have hz' := tsupport_comp_subset_preimage ρδ (f := fun w ↦ x - w) (by fun_prop) hz
    have hball : z ∈ Metric.closedBall x δ := by
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using htsupp_ρ hz'
    exact hWU.subset (hball_W hball)
  let ψ_test : 𝓓(⟨U, hU⟩, ℝ) := ⟨ψ, hψ_cd, hψ_cs, hψ_supp⟩
  have hterm : ∀ i : Fin n,
      Integrable (fun z ↦
        -(fderiv ℝ ρδ (x - z) (EuclideanSpace.single i 1)) * Xj z i +
          ρδ (x - z) * fderiv ℝ (fun w ↦ Xj w i) z (EuclideanSpace.single i 1)) volume ∧
      ∫ z : EuclideanSpace ℝ (Fin n),
        (-(fderiv ℝ ρδ (x - z) (EuclideanSpace.single i 1)) * Xj z i +
          ρδ (x - z) * fderiv ℝ (fun w ↦ Xj w i) z (EuclideanSpace.single i 1)) = 0 := by
    intro i
    let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    let fi : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ Xj z i
    have hwf := ((locallyLipschitzOn_coord hX i).hasWeakFDerivOn_fderiv
      (μ := volume) (Ω := ⟨U, hU⟩)).hasWeakLineDerivOn ei
    have hint1 : Integrable (fun z ↦ lineDeriv ℝ ψ z ei • fi z) volume :=
      TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hwf.locallyIntegrableOn ψ_test ei
    have hint2 : Integrable (fun z ↦ ψ z • fderiv ℝ fi z ei) volume :=
      ψ_test.integrable_smul hwf.locallyIntegrableOn_deriv
    have hline : ∀ z, lineDeriv ℝ ψ z ei = -(fderiv ℝ ρδ (x - z) ei) := fun z ↦ by
      have hψ_diff : DifferentiableAt ℝ ψ z := (hψ_cd.differentiable (by simp)) z
      have hs : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ x - w)
          (-ContinuousLinearMap.id ℝ _) z := (hasFDerivAt_id z).const_sub x
      have hcomp := ((hρ_cd.differentiable (by simp) (x - z)).hasFDerivAt).comp z hs
      have hfd_eq : fderiv ℝ ψ z = -(fderiv ℝ ρδ (x - z)) := by
        change fderiv ℝ (ρδ ∘ fun w ↦ x - w) z = _; rw [hcomp.fderiv]; ext v; simp [ρδ]
      rw [hψ_diff.lineDeriv_eq_fderiv, hfd_eq, neg_apply]
    have hibp : ∫ z, lineDeriv ℝ ψ z ei • fi z = -∫ z, ψ z • fderiv ℝ fi z ei :=
      hwf.integral_lineDeriv_smul_eq_neg_integral_smul ψ_test
    have hint_sum : Integrable (fun z ↦ lineDeriv ℝ ψ z ei • fi z + ψ z • fderiv ℝ fi z ei)
        volume := hint1.add hint2
    have hzero : ∫ z : EuclideanSpace ℝ (Fin n),
        (lineDeriv ℝ ψ z ei • fi z + ψ z • fderiv ℝ fi z ei) = 0 := by
      rw [integral_add hint1 hint2, hibp, neg_add_cancel]
    refine ⟨hint_sum.congr (Eventually.of_forall fun z ↦ ?_), ?_⟩
    · dsimp only; rw [hline z, smul_eq_mul, smul_eq_mul]
    · rw [← hzero]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only; rw [hline z, smul_eq_mul, smul_eq_mul]
  have hpt_sum : ∀ z : EuclideanSpace ℝ (Fin n),
      -(fderiv ℝ ρδ (x - z) (Xj z)) +
        ρδ (x - z) * ∑ i : Fin n, fderiv ℝ (fun w ↦ Xj w i) z (EuclideanSpace.single i 1) =
      ∑ i : Fin n, (-(fderiv ℝ ρδ (x - z) (EuclideanSpace.single i 1)) * Xj z i +
        ρδ (x - z) * fderiv ℝ (fun w ↦ Xj w i) z (EuclideanSpace.single i 1)) := fun z ↦ by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    have hdecomp : Xj z = ∑ i : Fin n, (Xj z i) • EuclideanSpace.single i (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    conv_lhs => rw [hdecomp]
    simp [map_sum, map_smul, Finset.sum_neg_distrib, mul_comm]
  have hsum_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
      -(fderiv ℝ ρδ (x - z) (Xj z)) +
        ρδ (x - z) * ∑ i : Fin n, fderiv ℝ (fun w ↦ Xj w i) z (EuclideanSpace.single i 1))
      volume :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hterm i).1).congr
      (Eventually.of_forall fun z ↦ (hpt_sum z).symm)
  have hsum_zero : ∫ z : EuclideanSpace ℝ (Fin n),
      (-(fderiv ℝ ρδ (x - z) (Xj z)) +
        ρδ (x - z) * ∑ i : Fin n, fderiv ℝ (fun w ↦ Xj w i) z (EuclideanSpace.single i 1)) = 0 := by
    simp_rw [hpt_sum]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hterm i).1]
    exact Finset.sum_eq_zero fun i _ ↦ (hterm i).2
  have hcomp : Integrable ((fun z : EuclideanSpace ℝ (Fin n) ↦ -(fderiv ℝ ρδ (x - z) (Xj z)) +
      ρδ (x - z) * ∑ i : Fin n, fderiv ℝ (fun w ↦ Xj w i) z (EuclideanSpace.single i 1)) ∘
        fun y ↦ x - y) volume :=
    ((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
      (Homeomorph.subLeft x).measurableEmbedding).mpr hsum_int
  refine ⟨hcomp.congr (Eventually.of_forall fun y ↦ by
    dsimp only [Function.comp_apply]; rw [sub_sub_cancel]), ?_⟩
  rw [← hsum_zero, ← MeasureTheory.integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [sub_sub_cancel]

private lemma classicalXGrad_mollifyScalar_eq_integral
    (hWU : CompactlyContained W U) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u U)
    {δ : ℝ} (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin n)} (j : Fin m) :
    let ρδ := rescaledMollifier (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) δ
    classicalXGrad X (mollifyScalar W δ u) x j =
      ∫ y : EuclideanSpace ℝ (Fin n), W.indicator u (x - y) * fderiv ℝ ρδ y (X j x) := by
  intro ρδ
  have hρ_supp : ∀ y : EuclideanSpace ℝ (Fin n), 1 ≤ ‖y‖ → normalizedRadialBump y = 0 :=
    fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρδ := contDiff_rescaledMollifier δ contDiff_normalizedRadialBump
  have hρ_cs : HasCompactSupport ρδ := hasCompactSupport_rescaledMollifier hδ hρ_supp
  have hfd_cs : HasCompactSupport (fderiv ℝ ρδ) := hρ_cs.fderiv ℝ
  have hfd_cont : Continuous (fderiv ℝ ρδ) := (hρ_cd.of_le (by simp)).continuous_fderiv one_ne_zero
  have htsupp_ρ : tsupport ρδ ⊆ Metric.closedBall 0 δ :=
    closure_minimal ((support_rescaledMollifier_subset_ball hδ hρ_supp).trans
      Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  have hsupp_fd : tsupport (fderiv ℝ ρδ) ⊆ Metric.closedBall 0 δ :=
    (tsupport_fderiv_subset ℝ).trans htsupp_ρ
  have hu_ind_loc : LocallyIntegrable (W.indicator u) volume :=
    locallyIntegrable_indicator_of_continuousOn hWU hu
  have hu_sub_cb : IntegrableOn (fun y ↦ W.indicator u (x - y)) (Metric.closedBall 0 δ) volume := by
    have hpre : (fun y : EuclideanSpace ℝ (Fin n) ↦ x - y) ⁻¹' Metric.closedBall x δ =
        Metric.closedBall 0 δ := by ext y; simp [Metric.mem_closedBall, dist_eq_norm]
    rw [IntegrableOn, ← hpre]
    exact ((Measure.measurePreserving_sub_left volume x).integrableOn_comp_preimage
      (Homeomorph.subLeft x).measurableEmbedding).mpr
      (hu_ind_loc.integrableOn_isCompact (isCompact_closedBall x δ))
  rw [classicalXGrad_apply, mollifyScalar_def,
    fderiv_radialMollification_eq_integral hδ hρ_supp (contDiff_normalizedRadialBump (n := 1))
      hu_ind_loc x]
  have hint_f : Integrable (fun y ↦ W.indicator u (x - y) • fderiv ℝ ρδ y) volume := by
    obtain ⟨M, hM⟩ := hfd_cs.exists_bound_of_continuous hfd_cont
    refine Integrable.mono' (hu_sub_cb.integrable_indicator
      Metric.isClosed_closedBall.measurableSet |>.norm.const_mul M)
      ((hu_ind_loc.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).smul
        hfd_cont.aestronglyMeasurable) ?_
    filter_upwards with y
    by_cases hy : y ∈ Metric.closedBall 0 δ
    · rw [norm_smul, Real.norm_eq_abs, Set.indicator_of_mem hy, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM y) (abs_nonneg _)
    · have hnot : y ∉ tsupport (fderiv ℝ ρδ) := fun hm ↦ hy (hsupp_fd hm)
      have hfd0 : fderiv ℝ ρδ y = 0 := image_eq_zero_of_notMem_tsupport hnot
      rw [hfd0, smul_zero, norm_zero]
      exact mul_nonneg (by have := norm_nonneg (fderiv ℝ ρδ 0); exact (hM 0).trans' this)
        (norm_nonneg _)
  rw [ContinuousLinearMap.integral_apply hint_f (X j x)]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [smul_eq_mul])

private lemma mollifyVec_eq_setIntegral_test
    (hU : IsOpen U) (hWU : CompactlyContained W U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {δ : ℝ} (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin n)} (hball_W : Metric.closedBall x δ ⊆ W)
    (j : Fin m) :
    let ρδ := rescaledMollifier (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) δ
    let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
      fun z ↦ ρδ (x - z) • EuclideanSpace.single j (1 : ℝ)
    mollifyVec W δ g x j = ∫ x' in U, ⟪g x', φ x'⟫_ℝ := by
  intro ρδ φ
  have hpt : ∀ x' ∈ U, ⟪g x', φ x'⟫_ℝ = ρδ (x - x') * g x' j := fun x' _ ↦ by
    simp [φ, PiLp.inner_apply, mul_comm]
  rw [setIntegral_congr_fun hU.measurableSet hpt,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x' hx' ↦ by
      have hnot : x' ∉ Metric.closedBall x δ := fun hm ↦ hx' (hWU.subset (hball_W hm))
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hnot; push Not at hnot
      have hρ0 : ρδ (x - x') = 0 := rescaled_bump_eq_zero hδ hnot.le
      simp [hρ0])]
  rw [mollifyVec_apply, mollifyScalar_apply, radialMollification_apply]
  have hsub_g : ∫ y, W.indicator (fun z ↦ g z j) (x - y) * ρδ y =
      ∫ y, W.indicator (fun z ↦ g z j) y * ρδ (x - y) := by
    have h1 := MeasureTheory.integral_sub_left_eq_self
      (fun y ↦ W.indicator (fun z ↦ g z j) (x - y) * ρδ y) volume x
    simpa [sub_sub_cancel] using h1.symm
  rw [hsub_g]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ Metric.closedBall x δ
  · simp [Set.indicator_of_mem (hball_W hy), mul_comm]
  · rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hy; push Not at hy
    have hρ0 : ρδ (x - y) = 0 := rescaled_bump_eq_zero hδ hy.le
    rw [hρ0, mul_zero, zero_mul]

private lemma neg_setIntegral_mul_horizDiv_rescaled_bump
    (hU : IsOpen U) (hX : ∀ j, LocallyLipschitzOn U (X j))
    (hWU : CompactlyContained W U) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    {δ : ℝ} (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin n)} (hball_W : Metric.closedBall x δ ⊆ W)
    (j : Fin m) :
    let ρδ := rescaledMollifier (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) δ
    let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
      fun z ↦ ρδ (x - z) • EuclideanSpace.single j (1 : ℝ)
    (-∫ z in U, u z * horizDiv X φ z) =
      ∫ y : EuclideanSpace ℝ (Fin n), W.indicator u (x - y) *
        (fderiv ℝ ρδ y (X j (x - y)) -
          ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) (x - y)
            (EuclideanSpace.single i 1)) := by
  intro ρδ φ
  obtain ⟨hρ_cd, hρ_cs, htsupp_ρ⟩ := rescaled_bump_props hδ
  have hsupp_fd : tsupport (fderiv ℝ ρδ) ⊆ Metric.closedBall 0 δ :=
    (tsupport_fderiv_subset ℝ).trans htsupp_ρ
  have hdiv_φ_ae : ∀ᵐ z ∂(volume.restrict U), horizDiv X φ z =
      -(fderiv ℝ ρδ (x - z) (X j z)) +
        ρδ (x - z) * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) z (EuclideanSpace.single i 1) := by
    rw [ae_restrict_iff' hU.measurableSet]
    filter_upwards [(hX j).ae_differentiableAt_of_mem hU] with z hz_diff hzU
    have hz_d : DifferentiableAt ℝ (X j) z := hz_diff hzU
    rw [horizDiv_def]
    have hterm : ∀ i : Fin n,
        fderiv ℝ (fun y ↦ ∑ j' : Fin m, φ y j' * X j' y i) z (EuclideanSpace.single i 1) =
        -(fderiv ℝ ρδ (x - z) (EuclideanSpace.single i 1)) * X j z i +
          ρδ (x - z) * fderiv ℝ (fun w ↦ X j w i) z (EuclideanSpace.single i 1) := fun i ↦ by
      have heq_fn : (fun y ↦ ∑ j' : Fin m, φ y j' * X j' y i) =
          fun y ↦ ρδ (x - y) * X j y i := by ext y; simp [φ]
      rw [heq_fn]
      have h1 : HasFDerivAt (fun y ↦ ρδ (x - y)) (-(fderiv ℝ ρδ (x - z))) z := by
        have hs : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ x - y)
            (-ContinuousLinearMap.id ℝ _) z := (hasFDerivAt_id z).const_sub x
        have hcomp := ((hρ_cd.differentiable (by simp) (x - z)).hasFDerivAt).comp z hs
        change HasFDerivAt (ρδ ∘ fun y ↦ x - y) _ z; convert hcomp using 1; ext v; simp [ρδ]
      have h2 : DifferentiableAt ℝ (fun w ↦ X j w i) z :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).differentiableAt.comp z hz_d
      have hfd := fderiv_fun_mul h1.differentiableAt h2
      rw [h1.fderiv] at hfd
      rw [hfd, add_apply, smul_apply, smul_apply, neg_apply, smul_eq_mul, smul_eq_mul]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    have hdecomp : X j z = ∑ i : Fin n, (X j z i) • EuclideanSpace.single i (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    conv_rhs => rw [hdecomp]
    simp [map_sum, map_smul, Finset.sum_neg_distrib, mul_comm]
  have hcongr : ∫ z in U, u z * horizDiv X φ z =
      ∫ z in U, u z * (-(fderiv ℝ ρδ (x - z) (X j z)) +
        ρδ (x - z) * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) z (EuclideanSpace.single i 1)) :=
    integral_congr_ae (hdiv_φ_ae.mono fun z hz ↦ by dsimp only; rw [hz])
  rw [hcongr, setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ by
    have hnot : z ∉ Metric.closedBall x δ := fun hm ↦ hz (hWU.subset (hball_W hm))
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hnot; push Not at hnot
    have hρ0 : ρδ (x - z) = 0 := rescaled_bump_eq_zero hδ hnot.le
    have hnot_fd : x - z ∉ tsupport (fderiv ℝ ρδ) := fun hm ↦
      hnot.not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hsupp_fd hm)
    simp [hρ0, image_eq_zero_of_notMem_tsupport hnot_fd])]
  rw [← MeasureTheory.integral_sub_left_eq_self
    (fun z ↦ u z * (-(fderiv ℝ ρδ (x - z) (X j z)) +
      ρδ (x - z) * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) z (EuclideanSpace.single i 1)))
    volume x, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ Metric.closedBall 0 δ
  · have hyx : x - y ∈ W := hball_W (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy)
    rw [Set.indicator_of_mem hyx, sub_sub_cancel]; ring
  · have hnot_fd : y ∉ tsupport (fderiv ℝ ρδ) := fun hm ↦ hy (hsupp_fd hm)
    rw [Metric.mem_closedBall, dist_zero_right] at hy; push Not at hy
    have hρ0 : ρδ y = 0 := rescaled_bump_eq_zero hδ hy.le
    have hfd0 : fderiv ℝ ρδ y = 0 := image_eq_zero_of_notMem_tsupport hnot_fd
    rw [sub_sub_cancel, hρ0, hfd0, zero_apply, zero_mul, neg_zero, add_zero, mul_zero,
      neg_zero, sub_zero, mul_zero]

private lemma friedrichs_commutator_identity_of_locallyLipschitzOn
    (hU : IsOpen U) (hX : ∀ j, LocallyLipschitzOn U (X j))
    (hWU : CompactlyContained W U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hwg : HasWeakXGradOn X U u g)
    {δ δ₀ : ℝ} (hδ₀ : Metric.cthickening δ₀ (closure V) ⊆ W) (hδ : 0 < δ) (hδ_lt : δ < δ₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V) (j : Fin m) :
    classicalXGrad X (mollifyScalar W δ u) x j - mollifyVec W δ g x j =
      ∫ y : EuclideanSpace ℝ (Fin n), (u (x - y) - u x) *
        (fderiv ℝ (rescaledMollifier normalizedRadialBump δ) y (X j x - X j (x - y)) +
          rescaledMollifier normalizedRadialBump δ y *
            ∑ i : Fin n, fderiv ℝ (fun z ↦ X j z i) (x - y) (EuclideanSpace.single i 1)) := by
  let ρδ : EuclideanSpace ℝ (Fin n) → ℝ := rescaledMollifier normalizedRadialBump δ
  obtain ⟨hρ_cd, hρ_cs, htsupp_ρ⟩ := rescaled_bump_props hδ
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun z ↦ ρδ (x - z) • EuclideanSpace.single j (1 : ℝ)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    ((hρ_cd.comp (contDiff_const.sub contDiff_id)).of_le (by simp)).smul contDiff_const
  have hφ_cs : HasCompactSupport φ := (hρ_cs.comp_homeomorph (Homeomorph.subLeft x)).smul_right
  have hball_W : Metric.closedBall x δ ⊆ W := fun z hz ↦ hδ₀ <|
    Metric.mem_cthickening_of_dist_le z x δ₀ (closure V) (subset_closure hx)
      ((Metric.mem_closedBall.mp hz).trans hδ_lt.le)
  have hφ_supp : tsupport φ ⊆ U := fun z hz ↦ by
    have hz1 := tsupport_smul_subset_left (fun z ↦ ρδ (x - z))
      (fun _ ↦ EuclideanSpace.single j (1 : ℝ)) hz
    have hz2 := tsupport_comp_subset_preimage ρδ (f := fun z ↦ x - z) (by fun_prop) hz1
    have hzb : z ∈ Metric.closedBall x δ := by
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using htsupp_ρ hz2
    exact hWU.subset (hball_W hzb)
  have hweak := hwg.2.2 φ hφ_cd hφ_cs hφ_supp
  have hu_ind_loc : LocallyIntegrable (W.indicator u) volume :=
    locallyIntegrable_indicator_of_continuousOn hWU hu
  have hfd_cs : HasCompactSupport (fderiv ℝ ρδ) := hρ_cs.fderiv ℝ
  have hfd_cont : Continuous (fderiv ℝ ρδ) := (hρ_cd.of_le (by simp)).continuous_fderiv one_ne_zero
  have hsupp_fd : tsupport (fderiv ℝ ρδ) ⊆ Metric.closedBall 0 δ :=
    (tsupport_fderiv_subset ℝ).trans htsupp_ρ
  have hu_sub_cb : IntegrableOn (fun y ↦ W.indicator u (x - y)) (Metric.closedBall 0 δ) volume := by
    have hpre : (fun y : EuclideanSpace ℝ (Fin n) ↦ x - y) ⁻¹' Metric.closedBall x δ =
        Metric.closedBall 0 δ := by ext y; simp [Metric.mem_closedBall, dist_eq_norm]
    rw [IntegrableOn, ← hpre]
    exact ((Measure.measurePreserving_sub_left volume x).integrableOn_comp_preimage
      (Homeomorph.subLeft x).measurableEmbedding).mpr
      (hu_ind_loc.integrableOn_isCompact (isCompact_closedBall x δ))
  have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ ρδ y (X j x)) volume :=
    ((hfd_cont.clm_apply continuous_const).integrable_of_hasCompactSupport
      (hfd_cs.mono fun y hy ↦ by
        rw [Function.mem_support] at hy ⊢; intro h0; apply hy; simp [h0]))
  obtain ⟨hint2, h2_zero⟩ := integral_div_rescaled_bump_X_eq_zero hU (hX j) hWU hδ hball_W
  let D : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    fderiv ℝ ρδ y (X j x - X j (x - y)) +
      ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) (x - y) (EuclideanSpace.single i 1)
  have hint_D : Integrable D volume := by
    refine (hint1.add hint2).congr (Eventually.of_forall fun y ↦ ?_)
    simp only [D, Pi.add_apply, map_sub]; ring
  have hzero_const : ∫ y : EuclideanSpace ℝ (Fin n), u x * D y = 0 := by
    have h1 : ∫ y : EuclideanSpace ℝ (Fin n), fderiv ℝ ρδ y (X j x) = 0 := by
      rw [← ContinuousLinearMap.integral_apply (hfd_cont.integrable_of_hasCompactSupport hfd_cs)
        (X j x), hρ_cs.integral_fderiv_eq_zero (hρ_cd.of_le (by simp)), zero_apply]
    have hD_zero : ∫ y : EuclideanSpace ℝ (Fin n), D y = 0 := by
      have hadd := integral_add hint1 hint2
      rw [h1, h2_zero, add_zero] at hadd
      rw [← hadd]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by
        simp only [D, map_sub]; ring)
    rw [integral_const_mul, hD_zero, mul_zero]
  have hint_u1 : Integrable (fun y ↦ W.indicator u (x - y) * fderiv ℝ ρδ y (X j x)) volume := by
    obtain ⟨M, hM⟩ := hfd_cs.exists_bound_of_continuous hfd_cont
    refine Integrable.mono' ((hu_sub_cb.integrable_indicator
      Metric.isClosed_closedBall.measurableSet).norm.const_mul (M * ‖X j x‖))
      ((hu_ind_loc.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).mul
        (hfd_cont.clm_apply continuous_const).aestronglyMeasurable) ?_
    filter_upwards with y
    by_cases hy : y ∈ Metric.closedBall 0 δ
    · rw [Set.indicator_of_mem hy]
      have h1 : ‖fderiv ℝ ρδ y (X j x)‖ ≤ M * ‖X j x‖ :=
        ((fderiv ℝ ρδ y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _))
      calc ‖W.indicator u (x - y) * fderiv ℝ ρδ y (X j x)‖
          = ‖W.indicator u (x - y)‖ * ‖fderiv ℝ ρδ y (X j x)‖ := norm_mul _ _
        _ ≤ ‖W.indicator u (x - y)‖ * (M * ‖X j x‖) :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = (M * ‖X j x‖) * ‖W.indicator u (x - y)‖ := mul_comm _ _
    · have hnot : y ∉ tsupport (fderiv ℝ ρδ) := fun hm ↦ hy (hsupp_fd hm)
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_apply, mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg ((norm_nonneg _).trans (hM 0)) (norm_nonneg _)) (norm_nonneg _)
  let K₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    fderiv ℝ ρδ y (X j (x - y)) -
      ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) (x - y) (EuclideanSpace.single i 1)
  have hint_K₂ : Integrable K₂ volume :=
    hint2.neg.congr (Eventually.of_forall fun y ↦ by simp only [K₂, Pi.neg_apply]; ring)
  have hint_u2 : Integrable (fun y ↦ W.indicator u (x - y) * K₂ y) volume := by
    obtain ⟨Bu, hBu⟩ := hWU.isCompact_closure.exists_bound_of_continuousOn
      (hu.mono hWU.closure_subset)
    let B0 : ℝ := max Bu 0
    have hu_meas : AEStronglyMeasurable (fun y ↦ W.indicator u (x - y)) volume :=
      hu_ind_loc.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
    refine Integrable.mono' (hint_K₂.norm.const_mul B0) (hu_meas.mul hint_K₂.aestronglyMeasurable)
      ?_
    filter_upwards with y
    have h_ind_le : ‖W.indicator u (x - y)‖ ≤ B0 := by
      by_cases hyW : x - y ∈ W
      · rw [Set.indicator_of_mem hyW]
        exact (hBu (x - y) (subset_closure hyW)).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hyW, norm_zero]
        exact le_max_right _ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right h_ind_le (norm_nonneg _)
  have hint_const : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ u x * D y) volume :=
    hint_D.const_mul (u x)
  have hdiff1 : (∫ y : EuclideanSpace ℝ (Fin n), W.indicator u (x - y) * fderiv ℝ ρδ y (X j x)) -
      ∫ y : EuclideanSpace ℝ (Fin n), W.indicator u (x - y) * K₂ y =
      ∫ y : EuclideanSpace ℝ (Fin n),
        (W.indicator u (x - y) * fderiv ℝ ρδ y (X j x) - W.indicator u (x - y) * K₂ y) :=
    (integral_sub hint_u1 hint_u2).symm
  have hdiff2 : (∫ y : EuclideanSpace ℝ (Fin n),
        (W.indicator u (x - y) * fderiv ℝ ρδ y (X j x) - W.indicator u (x - y) * K₂ y)) -
      ∫ y : EuclideanSpace ℝ (Fin n), u x * D y =
      ∫ y : EuclideanSpace ℝ (Fin n),
        ((W.indicator u (x - y) * fderiv ℝ ρδ y (X j x) - W.indicator u (x - y) * K₂ y) -
          u x * D y) :=
    (integral_sub (hint_u1.sub hint_u2) hint_const).symm
  rw [classicalXGrad_mollifyScalar_eq_integral hWU hu hδ j,
    mollifyVec_eq_setIntegral_test hU hWU hδ hball_W j, hweak,
    neg_setIntegral_mul_horizDiv_rescaled_bump hU hX hWU u hδ hball_W j, hdiff1]
  rw [← sub_zero (∫ y : EuclideanSpace ℝ (Fin n),
      (W.indicator u (x - y) * fderiv ℝ ρδ y (X j x) - W.indicator u (x - y) * K₂ y)),
    ← hzero_const, hdiff2]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [D, K₂]
  by_cases hy : y ∈ Metric.closedBall 0 δ
  · have hyx : x - y ∈ W := hball_W (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy)
    simp only [Set.indicator_of_mem hyx, map_sub]; ring
  · have hnot_fd : y ∉ tsupport (fderiv ℝ ρδ) := fun hm ↦ hy (hsupp_fd hm)
    rw [Metric.mem_closedBall, dist_zero_right] at hy; push Not at hy
    have hρ0 : rescaledMollifier normalizedRadialBump δ y = 0 := rescaled_bump_eq_zero hδ hy.le
    have hfd0 : fderiv ℝ ρδ y = 0 := image_eq_zero_of_notMem_tsupport hnot_fd
    simp only [ρδ, hρ0, hfd0, zero_apply, zero_mul, mul_zero, add_zero, sub_self]

private lemma osc_modulus_properties
    (hWU : CompactlyContained W U) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u U) :
    let osc : ℝ → ℝ := fun δ ↦ sSup { r : ℝ | ∃ y ∈ closure W, ∃ z ∈ closure W,
      ‖y - z‖ ≤ δ ∧ r = |u y - u z| }
    (∀ δ > 0, 0 ≤ osc δ) ∧ MonotoneOn osc (Set.Ioi 0) ∧ Tendsto osc (𝓝[>] 0) (𝓝 0) := by
  intro osc
  have hK_c : IsCompact (closure W) := hWU.isCompact_closure
  have huc : UniformContinuousOn u (closure W) :=
    hK_c.uniformContinuousOn_of_continuous (hu.mono hWU.closure_subset)
  have hbdd_osc : ∀ δ : ℝ, BddAbove { r : ℝ | ∃ y ∈ closure W, ∃ z ∈ closure W,
      ‖y - z‖ ≤ δ ∧ r = |u y - u z| } := fun δ ↦ by
    obtain ⟨Bu, hBu⟩ := hK_c.exists_bound_of_continuousOn (hu.mono hWU.closure_subset)
    exact ⟨2 * Bu, fun r ⟨y, hy, z, hz, _, hr⟩ ↦ by
      rw [hr]; calc |u y - u z| ≤ ‖u y‖ + ‖u z‖ := abs_sub _ _
        _ ≤ Bu + Bu := add_le_add (hBu y hy) (hBu z hz)
        _ = 2 * Bu := by ring⟩
  have hnonneg : ∀ δ > 0, 0 ≤ osc δ := fun δ hδ ↦ by
    by_cases hWne : (closure W).Nonempty
    · obtain ⟨y₀, hy₀⟩ := hWne
      exact le_csSup (hbdd_osc δ) ⟨y₀, hy₀, y₀, hy₀, by simp [hδ.le], by simp⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hWne
      have he : { r : ℝ | ∃ y ∈ closure W, ∃ z ∈ closure W,
          ‖y - z‖ ≤ δ ∧ r = |u y - u z| } = ∅ := by ext r; simp [hWne]
      simp [osc, he]
  have hmono : MonotoneOn osc (Set.Ioi 0) := fun δ₁ hδ₁ δ₂ _ h12 ↦ by
    have hδ₁_pos : 0 < δ₁ := hδ₁
    by_cases hWne : (closure W).Nonempty
    · obtain ⟨y₀, hy₀⟩ := hWne
      refine csSup_le_csSup (hbdd_osc δ₂) ⟨0, y₀, hy₀, y₀, hy₀, by simp [hδ₁_pos.le], by simp⟩ ?_
      rintro r ⟨y, hy, z, hz, hle, rfl⟩
      exact ⟨y, hy, z, hz, hle.trans h12, rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hWne
      have he : ∀ d, { r : ℝ | ∃ y ∈ closure W, ∃ z ∈ closure W,
          ‖y - z‖ ≤ d ∧ r = |u y - u z| } = ∅ := fun d ↦ by ext r; simp [hWne]
      simp [osc, he]
  have htend : Tendsto osc (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨η, hη, hη_unif⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
    refine ⟨η, hη, fun {δ} hδ hlt ↦ ?_⟩
    have hδ_pos : 0 < δ := hδ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg δ hδ_pos)]
    by_cases hWne : (closure W).Nonempty
    · obtain ⟨y₀, hy₀⟩ := hWne
      have hmem0 : (0 : ℝ) ∈ { r : ℝ | ∃ y ∈ closure W, ∃ z ∈ closure W,
          ‖y - z‖ ≤ δ ∧ r = |u y - u z| } :=
        ⟨y₀, hy₀, y₀, hy₀, by simp [hδ_pos.le], by simp⟩
      refine (csSup_le ⟨0, hmem0⟩ ?_).trans_lt (half_lt_self hε)
      rintro r ⟨y, hy, z, hz, hyz, rfl⟩
      have hdist : dist y z < η := by
        rw [dist_eq_norm]
        exact hyz.trans_lt (by simpa [Real.dist_eq, abs_of_nonneg hδ_pos.le] using hlt)
      exact (hη_unif y hy z hz hdist).le
    · rw [Set.not_nonempty_iff_eq_empty] at hWne
      have he : { r : ℝ | ∃ y ∈ closure W, ∃ z ∈ closure W,
          ‖y - z‖ ≤ δ ∧ r = |u y - u z| } = ∅ := by ext r; simp [hWne]
      dsimp only [osc]
      rw [he, Real.sSup_empty]
      exact hε
  exact ⟨hnonneg, hmono, htend⟩

private lemma abs_commutator_coord_le
    (hU : IsOpen U) (hX : ∀ j, LocallyLipschitzOn U (X j))
    (hVW : CompactlyContained V W) (hWU : CompactlyContained W U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hwg : HasWeakXGradOn X U u g)
    {LX : Fin m → ℝ≥0}
    (hLX : ∀ j, ∀ y ∈ closure W, ∀ z ∈ closure W, ‖X j y - X j z‖ ≤ LX j * ‖y - z‖)
    {DX : Fin m → ℝ}
    (hDX : ∀ j, ∀ y ∈ W,
      |∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) y (EuclideanSpace.single i 1)| ≤ DX j)
    {δ δ₀ : ℝ} (hδ₀W : Metric.cthickening δ₀ (closure V) ⊆ W)
    (hδ_pos : 0 < δ) (hδ_lt : δ < δ₀) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V) (j : Fin m) :
    let osc : ℝ → ℝ := fun d ↦ sSup { r : ℝ | ∃ y ∈ closure W, ∃ z ∈ closure W,
      ‖y - z‖ ≤ d ∧ r = |u y - u z| }
    let C1 : ℝ := mollifierFirstDerivConst (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ)
    |classicalXGrad X (mollifyScalar W δ u) x j - mollifyVec W δ g x j| ≤
      osc δ * ((LX j : ℝ) * C1 + DX j) := by
  intro osc C1
  rw [friedrichs_commutator_identity_of_locallyLipschitzOn hU hX hWU hu hwg hδ₀W hδ_pos hδ_lt hx j]
  have hball_W : Metric.closedBall x δ ⊆ W := fun z hz ↦ hδ₀W <|
    Metric.mem_cthickening_of_dist_le z x δ₀ (closure V) (subset_closure hx)
      ((Metric.mem_closedBall.mp hz).trans hδ_lt.le)
  let ρδ : EuclideanSpace ℝ (Fin n) → ℝ := rescaledMollifier normalizedRadialBump δ
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρδ := contDiff_rescaledMollifier δ contDiff_normalizedRadialBump
  have hρ_cs : HasCompactSupport ρδ := hasCompactSupport_rescaledMollifier hδ_pos
    (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm)
  have hfd_cont : Continuous (fderiv ℝ ρδ) :=
    (hρ_cd.of_le (by simp)).continuous_fderiv one_ne_zero
  have hfd_cs : HasCompactSupport (fderiv ℝ ρδ) := hρ_cs.fderiv ℝ
  have htsupp_ρ : tsupport ρδ ⊆ Metric.closedBall 0 δ :=
    closure_minimal ((support_rescaledMollifier_subset_ball hδ_pos
      (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm)).trans
        Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  have hsupp_fd : tsupport (fderiv ℝ ρδ) ⊆ Metric.closedBall 0 δ :=
    (tsupport_fderiv_subset ℝ).trans htsupp_ρ
  have hosc_nn : 0 ≤ osc δ := (osc_modulus_properties hWU hu).1 δ hδ_pos
  let B : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    osc δ * ((LX j : ℝ) * δ * ‖fderiv ℝ ρδ y‖ + DX j * ρδ y)
  have hB_int : Integrable B volume :=
    (((hfd_cont.norm.integrable_of_hasCompactSupport hfd_cs.norm).const_mul
      ((LX j : ℝ) * δ)).add ((hρ_cd.continuous.integrable_of_hasCompactSupport
        hρ_cs).const_mul (DX j))).const_mul (osc δ)
  have hpt_bound : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖(u (x - y) - u x) * (fderiv ℝ ρδ y (X j x - X j (x - y)) +
        ρδ y * ∑ i : Fin n, fderiv ℝ (fun z ↦ X j z i) (x - y)
          (EuclideanSpace.single i 1))‖ ≤ B y := fun y ↦ by
    by_cases hy : y ∈ Metric.closedBall 0 δ
    · have hy_norm : ‖y‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
      have hxy_in_W : x - y ∈ W := hball_W (by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hy_norm)
      have hxyW : x - y ∈ closure W := subset_closure hxy_in_W
      have hxW : x ∈ closure W := subset_closure (hVW.closure_subset (subset_closure hx))
      have hu_osc : |u (x - y) - u x| ≤ osc δ := by
        obtain ⟨Bu, hBu⟩ := hWU.isCompact_closure.exists_bound_of_continuousOn
          (hu.mono hWU.closure_subset)
        have hBu' : BddAbove { r : ℝ | ∃ y ∈ closure W, ∃ z ∈ closure W,
            ‖y - z‖ ≤ δ ∧ r = |u y - u z| } :=
          ⟨2 * Bu, fun r ⟨y', hy', z', hz', _, hr⟩ ↦ by
            rw [hr]; calc |u y' - u z'| ≤ ‖u y'‖ + ‖u z'‖ := abs_sub _ _
              _ ≤ Bu + Bu := add_le_add (hBu y' hy') (hBu z' hz')
              _ = 2 * Bu := by ring⟩
        exact le_csSup hBu' ⟨x - y, hxyW, x, hxW, by simpa [norm_neg] using hy_norm, rfl⟩
      have hX_diff : ‖X j x - X j (x - y)‖ ≤ (LX j : ℝ) * δ :=
        (hLX j x hxW (x - y) hxyW).trans <|
          mul_le_mul_of_nonneg_left (by simpa [sub_sub_cancel] using hy_norm) (LX j).coe_nonneg
      have hdiv_le : |∑ i : Fin n, fderiv ℝ (fun z ↦ X j z i) (x - y)
          (EuclideanSpace.single i 1)| ≤ DX j := hDX j (x - y) hxy_in_W
      have hkern_le : ‖fderiv ℝ ρδ y (X j x - X j (x - y)) +
          ρδ y * ∑ i : Fin n, fderiv ℝ (fun z ↦ X j z i) (x - y)
            (EuclideanSpace.single i 1)‖ ≤
          (LX j : ℝ) * δ * ‖fderiv ℝ ρδ y‖ + DX j * ρδ y := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine ((fderiv ℝ ρδ y).le_opNorm _).trans ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hX_diff (norm_nonneg _)
        · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
            (rescaled_bump_nonneg hδ_pos.le y)]
          have hm := mul_le_mul_of_nonneg_left hdiv_le (rescaled_bump_nonneg hδ_pos.le y)
          linarith
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul hu_osc hkern_le (norm_nonneg _) hosc_nn
    · have hnot_fd : y ∉ tsupport (fderiv ℝ ρδ) := fun hm ↦ hy (hsupp_fd hm)
      rw [Metric.mem_closedBall, dist_zero_right] at hy; push Not at hy
      have hρ0 : ρδ y = 0 := rescaled_bump_eq_zero hδ_pos hy.le
      have hfd0 : fderiv ℝ ρδ y = 0 := image_eq_zero_of_notMem_tsupport hnot_fd
      simp [B, hρ0, hfd0]
  have hB_int_val : ∫ y : EuclideanSpace ℝ (Fin n), B y = osc δ * ((LX j : ℝ) * C1 + DX j) := by
    simp only [B, integral_const_mul]
    have h1 : Integrable (fun y ↦ ‖fderiv ℝ ρδ y‖) volume :=
      hfd_cont.norm.integrable_of_hasCompactSupport hfd_cs.norm
    have h2 : Integrable ρδ volume := hρ_cd.continuous.integrable_of_hasCompactSupport hρ_cs
    rw [integral_add (h1.const_mul ((LX j : ℝ) * δ)) (h2.const_mul (DX j)),
      integral_const_mul, integral_const_mul, fderiv_rescaled_bump_integral_eq δ hδ_pos,
      integral_rescaled_bump_eq_one hδ_pos]
    congr 1
    have hne : δ ≠ 0 := hδ_pos.ne'
    calc (LX j : ℝ) * δ * (δ⁻¹ * C1) + DX j * 1
        = (LX j : ℝ) * (δ * δ⁻¹) * C1 + DX j := by ring
      _ = (LX j : ℝ) * C1 + DX j := by rw [mul_inv_cancel₀ hne, mul_one]
  exact (norm_integral_le_of_norm_le hB_int (Eventually.of_forall hpt_bound)).trans_eq hB_int_val

/-- Uniform Friedrichs commutator estimate for locally Lipschitz vector fields: if `u` is
continuous on `U` with weak horizontal gradient `g`, each `X_j` is locally Lipschitz on `U`, and
`V ⋐ W ⋐ U`, then there exist `δ₀ > 0` and a nonnegative monotone modulus `w` with
`w(δ) → 0` as `δ → 0⁺` such that
`‖classicalXGrad X (mollifyScalar W δ u) x - mollifyVec W δ g x‖ ≤ w δ` for all `x ∈ V` and
`δ ∈ (0, δ₀)`. -/
theorem exists_friedrichs_commutator_modulus_of_locallyLipschitzOn
    (hU : IsOpen U) (hX : ∀ j, LocallyLipschitzOn U (X j))
    (hVW : CompactlyContained V W) (hWU : CompactlyContained W U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hwg : HasWeakXGradOn X U u g) :
    ∃ δ₀ > 0, ∃ w : ℝ → ℝ, (∀ δ > 0, 0 ≤ w δ) ∧ MonotoneOn w (Set.Ioi 0) ∧
      Tendsto w (𝓝[>] 0) (𝓝 0) ∧
      ∀ δ ∈ Set.Ioo 0 δ₀, ∀ x ∈ V,
        ‖classicalXGrad X (mollifyScalar W δ u) x - mollifyVec W δ g x‖ ≤ w δ := by
  obtain ⟨δ₀, hδ₀, hδ₀W⟩ := hVW.isCompact_closure.exists_cthickening_subset_open
    hWU.isOpen hVW.closure_subset
  obtain ⟨LX, hLX, hDX⟩ := exists_lip_and_div_bound_of_locallyLipschitzOn hX hWU
  let DX : Fin m → ℝ := fun j ↦ (n : ℝ) * (LX j : ℝ)
  have hDX0 : ∀ j, 0 ≤ DX j := fun j ↦ mul_nonneg (Nat.cast_nonneg n) (LX j).coe_nonneg
  let C1 : ℝ := mollifierFirstDerivConst (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ)
  let L_max : ℝ := ∑ j : Fin m, (LX j : ℝ)
  let D_max : ℝ := ∑ j : Fin m, DX j
  let C_const : ℝ := Real.sqrt m * (L_max * C1 + D_max)
  let osc : ℝ → ℝ := fun δ ↦ sSup { r : ℝ | ∃ y ∈ closure W, ∃ z ∈ closure W,
    ‖y - z‖ ≤ δ ∧ r = |u y - u z| }
  obtain ⟨hosc_nonneg, hosc_mono, hosc_tend⟩ := osc_modulus_properties hWU hu
  have hC1_nn : 0 ≤ C1 := mollifierFirstDerivConst_nonneg _
  have hL_nn : 0 ≤ L_max := Finset.sum_nonneg fun j' _ ↦ (LX j').coe_nonneg
  have hD_nn : 0 ≤ D_max := Finset.sum_nonneg fun j' _ ↦ hDX0 j'
  have hCconst_nn : 0 ≤ C_const := by positivity
  refine ⟨δ₀, hδ₀, fun δ ↦ C_const * osc δ, fun δ hδ ↦ mul_nonneg hCconst_nn (hosc_nonneg δ hδ),
    fun δ₁ hδ₁ δ₂ hδ₂ h12 ↦ mul_le_mul_of_nonneg_left (hosc_mono hδ₁ hδ₂ h12) hCconst_nn,
    by simpa using (tendsto_const_nhds.mul hosc_tend), fun δ hδ x hx ↦ ?_⟩
  have hcoord_le : ∀ j : Fin m,
      ‖(classicalXGrad X (mollifyScalar W δ u) x - mollifyVec W δ g x) j‖ ≤
      osc δ * (L_max * C1 + D_max) := fun j ↦ by
    rw [PiLp.sub_apply, Real.norm_eq_abs]
    refine (abs_commutator_coord_le hU hX hVW hWU hu hwg hLX hDX hδ₀W hδ.1 hδ.2 hx j).trans ?_
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j' _ ↦ (LX j').coe_nonneg) (Finset.mem_univ j)) hC1_nn)
        (Finset.single_le_sum (fun j' _ ↦ hDX0 j') (Finset.mem_univ j)))
      (hosc_nonneg δ hδ.1)
  have hnonneg_rhs : 0 ≤ osc δ * (L_max * C1 + D_max) :=
    mul_nonneg (hosc_nonneg δ hδ.1) (by positivity)
  have hsq_le : ∑ j : Fin m,
      ‖(classicalXGrad X (mollifyScalar W δ u) x - mollifyVec W δ g x) j‖ ^ 2 ≤
      m * ((osc δ * (L_max * C1 + D_max)) ^ 2) := by
    calc ∑ j : Fin m, ‖(classicalXGrad X (mollifyScalar W δ u) x - mollifyVec W δ g x) j‖ ^ 2
        ≤ ∑ _j : Fin m, (osc δ * (L_max * C1 + D_max)) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ sq_le_sq'
            (by linarith [norm_nonneg ((classicalXGrad X (mollifyScalar W δ u) x -
              mollifyVec W δ g x) j), hnonneg_rhs]) (hcoord_le j)
      _ = m * ((osc δ * (L_max * C1 + D_max)) ^ 2) := by simp
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ j : Fin m,
        ‖(classicalXGrad X (mollifyScalar W δ u) x - mollifyVec W δ g x) j‖ ^ 2)
      ≤ Real.sqrt (m * ((osc δ * (L_max * C1 + D_max)) ^ 2)) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt m * (osc δ * (L_max * C1 + D_max)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hnonneg_rhs]
    _ = C_const * osc δ := by ring

end LocallyLipschitzCommutator

/-! ### 2. Differentiability along horizontal curves (Propositions 2.5 and 2.6) -/

section CurveDiff

variable {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {U : Set (EuclideanSpace ℝ (Fin n))}

private lemma exists_compactlyContained_between_of_isCompact
    {K : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ V W : Set (EuclideanSpace ℝ (Fin n)),
      K ⊆ V ∧ CompactlyContained V W ∧ CompactlyContained W U := by
  obtain ⟨r₁, hr₁, hr₁U⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨r₂, hr₂, hr₂c⟩ := hK.exists_isCompact_cthickening
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let W : Set (EuclideanSpace ℝ (Fin n)) := Metric.thickening r K
  let V : Set (EuclideanSpace ℝ (Fin n)) := Metric.thickening (r / 2) K
  have hcl_W : closure W ⊆ Metric.cthickening r K :=
    closure_minimal (Metric.thickening_subset_cthickening r K) Metric.isClosed_cthickening
  have hWU : CompactlyContained W U := by
    refine ⟨Metric.isOpen_thickening, ?_, ?_⟩
    · exact hr₂c.of_isClosed_subset isClosed_closure
        (hcl_W.trans (Metric.cthickening_mono (min_le_right _ _) K))
    · exact hcl_W.trans ((Metric.cthickening_mono (min_le_left _ _) K).trans hr₁U)
  have hcl_V : closure V ⊆ Metric.cthickening (r / 2) K :=
    closure_minimal (Metric.thickening_subset_cthickening (r / 2) K) Metric.isClosed_cthickening
  have hVW_sub : Metric.cthickening (r / 2) K ⊆ W :=
    Metric.cthickening_subset_thickening' hr (half_lt_self hr) K
  have hVW : CompactlyContained V W := by
    refine ⟨Metric.isOpen_thickening, ?_, hcl_V.trans hVW_sub⟩
    exact hWU.isCompact_closure.of_isClosed_subset isClosed_closure
      ((hcl_V.trans hVW_sub).trans subset_closure)
  exact ⟨V, W, Metric.self_subset_thickening (half_pos hr) K, hVW, hWU⟩

private lemma integrable_rescaled_bump_smul
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWU : CompactlyContained W U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg : LocallyIntegrableOn g U volume) {δ : ℝ} (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : Metric.closedBall x δ ⊆ W) :
    Integrable (fun y ↦ rescaledMollifier normalizedRadialBump δ (x - y) • g y) volume := by
  let ρδ : EuclideanSpace ℝ (Fin n) → ℝ := rescaledMollifier normalizedRadialBump δ
  have hcs := hasCompactSupport_rescaledMollifier hδ
    (fun _ : EuclideanSpace ℝ (Fin n) ↦ normalizedRadialBump_eq_zero_of_one_le_norm)
  have hcont_k : Continuous (fun y ↦ ρδ (x - y)) :=
    ((contDiff_rescaledMollifier δ (contDiff_normalizedRadialBump (n := 0))).continuous).comp
      (continuous_const.sub continuous_id)
  have hcs_k : HasCompactSupport (fun y ↦ ρδ (x - y)) := hcs.comp_homeomorph (Homeomorph.subLeft x)
  have hres_int := (hg.mono_set (hx.trans hWU.subset)).integrableOn_isCompact
    (isCompact_closedBall x δ)
  obtain ⟨M, hM⟩ := hcs_k.exists_bound_of_continuous hcont_k
  have hball_int : IntegrableOn (fun y ↦ ρδ (x - y) • g y) (Metric.closedBall x δ) volume := by
    refine Integrable.mono' (hres_int.norm.const_mul M)
      (hcont_k.aestronglyMeasurable.smul hres_int.aestronglyMeasurable) ?_
    filter_upwards with y
    calc ‖ρδ (x - y) • g y‖ = ‖ρδ (x - y)‖ * ‖g y‖ := norm_smul _ _
      _ ≤ M * ‖g y‖ := mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)
  refine (hball_int.integrable_indicator Metric.isClosed_closedBall.measurableSet).congr
    (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ Metric.closedBall x δ
  · rw [Set.indicator_of_mem hy]
  · have hnot : y ∉ Metric.closedBall x δ := hy
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hnot; push Not at hnot
    rw [Set.indicator_of_notMem hy, rescaled_bump_eq_zero hδ hnot.le, zero_smul]

private lemma norm_mollifyVec_le_of_ae_norm_le
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWU : CompactlyContained W U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg : LocallyIntegrableOn g U volume) {δ : ℝ} (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : Metric.closedBall x δ ⊆ W)
    {L : ℝ} (hae : ∀ᵐ y ∂(volume.restrict W), ‖g y‖ ≤ L) :
    ‖mollifyVec W δ g x‖ ≤ L := by
  rw [mollifyVec_eq_integral_ball hWU hg hδ hx]
  have hae_W : ∀ᵐ y ∂volume, y ∈ W → ‖g y‖ ≤ L :=
    (ae_restrict_iff' hWU.isOpen.measurableSet).mp hae
  have hint_prod := integrable_rescaled_bump_smul hWU hg hδ hx
  have hint_ρ_sub : Integrable (fun y ↦
      rescaledMollifier (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) δ (x - y)) volume :=
    ((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
      (Homeomorph.subLeft x).measurableEmbedding).mpr (integrable_rescaled_bump hδ)
  have hint_rhs : Integrable (fun y ↦
      L * rescaledMollifier normalizedRadialBump δ (x - y)) volume :=
    hint_ρ_sub.const_mul L
  have hle : ∫ y, ‖rescaledMollifier normalizedRadialBump δ (x - y) • g y‖ ≤
      ∫ y, L * rescaledMollifier normalizedRadialBump δ (x - y) := by
    refine integral_mono_ae hint_prod.norm hint_rhs ?_
    filter_upwards [hae_W] with y hyW
    rw [norm_smul, Real.norm_of_nonneg (rescaled_bump_nonneg hδ.le (x - y))]
    by_cases hy : y ∈ Metric.closedBall x δ
    · have hle_L := hyW (hx hy)
      calc rescaledMollifier normalizedRadialBump δ (x - y) * ‖g y‖
          ≤ rescaledMollifier normalizedRadialBump δ (x - y) * L :=
            mul_le_mul_of_nonneg_left hle_L (rescaled_bump_nonneg hδ.le (x - y))
        _ = L * rescaledMollifier normalizedRadialBump δ (x - y) := mul_comm _ _
    · rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hy; push Not at hy
      rw [rescaled_bump_eq_zero hδ hy.le, zero_mul, mul_zero]
  have hint_eq : ∫ y : EuclideanSpace ℝ (Fin n),
      L * rescaledMollifier normalizedRadialBump δ (x - y) = L := by
    rw [integral_const_mul, MeasureTheory.integral_sub_left_eq_self _ volume x,
      integral_rescaled_bump_eq_one hδ, mul_one]
  exact (norm_integral_le_integral_norm _).trans (hle.trans_eq hint_eq)

private lemma mollifyVec_mem_closure_convexHull
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWU : CompactlyContained W U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg : LocallyIntegrableOn g U volume)
    {N : Set (EuclideanSpace ℝ (Fin n))} (hN : volume N = 0)
    {δ r : ℝ} (hδ : 0 < δ) (hδr : δ < r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : Metric.closedBall x δ ⊆ W) :
    mollifyVec W δ g x ∈ closure (convexHull ℝ (g '' ((U ∩ Metric.ball x r) \ N))) := by
  rw [mollifyVec_eq_integral_ball hWU hg hδ hx]
  have hint_ρ_sub : Integrable (fun y ↦
      rescaledMollifier (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) δ (x - y)) volume :=
    ((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
      (Homeomorph.subLeft x).measurableEmbedding).mpr (integrable_rescaled_bump hδ)
  refine integral_smul_mem_closure_convexHull hN
    (fun y ↦ rescaled_bump_nonneg hδ.le (x - y)) (fun y hy ↦ ?_)
    (by rw [MeasureTheory.integral_sub_left_eq_self _ volume x, integral_rescaled_bump_eq_one hδ])
    hint_ρ_sub (integrable_rescaled_bump_smul hWU hg hδ hx)
  have hnot_ball : y ∉ Metric.closedBall x δ := fun hy_cb ↦
    hy ⟨hWU.subset (hx hy_cb), Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy_cb).trans_lt hδr)⟩
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hnot_ball; push Not at hnot_ball
  exact rescaled_bump_eq_zero hδ hnot_ball.le

private lemma coeFn_sum_smul_toLp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} {s : Finset ℕ} {c : ℕ → ℝ} {f : ℕ → ℝ → E}
    (hf : ∀ i, MemLp (f i) 2 μ) :
    ((∑ i ∈ s, c i • (hf i).toLp (f i) : Lp E 2 μ) : ℝ → E) =ᵐ[μ]
      fun t ↦ ∑ i ∈ s, c i • f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero E 2 μ] with t ht; simpa using ht
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (c i • (hf i).toLp (f i))
        (∑ j ∈ s, c j • (hf j).toLp (f j)),
        Lp.coeFn_smul (c i) ((hf i).toLp (f i)), (hf i).coeFn_toLp, ih]
        with t hadd hsmul htoLp hs
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, htoLp, hs]

private lemma ae_tendsto_convexComb_of_weak_Lp
    {a b : ℝ} {v : ℕ → ℝ → EuclideanSpace ℝ (Fin m)}
    {gγ : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℕ → ℕ}
    (hv : ∀ k, MemLp (v k) 2 (volume.restrict (Ioc a b)))
    (hgγ : MemLp gγ 2 (volume.restrict (Ioc a b)))
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 2
      (volume.restrict (Ioc a b))) ((hv (φ k)).toLp (v (φ k))))
      atTop (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 2
        (volume.restrict (Ioc a b))) (hgγ.toLp gγ)))) :
    ∃ (s : ℕ → Finset ℕ) (c : ℕ → ℕ → ℝ) (ψ : ℕ → ℕ),
      (∀ r i, i ∈ s r → 0 ≤ c r i) ∧ (∀ r, ∑ i ∈ s r, c r i = 1) ∧ StrictMono ψ ∧
      ∀ᵐ t ∂volume.restrict (Ioc a b),
        Tendsto (fun r ↦ ∑ i ∈ s (ψ r), c (ψ r) i • v (φ (ψ r + i)) t) atTop (𝓝 (gγ t)) := by
  obtain ⟨s, c, hc_nonneg, hc_sum, hLp_tend⟩ :=
    TauCeti.exists_tendsto_sum_smul_of_tendsto_weak hweak
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hLp_tend).exists_seq_tendsto_ae
  have hS_ae : ∀ r : ℕ,
      ((∑ i ∈ s (ψ r), c (ψ r) i • (hv (φ (ψ r + i))).toLp (v (φ (ψ r + i))) :
        Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ioc a b))) :
        ℝ → EuclideanSpace ℝ (Fin m)) =ᵐ[volume.restrict (Ioc a b)]
      fun t ↦ ∑ i ∈ s (ψ r), c (ψ r) i • v (φ (ψ r + i)) t := fun r ↦
    coeFn_sum_smul_toLp (f := fun i ↦ v (φ (ψ r + i))) (fun i ↦ hv (φ (ψ r + i)))
  refine ⟨s, c, ψ, hc_nonneg, hc_sum, hψ_mono, ?_⟩
  filter_upwards [hψ_ae, ae_all_iff.mpr hS_ae, hgγ.coeFn_toLp] with t ht_lim hS_t hgγ_t
  rw [← hgγ_t]
  exact ht_lim.congr fun r ↦ hS_t r

private lemma ae_mem_subgradient_of_weak_limit
    (hU : IsOpen U) {W : Set (EuclideanSpace ℝ (Fin n))}
    (hWU : CompactlyContained W U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg_loc : LocallyIntegrableOn g U volume)
    (hg_top : ∀ V', CompactlyContained V' U → MemLp g ⊤ (volume.restrict V'))
    {N : Set (EuclideanSpace ℝ (Fin n))} (hN : IsAdmissibleNullSet U g N)
    {a b : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {δ : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ k) (hδ_anti : Antitone δ)
    (hδ_tend : Tendsto δ atTop (𝓝 0))
    (hclosed_W : ∀ k, ∀ t ∈ Ioc a b, Metric.closedBall (γ t) (δ k) ⊆ W)
    {w : ℝ → ℝ} (hw_mono : MonotoneOn w (Set.Ioi 0))
    (hw_tend : Tendsto w (𝓝[>] 0) (𝓝 0))
    {v : ℕ → ℝ → EuclideanSpace ℝ (Fin m)}
    (hcomm : ∀ k, ∀ t ∈ Ioc a b, ‖v k t - mollifyVec W (δ k) g (γ t)‖ ≤ w (δ k))
    {gγ : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hv : ∀ k, MemLp (v k) 2 (volume.restrict (Ioc a b)))
    (hgγ : MemLp gγ 2 (volume.restrict (Ioc a b)))
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 2
      (volume.restrict (Ioc a b))) ((hv (φ k)).toLp (v (φ k))))
      atTop (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 2
        (volume.restrict (Ioc a b))) (hgγ.toLp gγ)))) :
    ∀ᵐ t ∂volume.restrict (Ioc a b), gγ t ∈ subgradient U g N (γ t) := by
  obtain ⟨s, c, ψ, hc_nonneg, hc_sum, hψ_mono, hv_ae⟩ :=
    ae_tendsto_convexComb_of_weak_Lp hv hgγ hweak
  have hw_lim : Tendsto (fun r ↦ w (δ (φ (ψ r)))) atTop (𝓝 0) := by
    have hδ_gt : Tendsto (fun r ↦ δ (φ (ψ r))) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hδ_tend.comp (hφ.tendsto_atTop.comp hψ_mono.tendsto_atTop))
        (Eventually.of_forall fun r ↦ hδ_pos _)
    exact hw_tend.comp hδ_gt
  filter_upwards [hv_ae, ae_restrict_mem measurableSet_Ioc] with t ht_lim ht_mem
  have hγtU : γ t ∈ U :=
    hWU.subset (hclosed_W 0 t ht_mem (Metric.mem_closedBall_self (hδ_pos 0).le))
  let z : ℕ → EuclideanSpace ℝ (Fin m) := fun r ↦
    ∑ i ∈ s (ψ r), c (ψ r) i • mollifyVec W (δ (φ (ψ r + i))) g (γ t)
  have hdiff_le : ∀ r : ℕ,
      ‖(∑ i ∈ s (ψ r), c (ψ r) i • v (φ (ψ r + i)) t) - z r‖ ≤ w (δ (φ (ψ r))) := fun r ↦ by
    have hsub : (∑ i ∈ s (ψ r), c (ψ r) i • v (φ (ψ r + i)) t) - z r =
        ∑ i ∈ s (ψ r), c (ψ r) i •
          (v (φ (ψ r + i)) t - mollifyVec W (δ (φ (ψ r + i))) g (γ t)) := by
      simp only [z, ← Finset.sum_sub_distrib, smul_sub]
    rw [hsub]
    calc ‖∑ i ∈ s (ψ r), c (ψ r) i •
            (v (φ (ψ r + i)) t - mollifyVec W (δ (φ (ψ r + i))) g (γ t))‖
        ≤ ∑ i ∈ s (ψ r), ‖c (ψ r) i •
            (v (φ (ψ r + i)) t - mollifyVec W (δ (φ (ψ r + i))) g (γ t))‖ := norm_sum_le _ _
      _ = ∑ i ∈ s (ψ r), c (ψ r) i *
            ‖v (φ (ψ r + i)) t - mollifyVec W (δ (φ (ψ r + i))) g (γ t)‖ :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hc_nonneg (ψ r) i hi)]
      _ ≤ ∑ i ∈ s (ψ r), c (ψ r) i * w (δ (φ (ψ r))) := by
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hc_nonneg (ψ r) i hi)
          have h1 := hcomm (φ (ψ r + i)) t ht_mem
          have h2 : w (δ (φ (ψ r + i))) ≤ w (δ (φ (ψ r))) :=
            hw_mono (hδ_pos _) (hδ_pos _) (hδ_anti (hφ.monotone (Nat.le_add_right _ _)))
          exact h1.trans h2
      _ = w (δ (φ (ψ r))) := by rw [← Finset.sum_mul, hc_sum (ψ r), one_mul]
  have hz_lim : Tendsto z atTop (𝓝 (gγ t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun r ↦ ‖z r - ∑ i ∈ s (ψ r), c (ψ r) i • v (φ (ψ r + i)) t‖ +
        ‖(∑ i ∈ s (ψ r), c (ψ r) i • v (φ (ψ r + i)) t) - gγ t‖) atTop (𝓝 (0 + 0)) :=
      (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun r ↦ by simpa [norm_sub_rev] using hdiff_le r) hw_lim).add
        (tendsto_iff_norm_sub_tendsto_zero.mp ht_lim)
    rw [zero_add] at h1
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun r ↦ norm_sub_le_norm_sub_add_norm_sub (z r) _ (gγ t)) h1
  rw [subgradient_eq_iInter hU hg_top hN hγtU, mem_iInter]
  intro k
  let Ck : Set (EuclideanSpace ℝ (Fin m)) :=
    closure (convexHull ℝ (g '' ((U ∩ Metric.ball (γ t) (1 / ((k : ℝ) + 1))) \ N)))
  have hδ_lt : ∃ R₀ : ℕ, ∀ r ≥ R₀, δ (φ (ψ r)) < 1 / ((k : ℝ) + 1) := by
    have hlt := ((hδ_tend.comp (hφ.tendsto_atTop.comp hψ_mono.tendsto_atTop)).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))))
    exact eventually_atTop.mp hlt
  obtain ⟨R₀, hR₀⟩ := hδ_lt
  refine isClosed_closure.mem_of_tendsto hz_lim (eventually_atTop.mpr ⟨R₀, fun r hr ↦ ?_⟩)
  have hmem_term : ∀ i ∈ s (ψ r), mollifyVec W (δ (φ (ψ r + i))) g (γ t) ∈ Ck := fun i _ ↦ by
    have hdr : δ (φ (ψ r + i)) < 1 / ((k : ℝ) + 1) :=
      (hδ_anti (hφ.monotone (Nat.le_add_right _ _))).trans_lt (hR₀ r hr)
    exact mollifyVec_mem_closure_convexHull hWU hg_loc
      ((isAdmissibleNullSet_iff _ _ _).mp hN).1 (hδ_pos _) hdr
      (hclosed_W (φ (ψ r + i)) t ht_mem)
  exact (convex_convexHull ℝ _).closure.sum_mem (fun i hi ↦ hc_nonneg (ψ r) i hi)
    (hc_sum (ψ r)) hmem_term

private lemma mollify_ftc_and_limit
    {V W : Set (EuclideanSpace ℝ (Fin n))} (hVW : CompactlyContained V W)
    (hWU : CompactlyContained W U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u U)
    {β : ℝ} (hle_β : -β ≤ β)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {A : ℝ → EuclideanSpace ℝ (Fin m)}
    (hH : IsHorizontalCurveOn X U (-β) β γ A)
    (hKV : γ '' Icc (-β) β ⊆ V)
    {δ : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ k) (hδ_tend : Tendsto δ atTop (𝓝 0))
    (hA_int_Ioc : IntegrableOn A (Ioc (-β) β) volume)
    {gγ : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hweakStar : ∀ ψ : ℝ → EuclideanSpace ℝ (Fin m), IntervalIntegrable ψ volume (-β) β →
      Tendsto (fun k ↦ ∫ t in (-β)..β,
        ⟪classicalXGrad X (mollifyScalar W (δ (φ k)) u) (γ t), ψ t⟫_ℝ)
        atTop (𝓝 (∫ t in (-β)..β, ⟪gγ t, ψ t⟫_ℝ))) :
    ∀ t ∈ Icc (-β) β, (u ∘ γ) t - (u ∘ γ) (-β) = ∫ τ in (-β)..t, ⟪gγ τ, A τ⟫_ℝ := by
  let u_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k ↦ mollifyScalar W (δ k) u
  let v : ℕ → ℝ → EuclideanSpace ℝ (Fin m) := fun k t ↦ classicalXGrad X (u_seq k) (γ t)
  have hftc_k : ∀ k : ℕ, ∀ t ∈ Icc (-β) β,
      u_seq k (γ t) - u_seq k (γ (-β)) = ∫ τ in (-β)..t, ⟪v k τ, A τ⟫_ℝ := fun k t ht ↦ by
    have hsub_uIcc : uIcc (-β) t ⊆ uIcc (-β) β := by
      rw [uIcc_of_le ht.1, uIcc_of_le hle_β]; exact Icc_subset_Icc le_rfl ht.2
    have hsub_Ioc : uIoc (-β) t ⊆ Ioc (-β) β := by
      rw [uIoc_of_le ht.1]; exact Ioc_subset_Ioc le_rfl ht.2
    have hderiv_ae : ∀ᵐ τ, τ ∈ uIoc (-β) t →
        HasDerivAt γ (∑ j : Fin m, A τ j • X j (γ τ)) τ := by
      have h1 := ae_restrict_of_ae_restrict_of_subset hsub_Ioc hH.2.2.2
      rw [uIoc_of_le ht.1] at h1 ⊢
      rwa [ae_restrict_iff' measurableSet_Ioc] at h1
    have h_eq := (hH.1.mono hsub_uIcc).integral_fderiv_apply_eq_sub hderiv_ae
      ((contDiff_mollifyScalar_of_continuousOn hWU hu_cont (hδ_pos k)).of_le (by simp))
    rw [← h_eq]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ _ ↦ ?_)
    exact (classicalXGrad_inner_eq_fderiv X (u_seq k) (γ τ) (A τ)).symm
  have hu_unif : TendstoUniformlyOn (fun d ↦ mollifyScalar W d u) u (𝓝[>] (0 : ℝ)) (closure V) :=
    tendstoUniformlyOn_mollifyScalar hVW hWU hu_cont
  have hu_pt : ∀ t ∈ Icc (-β) β, Tendsto (fun k ↦ u_seq (φ k) (γ t)) atTop (𝓝 (u (γ t))) := by
    intro t ht
    have hγ_clV : γ t ∈ closure V := subset_closure (hKV ⟨t, ht, rfl⟩)
    have hδ_gt : Tendsto (fun k ↦ δ (φ k)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hδ_tend.comp hφ.tendsto_atTop) (Eventually.of_forall fun k ↦ hδ_pos _)
    exact (hu_unif.tendsto_at hγ_clV).comp hδ_gt
  intro t ht
  let ψ : ℝ → EuclideanSpace ℝ (Fin m) := (Ioc (-β) t).indicator A
  have hψ_int : IntervalIntegrable ψ volume (-β) β :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle_β).mpr
      (hA_int_Ioc.indicator measurableSet_Ioc)
  have hint_swap : ∀ (f : ℝ → EuclideanSpace ℝ (Fin m)),
      ∫ τ in (-β)..β, ⟪f τ, ψ τ⟫_ℝ = ∫ τ in (-β)..t, ⟪f τ, A τ⟫_ℝ := fun f ↦ by
    rw [intervalIntegral.integral_of_le hle_β, intervalIntegral.integral_of_le ht.1]
    have h_ind : (fun τ ↦ ⟪f τ, ψ τ⟫_ℝ) = (Ioc (-β) t).indicator (fun τ ↦ ⟪f τ, A τ⟫_ℝ) := by
      ext τ; by_cases hτ : τ ∈ Ioc (-β) t <;> simp [ψ, hτ]
    rw [h_ind, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc le_rfl ht.2)]
  have hRHS_lim : Tendsto (fun k ↦ ∫ τ in (-β)..t, ⟪v (φ k) τ, A τ⟫_ℝ) atTop
      (𝓝 (∫ τ in (-β)..t, ⟪gγ τ, A τ⟫_ℝ)) := by
    simpa only [hint_swap] using hweakStar ψ hψ_int
  have hLHS_lim : Tendsto (fun k ↦ u_seq (φ k) (γ t) - u_seq (φ k) (γ (-β))) atTop
      (𝓝 ((u ∘ γ) t - (u ∘ γ) (-β))) :=
    (hu_pt t ht).sub (hu_pt (-β) (left_mem_Icc.mpr hle_β))
  exact tendsto_nhds_unique hLHS_lim (hRHS_lim.congr fun k ↦ (hftc_k (φ k) t ht).symm)

private lemma ac_and_memLp_deriv_of_integral_eq
    {p : ℝ≥0∞} {β M : ℝ} (hle_β : -β ≤ β)
    {f : ℝ → ℝ} {gγ A : ℝ → EuclideanSpace ℝ (Fin m)}
    (hgγ_meas : AEStronglyMeasurable gγ (volume.restrict (Ioc (-β) β)))
    (hgγ_bound : ∀ᵐ t ∂volume.restrict (Ioc (-β) β), ‖gγ t‖ ≤ M)
    (hA_int_Ioc : IntegrableOn A (Ioc (-β) β) volume)
    (hAp : MemLp A p (volume.restrict (Ioo (-β) β)))
    (hint_eq_negβ : ∀ t ∈ Icc (-β) β, f t - f (-β) = ∫ τ in (-β)..t, ⟪gγ τ, A τ⟫_ℝ) :
    AbsolutelyContinuousOnInterval f (-β) β ∧
      (∀ᵐ t ∂volume.restrict (Ioo (-β) β), deriv f t = ⟪gγ t, A t⟫_ℝ) ∧
      MemLp (deriv f) p (volume.restrict (Ioo (-β) β)) ∧
      (∀ s ∈ Icc (-β) β, ∀ t ∈ Icc (-β) β, f t - f s = ∫ τ in s..t, ⟪gγ τ, A τ⟫_ℝ) := by
  have hIoo_eq : volume.restrict (Ioo (-β) β) = volume.restrict (Ioc (-β) β) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have hgγA_int : IntervalIntegrable (fun τ ↦ ⟪gγ τ, A τ⟫_ℝ) volume (-β) β := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle_β]
    refine (hA_int_Ioc.norm.const_mul (max M 0)).mono'
      (hgγ_meas.inner hA_int_Ioc.aestronglyMeasurable) (hgγ_bound.mono fun τ hτ ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (hτ.trans (le_max_left _ _)) (norm_nonneg _))
  have hAC : AbsolutelyContinuousOnInterval f (-β) β := by
    have hf_AC := hgγA_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    have hc_AC := (LipschitzWith.const (f (-β))).lipschitzOnWith.absolutelyContinuousOnInterval
      (a := -β) (b := β)
    refine (hc_AC.add hf_AC).congr fun t ht ↦ ?_
    rw [uIcc_of_le hle_β] at ht
    simp only [Pi.add_apply, ← hint_eq_negβ t ht]; ring
  have hderiv_ae : ∀ᵐ t ∂volume.restrict (Ioo (-β) β), deriv f t = ⟪gγ t, A t⟫_ℝ := by
    have hldt := hgγA_int.ae_hasDerivAt_integral
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hldt] with t ht ht_mem
    have h_eq : f =ᶠ[𝓝 t] fun s ↦ f (-β) + ∫ τ in (-β)..s, ⟪gγ τ, A τ⟫_ℝ := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with s hs
      rw [← hint_eq_negβ s (Ioo_subset_Icc_self hs)]; ring
    have hd := ((hasDerivAt_const t (f (-β))).add
      (ht (uIcc_of_le hle_β ▸ Ioo_subset_Icc_self ht_mem) (-β) left_mem_uIcc)).congr_of_eventuallyEq
      h_eq
    simpa using hd.deriv
  have hderiv_memLp : MemLp (deriv f) p (volume.restrict (Ioo (-β) β)) := by
    have hgγA_memLp : MemLp (fun t ↦ ⟪gγ t, A t⟫_ℝ) p (volume.restrict (Ioo (-β) β)) := by
      have hgγ_meas_Ioo : AEStronglyMeasurable gγ (volume.restrict (Ioo (-β) β)) := by
        rw [hIoo_eq]; exact hgγ_meas
      have hgγ_bound_Ioo : ∀ᵐ t ∂volume.restrict (Ioo (-β) β), ‖gγ t‖ ≤ M := by
        rw [hIoo_eq]; exact hgγ_bound
      refine MemLp.mono' (hAp.norm.const_mul (max M 0))
        (hgγ_meas_Ioo.inner hAp.aestronglyMeasurable) ?_
      filter_upwards [hgγ_bound_Ioo] with t ht
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (ht.trans (le_max_left _ _)) (norm_nonneg _))
    exact hgγA_memLp.ae_eq (Filter.EventuallyEq.symm hderiv_ae)
  have hint_eq_all : ∀ s ∈ Icc (-β) β, ∀ t ∈ Icc (-β) β,
      f t - f s = ∫ τ in s..t, ⟪gγ τ, A τ⟫_ℝ := fun s hs t ht ↦ by
    have hs_int := hgγA_int.mono_set (by
      rw [uIcc_of_le hs.1, uIcc_of_le hle_β]; exact Icc_subset_Icc le_rfl hs.2)
    have ht_int := hgγA_int.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hle_β]; exact Icc_subset_Icc le_rfl ht.2)
    rw [← intervalIntegral.integral_interval_sub_left ht_int hs_int,
      ← hint_eq_negβ t ht, ← hint_eq_negβ s hs]
    ring
  exact ⟨hAC, hderiv_ae, hderiv_memLp, hint_eq_all⟩

/-- Differentiability of `W^{1,∞}_{X,loc}(U)` functions along horizontal curves: if `X` satisfies
`(X1)` and is locally Lipschitz on `U`, `u ∈ W^{1,∞}_{X,loc}(U)` is continuous on `U` with weak
horizontal gradient `g` and admissible null set `N`, and `γ` is a horizontal curve on `[-β, β]`
with control `A ∈ L^p((-β, β), ℝᵐ)` (`1 ≤ p ≤ ∞`), then `u ∘ γ ∈ W^{1,p}(-β, β)` and there exists
`g_γ ∈ L^∞((-β, β), ℝᵐ)` such that `(u ∘ γ)'(t) = ⟪g_γ(t), A(t)⟫` and `g_γ(t) ∈ ∂_{X,N} u(γ(t))`
for almost every `t ∈ (-β, β)`. -/
theorem proposition_derivabilitaac
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hX1 : ConditionX1 X U) (hX_lip : ∀ j, LocallyLipschitzOn U (X j))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hwg : HasWeakXGradOn X U u g)
    (hloc : MemWX1pLoc X U ⊤ u)
    {N : Set (EuclideanSpace ℝ (Fin n))} (hN : IsAdmissibleNullSet U g N)
    {β : ℝ} (hβ : 0 < β)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {A : ℝ → EuclideanSpace ℝ (Fin m)}
    (hH : IsHorizontalCurveOn X U (-β) β γ A)
    (hAp : MemLp A p (volume.restrict (Ioo (-β) β))) :
    AbsolutelyContinuousOnInterval (u ∘ γ) (-β) β ∧
      MemLp (deriv (u ∘ γ)) p (volume.restrict (Ioo (-β) β)) ∧
      (∃ w : TauCeti.W1p volume ⟨Ioo (-β) β, isOpen_Ioo⟩ p,
        TauCeti.W1p.value w =ᵐ[volume.restrict (Ioo (-β) β)] (u ∘ γ) ∧
        TauCeti.W1p.gradient w =ᵐ[volume.restrict (Ioo (-β) β)] deriv (u ∘ γ)) ∧
      ∃ gγ : ℝ → EuclideanSpace ℝ (Fin m),
        MemLp gγ ⊤ (volume.restrict (Ioo (-β) β)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (-β) β), gγ t ∈ subgradient U g N (γ t)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (-β) β), deriv (u ∘ γ) t = ⟪gγ t, A t⟫_ℝ) ∧
        (∀ s ∈ Icc (-β) β, ∀ t ∈ Icc (-β) β,
          (u ∘ γ) t - (u ∘ γ) s = ∫ τ in s..t, ⟪gγ τ, A τ⟫_ℝ) := by
  have hU : IsOpen U := hX1.1.1
  have hle_β : -β ≤ β := by linarith
  have hK_c : IsCompact (γ '' Icc (-β) β) := isCompact_Icc.image_of_continuousOn hH.continuousOn
  have hKU : γ '' Icc (-β) β ⊆ U := by rintro _ ⟨t, ht, rfl⟩; exact hH.2.1 t ht
  obtain ⟨V, W, hKV, hVW, hWU⟩ := exists_compactlyContained_between_of_isCompact hU hK_c hKU
  obtain ⟨δ₀, hδ₀, w, _, hw_mono, hw_tend, hcomm⟩ :=
    exists_friedrichs_commutator_modulus_of_locallyLipschitzOn hU hX_lip hVW hWU hu_cont hwg
  obtain ⟨δ₀', hδ₀', hδ₀'W⟩ := hVW.isCompact_closure.exists_cthickening_subset_open
    hWU.isOpen hVW.closure_subset
  let δ₁ : ℝ := min δ₀ δ₀'
  have hδ₁ : 0 < δ₁ := lt_min hδ₀ hδ₀'
  have hg_memLp : ∀ V', CompactlyContained V' U → MemLp g ⊤ (volume.restrict V') := fun V' hV' ↦ by
    obtain ⟨_, g', hw', hg'⟩ := hloc V' hV'
    exact hg'.ae_eq (hasWeakXGradOn_unique_ae hV'.isOpen (hwg.mono hV'.subset) hw').symm
  have hg_top_W := hg_memLp W hWU
  have htop_W : eLpNormEssSup g (volume.restrict W) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hg_top_W.aestronglyMeasurable]
    exact hg_top_W.eLpNorm_lt_top.ne
  let L : ℝ := (eLpNormEssSup g (volume.restrict W)).toReal
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hg_ae_L : ∀ᵐ y ∂(volume.restrict W), ‖g y‖ ≤ L := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup g (volume.restrict W)] with y hy
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal htop_W] at hy
    exact (ENNReal.ofReal_le_ofReal_iff hL0).mp hy
  let δ : ℕ → ℝ := fun k ↦ δ₁ / ((k : ℝ) + 2)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
  have hδ_lt : ∀ k, δ k < δ₁ := fun k ↦ by
    dsimp [δ]; exact div_lt_self hδ₁ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hδ_anti : Antitone δ := fun k₁ k₂ h12 ↦ by dsimp [δ]; gcongr
  have hδ_tend : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hclosed_W : ∀ k, ∀ t ∈ Icc (-β) β, Metric.closedBall (γ t) (δ k) ⊆ W :=
    fun k t ht z hz ↦ hδ₀'W <| Metric.mem_cthickening_of_dist_le z (γ t) δ₀' (closure V)
      (subset_closure (hKV ⟨t, ht, rfl⟩))
      ((Metric.mem_closedBall.mp hz).trans ((hδ_lt k).le.trans (min_le_right _ _)))
  let M : ℝ := L + w (δ 0)
  let v : ℕ → ℝ → EuclideanSpace ℝ (Fin m) := fun k t ↦
    classicalXGrad X (mollifyScalar W (δ k) u) (γ t)
  have hv_bound : ∀ k, ∀ t ∈ Icc (-β) β, ‖v k t‖ ≤ M := fun k t ht ↦ by
    have hm_le : ‖mollifyVec W (δ k) g (γ t)‖ ≤ L :=
      norm_mollifyVec_le_of_ae_norm_le hWU hwg.2.1 (hδ_pos k) (hclosed_W k t ht) hg_ae_L
    have hc_le : ‖v k t - mollifyVec W (δ k) g (γ t)‖ ≤ w (δ k) :=
      hcomm (δ k) ⟨hδ_pos k, (hδ_lt k).trans_le (min_le_left _ _)⟩ (γ t) (hKV ⟨t, ht, rfl⟩)
    have hw_le : w (δ k) ≤ w (δ 0) := hw_mono (hδ_pos k) (hδ_pos 0) (hδ_anti (Nat.zero_le k))
    calc ‖v k t‖ = ‖(v k t - mollifyVec W (δ k) g (γ t)) + mollifyVec W (δ k) g (γ t)‖ := by simp
      _ ≤ ‖v k t - mollifyVec W (δ k) g (γ t)‖ + ‖mollifyVec W (δ k) g (γ t)‖ := norm_add_le _ _
      _ ≤ w (δ k) + L := add_le_add hc_le hm_le
      _ ≤ w (δ 0) + L := by gcongr
      _ = M := by ring
  have hv_meas : ∀ k, AEStronglyMeasurable (v k) (volume.restrict (Ioc (-β) β)) := fun k ↦ by
    have hu_cd : ContDiff ℝ (⊤ : ℕ∞) (mollifyScalar W (δ k) u) :=
      contDiff_mollifyScalar_of_continuousOn hWU hu_cont (hδ_pos k)
    have hfd_cont : Continuous (fderiv ℝ (mollifyScalar W (δ k) u)) :=
      (hu_cd.of_le (by simp)).continuous_fderiv one_ne_zero
    have hpi : ContinuousOn (fun t j ↦ fderiv ℝ (mollifyScalar W (δ k) u) (γ t) (X j (γ t)))
        (Icc (-β) β) :=
      continuousOn_pi.mpr fun j ↦ (hfd_cont.comp_continuousOn hH.continuousOn).clm_apply
        ((hX_lip j).continuousOn.comp hH.continuousOn fun t ht ↦ hH.2.1 t ht)
    have hv_cont : ContinuousOn (v k) (Icc (-β) β) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).continuousOn.comp hpi (mapsTo_univ _ _)
    exact (hv_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  obtain ⟨gγ, hgγ_meas, hgγ_bound, φ, hφ, ⟨hv_mem, hgγ_mem, hweak⟩, hweakStar⟩ :=
    TauCeti.exists_subseq_intervalIntegral_weakStar_of_ae_norm_le hle_β hv_meas
      fun k ↦ (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
        hv_bound k t (Ioc_subset_Icc_self ht)
  have hIoo_eq : volume.restrict (Ioo (-β) β) = volume.restrict (Ioc (-β) β) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have : IsFiniteMeasure (volume.restrict (Ioo (-β) β)) := ⟨by simp⟩
  have hA_int_Ioc : IntegrableOn A (Ioc (-β) β) volume := by
    rw [IntegrableOn, ← hIoo_eq]; exact hAp.integrable Fact.out
  have hint_eq_negβ := mollify_ftc_and_limit hVW hWU hu_cont hle_β hH hKV hδ_pos hδ_tend
    hA_int_Ioc hφ hweakStar
  obtain ⟨hAC, hderiv_ae, hderiv_memLp, hint_eq_all⟩ :=
    ac_and_memLp_deriv_of_integral_eq hle_β hgγ_meas hgγ_bound hA_int_Ioc hAp hint_eq_negβ
  have hgγ_top : MemLp gγ ⊤ (volume.restrict (Ioo (-β) β)) := by
    rw [hIoo_eq]; exact memLp_top_of_bound hgγ_meas M hgγ_bound
  have hsub_ae : ∀ᵐ t ∂volume.restrict (Ioo (-β) β), gγ t ∈ subgradient U g N (γ t) := by
    rw [hIoo_eq]
    exact ae_mem_subgradient_of_weak_limit hU hWU hwg.2.1 hg_memLp hN hδ_pos hδ_anti hδ_tend
      (fun k t ht ↦ hclosed_W k t (Ioc_subset_Icc_self ht)) hw_mono hw_tend
      (fun k t ht ↦ hcomm (δ k) ⟨hδ_pos k, (hδ_lt k).trans_le (min_le_left _ _)⟩ (γ t)
        (hKV ⟨t, Ioc_subset_Icc_self ht, rfl⟩))
      hφ hv_mem hgγ_mem hweak
  exact ⟨hAC, hderiv_memLp, hAC.exists_w1p_value_gradient_ae_eq hderiv_memLp,
    gγ, hgγ_top, hsub_ae, hderiv_ae, hint_eq_all⟩

/-- Differentiability of `C¹_X(U)` functions along `C¹` horizontal curves: if `X` satisfies
`(X1)` and is locally Lipschitz on `U`, `u ∈ C¹_X(U)`, and `γ ∈ C¹([-β, β], U)` is a horizontal
curve with continuous control `A ∈ C([-β, β], ℝᵐ)`, then `u ∘ γ ∈ C¹(-β, β)` and
`HasDerivAt (u ∘ γ) ⟪g (γ t), A t⟫ t` for every `t ∈ (-β, β)` and any continuous weak
horizontal gradient `g` of `u`. -/
theorem proposition_derivabilitaacc1
    (hX1 : ConditionX1 X U) (hX_lip : ∀ j, LocallyLipschitzOn U (X j))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsC1XOn X U u)
    {β : ℝ} (hβ : 0 < β)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {A : ℝ → EuclideanSpace ℝ (Fin m)}
    (hγ_cd : ContDiffOn ℝ 1 γ (Icc (-β) β))
    (hγ_mem : ∀ t ∈ Icc (-β) β, γ t ∈ U)
    (hA_cont : ContinuousOn A (Icc (-β) β))
    (hγ_deriv : ∀ t ∈ Ioo (-β) β, HasDerivAt γ (∑ j : Fin m, A t j • X j (γ t)) t) :
    ContDiffOn ℝ 1 (u ∘ γ) (Ioo (-β) β) ∧
      ∀ g, ContinuousOn g U → HasWeakXGradOn X U u g →
        ∀ t ∈ Ioo (-β) β, HasDerivAt (u ∘ γ) ⟪g (γ t), A t⟫_ℝ t := by
  have hU : IsOpen U := hX1.1.1
  have hle_β : -β ≤ β := by linarith
  obtain ⟨hu_cont, g₀, hg₀_cont, hwg₀⟩ := hu
  have hloc : MemWX1pLoc X U ⊤ u := IsC1XOn.memWX1pLoc_top ⟨hu_cont, g₀, hg₀_cont, hwg₀⟩
  obtain ⟨N, -, hN⟩ := exists_isAdmissibleNullSet hU hwg₀.2.1
  obtain ⟨Lγ, hLγ⟩ := hγ_cd.exists_lipschitzOnWith one_ne_zero (convex_Icc (-β) β) isCompact_Icc
  have hγ_ac : AbsolutelyContinuousOnInterval γ (-β) β := by
    rw [← uIcc_of_le hle_β] at hLγ
    exact hLγ.absolutelyContinuousOnInterval
  have hA_meas : AEStronglyMeasurable A (volume.restrict (Ioc (-β) β)) :=
    (hA_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hγ_ae : ∀ᵐ t ∂volume.restrict (Ioc (-β) β),
      HasDerivAt γ (∑ j : Fin m, A t j • X j (γ t)) t := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hγ_deriv t ht
  have hH : IsHorizontalCurveOn X U (-β) β γ A := ⟨hγ_ac, hγ_mem, hA_meas, hγ_ae⟩
  obtain ⟨BA, hBA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
  have hA_top : MemLp A ⊤ (volume.restrict (Ioo (-β) β)) :=
    memLp_top_of_bound ((hA_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      BA ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hBA t (Ioo_subset_Icc_self ht))
  have : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  obtain ⟨_, _, _, gγ, _, hgγ_sub, _, hint_eq⟩ :=
    proposition_derivabilitaac hX1 hX_lip hu_cont hwg₀ hloc hN hβ hH hA_top
  have hgγ_ae : gγ =ᵐ[volume.restrict (Ioo (-β) β)] (fun t ↦ g₀ (γ t)) := by
    filter_upwards [hgγ_sub, ae_restrict_mem measurableSet_Ioo] with t ht_sub ht_mem
    have hsing := subgradient_eq_singleton_of_continuousOn hU hg₀_cont
      ((isAdmissibleNullSet_iff _ _ _).mp hN).1 (hγ_mem t (Ioo_subset_Icc_self ht_mem))
    rw [hsing, mem_singleton_iff] at ht_sub
    exact ht_sub
  let f₀ : ℝ → ℝ := fun t ↦ ⟪g₀ (γ t), A t⟫_ℝ
  have hf₀_cont : ContinuousOn f₀ (Icc (-β) β) :=
    (hg₀_cont.comp hγ_cd.continuousOn hγ_mem).inner hA_cont
  have hf₀_int : IntervalIntegrable f₀ volume (-β) β :=
    (hf₀_cont.mono (uIcc_of_le hle_β ▸ Subset.rfl)).intervalIntegrable
  have hderiv_g₀ : ∀ t ∈ Ioo (-β) β, HasDerivAt (u ∘ γ) (f₀ t) t := fun t ht ↦ by
    have hftc : HasDerivAt (fun s ↦ (u ∘ γ) (-β) + ∫ τ in (-β)..s, f₀ τ) (f₀ t) t := by
      have hi_t := hf₀_int.mono_set (by
        rw [uIcc_of_le ht.1.le, uIcc_of_le hle_β]; exact Icc_subset_Icc le_rfl ht.2.le)
      have h_cat : ContinuousAt f₀ t :=
        (hf₀_cont.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds ht)
      exact ((hasDerivAt_const t ((u ∘ γ) (-β))).add
        (intervalIntegral.integral_hasDerivAt_right hi_t
          ((hf₀_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
          h_cat)).congr_deriv (zero_add _)
    refine hftc.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hint_eq_s := hint_eq (-β) (left_mem_Icc.mpr hle_β) s (Ioo_subset_Icc_self hs)
    have hcongr_s : ∫ τ in (-β)..s, ⟪gγ τ, A τ⟫_ℝ = ∫ τ in (-β)..s, f₀ τ := by
      refine intervalIntegral.integral_congr_ae ?_
      have hsub : Ioc (-β) s ⊆ Ioo (-β) β := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_lt hs.2⟩
      have hres : gγ =ᵐ[volume.restrict (Ioc (-β) s)] (fun τ ↦ g₀ (γ τ)) :=
        ae_restrict_of_ae_restrict_of_subset hsub hgγ_ae
      rw [uIoc_of_le hs.1.le]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hres] with τ hτ hτ_mem
      dsimp only [f₀]
      rw [hτ hτ_mem]
    rw [hcongr_s] at hint_eq_s
    linarith
  have hcd_uγ : ContDiffOn ℝ 1 (u ∘ γ) (Ioo (-β) β) := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht ↦ (hderiv_g₀ t ht).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr ?_⟩
    exact (hf₀_cont.mono Ioo_subset_Icc_self).congr fun t ht ↦ (hderiv_g₀ t ht).deriv
  refine ⟨hcd_uγ, fun g hg_cont hwg t ht ↦ ?_⟩
  have huniq : g =ᵐ[volume.restrict U] g₀ := hasWeakXGradOn_unique_ae hU hwg hwg₀
  have heq_U : EqOn g g₀ U := Measure.eqOn_open_of_ae_eq huniq hU hg_cont hg₀_cont
  have hpt : g (γ t) = g₀ (γ t) := heq_U (hγ_mem t (Ioo_subset_Icc_self ht))
  simpa only [f₀, hpt] using hderiv_g₀ t ht

end CurveDiff

end Papers.arxiv_2202_14008
