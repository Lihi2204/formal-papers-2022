module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. Arun, Phoolan Prasad, "System of
   kinematical conservation laws (KCL) a review article", arXiv:2203.06857,
   https://arxiv.org/abs/2203.06857. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar Conservation Laws, Integral Balances, and Rankine–Hugoniot Jump Relations

Formalizes Section 2 and the smooth/piecewise-$C^1$ core of Section 3 of K. R. Arun and
Phoolan Prasad, *System of Kinematical Conservation Laws (KCL): A Review Article*
(`arXiv:2203.06857v1`), under standard Lean axioms:

1. **One-dimensional fluid mass conservation (Section 2)**: integral mass balance, conservative
   continuity PDE, Euler's continuity equation, their equivalences under $C^1$ regularity, and an
   explicit smooth positive-density non-uniqueness witness demonstrating system incompleteness.
2. **Scalar conservation laws and Rankine–Hugoniot jump relations (Section 3)**: integral and PDE
   conservation forms, quasilinear and characteristic-speed transport forms, and the Leibniz and
   Rankine–Hugoniot jump theorem across moving discontinuity curves.

## Main declarations

- **Section 2 (Fluid mass conservation)**: `SatisfiesFluidMassBalanceOn`,
  `SatisfiesFluidContinuityPDEOn`, `SatisfiesEulerContinuityOn`,
  `satisfiesFluidContinuityPDEOn_iff_euler`, `satisfiesFluidMassBalanceOn_iff_pde`,
  `satisfiesFluidMassBalanceOn_iff_euler`, `exists_distinct_fluidMassBalance_same_init`.
- **Section 3 (Scalar conservation laws and shocks)**: `SatisfiesScalarIntegralBalanceOn`,
  `SatisfiesScalarConservationPDEOn`, `SatisfiesScalarQuasilinearPDEOn`, `scalarCharSpeed`,
  `SatisfiesScalarTransportPDEOn`, `satisfiesScalarIntegralBalanceOn_iff_pde`,
  `satisfiesScalarConservationPDEOn_iff_quasilinear`,
  `satisfiesScalarConservationPDEOn_iff_transport`, `SatisfiesLaxShockEntropy`,
  `SatisfiesScalarJumpRelation`, `IsScalarShockAt`,
  `hasDerivAt_scalarIntegral_across_discontinuity`, `hasDerivAt_scalarIntegral_iff_jumpRelation`.

## Source correspondence

- `KCL_review_article.tex` (`arXiv:2203.06857v1`), Section 2:
  - Eq. (2.1): `SatisfiesFluidMassBalanceOn`, `satisfiesFluidMassBalanceOn_iff_pde`.
  - Eq. (2.2): `SatisfiesFluidContinuityPDEOn`, `satisfiesFluidContinuityPDEOn_iff_euler`.
  - Eq. (2.3) and incompleteness remark: `SatisfiesEulerContinuityOn`,
    `exists_distinct_fluidMassBalance_same_init`.
- `KCL_review_article.tex` (`arXiv:2203.06857v1`), Section 3:
  - Eq. (3.1), Eq. (3.2), Definition 3.1: `SatisfiesScalarIntegralBalanceOn`,
    `SatisfiesScalarConservationPDEOn`, `satisfiesScalarIntegralBalanceOn_iff_pde`.
  - Eq. (3.3): `SatisfiesScalarQuasilinearPDEOn`, `scalarCharSpeed`,
    `SatisfiesScalarTransportPDEOn`, `satisfiesScalarConservationPDEOn_iff_quasilinear`,
    `satisfiesScalarConservationPDEOn_iff_transport`.
  - Eq. (3.4), Eq. (3.5), Definitions 3.2–3.3: `SatisfiesLaxShockEntropy`,
    `SatisfiesScalarJumpRelation`, `IsScalarShockAt`,
    `hasDerivAt_scalarIntegral_iff_jumpRelation`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff Interval
open MeasureTheory Set Filter

namespace Papers.arxiv_2203_06857
/-! ### Private Parametric Interval-Integral and Leibniz Calculus Helpers -/

section ParametricHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma partial_t_eq_fderiv {Ix It : Set ℝ} (hIx : IsOpen Ix) (hIt : IsOpen It)
    {Φ : ℝ → ℝ → E} (hΦ : ContDiffOn ℝ 1 (Function.uncurry Φ) (Ix ×ˢ It))
    {x t : ℝ} (hx : x ∈ Ix) (ht : t ∈ It) :
    HasDerivAt (fun s ↦ Φ x s) (fderiv ℝ (Function.uncurry Φ) (x, t) (0, 1)) t := by
  have hmem : (x, t) ∈ Ix ×ˢ It := ⟨hx, ht⟩
  have hd : DifferentiableAt ℝ (Function.uncurry Φ) (x, t) :=
    (hΦ.differentiableOn one_ne_zero).differentiableAt ((hIx.prod hIt).mem_nhds hmem)
  exact hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))

private lemma partial_x_eq_fderiv {Ix It : Set ℝ} (hIx : IsOpen Ix) (hIt : IsOpen It)
    {Ψ : ℝ → ℝ → E} (hΨ : ContDiffOn ℝ 1 (Function.uncurry Ψ) (Ix ×ˢ It))
    {x t : ℝ} (hx : x ∈ Ix) (ht : t ∈ It) :
    HasDerivAt (fun y ↦ Ψ y t) (fderiv ℝ (Function.uncurry Ψ) (x, t) (1, 0)) x := by
  have hmem : (x, t) ∈ Ix ×ˢ It := ⟨hx, ht⟩
  have hd : DifferentiableAt ℝ (Function.uncurry Ψ) (x, t) :=
    (hΨ.differentiableOn one_ne_zero).differentiableAt ((hIx.prod hIt).mem_nhds hmem)
  exact hd.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))

private lemma continuousOn_partial_t {Ix It : Set ℝ} (hIx : IsOpen Ix) (hIt : IsOpen It)
    {Φ : ℝ → ℝ → E} (hΦ : ContDiffOn ℝ 1 (Function.uncurry Φ) (Ix ×ˢ It))
    {t : ℝ} (ht : t ∈ It) :
    ContinuousOn (fun x ↦ deriv (fun s ↦ Φ x s) t) Ix := by
  have hcont_fd : ContinuousOn (fderiv ℝ (Function.uncurry Φ)) (Ix ×ˢ It) :=
    hΦ.continuousOn_fderiv_of_isOpen (hIx.prod hIt) le_rfl
  have hcont : ContinuousOn (fun x ↦ fderiv ℝ (Function.uncurry Φ) (x, t) (0, 1)) Ix :=
    (ContinuousLinearMap.apply ℝ E (0, 1)).continuous.comp_continuousOn
      (hcont_fd.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, ht⟩)
  exact hcont.congr fun x hx ↦ (partial_t_eq_fderiv hIx hIt hΦ hx ht).deriv

private lemma continuousOn_partial_x {Ix It : Set ℝ} (hIx : IsOpen Ix) (hIt : IsOpen It)
    {Ψ : ℝ → ℝ → E} (hΨ : ContDiffOn ℝ 1 (Function.uncurry Ψ) (Ix ×ˢ It))
    {t : ℝ} (ht : t ∈ It) :
    ContinuousOn (fun x ↦ deriv (fun y ↦ Ψ y t) x) Ix := by
  have hcont_fd : ContinuousOn (fderiv ℝ (Function.uncurry Ψ)) (Ix ×ˢ It) :=
    hΨ.continuousOn_fderiv_of_isOpen (hIx.prod hIt) le_rfl
  have hcont : ContinuousOn (fun x ↦ fderiv ℝ (Function.uncurry Ψ) (x, t) (1, 0)) Ix :=
    (ContinuousLinearMap.apply ℝ E (1, 0)).continuous.comp_continuousOn
      (hcont_fd.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, ht⟩)
  exact hcont.congr fun x hx ↦ (partial_x_eq_fderiv hIx hIt hΨ hx ht).deriv

private lemma hasDerivAt_intervalIntegral_of_contDiffOn [CompleteSpace E]
    {Ix It : Set ℝ} (hIx : IsOpen Ix) (hIx_conv : Convex ℝ Ix) (hIt : IsOpen It)
    {Φ : ℝ → ℝ → E} (hΦ : ContDiffOn ℝ 1 (Function.uncurry Φ) (Ix ×ˢ It))
    {a b t : ℝ} (ha : a ∈ Ix) (hb : b ∈ Ix) (ht : t ∈ It) :
    HasDerivAt (fun s ↦ ∫ x in a..b, Φ x s) (∫ x in a..b, deriv (fun s ↦ Φ x s) t) t := by
  have hsub : [[a, b]] ⊆ Ix := hIx_conv.ordConnected.uIcc_subset ha hb
  let f : ℝ → ℝ → E := fun s x ↦ Φ x s
  have hf_cd : ContDiffOn ℝ 1 f.uncurry (It ×ˢ [[a, b]]) := by
    have hswap : f.uncurry = Function.uncurry Φ ∘ Prod.swap := funext fun ⟨_, _⟩ ↦ rfl
    rw [hswap]
    exact hΦ.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      fun p hp ↦ ⟨hsub hp.2, hp.1⟩
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (hIt.mem_nhds ht) hf_cd
  have hd := hfd.hasDerivAt
  let ev1 : (ℝ →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E 1
  have hcont_fd : ContinuousOn (fun x ↦ fderiv ℝ (fun s ↦ Φ x s) t) [[a, b]] := by
    have hc : ContinuousOn (fun x ↦ (fderiv ℝ (Function.uncurry Φ) (x, t)).comp
        (ContinuousLinearMap.inr ℝ ℝ ℝ)) Ix :=
      (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) E).flip (ContinuousLinearMap.inr ℝ ℝ ℝ)
        |>.continuous.comp_continuousOn
        ((hΦ.continuousOn_fderiv_of_isOpen (hIx.prod hIt) le_rfl).comp
          (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, ht⟩)
    refine (hc.mono hsub).congr fun x hx ↦ ?_
    have hmem : (x, t) ∈ Ix ×ˢ It := ⟨hsub hx, ht⟩
    have hd_at : DifferentiableAt ℝ (Function.uncurry Φ) (x, t) :=
      (hΦ.differentiableOn one_ne_zero).differentiableAt ((hIx.prod hIt).mem_nhds hmem)
    exact (hd_at.hasFDerivAt.comp t
      ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t))).fderiv
  have hint_fd : IntervalIntegrable (fun x ↦ fderiv ℝ (fun s ↦ Φ x s) t) volume a b :=
    hcont_fd.intervalIntegrable
  have hev : (∫ x in a..b, fderiv ℝ (fun s ↦ Φ x s) t) 1 =
      ∫ x in a..b, deriv (fun s ↦ Φ x s) t := by
    have hc := (ev1.intervalIntegral_comp_comm hint_fd).symm
    exact hc
  rwa [hev] at hd

/-- Equivalence between integral conservation balance on every subinterval
$[x_\ell, x_r] \subseteq I_x$ and the divergence-form PDE $\partial_t \Phi + \partial_x \Psi = 0$
on $I_x \times I_t$ for $C^1$ fields. -/
theorem integral_balance_iff_divergence_pde [CompleteSpace E]
    {Ix It : Set ℝ} (hIx : IsOpen Ix) (hIx_conv : Convex ℝ Ix) (hIt : IsOpen It)
    {Φ Ψ : ℝ → ℝ → E} (hΦ : ContDiffOn ℝ 1 (Function.uncurry Φ) (Ix ×ˢ It))
    (hΨ : ContDiffOn ℝ 1 (Function.uncurry Ψ) (Ix ×ˢ It)) :
    (∀ xℓ ∈ Ix, ∀ xr ∈ Ix, xℓ ≤ xr → ∀ t ∈ It,
      HasDerivAt (fun s ↦ ∫ x in xℓ..xr, Φ x s) (Ψ xℓ t - Ψ xr t) t) ↔
    (∀ x ∈ Ix, ∀ t ∈ It, deriv (fun s ↦ Φ x s) t + deriv (fun y ↦ Ψ y t) x = 0) := by
  refine ⟨fun hbal x₀ hx₀ t ht ↦ ?_, fun hpde xℓ hxℓ xr hxr hle t ht ↦ ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hIx x₀ hx₀
    have hIcc : Icc (x₀ - δ / 2) (x₀ + δ / 2) ⊆ Ix := fun y hy ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    let a := x₀ - δ / 2
    have ha : a ∈ Ix := hIcc ⟨le_rfl, by dsimp only [a]; linarith [hδ]⟩
    let q : ℝ → E := fun x ↦ deriv (fun s ↦ Φ x s) t + deriv (fun y ↦ Ψ y t) x
    have hq_cont : ContinuousOn q Ix :=
      (continuousOn_partial_t hIx hIt hΦ ht).add (continuousOn_partial_x hIx hIt hΨ ht)
    have hzero : ∀ y ∈ Ioo a (x₀ + δ / 2), ∫ x in a..y, q x = 0 := fun y hy ↦ by
      have hy_mem : y ∈ Ix := hIcc ⟨hy.1.le, hy.2.le⟩
      have hsub : Icc a y ⊆ Ix := fun z hz ↦ hIcc ⟨hz.1, hz.2.trans hy.2.le⟩
      have hd1 := hbal a ha y hy_mem hy.1.le t ht
      have hd2 := hasDerivAt_intervalIntegral_of_contDiffOn hIx hIx_conv hIt hΦ ha hy_mem ht
      have hint_eq : ∫ x in a..y, deriv (fun s ↦ Φ x s) t = Ψ a t - Ψ y t := hd2.unique hd1
      have hint_Φ : IntervalIntegrable (fun x ↦ deriv (fun s ↦ Φ x s) t) volume a y :=
        ((continuousOn_partial_t hIx hIt hΦ ht).mono
          (by rwa [uIcc_of_le hy.1.le])).intervalIntegrable
      have hint_Ψ : IntervalIntegrable (fun x ↦ deriv (fun z ↦ Ψ z t) x) volume a y :=
        ((continuousOn_partial_x hIx hIt hΨ ht).mono
          (by rwa [uIcc_of_le hy.1.le])).intervalIntegrable
      have hftc : ∫ x in a..y, deriv (fun z ↦ Ψ z t) x = Ψ y t - Ψ a t := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun z ↦ Ψ z t)
          hy.1.le ?_ ?_ hint_Ψ
        · exact hΨ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
            fun z hz ↦ ⟨hsub hz, ht⟩
        · intro z hz
          have hz_mem : z ∈ Ix := hsub ⟨hz.1.le, hz.2.le⟩
          exact (partial_x_eq_fderiv hIx hIt hΨ hz_mem ht).deriv ▸
            partial_x_eq_fderiv hIx hIt hΨ hz_mem ht
      rw [intervalIntegral.integral_add hint_Φ hint_Ψ, hint_eq, hftc, sub_add_sub_cancel, sub_self]
    have hx₀_in : x₀ ∈ Ioo a (x₀ + δ / 2) := ⟨by dsimp only [a]; linarith [hδ], by linarith [hδ]⟩
    have hd_zero : HasDerivAt (fun y ↦ ∫ x in a..y, q x) 0 x₀ :=
      (hasDerivAt_const x₀ (0 : E)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioo.mem_nhds hx₀_in) fun y hy ↦ hzero y hy)
    have hq_int : IntervalIntegrable q volume a x₀ :=
      (hq_cont.mono (hIx_conv.ordConnected.uIcc_subset ha hx₀)).intervalIntegrable
    have hq_meas : StronglyMeasurableAtFilter q (nhds x₀) volume :=
      hq_cont.stronglyMeasurableAtFilter hIx _ hx₀
    have hd_ftc : HasDerivAt (fun y ↦ ∫ x in a..y, q x) (q x₀) x₀ :=
      (intervalIntegral.integral_hasStrictDerivAt_right hq_int hq_meas
        (hq_cont.continuousAt (hIx.mem_nhds hx₀))).hasDerivAt
    exact hd_ftc.unique hd_zero
  · have hsub : Icc xℓ xr ⊆ Ix := hIx_conv.ordConnected.out hxℓ hxr
    have hd := hasDerivAt_intervalIntegral_of_contDiffOn hIx hIx_conv hIt hΦ hxℓ hxr ht
    have hint_Ψ : IntervalIntegrable (fun x ↦ deriv (fun z ↦ Ψ z t) x) volume xℓ xr :=
      ((continuousOn_partial_x hIx hIt hΨ ht).mono (by rwa [uIcc_of_le hle])).intervalIntegrable
    have hftc : ∫ x in xℓ..xr, deriv (fun z ↦ Ψ z t) x = Ψ xr t - Ψ xℓ t := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun z ↦ Ψ z t)
        hle ?_ ?_ hint_Ψ
      · exact hΨ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun z hz ↦ ⟨hsub hz, ht⟩
      · intro z hz
        have hz_mem : z ∈ Ix := hsub ⟨hz.1.le, hz.2.le⟩
        exact (partial_x_eq_fderiv hIx hIt hΨ hz_mem ht).deriv ▸
          partial_x_eq_fderiv hIx hIt hΨ hz_mem ht
    have heq : ∫ x in xℓ..xr, deriv (fun s ↦ Φ x s) t = Ψ xℓ t - Ψ xr t := by
      have hcongr : ∫ x in xℓ..xr, deriv (fun s ↦ Φ x s) t =
          ∫ x in xℓ..xr, -deriv (fun z ↦ Ψ z t) x :=
        intervalIntegral.integral_congr fun x hx ↦ eq_neg_of_add_eq_zero_left
          (hpde x (hsub (by rwa [uIcc_of_le hle] at hx)) t ht)
      rw [hcongr, intervalIntegral.integral_neg, hftc, neg_sub]
    rwa [heq] at hd

private lemma hasDerivAt_intervalIntegral_moving_right {Ix It : Set ℝ}
    (hIx : IsOpen Ix) (hIx_conv : Convex ℝ Ix) (hIt : IsOpen It)
    {Φ : ℝ → ℝ → ℝ} (hΦ : ContDiffOn ℝ 1 (Function.uncurry Φ) (Ix ×ˢ It))
    {X : ℝ → ℝ} {a t : ℝ} (ha : a ∈ Ix) (ht : t ∈ It) (hXt : X t ∈ Ix)
    (hX : DifferentiableAt ℝ X t) :
    HasDerivAt (fun s ↦ ∫ x in a..(X s), Φ x s)
      ((∫ x in a..(X t), deriv (fun s ↦ Φ x s) t) + deriv X t * Φ (X t) t) t := by
  have hd_fixed := hasDerivAt_intervalIntegral_of_contDiffOn hIx hIx_conv hIt hΦ ha hXt ht
  let R : ℝ → ℝ := fun s ↦ ∫ x in (X t)..(X s), (Φ x s - Φ (X t) t)
  have hd_rem : HasDerivAt R 0 t := by
    rw [hasDerivAt_iff_tendsto]
    have hΦ_cont : ContinuousAt (Function.uncurry Φ) (X t, t) :=
      hΦ.continuousOn.continuousAt ((hIx.prod hIt).mem_nhds ⟨hXt, ht⟩)
    have hX_cont : ContinuousAt X t := hX.continuousAt
    have hslope : Tendsto (fun s ↦ (s - t)⁻¹ * (X s - X t)) (nhdsWithin t {t}ᶜ)
        (nhds (deriv X t)) := by
      have h0 : (fun s ↦ (s - t)⁻¹ * (X s - X t)) = slope X t := by
        ext s; rw [slope_def_field, div_eq_inv_mul]
      rw [h0]
      exact hX.hasDerivAt.tendsto_slope
    obtain ⟨δ₁, hδ₁, hslope_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope 1 zero_lt_one
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    let M := |deriv X t| + 1
    have hM : 0 < M := by positivity
    obtain ⟨δ₂, hδ₂, hΦ_close⟩ := Metric.continuousAt_iff.mp hΦ_cont (ε / M) (div_pos hε hM)
    obtain ⟨δ₃, hδ₃, hX_close⟩ := Metric.continuousAt_iff.mp hX_cont δ₂ hδ₂
    obtain ⟨δ₄, hδ₄, hIx_ball⟩ := Metric.isOpen_iff.mp hIx (X t) hXt
    obtain ⟨δ₅, hδ₅, hIt_ball⟩ := Metric.isOpen_iff.mp hIt t ht
    obtain ⟨δ₆, hδ₆, hX_ix⟩ := Metric.continuousAt_iff.mp hX_cont δ₄ hδ₄
    let δ := min δ₁ (min δ₂ (min δ₃ (min δ₅ δ₆)))
    have hδ : 0 < δ := by positivity
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun s hs ↦ ?_⟩
    have hs1 : dist s t < δ₁ := lt_of_lt_of_le hs (min_le_left _ _)
    have hs234 : dist s t < min δ₂ (min δ₃ (min δ₅ δ₆)) := lt_of_lt_of_le hs (min_le_right _ _)
    have hs2 : dist s t < δ₂ := lt_of_lt_of_le hs234 (min_le_left _ _)
    have hs34 : dist s t < min δ₃ (min δ₅ δ₆) := lt_of_lt_of_le hs234 (min_le_right _ _)
    have hs3 : dist s t < δ₃ := lt_of_lt_of_le hs34 (min_le_left _ _)
    have hs56 : dist s t < min δ₅ δ₆ := lt_of_lt_of_le hs34 (min_le_right _ _)
    have hs5 : dist s t < δ₅ := lt_of_lt_of_le hs56 (min_le_left _ _)
    have hs6 : dist s t < δ₆ := lt_of_lt_of_le hs56 (min_le_right _ _)
    simp only [R, intervalIntegral.integral_same, sub_zero, smul_zero, dist_zero_right,
      Real.norm_eq_abs]
    rcases eq_or_ne s t with rfl | hne
    · simpa using hε
    · have hX_lt2 : |X s - X t| < δ₂ := by simpa [Real.dist_eq] using hX_close hs3
      have hXs_mem : X s ∈ Ix := hIx_ball (hX_ix hs6)
      have hs_mem : s ∈ It := hIt_ball hs5
      have hbd_int : ‖∫ x in (X t)..(X s), (Φ x s - Φ (X t) t)‖ ≤ (ε / M) * |X s - X t| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
        have hx_dist : |x - X t| ≤ |X s - X t| := by
          rcases le_total (X t) (X s) with hle | hle
          · rw [uIoc_of_le hle] at hx
            rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith)]
            exact sub_le_sub_right hx.2 (X t)
          · rw [uIoc_of_ge hle] at hx
            rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith)]
            linarith [hx.1]
        have hp_dist : dist (x, s) (X t, t) < δ₂ := by
          rw [Prod.dist_eq]
          exact max_lt (by rw [Real.dist_eq]; exact lt_of_le_of_lt hx_dist hX_lt2) hs2
        exact (hΦ_close hp_dist).le
      have hsl_lt : |(s - t)⁻¹ * (X s - X t)| < M := by
        have hd_sl := hslope_bd hne hs1
        rw [Real.dist_eq] at hd_sl
        linarith [abs_sub_abs_le_abs_sub ((s - t)⁻¹ * (X s - X t)) (deriv X t)]
      calc |(|s - t|⁻¹ * |∫ x in (X t)..(X s), (Φ x s - Φ (X t) t)|)|
          = |s - t|⁻¹ * |∫ x in (X t)..(X s), (Φ x s - Φ (X t) t)| :=
            abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (abs_nonneg _))
        _ ≤ |s - t|⁻¹ * ((ε / M) * |X s - X t|) := by
            rw [← Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left hbd_int (inv_nonneg.mpr (abs_nonneg _))
        _ = (ε / M) * |(s - t)⁻¹ * (X s - X t)| := by
            rw [abs_mul, abs_inv]; ring
        _ < (ε / M) * M := mul_lt_mul_of_pos_left hsl_lt (div_pos hε hM)
        _ = ε := div_mul_cancel₀ ε hM.ne'
  have hd_lin : HasDerivAt (fun s ↦ (X s - X t) * Φ (X t) t) (deriv X t * Φ (X t) t) t := by
    simpa using (hX.hasDerivAt.sub_const (X t)).mul_const (Φ (X t) t)
  have hd_sum := (hd_fixed.add hd_lin).add hd_rem
  rw [add_zero] at hd_sum
  refine hd_sum.congr_of_eventuallyEq ?_
  have hX_ev : ∀ᶠ s in nhds t, X s ∈ Ix ∧ s ∈ It :=
    (hX.continuousAt.eventually (hIx.mem_nhds hXt)).and (hIt.mem_nhds ht)
  filter_upwards [hX_ev] with s ⟨hXs, hs⟩
  have hcont_s : ContinuousOn (fun x ↦ Φ x s) Ix :=
    hΦ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, hs⟩
  have hi1 : IntervalIntegrable (fun x ↦ Φ x s) volume a (X t) :=
    (hcont_s.mono (hIx_conv.ordConnected.uIcc_subset ha hXt)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun x ↦ Φ x s) volume (X t) (X s) :=
    (hcont_s.mono (hIx_conv.ordConnected.uIcc_subset hXt hXs)).intervalIntegrable
  have hconst_int : ∫ _ in (X t)..(X s), Φ (X t) t = (X s - X t) * Φ (X t) t := by
    simp [intervalIntegral.integral_const]
  have hR_eq : R s = (∫ x in (X t)..(X s), Φ x s) - (X s - X t) * Φ (X t) t := by
    dsimp only [R]
    rw [intervalIntegral.integral_sub hi2 intervalIntegrable_const, hconst_int]
  dsimp only [Pi.add_apply]
  rw [hR_eq, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  ring

end ParametricHelpers

/-! ### Section 1: Conservation of Mass in One-Dimensional Fluid Mechanics (Section 2) -/

section FluidMassConservation

/-- Integral conservation of mass on spatial domain `Ix` and time domain `It`: for every interval
$[x_\ell, x_r]$ with $x_\ell, x_r \in I_x$ and $x_\ell \le x_r$ and every $t \in I_t$, the time
derivative of total mass $\int_{x_\ell}^{x_r} \rho(x, t)\,dx$ equals the net mass influx
$\rho(x_\ell, t) u(x_\ell, t) - \rho(x_r, t) u(x_r, t)$. -/
@[expose]
def SatisfiesFluidMassBalanceOn (Ix It : Set ℝ) (ρ u : ℝ → ℝ → ℝ) : Prop :=
  ∀ xℓ ∈ Ix, ∀ xr ∈ Ix, xℓ ≤ xr → ∀ t ∈ It,
    HasDerivAt (fun s ↦ ∫ x in xℓ..xr, ρ x s) (ρ xℓ t * u xℓ t - ρ xr t * u xr t) t

lemma satisfiesFluidMassBalanceOn_def (Ix It : Set ℝ) (ρ u : ℝ → ℝ → ℝ) :
    SatisfiesFluidMassBalanceOn Ix It ρ u =
      ∀ xℓ ∈ Ix, ∀ xr ∈ Ix, xℓ ≤ xr → ∀ t ∈ It,
        HasDerivAt (fun s ↦ ∫ x in xℓ..xr, ρ x s) (ρ xℓ t * u xℓ t - ρ xr t * u xr t) t := rfl

@[simp, grind =]
lemma satisfiesFluidMassBalanceOn_iff {Ix It : Set ℝ} {ρ u : ℝ → ℝ → ℝ} :
    SatisfiesFluidMassBalanceOn Ix It ρ u ↔
      ∀ xℓ ∈ Ix, ∀ xr ∈ Ix, xℓ ≤ xr → ∀ t ∈ It,
        HasDerivAt (fun s ↦ ∫ x in xℓ..xr, ρ x s) (ρ xℓ t * u xℓ t - ρ xr t * u xr t) t :=
  Iff.rfl

/-- Conservative differential continuity equation $\rho_t + (\rho u)_x = 0$ on $I_x \times I_t$. -/
@[expose]
def SatisfiesFluidContinuityPDEOn (Ix It : Set ℝ) (ρ u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ix, ∀ t ∈ It, deriv (fun s ↦ ρ x s) t + deriv (fun y ↦ ρ y t * u y t) x = 0

lemma satisfiesFluidContinuityPDEOn_def (Ix It : Set ℝ) (ρ u : ℝ → ℝ → ℝ) :
    SatisfiesFluidContinuityPDEOn Ix It ρ u =
      ∀ x ∈ Ix, ∀ t ∈ It, deriv (fun s ↦ ρ x s) t + deriv (fun y ↦ ρ y t * u y t) x = 0 := rfl

@[simp, grind =]
lemma satisfiesFluidContinuityPDEOn_iff {Ix It : Set ℝ} {ρ u : ℝ → ℝ → ℝ} :
    SatisfiesFluidContinuityPDEOn Ix It ρ u ↔
      ∀ x ∈ Ix, ∀ t ∈ It, deriv (fun s ↦ ρ x s) t + deriv (fun y ↦ ρ y t * u y t) x = 0 :=
  Iff.rfl

/-- Euler's expanded continuity equation $\rho_t + u \rho_x + \rho u_x = 0$ on $I_x \times I_t$. -/
@[expose]
def SatisfiesEulerContinuityOn (Ix It : Set ℝ) (ρ u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ix, ∀ t ∈ It,
    deriv (fun s ↦ ρ x s) t + u x t * deriv (fun y ↦ ρ y t) x +
      ρ x t * deriv (fun y ↦ u y t) x = 0

lemma satisfiesEulerContinuityOn_def (Ix It : Set ℝ) (ρ u : ℝ → ℝ → ℝ) :
    SatisfiesEulerContinuityOn Ix It ρ u =
      ∀ x ∈ Ix, ∀ t ∈ It,
        deriv (fun s ↦ ρ x s) t + u x t * deriv (fun y ↦ ρ y t) x +
          ρ x t * deriv (fun y ↦ u y t) x = 0 := rfl

@[simp, grind =]
lemma satisfiesEulerContinuityOn_iff {Ix It : Set ℝ} {ρ u : ℝ → ℝ → ℝ} :
    SatisfiesEulerContinuityOn Ix It ρ u ↔
      ∀ x ∈ Ix, ∀ t ∈ It,
        deriv (fun s ↦ ρ x s) t + u x t * deriv (fun y ↦ ρ y t) x +
          ρ x t * deriv (fun y ↦ u y t) x = 0 :=
  Iff.rfl

/-- When $\rho(\cdot, t)$ and $u(\cdot, t)$ are spatially differentiable on $I_x$, the conservative
continuity PDE $\rho_t + (\rho u)_x = 0$ is equivalent to Euler's continuity equation
$\rho_t + u \rho_x + \rho u_x = 0$. -/
theorem satisfiesFluidContinuityPDEOn_iff_euler {Ix It : Set ℝ} {ρ u : ℝ → ℝ → ℝ}
    (hρ : ∀ x ∈ Ix, ∀ t ∈ It, DifferentiableAt ℝ (fun y ↦ ρ y t) x)
    (hu : ∀ x ∈ Ix, ∀ t ∈ It, DifferentiableAt ℝ (fun y ↦ u y t) x) :
    SatisfiesFluidContinuityPDEOn Ix It ρ u ↔ SatisfiesEulerContinuityOn Ix It ρ u := by
  refine forall₂_congr fun x hx ↦ forall₂_congr fun t ht ↦ ?_
  have hmul : deriv (fun y ↦ ρ y t * u y t) x =
      deriv (fun y ↦ ρ y t) x * u x t + ρ x t * deriv (fun y ↦ u y t) x :=
    deriv_mul (hρ x hx t ht) (hu x hx t ht)
  rw [hmul]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For $C^1$ density $\rho$ and velocity $u$ on an open spatial interval $I_x$ and open time
domain $I_t$, integral mass conservation is equivalent to the continuity PDE
$\rho_t + (\rho u)_x = 0$. -/
theorem satisfiesFluidMassBalanceOn_iff_pde {Ix It : Set ℝ}
    (hIx : IsOpen Ix) (hIx_conv : Convex ℝ Ix) (hIt : IsOpen It)
    {ρ u : ℝ → ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ix ×ˢ It))
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Ix ×ˢ It)) :
    SatisfiesFluidMassBalanceOn Ix It ρ u ↔ SatisfiesFluidContinuityPDEOn Ix It ρ u :=
  integral_balance_iff_divergence_pde hIx hIx_conv hIt hρ (hρ.mul hu)

/-- For $C^1$ density $\rho$ and velocity $u$ on an open spatial interval $I_x$ and open time
domain $I_t$, integral mass conservation is equivalent to Euler's continuity equation
$\rho_t + u \rho_x + \rho u_x = 0$. -/
theorem satisfiesFluidMassBalanceOn_iff_euler {Ix It : Set ℝ}
    (hIx : IsOpen Ix) (hIx_conv : Convex ℝ Ix) (hIt : IsOpen It)
    {ρ u : ℝ → ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ix ×ˢ It))
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Ix ×ˢ It)) :
    SatisfiesFluidMassBalanceOn Ix It ρ u ↔ SatisfiesEulerContinuityOn Ix It ρ u := by
  rw [satisfiesFluidMassBalanceOn_iff_pde hIx hIx_conv hIt hρ hu]
  exact satisfiesFluidContinuityPDEOn_iff_euler
    (fun x hx t ht ↦ (partial_x_eq_fderiv hIx hIt hρ hx ht).differentiableAt)
    (fun x hx t ht ↦ (partial_x_eq_fderiv hIx hIt hu hx ht).differentiableAt)

/-- Explicit smooth positive-density non-uniqueness witness: there exist two distinct $C^\infty$
state pairs $(\rho_1, u_1)$ and $(\rho_2, u_2)$ on $\mathbb{R} \times \mathbb{R}$ with strictly
positive densities $\rho_1, \rho_2 > 0$, sharing identical initial density and initial velocity at
$t = 0$, both satisfying the integral mass balance and continuity PDEs everywhere, yet having
$\rho_1(0, 1) \ne \rho_2(0, 1)$. -/
theorem exists_distinct_fluidMassBalance_same_init :
    ∃ ρ₁ u₁ ρ₂ u₂ : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry ρ₁) ∧ ContDiff ℝ ∞ (Function.uncurry u₁) ∧
      ContDiff ℝ ∞ (Function.uncurry ρ₂) ∧ ContDiff ℝ ∞ (Function.uncurry u₂) ∧
      (∀ x t, 0 < ρ₁ x t) ∧ (∀ x t, 0 < ρ₂ x t) ∧
      (∀ x, ρ₁ x 0 = ρ₂ x 0) ∧ (∀ x, u₁ x 0 = u₂ x 0) ∧
      ρ₁ 0 1 ≠ ρ₂ 0 1 ∧
      SatisfiesFluidMassBalanceOn univ univ ρ₁ u₁ ∧
      SatisfiesFluidContinuityPDEOn univ univ ρ₁ u₁ ∧
      SatisfiesEulerContinuityOn univ univ ρ₁ u₁ ∧
      SatisfiesFluidMassBalanceOn univ univ ρ₂ u₂ ∧
      SatisfiesFluidContinuityPDEOn univ univ ρ₂ u₂ ∧
      SatisfiesEulerContinuityOn univ univ ρ₂ u₂ := by
  let ρ₁ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let u₁ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let ρ₂ : ℝ → ℝ → ℝ := fun _ t ↦ Real.exp (-t ^ 2 / 2)
  let u₂ : ℝ → ℝ → ℝ := fun x t ↦ t * x
  have hcd_ρ₁ : ContDiff ℝ ∞ (Function.uncurry ρ₁) := contDiff_const
  have hcd_u₁ : ContDiff ℝ ∞ (Function.uncurry u₁) := contDiff_const
  have hcd_ρ₂ : ContDiff ℝ ∞ (Function.uncurry ρ₂) := by
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.exp (-p.2 ^ 2 / 2))
    fun_prop
  have hcd_u₂ : ContDiff ℝ ∞ (Function.uncurry u₂) := by
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.2 * p.1)
    fun_prop
  have hpde₁ : SatisfiesFluidContinuityPDEOn univ univ ρ₁ u₁ := fun x _ t _ ↦ by
    simp [ρ₁, u₁]
  have hpde₂ : SatisfiesFluidContinuityPDEOn univ univ ρ₂ u₂ := fun x _ t _ ↦ by
    have hdt : HasDerivAt (fun s ↦ Real.exp (-s ^ 2 / 2))
        (-t * Real.exp (-t ^ 2 / 2)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) (-t) t := by
        convert ((hasDerivAt_pow 2 t).neg.div_const 2) using 1
        ring
      simpa [mul_comm] using h1.exp
    have hdx : HasDerivAt (fun y ↦ Real.exp (-t ^ 2 / 2) * (t * y))
        (t * Real.exp (-t ^ 2 / 2)) x := by
      have hlin : HasDerivAt (fun y ↦ (Real.exp (-t ^ 2 / 2) * t) * y)
          (Real.exp (-t ^ 2 / 2) * t) x := by
        simpa using (hasDerivAt_id x).const_mul (Real.exp (-t ^ 2 / 2) * t)
      convert hlin using 1
      · ext y; ring
      · ring
    dsimp only [ρ₂, u₂]
    rw [hdt.deriv, hdx.deriv]
    ring
  have hbal₁ := (satisfiesFluidMassBalanceOn_iff_pde isOpen_univ convex_univ isOpen_univ
    (hcd_ρ₁.of_le (by simp)).contDiffOn (hcd_u₁.of_le (by simp)).contDiffOn).mpr hpde₁
  have hbal₂ := (satisfiesFluidMassBalanceOn_iff_pde isOpen_univ convex_univ isOpen_univ
    (hcd_ρ₂.of_le (by simp)).contDiffOn (hcd_u₂.of_le (by simp)).contDiffOn).mpr hpde₂
  have heul₁ := (satisfiesFluidMassBalanceOn_iff_euler isOpen_univ convex_univ isOpen_univ
    (hcd_ρ₁.of_le (by simp)).contDiffOn (hcd_u₁.of_le (by simp)).contDiffOn).mp hbal₁
  have heul₂ := (satisfiesFluidMassBalanceOn_iff_euler isOpen_univ convex_univ isOpen_univ
    (hcd_ρ₂.of_le (by simp)).contDiffOn (hcd_u₂.of_le (by simp)).contDiffOn).mp hbal₂
  refine ⟨ρ₁, u₁, ρ₂, u₂, hcd_ρ₁, hcd_u₁, hcd_ρ₂, hcd_u₂,
    fun _ _ ↦ zero_lt_one, fun _ t ↦ Real.exp_pos _,
    fun _ ↦ by simp [ρ₁, ρ₂], fun _ ↦ by simp [u₁, u₂], ?_,
    hbal₁, hpde₁, heul₁, hbal₂, hpde₂, heul₂⟩
  dsimp only [ρ₁, ρ₂]
  intro heq
  have hlt : (-1 ^ 2 / 2 : ℝ) < 0 := by norm_num
  have hexp : Real.exp (-1 ^ 2 / 2) < 1 := Real.exp_lt_one_iff.mpr hlt
  linarith

end FluidMassConservation

/-! ### Section 2: Scalar Conservation Laws, Shocks, and Global Well-Posedness (Section 3) -/

section ScalarConservationLaws

/-- Integral scalar conservation balance: for every interval $[x_\ell, x_r] \subseteq I_x$ with
$x_\ell \le x_r$ and every $t \in I_t$,
$\frac{d}{dt} \int_{x_\ell}^{x_r} H(u(x, t))\,dx = F(u(x_\ell, t)) - F(u(x_r, t))$. -/
@[expose]
def SatisfiesScalarIntegralBalanceOn (Ix It : Set ℝ) (H F : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ xℓ ∈ Ix, ∀ xr ∈ Ix, xℓ ≤ xr → ∀ t ∈ It,
    HasDerivAt (fun s ↦ ∫ x in xℓ..xr, H (u x s)) (F (u xℓ t) - F (u xr t)) t

lemma satisfiesScalarIntegralBalanceOn_def (Ix It : Set ℝ) (H F : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    SatisfiesScalarIntegralBalanceOn Ix It H F u =
      ∀ xℓ ∈ Ix, ∀ xr ∈ Ix, xℓ ≤ xr → ∀ t ∈ It,
        HasDerivAt (fun s ↦ ∫ x in xℓ..xr, H (u x s)) (F (u xℓ t) - F (u xr t)) t := rfl

@[simp, grind =]
lemma satisfiesScalarIntegralBalanceOn_iff {Ix It : Set ℝ} {H F : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    SatisfiesScalarIntegralBalanceOn Ix It H F u ↔
      ∀ xℓ ∈ Ix, ∀ xr ∈ Ix, xℓ ≤ xr → ∀ t ∈ It,
        HasDerivAt (fun s ↦ ∫ x in xℓ..xr, H (u x s)) (F (u xℓ t) - F (u xr t)) t :=
  Iff.rfl

/-- Conservative scalar PDE $\partial_t H(u) + \partial_x F(u) = 0$ on $I_x \times I_t$. -/
@[expose]
def SatisfiesScalarConservationPDEOn (Ix It : Set ℝ) (H F : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ix, ∀ t ∈ It, deriv (fun s ↦ H (u x s)) t + deriv (fun y ↦ F (u y t)) x = 0

lemma satisfiesScalarConservationPDEOn_def (Ix It : Set ℝ) (H F : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    SatisfiesScalarConservationPDEOn Ix It H F u =
      ∀ x ∈ Ix, ∀ t ∈ It, deriv (fun s ↦ H (u x s)) t + deriv (fun y ↦ F (u y t)) x = 0 := rfl

@[simp, grind =]
lemma satisfiesScalarConservationPDEOn_iff {Ix It : Set ℝ} {H F : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    SatisfiesScalarConservationPDEOn Ix It H F u ↔
      ∀ x ∈ Ix, ∀ t ∈ It, deriv (fun s ↦ H (u x s)) t + deriv (fun y ↦ F (u y t)) x = 0 :=
  Iff.rfl

/-- Quasilinear scalar PDE $\dot{H}(u) u_t + \dot{F}(u) u_x = 0$ on $I_x \times I_t$. -/
@[expose]
def SatisfiesScalarQuasilinearPDEOn (Ix It : Set ℝ) (H F : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ix, ∀ t ∈ It,
    deriv H (u x t) * deriv (fun s ↦ u x s) t + deriv F (u x t) * deriv (fun y ↦ u y t) x = 0

lemma satisfiesScalarQuasilinearPDEOn_def (Ix It : Set ℝ) (H F : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    SatisfiesScalarQuasilinearPDEOn Ix It H F u =
      ∀ x ∈ Ix, ∀ t ∈ It,
        deriv H (u x t) * deriv (fun s ↦ u x s) t +
          deriv F (u x t) * deriv (fun y ↦ u y t) x = 0 := rfl

@[simp, grind =]
lemma satisfiesScalarQuasilinearPDEOn_iff {Ix It : Set ℝ} {H F : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    SatisfiesScalarQuasilinearPDEOn Ix It H F u ↔
      ∀ x ∈ Ix, ∀ t ∈ It,
        deriv H (u x t) * deriv (fun s ↦ u x s) t +
          deriv F (u x t) * deriv (fun y ↦ u y t) x = 0 :=
  Iff.rfl

/-- Scalar characteristic speed $a(u) = \dot{F}(u) / \dot{H}(u)$ associated with conserved
quantity $H$ and flux $F$. -/
@[expose]
noncomputable def scalarCharSpeed (H F : ℝ → ℝ) (u : ℝ) : ℝ :=
  deriv F u / deriv H u

lemma scalarCharSpeed_def (H F : ℝ → ℝ) :
    scalarCharSpeed H F = fun u ↦ deriv F u / deriv H u := rfl

@[simp, grind =]
lemma scalarCharSpeed_apply (H F : ℝ → ℝ) (u : ℝ) :
    scalarCharSpeed H F u = deriv F u / deriv H u := rfl

/-- Characteristic-speed scalar transport PDE $u_t + (\dot{F}(u) / \dot{H}(u)) u_x = 0$ on
$I_x \times I_t$. -/
@[expose]
def SatisfiesScalarTransportPDEOn (Ix It : Set ℝ) (H F : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ix, ∀ t ∈ It,
    deriv (fun s ↦ u x s) t + scalarCharSpeed H F (u x t) * deriv (fun y ↦ u y t) x = 0

lemma satisfiesScalarTransportPDEOn_def (Ix It : Set ℝ) (H F : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    SatisfiesScalarTransportPDEOn Ix It H F u =
      ∀ x ∈ Ix, ∀ t ∈ It,
        deriv (fun s ↦ u x s) t + scalarCharSpeed H F (u x t) * deriv (fun y ↦ u y t) x = 0 := rfl

@[simp, grind =]
lemma satisfiesScalarTransportPDEOn_iff {Ix It : Set ℝ} {H F : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    SatisfiesScalarTransportPDEOn Ix It H F u ↔
      ∀ x ∈ Ix, ∀ t ∈ It,
        deriv (fun s ↦ u x s) t + scalarCharSpeed H F (u x t) * deriv (fun y ↦ u y t) x = 0 :=
  Iff.rfl

/-- For $C^1$ functions $H, F : \mathbb{R} \to \mathbb{R}$ and a $C^1$ state field $u$ on an open
spatial interval $I_x$ and open time domain $I_t$, the integral balance is equivalent to the
conservative PDE $\partial_t H(u) + \partial_x F(u) = 0$. -/
theorem satisfiesScalarIntegralBalanceOn_iff_pde {Ix It : Set ℝ}
    (hIx : IsOpen Ix) (hIx_conv : Convex ℝ Ix) (hIt : IsOpen It)
    {H F : ℝ → ℝ} (hH : ContDiff ℝ 1 H) (hF : ContDiff ℝ 1 F)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Ix ×ˢ It)) :
    SatisfiesScalarIntegralBalanceOn Ix It H F u ↔
      SatisfiesScalarConservationPDEOn Ix It H F u :=
  integral_balance_iff_divergence_pde hIx hIx_conv hIt (hH.comp_contDiffOn hu)
    (hF.comp_contDiffOn hu)

/-- Under pointwise differentiability of $H$, $F$, and $u$, the conservative PDE
$\partial_t H(u) + \partial_x F(u) = 0$ is equivalent to the quasilinear PDE
$\dot{H}(u) u_t + \dot{F}(u) u_x = 0$. -/
theorem satisfiesScalarConservationPDEOn_iff_quasilinear {Ix It : Set ℝ}
    {H F : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hH : ∀ x ∈ Ix, ∀ t ∈ It, DifferentiableAt ℝ H (u x t))
    (hF : ∀ x ∈ Ix, ∀ t ∈ It, DifferentiableAt ℝ F (u x t))
    (hut : ∀ x ∈ Ix, ∀ t ∈ It, DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hux : ∀ x ∈ Ix, ∀ t ∈ It, DifferentiableAt ℝ (fun y ↦ u y t) x) :
    SatisfiesScalarConservationPDEOn Ix It H F u ↔
      SatisfiesScalarQuasilinearPDEOn Ix It H F u := by
  refine forall₂_congr fun x hx ↦ forall₂_congr fun t ht ↦ ?_
  have hdH : deriv (fun s ↦ H (u x s)) t = deriv H (u x t) * deriv (fun s ↦ u x s) t :=
    ((hH x hx t ht).hasDerivAt.comp t (hut x hx t ht).hasDerivAt).deriv
  have hdF : deriv (fun y ↦ F (u y t)) x = deriv F (u x t) * deriv (fun y ↦ u y t) x :=
    ((hF x hx t ht).hasDerivAt.comp x (hux x hx t ht).hasDerivAt).deriv
  rw [hdH, hdF]

/-- When $\dot{H}(u(x, t)) \ne 0$ on $I_x \times I_t$, the quasilinear PDE
$\dot{H}(u) u_t + \dot{F}(u) u_x = 0$ is equivalent to the transport PDE
$u_t + (\dot{F}(u) / \dot{H}(u)) u_x = 0$. -/
theorem satisfiesScalarQuasilinearPDEOn_iff_transport {Ix It : Set ℝ}
    {H F : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hH' : ∀ x ∈ Ix, ∀ t ∈ It, deriv H (u x t) ≠ 0) :
    SatisfiesScalarQuasilinearPDEOn Ix It H F u ↔
      SatisfiesScalarTransportPDEOn Ix It H F u := by
  refine forall₂_congr fun x hx ↦ forall₂_congr fun t ht ↦ ?_
  have hne := hH' x hx t ht
  rw [scalarCharSpeed_apply]
  constructor <;> intro h
  · have hdiv := congrArg (· / deriv H (u x t)) h
    rw [zero_div, add_div, mul_div_cancel_left₀ _ hne, mul_div_right_comm] at hdiv
    exact hdiv
  · have hmul := congrArg (deriv H (u x t) * ·) h
    rw [mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ _ hne] at hmul
    exact hmul

/-- When $H$, $F$, and $u$ are differentiable and $\dot{H}(u(x, t)) \ne 0$ on $I_x \times I_t$,
the conservative PDE $\partial_t H(u) + \partial_x F(u) = 0$ is equivalent to
$u_t + (\dot{F}(u) / \dot{H}(u)) u_x = 0$. -/
theorem satisfiesScalarConservationPDEOn_iff_transport {Ix It : Set ℝ}
    {H F : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hH : ∀ x ∈ Ix, ∀ t ∈ It, DifferentiableAt ℝ H (u x t))
    (hF : ∀ x ∈ Ix, ∀ t ∈ It, DifferentiableAt ℝ F (u x t))
    (hut : ∀ x ∈ Ix, ∀ t ∈ It, DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hux : ∀ x ∈ Ix, ∀ t ∈ It, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hH' : ∀ x ∈ Ix, ∀ t ∈ It, deriv H (u x t) ≠ 0) :
    SatisfiesScalarConservationPDEOn Ix It H F u ↔
      SatisfiesScalarTransportPDEOn Ix It H F u :=
  (satisfiesScalarConservationPDEOn_iff_quasilinear hH hF hut hux).trans
    (satisfiesScalarQuasilinearPDEOn_iff_transport hH')

/-- Lax scalar shock entropy condition $a(u_r) < S < a(u_\ell)$ across a discontinuity of speed
$S$ separating left state $u_\ell$ and right state $u_r$. -/
@[expose]
def SatisfiesLaxShockEntropy (H F : ℝ → ℝ) (S uℓ ur : ℝ) : Prop :=
  scalarCharSpeed H F ur < S ∧ S < scalarCharSpeed H F uℓ

lemma satisfiesLaxShockEntropy_def (H F : ℝ → ℝ) (S uℓ ur : ℝ) :
    SatisfiesLaxShockEntropy H F S uℓ ur =
      (scalarCharSpeed H F ur < S ∧ S < scalarCharSpeed H F uℓ) := rfl

@[simp, grind =]
lemma satisfiesLaxShockEntropy_iff {H F : ℝ → ℝ} {S uℓ ur : ℝ} :
    SatisfiesLaxShockEntropy H F S uℓ ur ↔
      scalarCharSpeed H F ur < S ∧ S < scalarCharSpeed H F uℓ := Iff.rfl

/-- Scalar Rankine–Hugoniot jump relation $S (H(u_\ell) - H(u_r)) = F(u_\ell) - F(u_r)$ across a
discontinuity of speed $S$ separating left state $u_\ell$ and right state $u_r$. -/
@[expose]
def SatisfiesScalarJumpRelation (H F : ℝ → ℝ) (S uℓ ur : ℝ) : Prop :=
  S * (H uℓ - H ur) = F uℓ - F ur

lemma satisfiesScalarJumpRelation_def (H F : ℝ → ℝ) (S uℓ ur : ℝ) :
    SatisfiesScalarJumpRelation H F S uℓ ur = (S * (H uℓ - H ur) = F uℓ - F ur) := rfl

@[simp, grind =]
lemma satisfiesScalarJumpRelation_iff {H F : ℝ → ℝ} {S uℓ ur : ℝ} :
    SatisfiesScalarJumpRelation H F S uℓ ur ↔ S * (H uℓ - H ur) = F uℓ - F ur := Iff.rfl

/-- Admissible scalar shock discontinuity satisfying both the Rankine–Hugoniot jump relation and
the Lax entropy inequality. -/
@[expose]
def IsScalarShockAt (H F : ℝ → ℝ) (S uℓ ur : ℝ) : Prop :=
  SatisfiesScalarJumpRelation H F S uℓ ur ∧ SatisfiesLaxShockEntropy H F S uℓ ur

lemma isScalarShockAt_def (H F : ℝ → ℝ) (S uℓ ur : ℝ) :
    IsScalarShockAt H F S uℓ ur =
      (SatisfiesScalarJumpRelation H F S uℓ ur ∧ SatisfiesLaxShockEntropy H F S uℓ ur) := rfl

@[simp, grind =]
lemma isScalarShockAt_iff {H F : ℝ → ℝ} {S uℓ ur : ℝ} :
    IsScalarShockAt H F S uℓ ur ↔
      SatisfiesScalarJumpRelation H F S uℓ ur ∧ SatisfiesLaxShockEntropy H F S uℓ ur := Iff.rfl

/-- **1D Leibniz Jump-Defect Formula Across a Moving Discontinuity**: if $u$ agrees with $C^1$
classical solutions $u_{\mathrm{Left}}$ on $\{x < X(s)\}$ and $u_{\mathrm{Right}}$ on
$\{X(s) < x\}$ with $x_\ell < X(t) < x_r$, then $\frac{d}{dt} \int_{x_\ell}^{x_r} H(u(x, t))\,dx$
equals $(F(u(x_\ell, t)) - F(u(x_r, t))) +
\bigl(\dot{X}(t)(H(u_\ell) - H(u_r)) - (F(u_\ell) - F(u_r))\bigr)$. -/
theorem hasDerivAt_scalarIntegral_across_discontinuity {Ix It : Set ℝ}
    (hIx : IsOpen Ix) (hIx_conv : Convex ℝ Ix) (hIt : IsOpen It)
    {H F : ℝ → ℝ} (hH : ContDiff ℝ 1 H) (hF : ContDiff ℝ 1 F)
    {X : ℝ → ℝ} {uLeft uRight u : ℝ → ℝ → ℝ}
    (huL : ContDiffOn ℝ 1 (Function.uncurry uLeft) (Ix ×ˢ It))
    (huR : ContDiffOn ℝ 1 (Function.uncurry uRight) (Ix ×ˢ It))
    (heqL : ∀ x ∈ Ix, ∀ s ∈ It, x < X s → u x s = uLeft x s)
    (heqR : ∀ x ∈ Ix, ∀ s ∈ It, X s < x → u x s = uRight x s)
    {xℓ xr t : ℝ} (hxℓ : xℓ ∈ Ix) (hxr : xr ∈ Ix) (ht : t ∈ It)
    (hltL : xℓ < X t) (hltR : X t < xr) (hX : DifferentiableAt ℝ X t)
    (hpdeL : ∀ x ∈ Ix, x < X t →
      deriv (fun s ↦ H (uLeft x s)) t + deriv (fun y ↦ F (uLeft y t)) x = 0)
    (hpdeR : ∀ x ∈ Ix, X t < x →
      deriv (fun s ↦ H (uRight x s)) t + deriv (fun y ↦ F (uRight y t)) x = 0) :
    HasDerivAt (fun s ↦ ∫ x in xℓ..xr, H (u x s))
      (F (u xℓ t) - F (u xr t) +
        (deriv X t * (H (uLeft (X t) t) - H (uRight (X t) t)) -
          (F (uLeft (X t) t) - F (uRight (X t) t)))) t := by
  have hXt : X t ∈ Ix := hIx_conv.ordConnected.out hxℓ hxr ⟨hltL.le, hltR.le⟩
  have hHL : ContDiffOn ℝ 1 (Function.uncurry fun x s ↦ H (uLeft x s)) (Ix ×ˢ It) :=
    hH.comp_contDiffOn huL
  have hFL : ContDiffOn ℝ 1 (Function.uncurry fun x s ↦ F (uLeft x s)) (Ix ×ˢ It) :=
    hF.comp_contDiffOn huL
  have hHR : ContDiffOn ℝ 1 (Function.uncurry fun x s ↦ H (uRight x s)) (Ix ×ˢ It) :=
    hH.comp_contDiffOn huR
  have hFR : ContDiffOn ℝ 1 (Function.uncurry fun x s ↦ F (uRight x s)) (Ix ×ˢ It) :=
    hF.comp_contDiffOn huR
  have hdL := hasDerivAt_intervalIntegral_moving_right hIx hIx_conv hIt hHL hxℓ ht hXt hX
  have hdR_neg := (hasDerivAt_intervalIntegral_moving_right hIx hIx_conv hIt hHR hxr ht hXt hX).neg
  have hdR : HasDerivAt (fun s ↦ ∫ x in (X s)..xr, H (uRight x s))
      ((∫ x in (X t)..xr, deriv (fun s ↦ H (uRight x s)) t) -
        deriv X t * H (uRight (X t) t)) t := by
    refine (hdR_neg.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ intervalIntegral.integral_symm xr (X s))).congr_deriv ?_
    rw [intervalIntegral.integral_symm xr (X t)]
    ring
  have hsubL : Icc xℓ (X t) ⊆ Ix := hIx_conv.ordConnected.out hxℓ hXt
  have hsubR : Icc (X t) xr ⊆ Ix := hIx_conv.ordConnected.out hXt hxr
  have hint_FL : IntervalIntegrable (fun x ↦ deriv (fun y ↦ F (uLeft y t)) x) volume xℓ (X t) :=
    ((continuousOn_partial_x hIx hIt hFL ht).mono (by rwa [uIcc_of_le hltL.le])).intervalIntegrable
  have hftcL : ∫ x in xℓ..(X t), deriv (fun y ↦ F (uLeft y t)) x =
      F (uLeft (X t) t) - F (uLeft xℓ t) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun y ↦ F (uLeft y t))
      hltL.le ?_ ?_ hint_FL
    · exact hFL.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun z hz ↦ ⟨hsubL hz, ht⟩
    · intro z hz
      have hz_mem : z ∈ Ix := hsubL ⟨hz.1.le, hz.2.le⟩
      exact (partial_x_eq_fderiv hIx hIt hFL hz_mem ht).deriv ▸
        partial_x_eq_fderiv hIx hIt hFL hz_mem ht
  have hint_L_eq : ∫ x in xℓ..(X t), deriv (fun s ↦ H (uLeft x s)) t =
      F (u xℓ t) - F (uLeft (X t) t) := by
    have hae : EqOn (fun x ↦ deriv (fun s ↦ H (uLeft x s)) t)
        (fun x ↦ -deriv (fun y ↦ F (uLeft y t)) x) (Ioo xℓ (X t)) := fun x hx ↦
      eq_neg_of_add_eq_zero_left (hpdeL x (hsubL ⟨hx.1.le, hx.2.le⟩) hx.2)
    have hcongr : ∫ x in xℓ..(X t), deriv (fun s ↦ H (uLeft x s)) t =
        ∫ x in xℓ..(X t), -deriv (fun y ↦ F (uLeft y t)) x := by
      refine intervalIntegral.integral_congr_ae ?_
      have hnull : volume ({X t} : Set ℝ) = 0 := measure_singleton (X t)
      filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx_ne hx_ioc
      rw [uIoc_of_le hltL.le] at hx_ioc
      exact hae ⟨hx_ioc.1, lt_of_le_of_ne hx_ioc.2 hx_ne⟩
    rw [hcongr, intervalIntegral.integral_neg, hftcL, heqL xℓ hxℓ t ht hltL, neg_sub]
  have hint_FR : IntervalIntegrable (fun x ↦ deriv (fun y ↦ F (uRight y t)) x) volume (X t) xr :=
    ((continuousOn_partial_x hIx hIt hFR ht).mono (by rwa [uIcc_of_le hltR.le])).intervalIntegrable
  have hftcR : ∫ x in (X t)..xr, deriv (fun y ↦ F (uRight y t)) x =
      F (uRight xr t) - F (uRight (X t) t) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun y ↦ F (uRight y t))
      hltR.le ?_ ?_ hint_FR
    · exact hFR.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun z hz ↦ ⟨hsubR hz, ht⟩
    · intro z hz
      have hz_mem : z ∈ Ix := hsubR ⟨hz.1.le, hz.2.le⟩
      exact (partial_x_eq_fderiv hIx hIt hFR hz_mem ht).deriv ▸
        partial_x_eq_fderiv hIx hIt hFR hz_mem ht
  have hint_R_eq : ∫ x in (X t)..xr, deriv (fun s ↦ H (uRight x s)) t =
      F (uRight (X t) t) - F (u xr t) := by
    have hcongr : ∫ x in (X t)..xr, deriv (fun s ↦ H (uRight x s)) t =
        ∫ x in (X t)..xr, -deriv (fun y ↦ F (uRight y t)) x :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ by
        rw [uIoc_of_le hltR.le] at hx
        exact eq_neg_of_add_eq_zero_left (hpdeR x (hsubR ⟨hx.1.le, hx.2⟩) hx.1))
    rw [hcongr, intervalIntegral.integral_neg, hftcR, heqR xr hxr t ht hltR, neg_sub]
  have hd_sum : HasDerivAt (fun s ↦ (∫ x in xℓ..(X s), H (uLeft x s)) +
        (∫ x in (X s)..xr, H (uRight x s)))
      (F (u xℓ t) - F (u xr t) +
        (deriv X t * (H (uLeft (X t) t) - H (uRight (X t) t)) -
          (F (uLeft (X t) t) - F (uRight (X t) t)))) t :=
    (hdL.add hdR).congr_deriv (by rw [hint_L_eq, hint_R_eq]; ring)
  refine hd_sum.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ s in nhds t, s ∈ It ∧ xℓ < X s ∧ X s < xr :=
    Filter.Eventually.and (hIt.mem_nhds ht)
      (Filter.Eventually.and (hX.continuousAt.eventually (Ioi_mem_nhds hltL))
        (hX.continuousAt.eventually (Iio_mem_nhds hltR)))
  filter_upwards [hev] with s ⟨hs, hxsL, hxsR⟩
  have hsub_all : Icc xℓ xr ⊆ Ix := hIx_conv.ordConnected.out hxℓ hxr
  have hXs : X s ∈ Ix := hsub_all ⟨hxsL.le, hxsR.le⟩
  have hL_ae : ∀ᵐ x ∂volume, x ∈ uIoc xℓ (X s) → H (u x s) = H (uLeft x s) := by
    have hnull : volume ({X s} : Set ℝ) = 0 := measure_singleton (X s)
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx_ne hx_in
    rw [uIoc_of_le hxsL.le] at hx_in
    have hlt : x < X s := lt_of_le_of_ne hx_in.2 hx_ne
    rw [heqL x (hsub_all ⟨hx_in.1.le, hlt.le.trans hxsR.le⟩) s hs hlt]
  have hR_ae : ∀ᵐ x ∂volume, x ∈ uIoc (X s) xr → H (u x s) = H (uRight x s) :=
    Eventually.of_forall fun x hx_in ↦ by
      rw [uIoc_of_le hxsR.le] at hx_in
      rw [heqR x (hsub_all ⟨hxsL.le.trans hx_in.1.le, hx_in.2⟩) s hs hx_in.1]
  have hiL_s : IntervalIntegrable (fun x ↦ H (uLeft x s)) volume xℓ (X s) :=
    (hHL.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨(hIx_conv.ordConnected.uIcc_subset hxℓ hXs) hx, hs⟩).intervalIntegrable
  have hiR_s : IntervalIntegrable (fun x ↦ H (uRight x s)) volume (X s) xr :=
    (hHR.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨(hIx_conv.ordConnected.uIcc_subset hXs hxr) hx, hs⟩).intervalIntegrable
  have hi_uL : IntervalIntegrable (fun x ↦ H (u x s)) volume xℓ (X s) :=
    hiL_s.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (hL_ae.mono fun _ h hx ↦ (h hx).symm))
  have hi_uR : IntervalIntegrable (fun x ↦ H (u x s)) volume (X s) xr :=
    hiR_s.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (hR_ae.mono fun _ h hx ↦ (h hx).symm))
  rw [← intervalIntegral.integral_congr_ae hL_ae, ← intervalIntegral.integral_congr_ae hR_ae,
    intervalIntegral.integral_add_adjacent_intervals hi_uL hi_uR]

/-- **Rankine–Hugoniot Jump Equivalence**: across a differentiable discontinuity curve $x = X(t)$
with $x_\ell < X(t) < x_r$ separating $C^1$ solutions $u_{\mathrm{Left}}$ and $u_{\mathrm{Right}}$
of $\partial_t H(u) + \partial_x F(u) = 0$, the integral conservation law holds at time $t$ if and
only if the Rankine–Hugoniot jump relation
$\dot{X}(t)(H(u_\ell) - H(u_r)) = F(u_\ell) - F(u_r)$ holds. -/
theorem hasDerivAt_scalarIntegral_iff_jumpRelation {Ix It : Set ℝ}
    (hIx : IsOpen Ix) (hIx_conv : Convex ℝ Ix) (hIt : IsOpen It)
    {H F : ℝ → ℝ} (hH : ContDiff ℝ 1 H) (hF : ContDiff ℝ 1 F)
    {X : ℝ → ℝ} {uLeft uRight u : ℝ → ℝ → ℝ}
    (huL : ContDiffOn ℝ 1 (Function.uncurry uLeft) (Ix ×ˢ It))
    (huR : ContDiffOn ℝ 1 (Function.uncurry uRight) (Ix ×ˢ It))
    (heqL : ∀ x ∈ Ix, ∀ s ∈ It, x < X s → u x s = uLeft x s)
    (heqR : ∀ x ∈ Ix, ∀ s ∈ It, X s < x → u x s = uRight x s)
    {xℓ xr t : ℝ} (hxℓ : xℓ ∈ Ix) (hxr : xr ∈ Ix) (ht : t ∈ It)
    (hltL : xℓ < X t) (hltR : X t < xr) (hX : DifferentiableAt ℝ X t)
    (hpdeL : ∀ x ∈ Ix, x < X t →
      deriv (fun s ↦ H (uLeft x s)) t + deriv (fun y ↦ F (uLeft y t)) x = 0)
    (hpdeR : ∀ x ∈ Ix, X t < x →
      deriv (fun s ↦ H (uRight x s)) t + deriv (fun y ↦ F (uRight y t)) x = 0) :
    HasDerivAt (fun s ↦ ∫ x in xℓ..xr, H (u x s)) (F (u xℓ t) - F (u xr t)) t ↔
      SatisfiesScalarJumpRelation H F (deriv X t) (uLeft (X t) t) (uRight (X t) t) := by
  have hd := hasDerivAt_scalarIntegral_across_discontinuity hIx hIx_conv hIt hH hF huL huR
    heqL heqR hxℓ hxr ht hltL hltR hX hpdeL hpdeR
  rw [satisfiesScalarJumpRelation_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ hd.congr_deriv (by linarith)⟩
  have heq := h.unique hd
  linarith


end ScalarConservationLaws

end Papers.arxiv_2203_06857
