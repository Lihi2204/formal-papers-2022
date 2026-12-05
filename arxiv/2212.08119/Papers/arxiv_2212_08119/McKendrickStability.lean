module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sachin Shivakumar, Amritam Das, and Matthew M. Peet, "Representation of linear PDEs with spatial
integral terms as Partial Integral Equations", arXiv:2212.08119 (v1),
https://arxiv.org/abs/2212.08119. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_08119.McKendrickLyapunov
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# McKendrick Population PDE Lyapunov $L_2$-Decay Instantiation (`arXiv:2212.08119v1`)

This module proves injectivity of the McKendrick state-reconstruction operator $\mathcal{T}$,
verifies strict LPI coercivity $H \ge \frac{59}{30} \mathcal{T}^* \mathcal{T}$ and positive
definiteness $H \in [\Pi_3]_{1, 1}^+$ (`mckendrick_H_posDef`), and instantiates `lpi_stability_L2`
on the McKendrick population PDE with mortality rate $c = -1$.

## Main declarations

- `mckendrick_piTOp_injective`: injectivity of $\mathcal{T}$ on $L_2[0, 1]$.
- `mckendrick_H_posDef`: positive definiteness $H \in [\Pi_3]_{1, 1}^+$.
- `mckendrick_lpi_stability`: exponential $L_2$-decay of classical solutions of the McKendrick
  population PDE with mortality rate $c = -1$.

## Source correspondence

- `integral_representation_acc2023.tex` (`arXiv:2212.08119v1`):
  - Section VI (`\label{thm:LPI_stability}`, Theorem 6) and Section VII.A:
    Lyapunov LPI stability criterion applied to the McKendrick age-structured population model.

## Formalization notes

- For $n = (0, 1, 0)$ ($n_1 > 0$), $\mathcal{T}$ is compact and not bounded below on $L_2[0, 1]$,
  so the Lyapunov LPI criterion certifies exponential $L_2$-norm decay (`mckendrick_lpi_stability`)
  via `lpi_stability_L2` rather than full Sobolev $H$-norm decay (see
  `Papers/arxiv_2212_08119/README.md`, `## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_08119

open MeasureTheory

/-- Injectivity of the McKendrick state-reconstruction operator $\mathcal{T}$ on $L_2[0, 1]$. -/
theorem mckendrick_piTOp_injective {xf : IntervalL2 0 1 1}
    (h : piTOp 0 1 mckendrickBoundaryParams xf = 0) : xf = 0 := by
  let y := piState 0 1 zero_lt_one mckendrickBoundaryParams xf
  have hy_val : IntervalH1.value y.x1 = 0 := by
    have h2 : SobolevState.toL2 y = 0 := by
      rw [toL2_piState 0 1 zero_lt_one mckendrickBoundaryParams xf, h]
    have hproj := congrArg IntervalL2.proj31 h2
    simpa only [y, SobolevState.toL2_def, map_add, IntervalL2.proj31_incl30,
      IntervalL2.proj31_incl31, IntervalL2.proj31_incl32, zero_add, add_zero, map_zero] using hproj
  have hy_x1 : y.x1 = 0 := by
    apply PiLp.ext
    intro i
    fin_cases i
    apply TauCeti.W1p.ext_value
    have hae : (TauCeti.W1p.value (y.x1 0) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] 0 := by
      have hcoord := IntervalH1.coeFn_value_coord y.x1 0
      rw [hy_val] at hcoord
      filter_upwards [hcoord.symm, Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 2
        (volume.restrict (Set.Ioo (0 : ℝ) 1))] with s hs hzs
      rw [hs, hzs]
      rfl
    have hv : TauCeti.W1p.value (y.x1 0) = 0 :=
      Lp.ext_iff.mpr (hae.trans (Lp.coeFn_zero ℝ 2 _).symm)
    have hz : TauCeti.W1p.value (0 : ScalarH1 0 1) = 0 := by
      simpa only [← TauCeti.W1p.valueL_apply] using
        map_zero (TauCeti.W1p.valueL (mu := volume) (Omega := openInterval 0 1) (p := 2))
    change TauCeti.W1p.value (y.x1 0) = TauCeti.W1p.value 0
    rw [hz]
    exact hv
  have hy_x0 : y.x0 = 0 := by
    apply Lp.ext_iff.mpr
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 0)) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1))] with s hs
    rw [hs]
    ext i
    exact Fin.elim0 i
  have hy_x2 : y.x2 = 0 := by
    apply PiLp.ext
    intro i
    exact Fin.elim0 i
  have hy_diff : SobolevState.diffOp y = 0 := by
    rw [SobolevState.diffOp_def, hy_x0, hy_x1, hy_x2, IntervalH1.deriv_zero,
      IntervalH2.deriv2_zero]
    simp only [map_zero, add_zero]
  have hdx : SobolevState.diffOp y = xf :=
    diffOp_piState 0 1 zero_lt_one mckendrickBoundaryParams xf
  rw [← hdx]
  exact hy_diff

private lemma slice_lt_prod_integral (g f : ℝ → ℝ) {μ : Measure ℝ}
    (hμ : μ = volume.restrict (Set.Ioo (0 : ℝ) 1))
    (hint : Integrable (fun p : ℝ × ℝ ↦
      {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ g p.1 * f p.2) p) (μ.prod μ)) :
    ∀ᵐ s ∂μ,
      ∫ θ in Set.Ioo (0 : ℝ) 1,
        {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ g p.1 * f p.2) (s, θ) =
        g s * ∫ θ in Set.Ioo (0 : ℝ) s, f θ := by
  subst hμ
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hslice : (fun θ ↦
      {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ g p.1 * f p.2) (s, θ)) =
      (Set.Iio s).indicator (fun θ ↦ g s * f θ) := by
    funext θ; by_cases hlt : θ < s <;> simp [hlt]
  rw [hslice, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hinter : Set.Iio s ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) s := by
    ext θ; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, lt_trans h2 hs.2⟩⟩
  rw [hinter, integral_const_mul]

private lemma mckendrick_H_coerc (xf : IntervalL2 0 1 1) :
    (59 / 30 : ℝ) * ‖piTOp 0 1 mckendrickBoundaryParams xf‖ ^ 2 ≤
      inner ℝ xf (threePIOp 0 mckendrickH1 mckendrickH2 xf) := by
  let T := piTOp 0 1 mckendrickBoundaryParams
  let A := piAOp 0 1 mckendrickBoundaryParams (mckendrickDynamicsParams (-1))
  let R : IntervalL2 0 1 1 →L[ℝ] IntervalL2 0 1 1 := ContinuousLinearMap.id ℝ _
  let H : IntervalL2 0 1 1 →L[ℝ] IntervalL2 0 1 1 :=
    -(T.adjoint.comp (R.comp A) + A.adjoint.comp (R.comp T))
  rw [← mckendrick_H_eq_threePIOp]
  change (59 / 30 : ℝ) * ‖T xf‖ ^ 2 ≤ inner ℝ xf (H xf)
  have hA_eq : A = -T - ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext; intro v; exact mckendrick_piAOp_eq_neg_piTOp_sub_id v
  have hinner_H : inner ℝ xf (H xf) = 2 * ‖T xf‖ ^ 2 + 2 * inner ℝ xf (T xf) := by
    dsimp only [H, R]
    change inner ℝ xf (-(T.adjoint (A xf) + A.adjoint (T xf))) = _
    rw [inner_neg_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, hA_eq]
    change -(inner ℝ (T xf) (-T xf - xf) + inner ℝ (-T xf - xf) (T xf)) = _
    simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right,
      real_inner_self_eq_norm_sq, real_inner_comm (T xf) xf]
    ring
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let qInt : ℝ := ∫ θ in Set.Ioo (0 : ℝ) 1, mckendrickQ θ * xf θ 0
  let i0 : ℝ := ∫ θ in Set.Ioo (0 : ℝ) 1, xf θ 0
  have hint_xf := scalar_lp_coord0_integrable xf
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ xf p.1 0 * xf p.2 0) (μ.prod μ) :=
    hint_xf.mul_prod hint_xf
  have hS_lt : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  have hS_gt : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
    measurableSet_lt measurable_fst measurable_snd
  let fLt : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ xf p.1 0 * xf p.2 0)
  let fGt : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p ↦ xf p.1 0 * xf p.2 0)
  have hint_fLt : Integrable fLt (μ.prod μ) := hint_prod.indicator hS_lt
  have hint_fGt : Integrable fGt (μ.prod μ) := hint_prod.indicator hS_gt
  have hfLt_eq : ∫ p : ℝ × ℝ, fLt p ∂(μ.prod μ) =
      ∫ s in Set.Ioo (0 : ℝ) 1, xf s 0 * ∫ θ in Set.Ioo (0 : ℝ) s, xf θ 0 := by
    rw [MeasureTheory.integral_prod _ hint_fLt]
    exact integral_congr_ae
      (slice_lt_prod_integral (fun s ↦ xf s 0) (fun θ ↦ xf θ 0) rfl hint_fLt)
  have hfLt_sym : ∫ p : ℝ × ℝ, fLt p ∂(μ.prod μ) = ∫ p : ℝ × ℝ, fGt p ∂(μ.prod μ) := by
    rw [MeasureTheory.integral_prod _ hint_fLt, MeasureTheory.integral_prod_symm _ hint_fGt]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    by_cases hlt : θ < s
    · simp [fLt, fGt, hlt, mul_comm]
    · simp [fLt, fGt, hlt]
  have hi0_sq : 2 * ∫ p : ℝ × ℝ, fLt p ∂(μ.prod μ) = i0 ^ 2 := by
    have hdiag : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p.1 ≠ p.2 :=
      ae_iff.mpr (by simpa [ne_eq, not_not] using ae_prod_diag_null μ)
    have hae : (fun p : ℝ × ℝ ↦ fLt p + fGt p) =ᵐ[μ.prod μ] fun p ↦ xf p.1 0 * xf p.2 0 := by
      filter_upwards [hdiag] with p hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [fLt, fGt, hlt, hlt.not_gt]
      · simp [fLt, fGt, hgt, hgt.not_gt]
    rw [two_mul]
    nth_rw 2 [hfLt_sym]
    rw [← integral_add hint_fLt hint_fGt, integral_congr_ae hae,
      MeasureTheory.integral_prod_mul (μ := μ) (ν := μ)
        (fun s : ℝ ↦ xf s 0) (fun s : ℝ ↦ xf s 0)]
    ring
  have h2inner_xT : 2 * inner ℝ xf (T xf) = (qInt + i0) ^ 2 - qInt ^ 2 := by
    rw [scalar_interval_inner zero_le_one]
    have hsplit_eq : ∫ s in Set.Ioo (0 : ℝ) 1, xf s 0 * (T xf s 0) =
        ∫ s in Set.Ioo (0 : ℝ) 1,
          xf s 0 * qInt + xf s 0 * ∫ θ in Set.Ioo (0 : ℝ) s, xf θ 0 := by
      refine integral_congr_ae ?_
      filter_upwards [mckendrick_coeFn_piTOp_split xf] with s hs
      rw [hs, mul_add]
    have hint_xf2 : Integrable (fun s : ℝ ↦ xf s 0 * ∫ θ in Set.Ioo (0 : ℝ) s, xf θ 0) μ :=
      hint_fLt.integral_prod_left.congr
        (slice_lt_prod_integral (fun s ↦ xf s 0) (fun θ ↦ xf θ 0) rfl hint_fLt)
    rw [hsplit_eq, integral_add (hint_xf.mul_const qInt) hint_xf2,
      ← hfLt_eq, integral_mul_const]
    have hsub : 2 * (i0 * qInt + ∫ p : ℝ × ℝ, fLt p ∂(μ.prod μ)) =
        2 * qInt * i0 + 2 * ∫ p : ℝ × ℝ, fLt p ∂(μ.prod μ) := by ring
    rw [hsub, hi0_sq]
    ring
  let w0 : IntervalL2 0 1 1 := IntervalL2.ofContinuousOn
    (fun s : ℝ ↦ EuclideanSpace.single (0 : Fin 1) ((1 - s) * s))
    (by
      simpa only [Function.comp_def, euclidSingleCLM_apply] using
        ((euclidSingleCLM (0 : Fin 1)).continuous.comp
          (by fun_prop : Continuous fun s : ℝ ↦ (1 - s) * s)).continuousOn)
  have hw0_norm_sq : ‖w0‖ ^ 2 = 1 / 30 := by
    rw [IntervalL2.norm_sq_eq_intervalIntegral zero_le_one w0]
    have hcongr : ∫ s in (0 : ℝ)..1, ‖w0 s‖ ^ 2 =
        ∫ s in (0 : ℝ)..1, (s ^ 2 - 2 * s ^ 3 + s ^ 4) := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [IntervalL2.coeFn_ofContinuousOn _ _] with s hs
      rw [hs, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      simp only [PiLp.ofLp_single, Pi.single_eq_same, Real.norm_eq_abs, sq_abs]
      ring
    rw [hcongr,
      intervalIntegral.integral_add
        ((continuous_pow 2).intervalIntegrable 0 1 |>.sub
          (((continuous_pow 3).const_mul 2).intervalIntegrable 0 1))
        ((continuous_pow 4).intervalIntegrable 0 1),
      intervalIntegral.integral_sub
        ((continuous_pow 2).intervalIntegrable 0 1)
        (((continuous_pow 3).const_mul 2).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
    norm_num
  have hq_inner : inner ℝ w0 (T xf) = qInt := by
    rw [scalar_interval_inner zero_le_one]
    have hint_w : Integrable (fun p : ℝ × ℝ ↦ ((1 - p.1) * p.1) * xf p.2 0) (μ.prod μ) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s) * s).continuousOn.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self).mul_prod hint_xf
    let gLt : ℝ × ℝ → ℝ :=
      {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ ((1 - p.1) * p.1) * xf p.2 0)
    have hint_gLt : Integrable gLt (μ.prod μ) := hint_w.indicator hS_lt
    have hg1 : ∫ p : ℝ × ℝ, gLt p ∂(μ.prod μ) =
        ∫ s in Set.Ioo (0 : ℝ) 1,
          ((1 - s) * s) * ∫ θ in Set.Ioo (0 : ℝ) s, xf θ 0 := by
      rw [MeasureTheory.integral_prod _ hint_gLt]
      exact integral_congr_ae
        (slice_lt_prod_integral (fun s ↦ (1 - s) * s) (fun θ ↦ xf θ 0) rfl hint_gLt)
    have hg2 : ∫ p : ℝ × ℝ, gLt p ∂(μ.prod μ) = (5 / 6 : ℝ) * qInt := by
      rw [MeasureTheory.integral_prod_symm _ hint_gLt]
      have heq_θ : ∀ᵐ θ ∂μ, (∫ s in Set.Ioo (0 : ℝ) 1, gLt (s, θ)) =
          (5 / 6 : ℝ) * (mckendrickQ θ * xf θ 0) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
        have hslice : (fun s ↦ gLt (s, θ)) =
            (Set.Ioi θ).indicator (fun s ↦ ((1 - s) * s) * xf θ 0) := by
          funext s; by_cases hlt : θ < s <;> simp [gLt, hlt]
        rw [hslice, integral_indicator measurableSet_Ioi,
          Measure.restrict_restrict measurableSet_Ioi]
        have hinter : Set.Ioi θ ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo θ 1 := by
          ext s; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
          exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, lt_trans hθ.1 h1, h2⟩⟩
        rw [hinter, integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hθ.2.le]
        have hint_sub : ∫ s in θ..1, (1 - s) * s = (5 / 6 : ℝ) * mckendrickQ θ := by
          have hfn : (fun s : ℝ ↦ (1 - s) * s) = fun s ↦ s - s ^ 2 := by funext s; ring
          rw [hfn, intervalIntegral.integral_sub (continuous_id'.intervalIntegrable θ 1)
            ((continuous_pow 2).intervalIntegrable θ 1), integral_id, integral_pow,
            mckendrickQ_def]
          ring
        rw [hint_sub]
        ring
      rw [integral_congr_ae heq_θ, integral_const_mul]
    have hcongr_w : ∫ s in Set.Ioo (0 : ℝ) 1, w0 s 0 * T xf s 0 =
        ∫ s in Set.Ioo (0 : ℝ) 1,
          ((1 - s) * s) * qInt + ((1 - s) * s) * ∫ θ in Set.Ioo (0 : ℝ) s, xf θ 0 := by
      refine integral_congr_ae ?_
      filter_upwards [IntervalL2.coeFn_ofContinuousOn _ _,
        mckendrick_coeFn_piTOp_split xf] with s hws hTs
      rw [hws, hTs, PiLp.ofLp_single, Pi.single_eq_same, mul_add]
    have hint_w1 : Integrable (fun s : ℝ ↦ ((1 - s) * s) * qInt) μ :=
      ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s) * s).continuousOn.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self).mul_const qInt
    have hint_w2 : Integrable (fun s : ℝ ↦ ((1 - s) * s) * ∫ θ in Set.Ioo (0 : ℝ) s, xf θ 0) μ :=
      hint_gLt.integral_prod_left.congr
        (slice_lt_prod_integral (fun s ↦ (1 - s) * s) (fun θ ↦ xf θ 0) rfl hint_gLt)
    rw [hcongr_w, integral_add hint_w1 hint_w2, ← hg1, hg2, integral_mul_const]
    have h16 : ∫ s in Set.Ioo (0 : ℝ) 1, (1 - s) * s = 1 / 6 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      have hfn : (fun s : ℝ ↦ (1 - s) * s) = fun s ↦ s - s ^ 2 := by funext s; ring
      rw [hfn, intervalIntegral.integral_sub (continuous_id'.intervalIntegrable 0 1)
        ((continuous_pow 2).intervalIntegrable 0 1), integral_id, integral_pow]
      norm_num
    rw [h16]
    ring
  have hq_bound : qInt ^ 2 ≤ (1 / 30 : ℝ) * ‖T xf‖ ^ 2 := by
    have hcs := abs_real_inner_le_norm w0 (T xf)
    rw [hq_inner] at hcs
    have hsq := sq_le_sq₀ (abs_nonneg qInt) (mul_nonneg (norm_nonneg w0) (norm_nonneg (T xf)))
      |>.mpr hcs
    rw [sq_abs, mul_pow, hw0_norm_sq] at hsq
    exact hsq
  have h2ge : -qInt ^ 2 ≤ 2 * inner ℝ xf (T xf) := by
    rw [h2inner_xT]
    linarith [sq_nonneg (qInt + i0)]
  linarith

/-- Positive definiteness $H \in [\Pi_3]_{1, 1}^+$ of the McKendrick Lyapunov operator
`threePIOp 0 mckendrickH1 mckendrickH2`. -/
theorem mckendrick_H_posDef :
    IsPosDefThreePIOp (threePIOp 0 mckendrickH1 mckendrickH2) := by
  rw [isPosDefThreePIOp_iff]
  refine ⟨isThreePIOp_threePIOp 0 isSeparableKernel_mckendrickH1 isSeparableKernel_mckendrickH2,
    fun xf hxf ↦ ?_⟩
  have hT_nz : piTOp 0 1 mckendrickBoundaryParams xf ≠ 0 :=
    fun h0 ↦ hxf (mckendrick_piTOp_injective h0)
  have hnorm : 0 < ‖piTOp 0 1 mckendrickBoundaryParams xf‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hT_nz)
  linarith [mckendrick_H_coerc xf]

/-- Lyapunov LPI $L_2$-decay instantiation on the McKendrick population dynamics PDE with
mortality parameter $c = -1$, using $R = I$,
$H = -(T^* R A + A^* R T) = \mathcal{P}_{\{0, H_1, H_2\}}$, $\alpha = 1$, and $\delta = 59/30$
(with $[\Pi_3]_{1, 1}^+$ membership certified by `isPosDefThreePIOp_id` and `mckendrick_H_posDef`).
-/
theorem mckendrick_lpi_stability :
    ∃ M γ : ℝ, 0 < M ∧ 0 < γ ∧
      ∀ (x0 : SobolevState 0 1 0 1 0) (x : ℝ → SobolevState 0 1 0 1 0)
        (dx : ℝ → IntervalL2 0 1 (nxDim 0 1 0)),
        inPDEDomain mckendrickBoundaryParams x0 →
        IsClassicalPDESolution mckendrickBoundaryParams (mckendrickDynamicsParams (-1)) x0 x dx →
        ∀ t : ℝ, 0 ≤ t →
          ‖SobolevState.toL2 (x t)‖ ≤ M * ‖SobolevState.toL2 x0‖ * Real.exp (-γ * t) := by
  let R : IntervalL2 0 1 1 →L[ℝ] IntervalL2 0 1 1 := ContinuousLinearMap.id ℝ _
  let H : IntervalL2 0 1 1 →L[ℝ] IntervalL2 0 1 1 := threePIOp 0 mckendrickH1 mckendrickH2
  exact lpi_stability_L2 0 1 zero_lt_one isAdmissibleBC_mckendrick
    (mckendrickDynamicsParams (-1)) zero_lt_one (by norm_num : (0 : ℝ) < 59 / 30) R H
    (fun y ↦ by rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul])
    mckendrick_H_coerc mckendrick_H_eq_threePIOp.symm

end Papers.arxiv_2212_08119
