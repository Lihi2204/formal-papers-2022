module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mateusz Krukowski, "Integral transforms characterized by convolution", arXiv:2208.09654 (v1),
https://arxiv.org/abs/2208.09654. Original paper copyright (c) 2022 Mateusz Krukowski, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/


public import Papers.arxiv_2208_09654.Laplace.Basic
public import TauCeti.MeasureTheory.Function.Lp.LinftyAlgebra

import PaperLib.Analysis.FunctionalEquation.ExponentialCauchy
import PaperLib.MeasureTheory.Group.CompactReiter
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Characterization of the Laplace Transform via Convolution

Formalization of Theorem 7 from Section 3 of Mateusz
Krukowski, *"Integral transforms characterized by convolution"* (`arXiv:2208.09654v1`, lines
385--465), characterizing bounded convolution-preserving linear operators on `L¹((0, ∞))` into both
`ℓ∞((0, ∞))` and measure-theoretic `L∞((0, ∞))` via `Option RightHalfPlane`, together with
non-vacuity witnesses and counterexamples to the unamended source theorem.

## Main declarations

- `Papers.arxiv_2208_09654.RightHalfPlane`, `Papers.arxiv_2208_09654.laplaceEvalOption`:
  closed right half-plane `{z : ℂ // 0 ≤ z.re}` and extended Laplace evaluation on
  `Option RightHalfPlane`.
- `Papers.arxiv_2208_09654.exists_exp_of_laplaceConv_hom`: characterization of nonzero
  multiplicative continuous linear functionals on `L¹((0, ∞))`.
- `Papers.arxiv_2208_09654.characterization_of_laplaceTransform`,
  `Papers.arxiv_2208_09654.characterization_of_laplaceTransform_lpTop`,
  `Papers.arxiv_2208_09654.ae_eq_of_forall_ae_eq_laplaceEvalOption`,
  `Papers.arxiv_2208_09654.ae_eq_none_restrict_iff_of_laplaceEvalOption`: sharp repaired Theorem 7
  for `ℓ∞((0, ∞))` and measure-theoretic `L∞((0, ∞))` codomains.
- `Papers.arxiv_2208_09654.laplaceTransformLpTop_nonvacuous_witness`,
  `Papers.arxiv_2208_09654.laplaceTransformMeasLpTop_nonvacuous_witness`,
  `Papers.arxiv_2208_09654.exists_theta_real_laplaceTransformLpTop`,
  `Papers.arxiv_2208_09654.exists_theta_real_laplaceTransformMeasLpTop`,
  `Papers.arxiv_2208_09654.not_exists_theta_zero_operator_laplace`,
  `Papers.arxiv_2208_09654.not_exists_theta_zero_operator_laplace_lpTop`,
  `Papers.arxiv_2208_09654.counterexample_total_integral_laplace`,
  `Papers.arxiv_2208_09654.counterexample_total_integral_laplace_lpTop`,
  `Papers.arxiv_2208_09654.counterexample_imaginary_axis_laplace`,
  `Papers.arxiv_2208_09654.counterexample_imaginary_axis_laplace_lpTop`: non-vacuity and
  discrepancy witnesses.

## Source correspondence & formalization notes

`main.tex` (Section 3, lines 385--465):
`\label{Laplaceconvolutionproperty}` (387--464). Note: Theorem 7 omits $T = 0$ and
$T(f)(y) = \mathcal{L}(f)(0)$ (`Option RightHalfPlane`) and restricts $z \in \mathbb{R}_+$ vs
$\mathrm{Re}\, z \ge 0$ (`iy`); see `Papers/arxiv_2208_09654/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2208_09654

open scoped Convolution ENNReal NNReal Topology
open Filter MeasureTheory Set

private lemma integral_posReal_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : ℝ → F) :
    ∫ x, φ x ∂posRealMeasure = ∫ x in Set.Ioi (0 : ℝ), φ x ∂volume := rfl

/-! ### 4. Multiplicative Functionals and Repaired Laplace Characterization -/

section Characterization

/-- The closed right half-plane `{z : ℂ // 0 ≤ z.re}` parametrizing bounded Laplace evaluations
on `(0, ∞)`. -/
abbrev RightHalfPlane : Type := {z : ℂ // 0 ≤ z.re}

/-- Extended Laplace evaluation on `Option RightHalfPlane`, mapping `none` to `0` and `some z` to
`laplaceEval f z.1`. -/
noncomputable def laplaceEvalOption (f : Lp ℂ 1 posRealMeasure) : Option RightHalfPlane → ℂ
  | none => 0
  | some z => laplaceEval f z.1

/-- Definitional equality for `laplaceEvalOption`. -/
theorem laplaceEvalOption_def (f : Lp ℂ 1 posRealMeasure) (o : Option RightHalfPlane) :
    laplaceEvalOption f o = Option.elim o 0 (fun z ↦ laplaceEval f z.1) := by cases o <;> rfl

/-- Evaluation of `laplaceEvalOption` at `none`. -/
@[simp, grind =]
theorem laplaceEvalOption_none (f : Lp ℂ 1 posRealMeasure) : laplaceEvalOption f none = 0 := rfl

/-- Evaluation of `laplaceEvalOption` at `some z`. -/
@[simp, grind =]
theorem laplaceEvalOption_some (f : Lp ℂ 1 posRealMeasure) (z : RightHalfPlane) :
    laplaceEvalOption f (some z) = laplaceEval f z.1 := rfl

private lemma exists_toDual_eq_complex_of_sigmaFinite {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SigmaFinite μ] (Λ : StrongDual ℂ (Lp ℂ 1 μ)) :
    ∃ χ : Lp ℂ ∞ μ, Lp.toDual ℂ μ ∞ 1 χ = Λ := by
  let ofRealLp₁ := Complex.ofRealCLM.compLpL 1 μ
  let ofRealLpTop := Complex.ofRealCLM.compLpL ∞ μ
  let reLp₁ := Complex.reCLM.compLpL 1 μ
  let imLp₁ := Complex.imCLM.compLpL 1 μ
  let Λre := Complex.reCLM.comp ((Λ.restrictScalars ℝ).comp ofRealLp₁)
  let Λim := Complex.imCLM.comp ((Λ.restrictScalars ℝ).comp ofRealLp₁)
  obtain ⟨χre, hχre⟩ := Lp.exists_toDual_eq_of_sigmaFinite Λre
  obtain ⟨χim, hχim⟩ := Lp.exists_toDual_eq_of_sigmaFinite Λim
  let χ : Lp ℂ ∞ μ := ofRealLpTop χre + Complex.I • ofRealLpTop χim
  refine ⟨χ, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hsplit : f = ofRealLp₁ (reLp₁ f) + Complex.I • ofRealLp₁ (imLp₁ f) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (ofRealLp₁ (reLp₁ f)) (Complex.I • ofRealLp₁ (imLp₁ f)),
      Lp.coeFn_smul Complex.I (ofRealLp₁ (imLp₁ f)),
      Complex.ofRealCLM.coeFn_compLpL (p := 1) (μ := μ) (reLp₁ f),
      Complex.ofRealCLM.coeFn_compLpL (p := 1) (μ := μ) (imLp₁ f),
      Complex.reCLM.coeFn_compLpL (p := 1) (μ := μ) f,
      Complex.imCLM.coeFn_compLpL (p := 1) (μ := μ) f] with x ha hs h1 h2 h3 h4
    rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, h1, h2]
    simp only [Complex.ofRealCLM_apply] at h3 h4 ⊢
    rw [h3, h4, Complex.reCLM_apply, Complex.imCLM_apply, mul_comm Complex.I, Complex.re_add_im]
  have hreal (u : Lp ℝ 1 μ) : Lp.toDual ℂ μ ∞ 1 χ (ofRealLp₁ u) = Λ (ofRealLp₁ u) := by
    have hχ_ae : (χ : Ω → ℂ) =ᵐ[μ] fun x ↦ (χre x : ℂ) + Complex.I * (χim x : ℂ) := by
      filter_upwards [Lp.coeFn_add (ofRealLpTop χre) (Complex.I • ofRealLpTop χim),
        Lp.coeFn_smul Complex.I (ofRealLpTop χim),
        Complex.ofRealCLM.coeFn_compLpL (p := ∞) (μ := μ) χre,
        Complex.ofRealCLM.coeFn_compLpL (p := ∞) (μ := μ) χim] with x ha hs hr hi
      rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hr, hi]
      simp only [Complex.ofRealCLM_apply]
    have hint_re : Integrable (fun x ↦ χre x * u x) μ := (Lp.memLp χre).integrable_mul (Lp.memLp u)
    have hint_im : Integrable (fun x ↦ χim x * u x) μ := (Lp.memLp χim).integrable_mul (Lp.memLp u)
    have hprod_ae : (fun x ↦ χ x * ofRealLp₁ u x) =ᵐ[μ]
        fun x ↦ Complex.ofRealCLM (χre x * u x) + Complex.I * Complex.ofRealCLM (χim x * u x) := by
      filter_upwards [hχ_ae, Complex.ofRealCLM.coeFn_compLpL (p := 1) (μ := μ) u] with x hcx hu
      rw [hcx, hu]; simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul]; ring
    have hre_eq : ∫ x, χre x * u x ∂μ = (Λ (ofRealLp₁ u)).re :=
      (by simpa only [Lp.toDual_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Λre]
        using congrArg (fun φ : StrongDual ℝ (Lp ℝ 1 μ) ↦ φ u) hχre :
        ∫ x, χre x * u x ∂μ = ((Λ.restrictScalars ℝ) (ofRealLp₁ u)).re)
    have him_eq : ∫ x, χim x * u x ∂μ = (Λ (ofRealLp₁ u)).im :=
      (by simpa only [Lp.toDual_apply, ContinuousLinearMap.comp_apply, Complex.imCLM_apply, Λim]
        using congrArg (fun φ : StrongDual ℝ (Lp ℝ 1 μ) ↦ φ u) hχim :
        ∫ x, χim x * u x ∂μ = ((Λ.restrictScalars ℝ) (ofRealLp₁ u)).im)
    rw [Lp.toDual_apply, integral_congr_ae hprod_ae, integral_add
        (Complex.ofRealCLM.integrable_comp hint_re)
        ((Complex.ofRealCLM.integrable_comp hint_im).const_mul Complex.I),
      integral_const_mul, Complex.ofRealCLM.integral_comp_comm hint_re,
      Complex.ofRealCLM.integral_comp_comm hint_im, Complex.ofRealCLM_apply,
      Complex.ofRealCLM_apply, hre_eq, him_eq, mul_comm Complex.I, Complex.re_add_im]
  calc
    Lp.toDual ℂ μ ∞ 1 χ f = Lp.toDual ℂ μ ∞ 1 χ (ofRealLp₁ (reLp₁ f)) +
        Complex.I • Lp.toDual ℂ μ ∞ 1 χ (ofRealLp₁ (imLp₁ f)) := by
      conv_lhs => rw [hsplit, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul]
    _ = Λ f := by rw [hreal, hreal, ← ContinuousLinearMap.map_smul, ← ContinuousLinearMap.map_add,
        ← hsplit]

private lemma posReal_shift_integral_properties {χ : ℝ → ℂ} {M : ℝ}
    (hχ_meas : Measurable χ) (hχ_bound : ∀ x, ‖χ x‖ ≤ M) (g : Lp ℂ 1 posRealMeasure) :
    (∀ v : ℝ, ‖∫ u, g u * χ (u + v) ∂posRealMeasure‖ ≤ M * ‖g‖) ∧
      ContinuousOn (fun v : ℝ ↦ ∫ u, g u * χ (u + v) ∂posRealMeasure) (Set.Ioi (0 : ℝ)) := by
  have hg_int := L1.integrable_coeFn g
  have hM : 0 ≤ M := (norm_nonneg (χ 0)).trans (hχ_bound 0)
  have hnorm_bd (v : ℝ) : ‖∫ u, g u * χ (u + v) ∂posRealMeasure‖ ≤ M * ‖g‖ := by
    have hprod : Integrable (fun u ↦ g u * χ (u + v)) posRealMeasure :=
      (hg_int.norm.const_mul M).mono' (hg_int.aestronglyMeasurable.mul
        (hχ_meas.comp (measurable_id.add_const v)).aestronglyMeasurable)
        (Eventually.of_forall fun u ↦ by
          rw [norm_mul, mul_comm M]
          exact mul_le_mul_of_nonneg_left (hχ_bound _) (norm_nonneg _))
    calc
      ‖∫ u, g u * χ (u + v) ∂posRealMeasure‖
          ≤ ∫ u, ‖g u * χ (u + v)‖ ∂posRealMeasure := norm_integral_le_integral_norm _
      _ ≤ ∫ u, M * ‖g u‖ ∂posRealMeasure :=
          integral_mono hprod.norm (hg_int.norm.const_mul M) fun u ↦ by
            rw [norm_mul, mul_comm M]; exact mul_le_mul_of_nonneg_left (hχ_bound _) (norm_nonneg _)
      _ = M * ‖g‖ := by rw [integral_const_mul, ← L1.norm_eq_integral_norm]
  refine ⟨hnorm_bd, ?_⟩
  set gExt := (Set.Ioi (0 : ℝ)).indicator (g : ℝ → ℂ)
  set χExt := (Set.Ioi (0 : ℝ)).indicator χ
  have hgExt := integrable_indicator_posReal g
  let F : ℝ → ℂ := fun v ↦ ∫ w, gExt (w - v) * χExt w ∂volume
  have hF_eq : Set.EqOn (fun v : ℝ ↦ ∫ u, g u * χ (u + v) ∂posRealMeasure) F
      (Set.Ioi (0 : ℝ)) := fun v hv ↦ by
    dsimp only [F]; rw [integral_posReal_eq, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self (fun w ↦ gExt (w - v) * χExt w) v]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [add_sub_cancel_right]; by_cases hu : u ∈ Set.Ioi (0 : ℝ)
    · simp [gExt, χExt, Set.indicator_of_mem hu,
        Set.indicator_of_mem (show u + v ∈ Set.Ioi (0 : ℝ) from add_pos hu hv)]
    · simp [gExt, Set.indicator_of_notMem hu]
  have hint (v : ℝ) : Integrable (fun w ↦ gExt (w - v) * χExt w) volume :=
    ((hgExt.comp_sub_right v).norm.const_mul M).mono'
      ((hgExt.comp_sub_right v).aestronglyMeasurable.mul
        (hχ_meas.indicator measurableSet_Ioi).aestronglyMeasurable) (Eventually.of_forall fun w ↦ by
        rw [norm_mul, mul_comm M]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        by_cases hw : w ∈ Set.Ioi (0 : ℝ) <;> simp [χExt, hw, hχ_bound w, hM])
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun v₀ ↦ by
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun v ↦ ?_) (by simpa only [mul_zero] using
      (hgExt.tendsto_integral_norm_translate_sub tendsto_id (b := v₀)).const_mul M)
    dsimp only [F]; rw [← integral_sub (hint v) (hint v₀)]
    calc
      ‖∫ w, (gExt (w - v) * χExt w - gExt (w - v₀) * χExt w) ∂volume‖
          ≤ ∫ w, ‖gExt (w - v) * χExt w - gExt (w - v₀) * χExt w‖ ∂volume :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ w, M * ‖gExt (w - v) - gExt (w - v₀)‖ ∂volume :=
          integral_mono ((hint v).sub (hint v₀)).norm
            (((hgExt.comp_sub_right v).sub (hgExt.comp_sub_right v₀)).norm.const_mul M) fun w ↦ by
              rw [← sub_mul, norm_mul, mul_comm M]
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              by_cases hw : w ∈ Set.Ioi (0 : ℝ) <;> simp [χExt, hw, hχ_bound w, hM]
      _ = M * ∫ w, ‖gExt (w - v) - gExt (w - v₀)‖ ∂volume := integral_const_mul _ _
  exact hF_cont.continuousOn.congr hF_eq

private lemma fubini_dual_laplaceConv {Λ : Lp ℂ 1 posRealMeasure →L[ℂ] ℂ} {χ : ℝ → ℂ} {M : ℝ}
    (hχ_meas : Measurable χ) (hχ_bound : ∀ x, ‖χ x‖ ≤ M)
    (hΛ_eq : ∀ f : Lp ℂ 1 posRealMeasure, Λ f = ∫ x, f x * χ x ∂posRealMeasure)
    (f g : Lp ℂ 1 posRealMeasure) :
    Λ (laplaceConv f g) = ∫ v, f v * (∫ u, g u * χ (u + v) ∂posRealMeasure) ∂posRealMeasure := by
  set fExt := (Set.Ioi (0 : ℝ)).indicator (f : ℝ → ℂ)
  set gExt := (Set.Ioi (0 : ℝ)).indicator (g : ℝ → ℂ)
  set χExt := (Set.Ioi (0 : ℝ)).indicator χ
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ fExt p.2 * gExt (p.1 - p.2))
      (volume.prod volume) := by
    simpa only [ContinuousLinearMap.mul_apply'] using (integrable_indicator_posReal
      f).convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) (integrable_indicator_posReal g)
  have hM : 0 ≤ M := (norm_nonneg (χ 0)).trans (hχ_bound 0)
  have hχ_prod : Integrable (fun p : ℝ × ℝ ↦ χExt p.1 * (fExt p.2 * gExt (p.1 - p.2)))
      (volume.prod volume) :=
    (hprod_int.norm.const_mul M).mono' (((hχ_meas.indicator measurableSet_Ioi).comp
      measurable_fst).aestronglyMeasurable.mul hprod_int.aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ by
        rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_
          (norm_nonneg (fExt p.2 * gExt (p.1 - p.2)))
        by_cases hp : p.1 ∈ Set.Ioi (0 : ℝ) <;> simp [χExt, hp, hχ_bound p.1, hM])
  have hL : Λ (laplaceConv f g) =
      ∫ x : ℝ, χExt x * (fExt ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] gExt) x ∂volume := by
    rw [hΛ_eq (laplaceConv f g), integral_posReal_eq, setIntegral_congr_ae measurableSet_Ioi
      ((ae_imp_of_ae_restrict (memLp_laplaceConv f g).coeFn_toLp).mono fun x hx hxI ↦ by
        rw [laplaceConv_def f g, hx hxI, mul_comm]), ← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; by_cases hx : x ∈ Set.Ioi (0 : ℝ)
      · dsimp only [fExt, gExt]; simp [χExt, hx]
      · simp [χExt, hx])
  calc
    Λ (laplaceConv f g) = ∫ x : ℝ, χExt x *
        (fExt ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] gExt) x ∂volume := hL
    _ = ∫ x : ℝ, ∫ v : ℝ, χExt x * (fExt v * gExt (x - v)) ∂volume ∂volume :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by
            dsimp only; rw [convolution_mul, integral_const_mul])
    _ = ∫ v : ℝ, ∫ x : ℝ, χExt x * (fExt v * gExt (x - v)) ∂volume ∂volume :=
          integral_integral_swap hχ_prod
    _ = ∫ v : ℝ, fExt v * (∫ u : ℝ, gExt u * χExt (u + v) ∂volume) ∂volume :=
          integral_congr_ae (Eventually.of_forall fun v ↦ by
            dsimp only
            rw [← integral_add_right_eq_self (fun x ↦ χExt x * (fExt v * gExt (x - v))) v]
            simp_rw [show (fun u : ℝ ↦ χExt (u + v) * (fExt v * gExt (u + v - v))) =
              fun u : ℝ ↦ fExt v * (gExt u * χExt (u + v)) from funext fun u ↦ by
                rw [add_sub_cancel_right]; ring, integral_const_mul])
    _ = ∫ v, f v * (∫ u, g u * χ (u + v) ∂posRealMeasure) ∂posRealMeasure := by
          rw [integral_posReal_eq, ← integral_indicator measurableSet_Ioi]
          refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_); dsimp only
          by_cases hv : v ∈ Set.Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem hv, show fExt v = f v by simp [fExt, hv]]
            congr 1; rw [integral_posReal_eq, ← integral_indicator measurableSet_Ioi]
            exact integral_congr_ae (Eventually.of_forall fun u ↦ by
              by_cases hu : u ∈ Set.Ioi (0 : ℝ)
              · simp [gExt, χExt, hu, show u + v ∈ Set.Ioi (0 : ℝ) from add_pos hu hv]
              · simp [gExt, hu])
          · simp [fExt, hv]

private lemma posRealMeasure_ae_comp_add_right {ψ₁ ψ₂ : ℝ → ℂ}
    (h : ψ₁ =ᵐ[posRealMeasure] ψ₂) {v : ℝ} (hv : 0 < v) :
    (fun u ↦ ψ₁ (u + v)) =ᵐ[posRealMeasure] (fun u ↦ ψ₂ (u + v)) := by
  have hind := (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioi).mp
    (show ψ₁ =ᵐ[volume.restrict (Set.Ioi 0)] ψ₂ from h)
  have hres : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)),
      (Set.Ioi (0 : ℝ)).indicator ψ₁ (u + v) = (Set.Ioi (0 : ℝ)).indicator ψ₂ (u + v) :=
    ae_restrict_of_ae
      ((measurePreserving_add_right volume v).quasiMeasurePreserving.ae_eq_comp hind)
  filter_upwards [hres, ae_restrict_mem measurableSet_Ioi] with u hu hmem
  simpa only [Set.indicator_of_mem (show u + v ∈ Set.Ioi (0 : ℝ) from add_pos hmem hv)] using hu

private lemma exp_cauchy_on_Ioi_classification {ψ : ℝ → ℂ}
    (hcont : ContinuousOn ψ (Set.Ioi (0 : ℝ))) {M : ℝ} (hbound : ∀ t > 0, ‖ψ t‖ ≤ M)
    (hne : ∀ t > 0, ψ t ≠ 0) (hmul : ∀ u > 0, ∀ v > 0, ψ (u + v) = ψ v * ψ u) :
    ∃ z : RightHalfPlane, ∀ t > 0, ψ t = Complex.exp (-z.1 * t) := by
  let idx : ℝ → ℕ := fun t ↦ Nat.floor (-t) + 2
  have hidx_pos (t : ℝ) : 0 < t + (idx t : ℕ) := by
    dsimp only [idx]; push_cast; rcases le_or_gt t 0 with ht | ht
    · linarith [Nat.lt_floor_add_one (-t)]
    · linarith [show (0 : ℝ) ≤ Nat.floor (-t) from Nat.cast_nonneg _]
  have hshift_indep (t : ℝ) (m n : ℕ) (hm : 0 < t + m) (hn : 0 < t + n) :
      ψ (t + m) / (ψ 1) ^ m = ψ (t + n) / (ψ 1) ^ n := by
    have h1ne := hne 1 zero_lt_one
    have hstep (s : ℝ) (hs : 0 < s) (k : ℕ) : ψ (s + k) = ψ s * (ψ 1) ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show s + ↑(k + 1) = (s + k) + 1 by push_cast; ring,
          hmul (s + k) (by positivity) 1 zero_lt_one, ih, pow_succ]; ring
    have hmn : ψ (t + ↑m) * ψ 1 ^ n = ψ (t + ↑n) * ψ 1 ^ m := by
      rw [← hstep (t + m) hm n, ← hstep (t + n) hn m, add_assoc, add_assoc, add_comm (m : ℝ) n]
    have hm_ne := pow_ne_zero m h1ne; have hn_ne := pow_ne_zero n h1ne
    field_simp [hm_ne, hn_ne]; rw [hmn]; ring
  let φ : ℝ → ℂ := fun t ↦ ψ (t + (idx t : ℕ)) / (ψ 1) ^ (idx t)
  have hφ_pos {t : ℝ} (ht : 0 < t) : φ t = ψ t := by
    simpa only [φ, Nat.cast_zero, add_zero, pow_zero, div_one] using
      hshift_indep t (idx t) 0 (hidx_pos t) (by simpa only [Nat.cast_zero, add_zero] using ht)
  have hφ_cauchy : Complex.IsExponentialCauchy φ := fun s t ↦ by
    have h1ne := hne 1 zero_lt_one
    have hst : 0 < (s + t) + (idx s + idx t : ℕ) := by push_cast; linarith [hidx_pos s, hidx_pos t]
    dsimp only [φ]
    rw [hshift_indep (s + t) (idx (s + t)) (idx s + idx t) (hidx_pos (s + t)) hst,
      show (s + t) + ↑(idx s + idx t) = (s + ↑(idx s)) + (t + ↑(idx t)) by push_cast; ring,
      hmul (s + ↑(idx s)) (hidx_pos s) (t + ↑(idx t)) (hidx_pos t), pow_add]
    field_simp [pow_ne_zero (idx s) h1ne, pow_ne_zero (idx t) h1ne]
  have hφ0 : φ 0 = 1 := by
    have h1ne := hne 1 zero_lt_one; dsimp only [φ]
    rw [hshift_indep 0 (idx 0) 2 (hidx_pos 0) (by norm_num), zero_add,
      show ((2 : ℕ) : ℝ) = 1 + 1 by norm_num, hmul 1 zero_lt_one 1 zero_lt_one, sq]
    exact div_self (mul_ne_zero h1ne h1ne)
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun t₀ ↦ by
    let N : ℕ := Nat.floor (-t₀ + 1) + 2
    have hpos_on : ∀ t ∈ Set.Ioo (t₀ - 1) (t₀ + 1), 0 < t + N := fun t ht ↦ by
      have := Nat.lt_floor_add_one (-t₀ + 1); dsimp only [N]; push_cast; linarith [ht.1]
    have hN_nhd : Set.Ioo (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
    exact ((((hcont.comp (continuous_id.add continuous_const).continuousOn hpos_on).div_const
      ((ψ 1) ^ N)) t₀ ⟨by linarith, by linarith⟩).continuousAt hN_nhd).congr
      (Filter.eventuallyEq_of_mem hN_nhd fun t ht ↦
        (hshift_indep t (idx t) N (hidx_pos t) (hpos_on t ht)).symm)
  obtain ⟨c, hc⟩ := hφ_cauchy.exists_eq_exp_of_continuous hφ_cont hφ0
  have hre_le : c.re ≤ 0 := by
    by_contra hlt
    obtain ⟨t, ht1, htM⟩ := ((Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop
      (not_le.mp hlt) tendsto_id)).eventually_gt_atTop (max M 1)).and
      (eventually_gt_atTop (0 : ℝ)) |>.exists
    simp only [Function.comp_apply, id_eq] at ht1
    have hnorm_t : ‖ψ t‖ = Real.exp (c.re * t) := by
      rw [← hφ_pos htM, hc t, Complex.norm_exp]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    linarith [hbound t htM, le_max_left M 1]
  refine ⟨⟨-c, by simpa only [Complex.neg_re, neg_nonneg] using hre_le⟩, fun t ht ↦ ?_⟩
  rw [← hφ_pos ht, hc t, neg_neg]

private lemma integrable_mul_of_ae_bound {H : ℝ → ℂ} {M : ℝ}
    (hH_meas : AEStronglyMeasurable H posRealMeasure) (hH_bound : ∀ t, ‖H t‖ ≤ M)
    (f : Lp ℂ 1 posRealMeasure) : Integrable (fun t ↦ f t * H t) posRealMeasure := by
  refine ((L1.integrable_coeFn f).norm.const_mul M).mono'
    ((L1.integrable_coeFn f).aestronglyMeasurable.mul hH_meas) (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, mul_comm M]; exact mul_le_mul_of_nonneg_left (hH_bound t) (norm_nonneg _)

private lemma eq_zero_of_bounded_posReal_orthogonal {H : ℝ → ℂ} {M : ℝ}
    (hH_meas : AEStronglyMeasurable H posRealMeasure) (hH_bound : ∀ t, ‖H t‖ ≤ M)
    (hH_orth : ∀ f : Lp ℂ 1 posRealMeasure, ∫ t, f t * H t ∂posRealMeasure = 0) :
    H =ᵐ[posRealMeasure] fun _ ↦ (0 : ℂ) := by
  have hmem := memLp_top_of_bound hH_meas M (Eventually.of_forall hH_bound)
  let d : Lp ℂ ∞ posRealMeasure := hmem.toLp H
  have hd0 : d = 0 := eq_zero_of_forall_dense_integral_mul_eq_zero dense_univ fun f _ ↦ by
    have hae : (fun t ↦ f t * d t) =ᵐ[posRealMeasure] fun t ↦ f t * H t :=
      hmem.coeFn_toLp.mono fun t ht ↦ by dsimp only [d]; rw [ht]
    rw [integral_congr_ae hae, hH_orth f]
  have hd_ae : (d : ℝ → ℂ) =ᵐ[posRealMeasure] fun _ ↦ (0 : ℂ) := by
    rw [hd0]; exact Lp.coeFn_zero _ _ _
  exact hmem.coeFn_toLp.symm.trans hd_ae

private lemma eqOn_Ioi_zero_of_bounded_continuousOn_orthogonal {H : ℝ → ℂ} {M : ℝ}
    (hH_cont : ContinuousOn H (Set.Ioi (0 : ℝ))) (hH_bound : ∀ t, ‖H t‖ ≤ M)
    (hH_orth : ∀ f : Lp ℂ 1 posRealMeasure, ∫ t, f t * H t ∂posRealMeasure = 0) :
    ∀ t > 0, H t = 0 := by
  have hH_meas : AEStronglyMeasurable H posRealMeasure := by
    rw [posRealMeasure_def]; exact hH_cont.aestronglyMeasurable measurableSet_Ioi
  exact Measure.eqOn_open_of_ae_eq (eq_zero_of_bounded_posReal_orthogonal hH_meas hH_bound hH_orth)
    isOpen_Ioi hH_cont continuousOn_const

/-- **Characterization of nonzero multiplicative continuous linear functionals on `L¹((0, ∞))`**:
every nonzero `Λ : Lp ℂ 1 posRealMeasure →L[ℂ] ℂ` satisfying `Λ (laplaceConv f g) = Λ f * Λ g`
is uniquely of the form `Λ f = laplaceEval f z.1` for some `z : RightHalfPlane`. -/
theorem exists_exp_of_laplaceConv_hom
    (Λ : Lp ℂ 1 posRealMeasure →L[ℂ] ℂ) (hΛ_ne : Λ ≠ 0)
    (hΛ : ∀ f g : Lp ℂ 1 posRealMeasure, Λ (laplaceConv f g) = Λ f * Λ g) :
    ∃! z : RightHalfPlane, ∀ f : Lp ℂ 1 posRealMeasure, Λ f = laplaceEval f z.1 := by
  have hf₀ : ∃ f₀ : Lp ℂ 1 posRealMeasure, Λ f₀ ≠ 0 := by
    by_contra h; push Not at h; exact hΛ_ne (ContinuousLinearMap.ext h)
  obtain ⟨f₀, hf₀_ne⟩ := hf₀
  let g₀ : Lp ℂ 1 posRealMeasure := (Λ f₀)⁻¹ • f₀
  have hg₀ : Λ g₀ = 1 := by dsimp only [g₀]; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hf₀_ne]
  obtain ⟨χ₀, hχ₀⟩ := exists_toDual_eq_complex_of_sigmaFinite Λ
  let χ₁ : ℝ → ℂ := (Lp.aestronglyMeasurable χ₀).mk χ₀
  let χ : ℝ → ℂ := fun x ↦ if ‖χ₁ x‖ ≤ ‖χ₀‖ then χ₁ x else 0
  have hχ_meas : Measurable χ := Measurable.ite
    (measurableSet_le (Lp.aestronglyMeasurable χ₀).stronglyMeasurable_mk.measurable.norm
      measurable_const)
    (Lp.aestronglyMeasurable χ₀).stronglyMeasurable_mk.measurable measurable_const
  have hχ_bound (x : ℝ) : ‖χ x‖ ≤ ‖χ₀‖ := by
    dsimp only [χ]; split_ifs with h <;> simp [h, norm_nonneg]
  have hχ_ae : (χ₀ : ℝ → ℂ) =ᵐ[posRealMeasure] χ := by
    filter_upwards [(Lp.aestronglyMeasurable χ₀).ae_eq_mk,
      Lp.ae_norm_le_norm_top χ₀] with x h1 h2
    have hle : ‖χ₁ x‖ ≤ ‖χ₀‖ := by simpa only [χ₁, ← h1] using h2
    dsimp only [χ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, h1]
  have hΛ_eq (f : Lp ℂ 1 posRealMeasure) : Λ f = ∫ x, f x * χ x ∂posRealMeasure := by
    rw [← hχ₀, Lp.toDual_apply]
    exact integral_congr_ae (hχ_ae.mono fun x hx ↦ by dsimp only; rw [hx, mul_comm])
  let ψFun : Lp ℂ 1 posRealMeasure → ℝ → ℂ := fun g v ↦ ∫ u, g u * χ (u + v) ∂posRealMeasure
  have hψFun_props (g : Lp ℂ 1 posRealMeasure) :=
    posReal_shift_integral_properties hχ_meas hχ_bound g
  have hfubini (f g : Lp ℂ 1 posRealMeasure) :=
    fubini_dual_laplaceConv hχ_meas hχ_bound hΛ_eq f g
  let ψ : ℝ → ℂ := ψFun g₀
  have hψ_meas : AEStronglyMeasurable ψ posRealMeasure := by
    rw [posRealMeasure_def]; exact (hψFun_props g₀).2.aestronglyMeasurable measurableSet_Ioi
  have hψ_ae : ψ =ᵐ[posRealMeasure] χ := (eq_zero_of_bounded_posReal_orthogonal
    (H := fun v ↦ ψ v - χ v) (hψ_meas.sub hχ_meas.aestronglyMeasurable)
    (fun v ↦ (norm_sub_le _ _).trans (add_le_add ((hψFun_props g₀).1 v) (hχ_bound v)))
    fun f ↦ by
      have hsub : (fun t ↦ f t * (ψ t - χ t)) = fun t ↦ f t * ψ t - f t * χ t := by ext t; ring
      rw [hsub, integral_sub (integrable_mul_of_ae_bound hψ_meas (hψFun_props g₀).1 f)
          (integrable_mul_of_ae_bound hχ_meas.aestronglyMeasurable hχ_bound f),
        ← hfubini f g₀, ← hΛ_eq f, hΛ f g₀, hg₀, mul_one, sub_self]).mono
    fun _ hv ↦ sub_eq_zero.mp hv
  have hΛ_ψ (f : Lp ℂ 1 posRealMeasure) : Λ f = ∫ t, f t * ψ t ∂posRealMeasure := by
    rw [hΛ_eq f]; exact integral_congr_ae (hψ_ae.mono fun t ht ↦ by dsimp only; rw [ht])
  have hψFun_eq (g : Lp ℂ 1 posRealMeasure) {v : ℝ} (hv : 0 < v) :
      ψFun g v = ∫ u, g u * ψ (u + v) ∂posRealMeasure :=
    integral_congr_ae ((posRealMeasure_ae_comp_add_right hψ_ae.symm hv).mono fun u hu ↦ by
      dsimp only at hu ⊢; rw [hu])
  have hψ_step1 (g : Lp ℂ 1 posRealMeasure) {v : ℝ} (hv : 0 < v) : ψFun g v = ψ v * Λ g := by
    refine sub_eq_zero.mp (eqOn_Ioi_zero_of_bounded_continuousOn_orthogonal
      (H := fun t ↦ ψFun g t - ψ t * Λ g)
      ((hψFun_props g).2.sub ((hψFun_props g₀).2.mul continuousOn_const))
      (fun t ↦ (norm_sub_le _ _).trans (add_le_add ((hψFun_props g).1 t)
        (by simpa only [norm_mul] using
          mul_le_mul_of_nonneg_right ((hψFun_props g₀).1 t) (norm_nonneg _)))) (fun f ↦ ?_) v hv)
    have hg_meas : AEStronglyMeasurable (ψFun g) posRealMeasure := by
      rw [posRealMeasure_def]; exact (hψFun_props g).2.aestronglyMeasurable measurableSet_Ioi
    have hsub : (fun t ↦ f t * (ψFun g t - ψ t * Λ g)) =
        fun t ↦ f t * ψFun g t - f t * (ψ t * Λ g) := by ext t; ring
    have hrhs : ∫ t, f t * (ψ t * Λ g) ∂posRealMeasure = Λ f * Λ g := by
      rw [show (fun t ↦ f t * (ψ t * Λ g)) = fun t ↦ (f t * ψ t) * Λ g by ext t; ring,
        integral_mul_const, ← hΛ_ψ f]
    have hi2 := integrable_mul_of_ae_bound (H := fun t ↦ ψ t * Λ g) (M := ‖χ₀‖ * ‖g₀‖ * ‖Λ g‖)
      (hψ_meas.mul aestronglyMeasurable_const) (fun t ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hψFun_props g₀).1 t) (norm_nonneg _)) f
    rw [hsub, integral_sub (integrable_mul_of_ae_bound hg_meas (hψFun_props g).1 f) hi2,
      ← hfubini f g, hrhs, hΛ f g, sub_self]
  have hψ_cauchy : ∀ u > 0, ∀ v > 0, ψ (u + v) = ψ v * ψ u := fun u hu v hv ↦ by
    have hshift : ContinuousOn (fun t : ℝ ↦ ψ (t + v)) (Set.Ioi (0 : ℝ)) :=
      (hψFun_props g₀).2.comp (continuous_id.add continuous_const).continuousOn
        fun t ht ↦ add_pos ht hv
    refine sub_eq_zero.mp (eqOn_Ioi_zero_of_bounded_continuousOn_orthogonal
      (H := fun t ↦ ψ (t + v) - ψ v * ψ t)
      (hshift.sub (continuousOn_const.mul (hψFun_props g₀).2))
      (fun t ↦ (norm_sub_le _ _).trans (add_le_add ((hψFun_props g₀).1 (t + v))
        (by simpa only [norm_mul] using
          mul_le_mul_of_nonneg_left ((hψFun_props g₀).1 t) (norm_nonneg _)))) (fun g ↦ ?_) u hu)
    have hsh_meas : AEStronglyMeasurable (fun t ↦ ψ (t + v)) posRealMeasure := by
      rw [posRealMeasure_def]; exact hshift.aestronglyMeasurable measurableSet_Ioi
    have hsub : (fun t ↦ g t * (ψ (t + v) - ψ v * ψ t)) =
        fun t ↦ g t * ψ (t + v) - g t * (ψ v * ψ t) := by ext t; ring
    have hrhs : ∫ t, g t * (ψ v * ψ t) ∂posRealMeasure = ψ v * Λ g := by
      rw [show (fun t ↦ g t * (ψ v * ψ t)) = fun t ↦ ψ v * (g t * ψ t) by ext t; ring,
        integral_const_mul, ← hΛ_ψ g]
    rw [hsub, integral_sub (integrable_mul_of_ae_bound hsh_meas
      (fun t ↦ (hψFun_props g₀).1 (t + v)) g) (integrable_mul_of_ae_bound
      (H := fun t ↦ ψ v * ψ t) (aestronglyMeasurable_const.mul hψ_meas)
      (fun t ↦ by simpa only [norm_mul] using
        mul_le_mul_of_nonneg_left ((hψFun_props g₀).1 t) (norm_nonneg _)) g),
      ← hψFun_eq g hv, hrhs, hψ_step1 g hv, sub_self]
  have hψ_ne : ∀ u > 0, ψ u ≠ 0 := fun u₀ hu₀ hzero ↦ by
    have hzero_ge : ∀ v > u₀, ψ v = 0 := fun v hv ↦ by
      rw [show v = (v - u₀) + u₀ by ring, hψ_cauchy (v - u₀) (sub_pos.mpr hv) u₀ hu₀, hzero,
        zero_mul]
    have hzero_all : ∀ u > 0, ψ u = 0 := fun u hu ↦ by
      obtain ⟨n, hn⟩ := exists_nat_gt (u₀ / u)
      have hmul_gt : u₀ < ((n + 1 : ℕ) : ℝ) * u :=
        (div_lt_iff₀ hu).mp (hn.trans (by exact_mod_cast Nat.lt_succ_self n))
      have hpow : ∀ k : ℕ, 1 ≤ k → ψ ((k : ℝ) * u) = (ψ u) ^ k := fun k hk ↦ by
        induction k, hk using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [show ((m + 1 : ℕ) : ℝ) * u = (m : ℝ) * u + u by push_cast; ring,
            hψ_cauchy ((m : ℝ) * u) (mul_pos (by exact_mod_cast hm) hu) u hu, ih, pow_succ']
      have hval := hzero_ge (((n + 1 : ℕ) : ℝ) * u) hmul_gt
      rw [hpow (n + 1) (Nat.succ_le_succ (Nat.zero_le n))] at hval
      by_contra hne_u; exact pow_ne_zero (n + 1) hne_u hval
    have hg0_zero : Λ g₀ = 0 := by
      have hae : (fun x ↦ g₀ x * ψ x) =ᵐ[posRealMeasure] fun _ ↦ (0 : ℂ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hmem
        rw [hzero_all x hmem, mul_zero]
      rw [hΛ_ψ g₀, integral_congr_ae hae, integral_zero]
    rw [hg₀] at hg0_zero; exact one_ne_zero hg0_zero
  obtain ⟨z, hz⟩ := exp_cauchy_on_Ioi_classification (hψFun_props g₀).2
    (fun t _ ↦ (hψFun_props g₀).1 t) hψ_ne hψ_cauchy
  have hz_rep (f : Lp ℂ 1 posRealMeasure) : Λ f = laplaceEval f z.1 := by
    rw [hΛ_ψ f, laplaceEval_apply]
    exact integral_congr_ae ((show ∀ᵐ x ∂posRealMeasure, x ∈ Set.Ioi (0 : ℝ) from
      ae_restrict_mem measurableSet_Ioi).mono fun x hmem ↦ by
      dsimp only [ψ, ψFun] at *; rw [hz x hmem, mul_comm])
  exact ⟨z, hz_rep, fun z' hz' ↦
    Subtype.ext (eq_of_forall_laplaceEval_eq fun f ↦ by rw [← hz' f, ← hz_rep f])⟩

/-- **Sharp Repaired Theorem 7 (pointwise `ℓ∞((0, ∞))` codomain)**: every continuous linear
operator `T : L¹((0, ∞)) →L[ℂ] ℓ∞((0, ∞))` turning `laplaceConv` into pointwise multiplication
is uniquely represented by a map `θ : (0, ∞) → Option RightHalfPlane` via
`T f y = laplaceEvalOption f (θ y)`, with `θ y = none` iff `T (·) y = 0`. -/
theorem characterization_of_laplaceTransform
    (T : Lp ℂ 1 posRealMeasure →L[ℂ] lp (fun _ : Set.Ioi (0 : ℝ) ↦ ℂ) ∞)
    (hT : ∀ f g : Lp ℂ 1 posRealMeasure, T (laplaceConv f g) = T f * T g) :
    ∃! θ : Set.Ioi (0 : ℝ) → Option RightHalfPlane,
      (∀ f : Lp ℂ 1 posRealMeasure, ⇑(T f) = laplaceEvalOption f ∘ θ) ∧
      (∀ y : Set.Ioi (0 : ℝ), θ y = none ↔ ∀ f : Lp ℂ 1 posRealMeasure, T f y = 0) := by
  let ev (y : Set.Ioi (0 : ℝ)) : lp (fun _ : Set.Ioi (0 : ℝ) ↦ ℂ) ∞ →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ u y, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 fun u ↦ by rw [one_mul]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero u y
  let Λ (y : Set.Ioi (0 : ℝ)) : Lp ℂ 1 posRealMeasure →L[ℂ] ℂ := (ev y).comp T
  have hΛ_apply (y : Set.Ioi (0 : ℝ)) (f : Lp ℂ 1 posRealMeasure) : Λ y f = T f y := rfl
  have hΛ_mul (y : Set.Ioi (0 : ℝ)) (f g : Lp ℂ 1 posRealMeasure) :
      Λ y (laplaceConv f g) = Λ y f * Λ y g := by
    change T (laplaceConv f g) y = T f y * T g y; rw [hT f g]; rfl
  classical
  let θ : Set.Ioi (0 : ℝ) → Option RightHalfPlane := fun y ↦
    if h : Λ y = 0 then none
    else some (Classical.choose (exists_exp_of_laplaceConv_hom (Λ y) h (hΛ_mul y)).exists)
  have hrep (f : Lp ℂ 1 posRealMeasure) : ⇑(T f) = laplaceEvalOption f ∘ θ := funext fun y ↦ by
    dsimp only [Function.comp_apply, θ]; split_ifs with h
    · simp only [laplaceEvalOption_none, ← hΛ_apply y f, h, zero_apply]
    · simp only [laplaceEvalOption_some, ← hΛ_apply y f]
      exact Classical.choose_spec (exists_exp_of_laplaceConv_hom (Λ y) h (hΛ_mul y)).exists f
  refine ⟨θ, ⟨hrep, fun y ↦ ?_⟩, fun θ' ⟨hrep', hnone'⟩ ↦ funext fun y ↦ ?_⟩
  · dsimp only [θ]; split_ifs with h
    · simp only [true_iff]; intro f; rw [← hΛ_apply y f, h, zero_apply]
    · simp only [false_iff]; intro hall; exact h (ContinuousLinearMap.ext hall)
  · cases h1 : θ y with
    | none => cases h2 : θ' y with
      | none => rfl
      | some _ =>
        exfalso
        have h2n := (hnone' y).mpr fun f ↦ by
          have := congrFun (hrep f) y; rwa [Function.comp_apply, h1, laplaceEvalOption_none] at this
        rw [h2] at h2n; exact Option.some_ne_none _ h2n
    | some _ => cases h2 : θ' y with
      | none =>
        exfalso
        have hΛ0 : Λ y = 0 := ContinuousLinearMap.ext ((hnone' y).mp h2)
        have h1n : θ y = none := by dsimp only [θ]; simp only [hΛ0, ↓reduceDIte]
        rw [h1] at h1n; exact Option.some_ne_none _ h1n
      | some _ =>
        congr 1; refine Subtype.ext (eq_of_forall_laplaceEval_eq fun f ↦ ?_)
        have hf1 := congrFun (hrep f) y; have hf2 := congrFun (hrep' f) y
        rw [Function.comp_apply, h1, laplaceEvalOption_some] at hf1
        rw [Function.comp_apply, h2, laplaceEvalOption_some] at hf2
        rw [← hf1, hf2]

private lemma exists_countable_dense_laplaceSubalgebra :
    ∃ A : Set (Lp ℂ 1 posRealMeasure), A.Countable ∧ Dense A ∧
      (∀ u ∈ A, ∀ v ∈ A, u + v ∈ A) ∧
      (∀ q₁ q₂ : ℚ, ∀ u ∈ A, ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) • u ∈ A) ∧
      (∀ u ∈ A, ∀ v ∈ A, laplaceConv u v ∈ A) := by
  let _ : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  obtain ⟨D₀, hD₀_count, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense
    (Lp ℂ 1 posRealMeasure)
  let step : Set (Lp ℂ 1 posRealMeasure) → Set (Lp ℂ 1 posRealMeasure) := fun S ↦
    S ∪ Set.image2 (· + ·) S S ∪
      (⋃ q : ℚ × ℚ, (fun u ↦ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) • u) '' S) ∪
      Set.image2 (fun u v ↦ laplaceConv u v) S S
  let level : ℕ → Set (Lp ℂ 1 posRealMeasure) := Nat.rec (D₀ ∪ {0}) (fun _ S ↦ step S)
  have hlevel_count (n : ℕ) : (level n).Countable := by
    induction n with
    | zero => exact hD₀_count.union (Set.countable_singleton 0)
    | succ n ih => exact ((ih.union (ih.image2 ih _)).union
        (Set.countable_iUnion fun _ ↦ ih.image _)).union (ih.image2 ih _)
  have hlevel_mono {m n : ℕ} (hmn : m ≤ n) : level m ⊆ level n := by
    induction hmn with
    | refl => exact Subset.rfl
    | @step k _ ih => intro x hx; exact Or.inl (Or.inl (Or.inl (ih hx)))
  refine ⟨⋃ n : ℕ, level n, Set.countable_iUnion hlevel_count,
    hD₀_dense.mono (fun x hx ↦ Set.mem_iUnion.mpr ⟨0, Or.inl hx⟩), ?_, ?_, ?_⟩
  · rintro u hu v hv; obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hu
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
    exact Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inl (Or.inr (Set.mem_image2_of_mem
      (hlevel_mono (le_max_left m n) hm) (hlevel_mono (le_max_right m n) hn))))⟩
  · rintro q₁ q₂ u hu; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hu
    exact Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨(q₁, q₂), u, hn, rfl⟩))⟩
  · rintro u hu v hv; obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hu
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
    exact Set.mem_iUnion.mpr ⟨max m n + 1, Or.inr (Set.mem_image2_of_mem
      (hlevel_mono (le_max_left m n) hm) (hlevel_mono (le_max_right m n) hn))⟩

private lemma extend_dense_rat_subalgebra_clm
    {A : Set (Lp ℂ 1 posRealMeasure)} (hA_dense : Dense A)
    (hA_add : ∀ u ∈ A, ∀ v ∈ A, u + v ∈ A)
    (hA_smul : ∀ q₁ q₂ : ℚ, ∀ u ∈ A, ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) • u ∈ A)
    (hA_conv : ∀ u ∈ A, ∀ v ∈ A, laplaceConv u v ∈ A)
    {C : ℝ} (hC : 0 ≤ C) (f₀ : Lp ℂ 1 posRealMeasure → ℂ) (hnorm : ∀ u ∈ A, ‖f₀ u‖ ≤ C * ‖u‖)
    (hadd : ∀ u ∈ A, ∀ v ∈ A, f₀ (u + v) = f₀ u + f₀ v)
    (hsmul : ∀ q₁ q₂ : ℚ, ∀ u ∈ A,
      f₀ (((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) • u) = ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) * f₀ u)
    (hmul : ∀ u ∈ A, ∀ v ∈ A, f₀ (laplaceConv u v) = f₀ u * f₀ v) :
    ∃ Λ : Lp ℂ 1 posRealMeasure →L[ℂ] ℂ,
      (∀ u ∈ A, Λ u = f₀ u) ∧ (∀ f g : Lp ℂ 1 posRealMeasure, Λ (laplaceConv f g) = Λ f * Λ g) := by
  have hA_neg {u : Lp ℂ 1 posRealMeasure} (hu : u ∈ A) : -u ∈ A := by
    simpa only [Rat.cast_neg, Rat.cast_one, Rat.cast_zero, zero_mul, add_zero, neg_smul,
      one_smul] using hA_smul (-1) 0 u hu
  have hf₀_neg {u : Lp ℂ 1 posRealMeasure} (hu : u ∈ A) : f₀ (-u) = -f₀ u := by
    simpa only [Rat.cast_neg, Rat.cast_one, Rat.cast_zero, zero_mul, add_zero, neg_smul,
      one_smul, neg_mul, one_mul] using hsmul (-1) 0 u hu
  let g₀ : A → ℂ := fun u ↦ f₀ u.1
  let Cnn : ℝ≥0 := ⟨C, hC⟩
  have hg₀_lip : LipschitzWith Cnn g₀ := LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    have hsub_eq : g₀ u - g₀ v = f₀ (u.1 - v.1) := by
      change f₀ u.1 - f₀ v.1 = f₀ (u.1 - v.1)
      rw [sub_eq_add_neg, sub_eq_add_neg u.1, hadd u.1 u.2 (-v.1) (hA_neg v.2), hf₀_neg v.2]
    rw [hsub_eq]
    exact hnorm (u.1 - v.1) (by rw [sub_eq_add_neg]; exact hA_add u.1 u.2 (-v.1) (hA_neg v.2))
  let Λfun : Lp ℂ 1 posRealMeasure → ℂ := hA_dense.extend g₀
  have hΛ_cont : Continuous Λfun :=
    (hA_dense.uniformContinuous_extend hg₀_lip.uniformContinuous).continuous
  have hΛ_eq_on : ∀ u ∈ A, Λfun u = f₀ u := fun u hu ↦
    hA_dense.extend_of_ind hg₀_lip.uniformContinuous ⟨u, hu⟩
  have hΛ_add : ∀ x y : Lp ℂ 1 posRealMeasure, Λfun (x + y) = Λfun x + Λfun y := fun x y ↦
    congrFun (Continuous.ext_on (hA_dense.prod hA_dense) (hΛ_cont.comp continuous_add)
      ((hΛ_cont.comp continuous_fst).add (hΛ_cont.comp continuous_snd)) fun p ⟨hp1, hp2⟩ ↦ by
        simp only [Function.comp_apply, Pi.add_apply, hΛ_eq_on _ (hA_add p.1 hp1 p.2 hp2),
          hΛ_eq_on _ hp1, hΛ_eq_on _ hp2, hadd p.1 hp1 p.2 hp2]) (x, y)
  have hRatC_dense : Dense {c : ℂ | ∃ q₁ q₂ : ℚ, c = (q₁ : ℂ) + (q₂ : ℂ) * Complex.I} :=
    (Complex.equivRealProdCLM.symm.toHomeomorph.surjective.denseRange.comp
      (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
      Complex.equivRealProdCLM.symm.continuous).mono (by
        rintro _ ⟨q, rfl⟩; exact ⟨q.1, q.2, by simp [Complex.equivRealProdCLM_symm_apply]⟩)
  have hΛ_smul : ∀ (c : ℂ) (x : Lp ℂ 1 posRealMeasure), Λfun (c • x) = c * Λfun x := fun c x ↦
    congrFun (Continuous.ext_on (hRatC_dense.prod hA_dense) (hΛ_cont.comp continuous_smul)
      (continuous_fst.mul (hΛ_cont.comp continuous_snd)) fun p ⟨⟨q₁, q₂, hq⟩, hu⟩ ↦ by
        simp only [Function.comp_apply, Pi.mul_apply]
        rw [hq, hΛ_eq_on _ (hA_smul q₁ q₂ p.2 hu), hΛ_eq_on _ hu, hsmul q₁ q₂ p.2 hu]) (c, x)
  have hΛ_norm : ∀ x : Lp ℂ 1 posRealMeasure, ‖Λfun x‖ ≤ C * ‖x‖ := fun x ↦
    closure_minimal (fun u hu ↦ by simp only [Set.mem_ofPred_eq, hΛ_eq_on u hu]; exact hnorm u hu)
      (isClosed_le hΛ_cont.norm (continuous_const.mul continuous_norm))
      (hA_dense.closure_eq.symm ▸ Set.mem_univ x)
  let Λ : Lp ℂ 1 posRealMeasure →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := Λfun, map_add' := hΛ_add
      map_smul' := fun c x ↦ by simpa only [RingHom.id_apply, smul_eq_mul] using hΛ_smul c x }
    C hΛ_norm
  refine ⟨Λ, hΛ_eq_on, fun f g ↦ congrFun (Continuous.ext_on (hA_dense.prod hA_dense)
    (Λ.continuous.comp laplaceConv.continuous₂)
    ((Λ.continuous.comp continuous_fst).mul (Λ.continuous.comp continuous_snd))
    fun p ⟨hp1, hp2⟩ ↦ by
      change Λ (laplaceConv p.1 p.2) = Λ p.1 * Λ p.2
      dsimp only [Λ, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hΛ_eq_on _ (hA_conv p.1 hp1 p.2 hp2), hΛ_eq_on _ hp1, hΛ_eq_on _ hp2,
        hmul p.1 hp1 p.2 hp2]) (f, g)⟩

/-- **Sharp Repaired Theorem 7 (measure-theoretic `L∞((0, ∞))` codomain)**: every continuous
linear operator `T : L¹((0, ∞)) →L[ℂ] L∞((0, ∞))` turning `laplaceConv` into a.e. pointwise
multiplication admits a function `θ : ℝ → Option RightHalfPlane` such that for every
`f ∈ L¹((0, ∞))`, `T f y = laplaceEvalOption f (θ y)` for `posRealMeasure`-a.e. `y`. -/
theorem characterization_of_laplaceTransform_lpTop
    (T : Lp ℂ 1 posRealMeasure →L[ℂ] Lp ℂ ∞ posRealMeasure)
    (hT : ∀ f g : Lp ℂ 1 posRealMeasure, T (laplaceConv f g) = T f * T g) :
    ∃ θ : ℝ → Option RightHalfPlane,
      ∀ f : Lp ℂ 1 posRealMeasure, ∀ᵐ y ∂posRealMeasure, T f y = laplaceEvalOption f (θ y) := by
  obtain ⟨A, hA_count, hA_dense, hA_add, hA_smul, hA_conv⟩ :=
    exists_countable_dense_laplaceSubalgebra
  have h_norm : ∀ᵐ y ∂posRealMeasure, ∀ u ∈ A, ‖T u y‖ ≤ ‖T‖ * ‖u‖ :=
    (ae_ball_iff hA_count).mpr fun u _ ↦
      (Lp.ae_norm_le_norm_top (T u)).mono fun y hy ↦ hy.trans (T.le_opNorm u)
  have h_add : ∀ᵐ y ∂posRealMeasure, ∀ u ∈ A, ∀ v ∈ A, T (u + v) y = T u y + T v y :=
    (ae_ball_iff hA_count).mpr fun u _ ↦ (ae_ball_iff hA_count).mpr fun v _ ↦ by
      rw [map_add]; exact Lp.coeFn_add (T u) (T v)
  have h_smul : ∀ᵐ y ∂posRealMeasure, ∀ q₁ q₂ : ℚ, ∀ u ∈ A,
      T (((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) • u) y =
        ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) * T u y :=
    ae_all_iff.mpr fun q₁ ↦ ae_all_iff.mpr fun q₂ ↦ (ae_ball_iff hA_count).mpr fun u _ ↦ by
      rw [map_smul]; exact Lp.coeFn_smul ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) (T u)
  have h_conv : ∀ᵐ y ∂posRealMeasure, ∀ u ∈ A, ∀ v ∈ A, T (laplaceConv u v) y = T u y * T v y :=
    (ae_ball_iff hA_count).mpr fun u _ ↦ (ae_ball_iff hA_count).mpr fun v _ ↦ by
      rw [hT u v]; exact Lp.coeFn_mul (T u) (T v)
  have hE := h_norm.and (h_add.and (h_smul.and h_conv))
  classical
  have h_ext (y : ℝ) (hy : (∀ u ∈ A, ‖T u y‖ ≤ ‖T‖ * ‖u‖) ∧
      (∀ u ∈ A, ∀ v ∈ A, T (u + v) y = T u y + T v y) ∧
      (∀ q₁ q₂ : ℚ, ∀ u ∈ A,
        T (((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) • u) y =
          ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) * T u y) ∧
      (∀ u ∈ A, ∀ v ∈ A, T (laplaceConv u v) y = T u y * T v y)) :=
    extend_dense_rat_subalgebra_clm hA_dense hA_add hA_smul hA_conv (norm_nonneg T)
      (fun u ↦ T u y) hy.1 hy.2.1 hy.2.2.1 hy.2.2.2
  let θ : ℝ → Option RightHalfPlane := fun y ↦
    if hy : (∀ u ∈ A, ‖T u y‖ ≤ ‖T‖ * ‖u‖) ∧
        (∀ u ∈ A, ∀ v ∈ A, T (u + v) y = T u y + T v y) ∧
        (∀ q₁ q₂ : ℚ, ∀ u ∈ A,
          T (((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) • u) y =
            ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) * T u y) ∧
        (∀ u ∈ A, ∀ v ∈ A, T (laplaceConv u v) y = T u y * T v y)
    then
      let Λ := Classical.choose (h_ext y hy)
      if hne : Λ = 0 then none
      else some (Classical.choose
        (exists_exp_of_laplaceConv_hom Λ hne (Classical.choose_spec (h_ext y hy)).2).exists)
    else none
  refine ⟨θ, fun f ↦ ?_⟩
  have hstep (n : ℕ) : ∃ u ∈ A, dist u f < 1 / ((n : ℝ) + 1) := by
    obtain ⟨u, hu, hdist⟩ := Metric.mem_closure_iff.mp (hA_dense.closure_eq.symm ▸ Set.mem_univ f)
      (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨u, hu, (dist_comm u f).trans_lt hdist⟩
  choose u hu_mem hdist using hstep
  have hu_lim : Tendsto u atTop (𝓝 f) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hdist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have h_ae_diff : ∀ᵐ y ∂posRealMeasure, ∀ n : ℕ, ‖T (u n) y - T f y‖ ≤ ‖T (u n) - T f‖ :=
    ae_all_iff.mpr fun n ↦ by
      filter_upwards [Lp.coeFn_sub (T (u n)) (T f), Lp.ae_norm_le_norm_top (T (u n) - T f)] with
        y hsub hle; simpa only [hsub, Pi.sub_apply] using hle
  filter_upwards [hE, h_ae_diff] with y hy hdiff
  have hT_lim : Tendsto (fun n ↦ T (u n) y) atTop (𝓝 (T f y)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hdiff
      (by simpa only [Function.comp_apply, sub_self, norm_zero] using
        (((T.continuous.tendsto f).comp hu_lim).sub (tendsto_const_nhds (x := T f))).norm))
  let Λ := Classical.choose (h_ext y hy)
  have hΛ_spec := Classical.choose_spec (h_ext y hy)
  have hΛ_lim : Tendsto (fun n ↦ T (u n) y) atTop (𝓝 (Λ f)) := by
    rw [show (fun n ↦ T (u n) y) = fun n ↦ Λ (u n) from funext fun n ↦ (hΛ_spec.1 _
      (hu_mem n)).symm]
    exact (Λ.continuous.tendsto f).comp hu_lim
  rw [tendsto_nhds_unique hT_lim hΛ_lim]
  dsimp only [θ]; split_ifs with hne
  · simp only [laplaceEvalOption_none]
    exact congrArg (fun φ : Lp ℂ 1 posRealMeasure →L[ℂ] ℂ ↦ φ f) hne
  · simp only [laplaceEvalOption_some]
    exact Classical.choose_spec (exists_exp_of_laplaceConv_hom Λ hne hΛ_spec.2).exists f

private lemma ae_eq_of_forall_ae_eq_laplaceEvalOption_meas (ν : Measure ℝ)
    {T : Lp ℂ 1 posRealMeasure →L[ℂ] Lp ℂ ∞ ν}
    {θ₁ θ₂ : ℝ → Option RightHalfPlane}
    (h₁ : ∀ f : Lp ℂ 1 posRealMeasure, ∀ᵐ y ∂ν, T f y = laplaceEvalOption f (θ₁ y))
    (h₂ : ∀ f : Lp ℂ 1 posRealMeasure, ∀ᵐ y ∂ν, T f y = laplaceEvalOption f (θ₂ y)) :
    θ₁ =ᵐ[ν] θ₂ := by
  let _ : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  obtain ⟨D₀, hD₀_count, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense
    (Lp ℂ 1 posRealMeasure)
  have hae : ∀ᵐ y ∂ν, ∀ u ∈ D₀,
      laplaceEvalOption u (θ₁ y) = laplaceEvalOption u (θ₂ y) :=
    (ae_ball_iff hD₀_count).mpr fun u _ ↦ by
      filter_upwards [h₁ u, h₂ u] with y hy1 hy2; rw [← hy1, ← hy2]
  filter_upwards [hae] with y hy
  have hcont_opt (o : Option RightHalfPlane) :
      Continuous (fun f : Lp ℂ 1 posRealMeasure ↦ laplaceEvalOption f o) := by
    cases o with
    | none => simpa only [laplaceEvalOption_none] using continuous_const
    | some z =>
      let φ : Lp ℂ 1 posRealMeasure →L[ℂ] ℂ := LinearMap.mkContinuous
        { toFun := fun f ↦ laplaceEval f z.1
          map_add' := fun f g ↦ laplaceEval_add f g z.2
          map_smul' := fun c f ↦ by
            simpa only [RingHom.id_apply, smul_eq_mul] using laplaceEval_smul c f z.1 }
        1 fun f ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          simpa only [one_mul] using norm_laplaceEval_le f z.2
      exact φ.continuous
  have hall (f : Lp ℂ 1 posRealMeasure) : laplaceEvalOption f (θ₁ y) = laplaceEvalOption f (θ₂ y) :=
    congrFun (Continuous.ext_on hD₀_dense (hcont_opt (θ₁ y)) (hcont_opt (θ₂ y)) hy) f
  cases hθ₁ : θ₁ y with
  | none => cases hθ₂ : θ₂ y with
    | none => rfl
    | some z =>
      exfalso; obtain ⟨f, hf_ne⟩ := exists_laplaceEval_ne_zero z.1
      have hf := hall f; rw [hθ₁, hθ₂, laplaceEvalOption_none, laplaceEvalOption_some] at hf
      exact hf_ne hf.symm
  | some z₁ => cases hθ₂ : θ₂ y with
    | none =>
      exfalso; obtain ⟨f, hf_ne⟩ := exists_laplaceEval_ne_zero z₁.1
      have hf := hall f; rw [hθ₁, hθ₂, laplaceEvalOption_some, laplaceEvalOption_none] at hf
      exact hf_ne hf
    | some z₂ =>
      congr 1; refine Subtype.ext (eq_of_forall_laplaceEval_eq fun f ↦ ?_)
      have hf := hall f
      rw [hθ₁, hθ₂, laplaceEvalOption_some, laplaceEvalOption_some] at hf; exact hf

/-- Almost-everywhere uniqueness of `θ` in `characterization_of_laplaceTransform_lpTop`. -/
theorem ae_eq_of_forall_ae_eq_laplaceEvalOption
    {T : Lp ℂ 1 posRealMeasure →L[ℂ] Lp ℂ ∞ posRealMeasure}
    {θ₁ θ₂ : ℝ → Option RightHalfPlane}
    (h₁ : ∀ f : Lp ℂ 1 posRealMeasure, ∀ᵐ y ∂posRealMeasure, T f y = laplaceEvalOption f (θ₁ y))
    (h₂ : ∀ f : Lp ℂ 1 posRealMeasure, ∀ᵐ y ∂posRealMeasure, T f y = laplaceEvalOption f (θ₂ y)) :
    θ₁ =ᵐ[posRealMeasure] θ₂ :=
  ae_eq_of_forall_ae_eq_laplaceEvalOption_meas posRealMeasure h₁ h₂

/-- Zero-equivalence characterization on restrictions for `L∞((0, ∞))`: for any map `θ`
representing `T : Lp ℂ 1 posRealMeasure →L[ℂ] Lp ℂ ∞ posRealMeasure` via
`laplaceEvalOption`, `θ y = none` `(posRealMeasure.restrict s)`-a.e. iff `T f y = 0`
`(posRealMeasure.restrict s)`-a.e. for every `f : Lp ℂ 1 posRealMeasure`. -/
theorem ae_eq_none_restrict_iff_of_laplaceEvalOption
    (s : Set ℝ)
    {T : Lp ℂ 1 posRealMeasure →L[ℂ] Lp ℂ ∞ posRealMeasure}
    {θ : ℝ → Option RightHalfPlane}
    (hθ : ∀ f : Lp ℂ 1 posRealMeasure,
      ∀ᵐ y ∂posRealMeasure, T f y = laplaceEvalOption f (θ y)) :
    (∀ᵐ y ∂(posRealMeasure.restrict s), θ y = none) ↔
      ∀ f : Lp ℂ 1 posRealMeasure, ∀ᵐ y ∂(posRealMeasure.restrict s), T f y = 0 := by
  refine ⟨fun hnone f ↦ ?_, fun hzero ↦ ?_⟩
  · filter_upwards [ae_restrict_of_ae (hθ f), hnone] with y hy1 hy2
    rw [hy1, hy2, laplaceEvalOption_none]
  · refine ae_eq_of_forall_ae_eq_laplaceEvalOption_meas (posRealMeasure.restrict s)
      (T := (0 : Lp ℂ 1 posRealMeasure →L[ℂ] Lp ℂ ∞ (posRealMeasure.restrict s)))
      (θ₁ := θ) (θ₂ := fun _ ↦ none) (fun f ↦ ?_) (fun f ↦ ?_)
    · filter_upwards [Lp.coeFn_zero ℂ ∞ (posRealMeasure.restrict s), hzero f,
        ae_restrict_of_ae (hθ f)] with y hy0 hyT hyθ
      simp only [zero_apply, Pi.zero_apply] at hy0 ⊢
      rw [hy0, ← hyT, hyθ]
    · filter_upwards [Lp.coeFn_zero ℂ ∞ (posRealMeasure.restrict s)] with y hy0
      simp only [zero_apply, Pi.zero_apply, laplaceEvalOption_none] at hy0 ⊢
      exact hy0

end Characterization

/-! ### 5. Non-Vacuity Witnesses and Source Discrepancy Counterexamples -/

section WitnessesAndCounterexamples

private lemma posRealMeasure_Ioo_ne_top : posRealMeasure (Set.Ioo (0 : ℝ) 1) ≠ ⊤ := by
  rw [posRealMeasure_Ioi_subset Set.Ioo_subset_Ioi_self, Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

private lemma unitIoo_laplaceEval_half_ne_zero :
    laplaceEval (indicatorConstLp 1 measurableSet_Ioo posRealMeasure_Ioo_ne_top (1 : ℂ))
      ((1 / 2 : ℝ) : ℂ) ≠ 0 := by
  intro hy0
  set f₀ : Lp ℂ 1 posRealMeasure :=
    indicatorConstLp 1 measurableSet_Ioo posRealMeasure_Ioo_ne_top (1 : ℂ)
  have hae : (fun x : ℝ ↦ Complex.exp (-((1 / 2 : ℝ) : ℂ) * x) * f₀ x) =ᵐ[
      volume.restrict (Set.Ioi 0)]
      (Set.Ioo (0 : ℝ) 1).indicator (fun x : ℝ ↦ Complex.exp (-((1 / 2 : ℝ) : ℂ) * x)) :=
    (show ⇑f₀ =ᵐ[volume.restrict (Set.Ioi 0)] _ from indicatorConstLp_coeFn (μ := posRealMeasure)
      (p := 1) (hs := measurableSet_Ioo) (hμs := posRealMeasure_Ioo_ne_top)
      (c := (1 : ℂ))).mono fun x hx ↦ by
      dsimp only; rw [hx]; by_cases hxI : x ∈ Set.Ioo (0 : ℝ) 1 <;> simp [hxI]
  rw [laplaceEval_apply, integral_posReal_eq,
    setIntegral_congr_ae measurableSet_Ioi (ae_imp_of_ae_restrict hae),
    setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self] at hy0
  have hint : IntegrableOn (fun x : ℝ ↦ Complex.exp (-((1 / 2 : ℝ) : ℂ) * x))
      (Set.Ioo (0 : ℝ) 1) volume :=
    (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (-((1 / 2 : ℝ) : ℂ) * x)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hre0 : ∫ x in Set.Ioo (0 : ℝ) 1,
      Complex.reCLM (Complex.exp (-((1 / 2 : ℝ) : ℂ) * x)) ∂volume = 0 := by
    rw [Complex.reCLM.integral_comp_comm hint, Complex.reCLM_apply, hy0, Complex.zero_re]
  have hmono := setIntegral_mono_on
    (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) :
      IntegrableOn (fun _ : ℝ ↦ Real.exp (-1)) (Set.Ioo (0 : ℝ) 1) volume)
    (Complex.reCLM.integrable_comp hint) measurableSet_Ioo fun x hx ↦ by
      rw [Complex.reCLM_apply, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.exp_ofReal_re]
      exact Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2])
  rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, one_mul, hre0] at hmono
  exact (Real.exp_pos (-1)).not_ge hmono

/-- Non-vacuity witness for `characterization_of_laplaceTransform`: `laplaceTransformLpTop`
satisfies all hypotheses and does not vanish on the unit indicator on `(0, 1)`. -/
theorem laplaceTransformLpTop_nonvacuous_witness :
    (∀ f g : Lp ℂ 1 posRealMeasure,
      laplaceTransformLpTop (laplaceConv f g) =
        laplaceTransformLpTop f * laplaceTransformLpTop g) ∧
    ∃ f₀ : Lp ℂ 1 posRealMeasure, laplaceTransformLpTop f₀ ≠ 0 := by
  refine ⟨laplaceTransformLpTop_laplaceConv,
    indicatorConstLp 1 measurableSet_Ioo posRealMeasure_Ioo_ne_top (1 : ℂ), fun h0 ↦ ?_⟩
  have hy0 : laplaceTransformLpTop
      (indicatorConstLp 1 measurableSet_Ioo posRealMeasure_Ioo_ne_top (1 : ℂ))
      ⟨1 / 2, by norm_num⟩ = 0 := by rw [h0]; rfl
  rw [laplaceTransformLpTop_apply] at hy0; exact unitIoo_laplaceEval_half_ne_zero hy0

/-- Non-vacuity witness for `characterization_of_laplaceTransform_lpTop`:
`laplaceTransformMeasLpTop` satisfies all hypotheses and is nonzero on the unit indicator on
`(0, 1)`. -/
theorem laplaceTransformMeasLpTop_nonvacuous_witness :
    (∀ f g : Lp ℂ 1 posRealMeasure,
      laplaceTransformMeasLpTop (laplaceConv f g) =
        laplaceTransformMeasLpTop f * laplaceTransformMeasLpTop g) ∧
    ∃ f₀ : Lp ℂ 1 posRealMeasure, laplaceTransformMeasLpTop f₀ ≠ 0 := by
  refine ⟨laplaceTransformMeasLpTop_laplaceConv,
    indicatorConstLp 1 measurableSet_Ioo posRealMeasure_Ioo_ne_top (1 : ℂ), fun h0 ↦ ?_⟩
  let f₀ : Lp ℂ 1 posRealMeasure :=
    indicatorConstLp 1 measurableSet_Ioo posRealMeasure_Ioo_ne_top (1 : ℂ)
  have hae_eval : (fun y : ℝ ↦ laplaceEval f₀ y) =ᵐ[posRealMeasure] fun _ ↦ (0 : ℂ) := by
    have hae0 : (laplaceTransformMeasLpTop f₀ : ℝ → ℂ) =ᵐ[posRealMeasure] fun _ ↦ (0 : ℂ) := by
      rw [h0]; exact Lp.coeFn_zero _ _ _
    filter_upwards [laplaceTransformMeasLpTop_ae_eq f₀, hae0] with y h1 h2; rw [← h1, h2]
  exact unitIoo_laplaceEval_half_ne_zero (Measure.eqOn_open_of_ae_eq hae_eval isOpen_Ioi
    ((continuousOn_laplaceEval f₀).comp Complex.continuous_ofReal.continuousOn fun y hy ↦
      show 0 ≤ (y : ℂ).re by simpa only [Complex.ofReal_re] using le_of_lt hy)
    continuousOn_const (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioi 0))

/-- Counterexample to the unamended Theorem 7 (pointwise `ℓ∞` codomain): the zero operator
`T = 0` satisfies all hypotheses of Theorem 7, yet there is no `θ : (0, ∞) → ℂ` representing
`T` via `laplaceEval f (θ y)`. -/
theorem not_exists_theta_zero_operator_laplace :
    let T : Lp ℂ 1 posRealMeasure →L[ℂ] lp (fun _ : Set.Ioi (0 : ℝ) ↦ ℂ) ∞ := 0
    (∀ f g : Lp ℂ 1 posRealMeasure, T (laplaceConv f g) = T f * T g) ∧
    ¬ ∃ θ : Set.Ioi (0 : ℝ) → ℂ,
      ∀ f : Lp ℂ 1 posRealMeasure, ⇑(T f) = fun y ↦ laplaceEval f (θ y) := by
  intro T; refine ⟨fun f g ↦ by simp [T], fun ⟨θ, hθ⟩ ↦ ?_⟩
  let y₀ : Set.Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  obtain ⟨f, hf⟩ := exists_laplaceEval_ne_zero (θ y₀)
  have hy := congrFun (hθ f) y₀; rw [show T f y₀ = 0 by simp [T]] at hy; exact hf hy.symm

/-- Counterexample to the unamended Theorem 7 (`L∞` codomain): the zero operator `T = 0`
satisfies all hypotheses, yet no `θ : ℝ → ℂ` satisfies `∀ f, ∀ᵐ y, T f y = laplaceEval f (θ y)`. -/
theorem not_exists_theta_zero_operator_laplace_lpTop :
    let T : Lp ℂ 1 posRealMeasure →L[ℂ] Lp ℂ ∞ posRealMeasure := 0
    (∀ f g : Lp ℂ 1 posRealMeasure, T (laplaceConv f g) = T f * T g) ∧
    ¬ ∃ θ : ℝ → ℂ,
      ∀ f : Lp ℂ 1 posRealMeasure, ∀ᵐ y ∂posRealMeasure, T f y = laplaceEval f (θ y) := by
  intro T; refine ⟨fun f g ↦ by simp [T], fun ⟨θ, hθ⟩ ↦ ?_⟩
  have hμ (q : {q : ℚ // 0 < q}) : posRealMeasure (Set.Ioc (0 : ℝ) (q.1 : ℝ)) ≠ ⊤ := by
    rw [posRealMeasure_Ioi_subset Set.Ioc_subset_Ioi_self, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  let fq (q : {q : ℚ // 0 < q}) := indicatorConstLp 1 measurableSet_Ioc (hμ q) (1 : ℂ)
  have hall : ∀ᵐ y ∂posRealMeasure,
      ∀ q : {q : ℚ // 0 < q}, (0 : ℂ) = laplaceEval (fq q) (θ y) := by
    rw [ae_all_iff]; intro q
    have h0 : (T (fq q) : ℝ → ℂ) =ᵐ[posRealMeasure] fun _ ↦ (0 : ℂ) := by
      simp only [T, zero_apply]; exact Lp.coeFn_zero _ _ _
    filter_upwards [h0, hθ (fq q)] with y hy0 hy; exact hy0.symm.trans hy
  have hneBot : (ae posRealMeasure).NeBot := by rw [ae_neBot]; exact NeZero.ne posRealMeasure
  obtain ⟨y, hy⟩ := hall.exists
  let F : ℝ → ℂ := fun t ↦ ∫ x in (0 : ℝ)..t, Complex.exp (-(θ y) * x)
  have hF_deriv (t : ℝ) : HasDerivAt F (Complex.exp (-(θ y) * t)) t :=
    intervalIntegral.integral_hasDerivAt_right ((Continuous.intervalIntegrable (by fun_prop) 0 t))
      ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-(θ y) * x)).stronglyMeasurableAtFilter _ _)
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-(θ y) * x)).continuousAt
  have hF0 : F =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ (0 : ℂ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun t ht ↦ (isClosed_eq
      (continuous_iff_continuousAt.mpr fun s ↦ (hF_deriv s).continuousAt)
      continuous_const).closure_subset (Metric.mem_closure_iff.mpr fun ε hε ↦ by
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (t / 2) (t - ε) < t from
          max_lt (half_lt_self ht) (sub_lt_self t hε))
        have hq_pos : (0 : ℚ) < q :=
          Rat.cast_pos.mp ((lt_of_lt_of_le (half_pos ht) (le_max_left _ _)).trans hq1)
        refine ⟨(q : ℝ), by
          change F (q : ℝ) = 0; dsimp only [F]
          rw [← laplaceEval_indicator_Ioc (θ y) (Rat.cast_pos.mpr hq_pos), ← hy ⟨q, hq_pos⟩], ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq2)]; linarith [le_max_right (t / 2) (t - ε)])
  have hd0 : deriv F 1 = 0 := by rw [hF0.deriv_eq, deriv_const]
  rw [(hF_deriv 1).deriv] at hd0; exact Complex.exp_ne_zero _ hd0

/-- Counterexample to the source theorem's zero-equivalence clause (line 399): the constant
total-integral operator `T(f)(y) = ∫ x, f x ∂posRealMeasure = laplaceEval f 0` satisfies all
standing hypotheses, forces `θ y = 0` everywhere, yet `T f y ≠ 0` for `f = 1_{(0, 1)}`. -/
theorem counterexample_total_integral_laplace :
    ∃ T : Lp ℂ 1 posRealMeasure →L[ℂ] lp (fun _ : Set.Ioi (0 : ℝ) ↦ ℂ) ∞,
      (∀ f g : Lp ℂ 1 posRealMeasure, T (laplaceConv f g) = T f * T g) ∧
      ¬ ∃ θ : Set.Ioi (0 : ℝ) → ℂ,
        (∀ f : Lp ℂ 1 posRealMeasure, ⇑(T f) = fun y ↦ laplaceEval f (θ y)) ∧
        (∀ y : Set.Ioi (0 : ℝ), θ y = 0 ↔ ∀ f : Lp ℂ 1 posRealMeasure, T f y = 0) := by
  let T : Lp ℂ 1 posRealMeasure →L[ℂ] lp (fun _ : Set.Ioi (0 : ℝ) ↦ ℂ) ∞ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ⟨fun _ ↦ laplaceEval f 0,
          ⟨‖f‖, by rintro _ ⟨_, rfl⟩; exact norm_laplaceEval_le f le_rfl⟩⟩
        map_add' := fun f g ↦ by ext _; exact laplaceEval_add f g le_rfl
        map_smul' := fun c f ↦ by ext _; exact laplaceEval_smul c f 0 }
      1 fun f ↦ by rw [one_mul]; exact lp.norm_le_of_forall_le (norm_nonneg f) fun _ ↦
        norm_laplaceEval_le f le_rfl
  refine ⟨T, fun f g ↦ by ext y; exact laplaceEval_laplaceConv f g le_rfl, ?_⟩
  rintro ⟨θ, hrep, hzero⟩; let y₀ : Set.Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  obtain ⟨f, hf⟩ := exists_laplaceEval_ne_zero 0
  exact hf ((hzero y₀).mp (eq_of_forall_laplaceEval_eq fun g ↦
    (congrFun (hrep g) y₀).symm.trans rfl) f)

/-- Counterexample to the proof-step real-parameter claim (line 463): the imaginary-axis
Fourier-Laplace operator `T(f)(y) = laplaceEval f (Complex.I * y)` satisfies all hypotheses of
Theorem 7, yet admits no real parameter `r ∈ ℝ` (in particular no `r ∈ (0, ∞)`). -/
theorem counterexample_imaginary_axis_laplace :
    ∃ T : Lp ℂ 1 posRealMeasure →L[ℂ] lp (fun _ : Set.Ioi (0 : ℝ) ↦ ℂ) ∞,
      (∀ f g : Lp ℂ 1 posRealMeasure, T (laplaceConv f g) = T f * T g) ∧
      ∀ y : Set.Ioi (0 : ℝ), ¬ ∃ r : ℝ,
        ∀ f : Lp ℂ 1 posRealMeasure, T f y = laplaceEval f (r : ℂ) := by
  have hre_zero (y : Set.Ioi (0 : ℝ)) : (Complex.I * (y.1 : ℂ)).re = 0 := by simp [Complex.mul_re]
  let T : Lp ℂ 1 posRealMeasure →L[ℂ] lp (fun _ : Set.Ioi (0 : ℝ) ↦ ℂ) ∞ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ⟨fun y ↦ laplaceEval f (Complex.I * (y.1 : ℂ)),
          ⟨‖f‖, by rintro _ ⟨y, rfl⟩; exact norm_laplaceEval_le f (hre_zero y).ge⟩⟩
        map_add' := fun f g ↦ by ext y; exact laplaceEval_add f g (hre_zero y).ge
        map_smul' := fun c f ↦ by ext y; exact laplaceEval_smul c f (Complex.I * (y.1 : ℂ)) }
      1 fun f ↦ by rw [one_mul]; exact lp.norm_le_of_forall_le (norm_nonneg f) fun y ↦
        norm_laplaceEval_le f (hre_zero y).ge
  refine ⟨T, fun f g ↦ by ext y; exact laplaceEval_laplaceConv f g (hre_zero y).ge,
    fun y ⟨r, hr⟩ ↦ ?_⟩
  have him := congrArg Complex.im (eq_of_forall_laplaceEval_eq (z₁ := Complex.I * (y.1 : ℂ))
    (z₂ := (r : ℂ)) fun f ↦ hr f)
  simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
    Complex.ofReal_re, one_mul, zero_add] at him
  exact y.2.ne' him

/-- Concrete intended-domain non-vacuity witness for `characterization_of_laplaceTransform`:
for `T = laplaceTransformLpTop`, all theorem hypotheses hold, `laplaceTransformLpTop f₀ ≠ 0`
for the unit indicator `f₀ = 1_{(0, 1)}`, and the unique `θ` satisfies
`∀ y : Set.Ioi (0 : ℝ), θ y = some ⟨y.1, y.2.le⟩`. -/
theorem exists_theta_real_laplaceTransformLpTop :
    ∃ (θ : Set.Ioi (0 : ℝ) → Option RightHalfPlane)
      (f₀ : Lp ℂ 1 posRealMeasure),
      laplaceTransformLpTop f₀ ≠ 0 ∧
      (∀ y : Set.Ioi (0 : ℝ), θ y = some ⟨y.1, y.2.le⟩) ∧
      (∀ f : Lp ℂ 1 posRealMeasure,
        ⇑(laplaceTransformLpTop f) = laplaceEvalOption f ∘ θ) ∧
      (∀ y : Set.Ioi (0 : ℝ),
        θ y = none ↔ ∀ f : Lp ℂ 1 posRealMeasure, laplaceTransformLpTop f y = 0) := by
  let f₀ : Lp ℂ 1 posRealMeasure :=
    indicatorConstLp 1 measurableSet_Ioo posRealMeasure_Ioo_ne_top (1 : ℂ)
  have hf₀_ne : laplaceTransformLpTop f₀ ≠ 0 := fun h0 ↦ by
    have hy0 : laplaceTransformLpTop f₀ ⟨1 / 2, by norm_num⟩ = 0 := by rw [h0]; rfl
    rw [laplaceTransformLpTop_apply] at hy0
    exact unitIoo_laplaceEval_half_ne_zero hy0
  obtain ⟨θ, ⟨hfac, hzero⟩, huniq⟩ :=
    characterization_of_laplaceTransform laplaceTransformLpTop laplaceTransformLpTop_laplaceConv
  have hθ_eq : ∀ y : Set.Ioi (0 : ℝ), θ y = some ⟨y.1, y.2.le⟩ := by
    have huniq' := huniq (fun y ↦ some ⟨y.1, y.2.le⟩) ⟨fun _ ↦ rfl, fun y ↦
      ⟨fun h ↦ absurd h (Option.some_ne_none _), fun hall ↦ by
        obtain ⟨f, hf⟩ := exists_laplaceEval_ne_zero y.1
        exact False.elim (hf (hall f))⟩⟩
    exact fun y ↦ (congrFun huniq' y).symm
  exact ⟨θ, f₀, hf₀_ne, hθ_eq, hfac, hzero⟩

/-- Concrete intended-domain non-vacuity witness for `characterization_of_laplaceTransform_lpTop`:
for `T = laplaceTransformMeasLpTop`, all theorem hypotheses hold, `T f₀ ≠ 0` for the unit
indicator `f₀ = 1_{(0, 1)}`, and any representing map `θ` agrees `posRealMeasure`-a.e. with
`y ↦ some ⟨y, hy⟩` on `(0, ∞)`. -/
theorem exists_theta_real_laplaceTransformMeasLpTop :
    ∃ (θ : ℝ → Option RightHalfPlane) (f₀ : Lp ℂ 1 posRealMeasure),
      laplaceTransformMeasLpTop f₀ ≠ 0 ∧
      (∀ f g : Lp ℂ 1 posRealMeasure,
        laplaceTransformMeasLpTop (laplaceConv f g) =
          laplaceTransformMeasLpTop f * laplaceTransformMeasLpTop g) ∧
      (∀ f : Lp ℂ 1 posRealMeasure,
        ∀ᵐ y ∂posRealMeasure, laplaceTransformMeasLpTop f y = laplaceEvalOption f (θ y)) ∧
      θ =ᵐ[posRealMeasure] fun y ↦ if hy : 0 ≤ y then some ⟨y, hy⟩ else none := by
  obtain ⟨hmult, f₀, hf₀_ne⟩ := laplaceTransformMeasLpTop_nonvacuous_witness
  obtain ⟨θ, hθ⟩ := characterization_of_laplaceTransform_lpTop laplaceTransformMeasLpTop hmult
  have hθ_ae : θ =ᵐ[posRealMeasure] fun y ↦ if hy : 0 ≤ y then some ⟨y, hy⟩ else none :=
    ae_eq_of_forall_ae_eq_laplaceEvalOption hθ fun g ↦ by
      filter_upwards [laplaceTransformMeasLpTop_ae_eq g,
        (ae_restrict_mem measurableSet_Ioi :
          ∀ᵐ y ∂posRealMeasure, y ∈ Set.Ioi (0 : ℝ))] with y hy_ae hy_pos
      rw [hy_ae, dite_eq_left hy_pos.le, laplaceEvalOption_some]
  exact ⟨θ, f₀, hf₀_ne, hmult, hθ, hθ_ae⟩

private lemma eq_of_forall_rat_indicator_laplaceEval_eq {z₁ z₂ : ℂ}
    (h : ∀ q : {q : ℚ // 0 < q},
      have hμ : posRealMeasure (Set.Ioc (0 : ℝ) (q.1 : ℝ)) ≠ ⊤ := by
        rw [posRealMeasure_Ioi_subset Set.Ioc_subset_Ioi_self, Real.volume_Ioc]
        exact ENNReal.ofReal_ne_top
      laplaceEval (indicatorConstLp 1 measurableSet_Ioc hμ (1 : ℂ)) z₁ =
        laplaceEval (indicatorConstLp 1 measurableSet_Ioc hμ (1 : ℂ)) z₂) :
    z₁ = z₂ := by
  let F : ℂ → ℝ → ℂ := fun z t ↦ ∫ x in (0 : ℝ)..t, Complex.exp (-z * x)
  have hF_deriv (z : ℂ) (t : ℝ) : HasDerivAt (F z) (Complex.exp (-z * t)) t :=
    intervalIntegral.integral_hasDerivAt_right ((Continuous.intervalIntegrable (by fun_prop) 0 t))
      ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-z * x)).stronglyMeasurableAtFilter _ _)
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-z * x)).continuousAt
  have hF_eq (t : ℝ) (ht : 0 < t) : F z₁ t = F z₂ t :=
    (isClosed_eq
      (continuous_iff_continuousAt.mpr fun s ↦ (hF_deriv z₁ s).continuousAt)
      (continuous_iff_continuousAt.mpr fun s ↦ (hF_deriv z₂ s).continuousAt)).closure_subset
      (Metric.mem_closure_iff.mpr fun ε hε ↦ by
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (t / 2) (t - ε) < t from
          max_lt (half_lt_self ht) (sub_lt_self t hε))
        have hq_pos : (0 : ℚ) < q :=
          Rat.cast_pos.mp ((lt_of_lt_of_le (half_pos ht) (le_max_left _ _)).trans hq1)
        refine ⟨(q : ℝ), ?_, ?_⟩
        · change F z₁ (q : ℝ) = F z₂ (q : ℝ); dsimp only [F]
          rw [← laplaceEval_indicator_Ioc z₁ (Rat.cast_pos.mpr hq_pos),
            ← laplaceEval_indicator_Ioc z₂ (Rat.cast_pos.mpr hq_pos)]
          exact h ⟨q, hq_pos⟩
        · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq2)]
          linarith [le_max_right (t / 2) (t - ε)])
  have hexp_eq (t : ℝ) (ht : 0 < t) : Complex.exp (-z₁ * t) = Complex.exp (-z₂ * t) := by
    have hnhds : F z₁ =ᶠ[𝓝 t] F z₂ := Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦
      hF_eq s hs
    rw [← (hF_deriv z₁ t).deriv, ← (hF_deriv z₂ t).deriv, hnhds.deriv_eq]
  refine eq_of_forall_laplaceEval_eq fun f ↦ ?_
  simp only [laplaceEval_apply]
  refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
  dsimp only; rw [hexp_eq x hx]

private lemma unitIoo_laplaceEval_zero_ne_zero :
    laplaceEval (indicatorConstLp 1 measurableSet_Ioo posRealMeasure_Ioo_ne_top (1 : ℂ)) 0 ≠ 0 := by
  set f₀ : Lp ℂ 1 posRealMeasure :=
    indicatorConstLp 1 measurableSet_Ioo posRealMeasure_Ioo_ne_top (1 : ℂ)
  have hae : (fun x : ℝ ↦ Complex.exp (-(0 : ℂ) * x) * f₀ x) =ᵐ[
      volume.restrict (Set.Ioi 0)]
      (Set.Ioo (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℂ)) :=
    (show ⇑f₀ =ᵐ[volume.restrict (Set.Ioi 0)] _ from indicatorConstLp_coeFn (μ := posRealMeasure)
      (p := 1) (hs := measurableSet_Ioo) (hμs := posRealMeasure_Ioo_ne_top)
      (c := (1 : ℂ))).mono fun x hx ↦ by
      dsimp only; rw [hx, neg_zero, zero_mul, Complex.exp_zero, one_mul]
  rw [laplaceEval_apply, integral_posReal_eq,
    setIntegral_congr_ae measurableSet_Ioi (ae_imp_of_ae_restrict hae),
    setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self,
    setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal zero_le_one, one_smul]
  exact one_ne_zero

/-- Counterexample to the source theorem's zero-equivalence clause (line 399) for `L∞((0, ∞))`:
the constant total-integral operator `T(f) = const (laplaceEval f 0)` satisfies all standing
hypotheses, forces `θ y = 0` a.e., yet `T f₀ ≠ 0` for `f₀ = 1_{(0, 1)}`. -/
theorem counterexample_total_integral_laplace_lpTop :
    ∃ T : Lp ℂ 1 posRealMeasure →L[ℂ] Lp ℂ ∞ posRealMeasure,
      (∀ f g : Lp ℂ 1 posRealMeasure, T (laplaceConv f g) = T f * T g) ∧
      ¬ ∃ θ : ℝ → ℂ,
        (∀ f : Lp ℂ 1 posRealMeasure,
          ∀ᵐ y ∂posRealMeasure, T f y = laplaceEval f (θ y)) ∧
        ((∀ᵐ y ∂posRealMeasure, θ y = 0) ↔ ∀ f : Lp ℂ 1 posRealMeasure, T f = 0) := by
  let T : Lp ℂ 1 posRealMeasure →L[ℂ] Lp ℂ ∞ posRealMeasure :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ algebraMap ℂ (Lp ℂ ∞ posRealMeasure) (laplaceEval f 0)
        map_add' := fun f g ↦ by rw [laplaceEval_add f g le_rfl, map_add]
        map_smul' := fun c f ↦ by
          simp only [RingHom.id_apply, laplaceEval_smul, Algebra.algebraMap_eq_smul_one, mul_smul] }
      1 fun f ↦ by
        rw [one_mul]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Algebra.algebraMap_eq_smul_one]
        refine (norm_smul_le _ _).trans ?_
        rw [norm_one, mul_one]; exact norm_laplaceEval_le f le_rfl
  have hT_mul (f g : Lp ℂ 1 posRealMeasure) : T (laplaceConv f g) = T f * T g := by
    change algebraMap ℂ (Lp ℂ ∞ posRealMeasure) (laplaceEval (laplaceConv f g) 0) =
      algebraMap ℂ (Lp ℂ ∞ posRealMeasure) (laplaceEval f 0) *
        algebraMap ℂ (Lp ℂ ∞ posRealMeasure) (laplaceEval g 0)
    rw [laplaceEval_laplaceConv f g le_rfl, map_mul]
  refine ⟨T, hT_mul, fun ⟨θ, hθ, hzero⟩ ↦ ?_⟩
  have hμ (q : {q : ℚ // 0 < q}) : posRealMeasure (Set.Ioc (0 : ℝ) (q.1 : ℝ)) ≠ ⊤ := by
    rw [posRealMeasure_Ioi_subset Set.Ioc_subset_Ioi_self, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  let fq (q : {q : ℚ // 0 < q}) := indicatorConstLp 1 measurableSet_Ioc (hμ q) (1 : ℂ)
  have hall : ∀ᵐ y ∂posRealMeasure,
      ∀ q : {q : ℚ // 0 < q}, laplaceEval (fq q) (θ y) = laplaceEval (fq q) 0 := by
    rw [ae_all_iff]; intro q
    have hconst : (T (fq q) : ℝ → ℂ) =ᵐ[posRealMeasure] fun _ ↦ laplaceEval (fq q) 0 :=
      Lp.coeFn_algebraMap (μ := posRealMeasure) (laplaceEval (fq q) 0)
    filter_upwards [hθ (fq q), hconst] with y hy1 hy2
    exact hy1.symm.trans hy2
  have hθ_zero : ∀ᵐ y ∂posRealMeasure, θ y = 0 :=
    hall.mono fun _ hy ↦ eq_of_forall_rat_indicator_laplaceEval_eq hy
  let f₀ : Lp ℂ 1 posRealMeasure :=
    indicatorConstLp 1 measurableSet_Ioo posRealMeasure_Ioo_ne_top (1 : ℂ)
  have hf0_ae : (fun _ : ℝ ↦ laplaceEval f₀ 0) =ᵐ[posRealMeasure] fun _ ↦ (0 : ℂ) := by
    have hTf0 : (T f₀ : ℝ → ℂ) =ᵐ[posRealMeasure] fun _ ↦ (0 : ℂ) := by
      rw [hzero.mp hθ_zero f₀]; exact Lp.coeFn_zero _ _ _
    exact (Lp.coeFn_algebraMap (μ := posRealMeasure) (laplaceEval f₀ 0)).symm.trans hTf0
  have hneBot : (ae posRealMeasure).NeBot := by rw [ae_neBot]; exact NeZero.ne posRealMeasure
  obtain ⟨y, hy⟩ := hf0_ae.exists
  exact unitIoo_laplaceEval_zero_ne_zero hy

/-- Counterexample to the proof-step real-parameter claim (line 463) for `L∞((0, ∞))`:
the imaginary-axis Fourier-Laplace operator `T(f)(y) = laplaceEval f (Complex.I * y)` defines a
bounded convolution-multiplicative operator `L¹((0, ∞)) →L[ℂ] L∞((0, ∞))`, yet admits no real
parameter function `θ : ℝ → ℝ`. -/
theorem counterexample_imaginary_axis_laplace_lpTop :
    ∃ T : Lp ℂ 1 posRealMeasure →L[ℂ] Lp ℂ ∞ posRealMeasure,
      (∀ f g : Lp ℂ 1 posRealMeasure, T (laplaceConv f g) = T f * T g) ∧
      ¬ ∃ θ : ℝ → ℝ,
        ∀ f : Lp ℂ 1 posRealMeasure,
          ∀ᵐ y ∂posRealMeasure, T f y = laplaceEval f ((θ y : ℝ) : ℂ) := by
  have hre_zero (y : ℝ) : (Complex.I * (y : ℂ)).re = 0 := by simp [Complex.mul_re]
  have hmem (f : Lp ℂ 1 posRealMeasure) :
      MemLp (fun y : ℝ ↦ laplaceEval f (Complex.I * (y : ℂ))) ∞ posRealMeasure := by
    have hcont : Continuous (fun y : ℝ ↦ laplaceEval f (Complex.I * (y : ℂ))) :=
      (continuousOn_laplaceEval f).comp_continuous
        (continuous_const.mul Complex.continuous_ofReal)
        fun y ↦ show 0 ≤ (Complex.I * (y : ℂ)).re from (hre_zero y).ge
    exact memLp_top_of_bound hcont.aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun y ↦ norm_laplaceEval_le f (hre_zero y).ge)
  let T : Lp ℂ 1 posRealMeasure →L[ℂ] Lp ℂ ∞ posRealMeasure :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ (hmem f).toLp (fun y : ℝ ↦ laplaceEval f (Complex.I * (y : ℂ)))
        map_add' := fun f g ↦ Lp.ext (by
          filter_upwards [(hmem (f + g)).coeFn_toLp,
            Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _),
            (hmem f).coeFn_toLp, (hmem g).coeFn_toLp] with y h1 h2 h3 h4
          rw [h1, h2, Pi.add_apply, h3, h4, laplaceEval_add f g (hre_zero y).ge])
        map_smul' := fun c f ↦ Lp.ext (by
          filter_upwards [(hmem (c • f)).coeFn_toLp,
            Lp.coeFn_smul c ((hmem f).toLp _),
            (hmem f).coeFn_toLp] with y h1 h2 h3
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
          rw [h1, h2, h3, laplaceEval_smul]) }
      1 fun f ↦ by
        rw [one_mul]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        refine Lp.norm_top_le_of_ae_bound (norm_nonneg f) ?_
        filter_upwards [(hmem f).coeFn_toLp] with y h1
        rw [h1]; exact norm_laplaceEval_le f (hre_zero y).ge
  have hT_ae (f : Lp ℂ 1 posRealMeasure) :
      ∀ᵐ y ∂posRealMeasure, T f y = laplaceEval f (Complex.I * (y : ℂ)) :=
    (hmem f).coeFn_toLp
  have hT_mul (f g : Lp ℂ 1 posRealMeasure) : T (laplaceConv f g) = T f * T g := Lp.ext (by
    filter_upwards [hT_ae (laplaceConv f g), Lp.coeFn_mul (T f) (T g),
      hT_ae f, hT_ae g] with y h1 h2 h3 h4
    rw [h1, h2, Pi.mul_apply, h3, h4, laplaceEval_laplaceConv f g (hre_zero y).ge])
  refine ⟨T, hT_mul, fun ⟨θ, hθ⟩ ↦ ?_⟩
  have hμ (q : {q : ℚ // 0 < q}) : posRealMeasure (Set.Ioc (0 : ℝ) (q.1 : ℝ)) ≠ ⊤ := by
    rw [posRealMeasure_Ioi_subset Set.Ioc_subset_Ioi_self, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  let fq (q : {q : ℚ // 0 < q}) := indicatorConstLp 1 measurableSet_Ioc (hμ q) (1 : ℂ)
  have hall : ∀ᵐ (y : ℝ) ∂posRealMeasure,
      ∀ q : {q : ℚ // 0 < q},
        laplaceEval (fq q) (Complex.I * (y : ℂ)) = laplaceEval (fq q) ((θ y : ℝ) : ℂ) := by
    rw [ae_all_iff]; intro q
    filter_upwards [hT_ae (fq q), hθ (fq q)] with y h1 h2
    exact h1.symm.trans h2
  have hneBot : (ae posRealMeasure).NeBot := by rw [ae_neBot]; exact NeZero.ne posRealMeasure
  obtain ⟨y, hy_eq, hy_pos⟩ :=
    (hall.and (ae_restrict_mem measurableSet_Ioi :
      ∀ᵐ y ∂posRealMeasure, y ∈ Set.Ioi (0 : ℝ))).exists
  have him := congrArg Complex.im (eq_of_forall_rat_indicator_laplaceEval_eq hy_eq)
  simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
    Complex.ofReal_re, one_mul, zero_add] at him
  exact hy_pos.ne' him

end WitnessesAndCounterexamples


end Papers.arxiv_2208_09654
