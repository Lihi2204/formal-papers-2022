module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomás Godoy, Pablo Rocha, "A decay estimate
   for the Fourier transform of certain singular measures in $\mathbb{R}^{4}$ and applications",
   arXiv:2204.11347, https://arxiv.org/abs/2204.11347. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11347.Defs
public import Papers.arxiv_2204_11347.Preliminaries
public import Papers.arxiv_2204_11347.CalculusInequalities

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactness.CountablyCompact

/-!
# Fourier Transform Decay Estimate for the Singular Measure (Section 3)

This file formalizes the second half of Section 3 of Godoy and Rocha (`arXiv:2204.11347`):
- Equation `\ref{muhat}` (`fourierMeasureUnnorm_singularMeasure_eq_iterated_integral`), expressing
  $\widehat{\mu}(\xi', \xi'')$ as an iterated integral in $(s, t) \in (c, d) \times (0, 1)$ via the
  nonisotropic polar change of variables $x = t \bullet (1, s) = (t^{\alpha_1}, s t^{\alpha_2})$;
- Theorem 1 (`\ref{muhat estimate}`, equation `\ref{muhat2}`,
  `exists_fourierMeasureUnnorm_singularMeasure_bound`), establishing the decay bound
  $$\|\widehat{\mu}(\xi', \xi'')\| \le C \|\xi''\|^{-(\alpha_1 + \alpha_2)/m}$$
  for all $\xi' \in \mathbb{R}^2$ and $\xi'' \in \mathbb{R}^2 \setminus \{0\}$ under hypotheses
  H1--H4.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_11347

open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace ENNReal Matrix Topology

/-! ### Iterated-integral representation `\ref{muhat}` -/

private noncomputable def polarChart (α₁ α₂ : ℝ) (p : R2) : R2 :=
  vec2 ((p 1) ^ α₁) ((p 1) ^ α₂ * p 0)

private noncomputable def polarChartFDeriv (α₁ α₂ : ℝ) (p : R2) : R2 →L[ℝ] R2 :=
  let eqv := EuclideanSpace.equiv (Fin 2) ℝ
  let Lfin : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    (α₁ * (p 1) ^ (α₁ - 1)) • (ContinuousLinearMap.proj (1 : Fin 2) |>.smulRight ![1, 0]) +
      ((p 1) ^ α₂) • (ContinuousLinearMap.proj (0 : Fin 2) |>.smulRight ![0, 1]) +
      (α₂ * (p 1) ^ (α₂ - 1) * p 0) •
        (ContinuousLinearMap.proj (1 : Fin 2) |>.smulRight ![0, 1])
  eqv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Lfin.comp eqv.toContinuousLinearEquiv.toContinuousLinearMap)

private theorem hasFDerivAt_polarChart {α₁ α₂ : ℝ} {p : R2} (hp1 : 0 < p 1) :
    HasFDerivAt (polarChart α₁ α₂) (polarChartFDeriv α₁ α₂ p) p := by
  let eqv := EuclideanSpace.equiv (Fin 2) ℝ
  let proj0 : R2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 2)).comp eqv.toContinuousLinearEquiv.toContinuousLinearMap
  let proj1 : R2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (1 : Fin 2)).comp eqv.toContinuousLinearEquiv.toContinuousLinearMap
  have hp0_at : HasFDerivAt (fun q : R2 ↦ q 0) proj0 p := proj0.hasFDerivAt
  have hp1_at : HasFDerivAt (fun q : R2 ↦ q 1) proj1 p := proj1.hasFDerivAt
  have hrpow1 : HasFDerivAt (fun q : R2 ↦ (q 1) ^ α₁)
      ((α₁ * (p 1) ^ (α₁ - 1)) • proj1) p :=
    hp1_at.rpow_const (Or.inl hp1.ne')
  have hrpow2 : HasFDerivAt (fun q : R2 ↦ (q 1) ^ α₂)
      ((α₂ * (p 1) ^ (α₂ - 1)) • proj1) p :=
    hp1_at.rpow_const (Or.inl hp1.ne')
  have hprod : HasFDerivAt (fun q : R2 ↦ (q 1) ^ α₂ * q 0)
      ((p 1) ^ α₂ • proj0 + (α₂ * (p 1) ^ (α₂ - 1) * p 0) • proj1) p := by
    convert hrpow2.mul hp0_at using 1
    ext v
    simp [mul_comm, mul_left_comm, mul_assoc]
  have hpi : HasFDerivAt (fun q : R2 ↦ (![(q 1) ^ α₁, (q 1) ^ α₂ * q 0] : Fin 2 → ℝ))
      (((α₁ * (p 1) ^ (α₁ - 1)) • proj1).smulRight ![1, 0] +
        ((p 1) ^ α₂ • proj0 +
          (α₂ * (p 1) ^ (α₂ - 1) * p 0) • proj1).smulRight ![0, 1]) p := by
    apply hasFDerivAt_pi''
    intro i
    fin_cases i
    · change HasFDerivAt (fun q : R2 ↦ (q 1) ^ α₁) _ p
      convert hrpow1 using 1
      ext v
      simp
    · change HasFDerivAt (fun q : R2 ↦ (q 1) ^ α₂ * q 0) _ p
      convert hprod using 1
      ext v
      simp
  have hcomp := eqv.symm.toContinuousLinearEquiv.hasFDerivAt.comp p hpi
  convert hcomp using 1
  · ext q i
    fin_cases i <;> simp [polarChart, eqv]
  · ext v i
    fin_cases i <;> simp [polarChartFDeriv, eqv, proj0, proj1]

private theorem abs_det_polarChartFDeriv {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) {p : R2} (hp1 : 0 < p 1) :
    |(polarChartFDeriv α₁ α₂ p).det| = α₁ * (p 1) ^ (α₁ + α₂ - 1) := by
  let eqv := EuclideanSpace.equiv (Fin 2) ℝ
  let Lfin : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    (α₁ * (p 1) ^ (α₁ - 1)) • (ContinuousLinearMap.proj (1 : Fin 2) |>.smulRight ![1, 0]) +
      ((p 1) ^ α₂) • (ContinuousLinearMap.proj (0 : Fin 2) |>.smulRight ![0, 1]) +
      (α₂ * (p 1) ^ (α₂ - 1) * p 0) •
        (ContinuousLinearMap.proj (1 : Fin 2) |>.smulRight ![0, 1])
  let eLin : (Fin 2 → ℝ) ≃ₗ[ℝ] R2 := eqv.symm.toLinearEquiv
  have hconj : (polarChartFDeriv α₁ α₂ p).toLinearMap =
      (eLin : (Fin 2 → ℝ) →ₗ[ℝ] R2) ∘ₗ Lfin.toLinearMap ∘ₗ
        (eLin.symm : R2 →ₗ[ℝ] (Fin 2 → ℝ)) := by
    ext v i
    rfl
  have hdet_eq : (polarChartFDeriv α₁ α₂ p).det =
      Matrix.det (LinearMap.toMatrix' Lfin.toLinearMap) := by
    rw [ContinuousLinearMap.det, hconj, LinearMap.det_conj, LinearMap.det_toMatrix']
  have hmat : Matrix.det (LinearMap.toMatrix' Lfin.toLinearMap) =
      -(α₁ * (p 1) ^ (α₁ + α₂ - 1)) := by
    rw [Matrix.det_fin_two]
    simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, Lfin,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, zero_ne_one, one_ne_zero, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, mul_one, zero_mul, add_zero, zero_add]
    have hpow : (p 1) ^ (α₁ - 1) * (p 1) ^ α₂ = (p 1) ^ (α₁ + α₂ - 1) := by
      rw [← Real.rpow_add hp1]
      congr 1
      ring
    linear_combination -(α₁ * hpow)
  rw [hdet_eq, hmat, abs_neg, abs_of_pos (mul_pos hα₁ (Real.rpow_pos_of_pos hp1 _))]

/-- **Equation `\ref{muhat}`**: for $\varphi$ satisfying H1 and H2 on $V^{a,b}$ with
$[c, d] \subset (a, b)$, the change of variables $x_1 = t^{\alpha_1}$, $x_2 = s t^{\alpha_2}$
yields
$$\widehat{\mu}(\xi', \xi'') = \alpha_1 \int_c^d \left( \int_0^1
  e^{-i(\xi'_0 t^{\alpha_1} + \xi'_1 s t^{\alpha_2} + t^m \langle \varphi(1, s), \xi'' \rangle)}
  t^{\alpha_1 + \alpha_2 - 1} \, dt \right) \, ds.$$ -/
theorem fourierMeasureUnnorm_singularMeasure_eq_iterated_integral
    {φ : R2 → R2} {α₁ α₂ m a b c d : ℝ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b)
    (hac : a < c) (_hcd : c ≤ d) (hdb : d < b) (ξ' ξ'' : R2) :
    fourierMeasureUnnorm (singularMeasure φ α₁ α₂ c d) (joinR2 ξ' ξ'') =
      (α₁ : ℂ) * ∫ s in Ioo c d, ∫ t in Ioo (0 : ℝ) 1,
        Complex.exp (-(((ξ' 0 * t ^ α₁ + ξ' 1 * s * t ^ α₂ +
          t ^ m * sliceG φ ξ'' s : ℝ) : ℂ) * Complex.I)) *
          ((t ^ (α₁ + α₂ - 1) : ℝ) : ℂ) := by
  have hφ := (hasHypH1_iff φ α₁ α₂ a b).mp hH1
  obtain ⟨hα₁, hα₂, _, _, hφhom⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  have hV1_sub_V : sectorV1 α₁ α₂ c d ⊆ sectorV α₁ α₂ a b := by
    intro x hx
    rcases mem_sectorV1_iff.mp hx with ⟨s, hs, t, ht, rfl⟩
    exact mem_sectorV_iff.mpr ⟨s, ⟨lt_trans hac hs.1, lt_trans hs.2 hdb⟩, t, ht.1, rfl⟩
  rw [fourierMeasureUnnorm_singularMeasure hα₁.ne' (hφ.continuousOn.mono hV1_sub_V)]
  let U₀ : Set R2 := {p : R2 | p 0 ∈ Ioo c d} ∩ {p : R2 | p 1 ∈ Ioo (0 : ℝ) 1}
  have hU₀_open : IsOpen U₀ :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hU₀_meas : MeasurableSet U₀ := hU₀_open.measurableSet
  have himg : polarChart α₁ α₂ '' U₀ = sectorV1 α₁ α₂ c d := by
    ext x
    simp only [mem_image, U₀, mem_inter_iff, mem_ofPred_eq, mem_sectorV1_iff]
    constructor
    · rintro ⟨p, ⟨hp0, hp1⟩, rfl⟩
      refine ⟨p 0, hp0, p 1, hp1, ?_⟩
      ext i
      fin_cases i <;> simp [polarChart, anisoDil_def]
    · rintro ⟨s, hs, t, ht, rfl⟩
      refine ⟨vec2 s t, ⟨by simpa using hs, by simpa using ht⟩, ?_⟩
      ext i
      fin_cases i <;> simp [polarChart, anisoDil_def]
  have hinj : InjOn (polarChart α₁ α₂) U₀ := by
    intro p hp q hq hEq
    have hp1 : 0 < p 1 := hp.2.1
    have hq1 : 0 < q 1 := hq.2.1
    have h0 : (p 1) ^ α₁ = (q 1) ^ α₁ := by
      simpa [polarChart] using congrArg (fun v : R2 ↦ v 0) hEq
    have ht_eq : p 1 = q 1 := by
      have hpow := congrArg (fun r : ℝ ↦ r ^ (1 / α₁)) h0
      dsimp only at hpow
      rw [← Real.rpow_mul hp1.le, ← Real.rpow_mul hq1.le, mul_one_div_cancel hα₁.ne',
        Real.rpow_one, Real.rpow_one] at hpow
      exact hpow
    have h1 : (p 1) ^ α₂ * p 0 = (q 1) ^ α₂ * q 0 := by
      simpa [polarChart] using congrArg (fun v : R2 ↦ v 1) hEq
    rw [ht_eq] at h1
    have hs_eq : p 0 = q 0 :=
      mul_left_cancel₀ (Real.rpow_pos_of_pos hq1 α₂).ne' h1
    ext i
    fin_cases i
    · exact hs_eq
    · exact ht_eq
  rw [← himg, integral_image_eq_integral_abs_det_fderiv_smul volume hU₀_meas
    (fun p hp ↦ (hasFDerivAt_polarChart hp.2.1).hasFDerivWithinAt) hinj]
  let F : ℝ × ℝ → ℂ := fun z ↦
    Complex.exp (-(((ξ' 0 * z.2 ^ α₁ + ξ' 1 * z.1 * z.2 ^ α₂ +
      z.2 ^ m * sliceG φ ξ'' z.1 : ℝ) : ℂ) * Complex.I)) *
      ((α₁ * z.2 ^ (α₁ + α₂ - 1) : ℝ) : ℂ)
  have hcongr_U₀ : EqOn
      (fun p : R2 ↦ |(polarChartFDeriv α₁ α₂ p).det| •
        Complex.exp (-(((⟪polarChart α₁ α₂ p, ξ'⟫_ℝ +
          ⟪φ (polarChart α₁ α₂ p), ξ''⟫_ℝ : ℝ) : ℂ) * Complex.I)))
      (fun p : R2 ↦ F (p 0, p 1)) U₀ := by
    intro p hp
    have hs_ab : p 0 ∈ Ioo a b := ⟨lt_trans hac hp.1.1, lt_trans hp.1.2 hdb⟩
    have ht_pos : 0 < p 1 := hp.2.1
    have hchart_eq : polarChart α₁ α₂ p = anisoDil α₁ α₂ (p 1) (vec2 1 (p 0)) := by
      ext i
      fin_cases i <;> simp [polarChart, anisoDil_def]
    have hslice_mem : vec2 1 (p 0) ∈ sectorV α₁ α₂ a b := by
      simpa [anisoDil_one] using anisoDil_vec2_mem_sectorV hs_ab zero_lt_one
    have hφ_eq : φ (polarChart α₁ α₂ p) = (p 1) ^ m • φ (vec2 1 (p 0)) := by
      rw [hchart_eq, hφhom _ hslice_mem (p 1) ht_pos]
    have hinner_eq : ⟪polarChart α₁ α₂ p, ξ'⟫_ℝ + ⟪φ (polarChart α₁ α₂ p), ξ''⟫_ℝ =
        ξ' 0 * (p 1) ^ α₁ + ξ' 1 * p 0 * (p 1) ^ α₂ + (p 1) ^ m * sliceG φ ξ'' (p 0) := by
      rw [hφ_eq, inner_smul_left, RCLike.conj_to_real, ← sliceG_def]
      simp only [polarChart, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two, star_trivial, vec2_apply_zero, vec2_apply_one]
      ring
    dsimp only
    rw [abs_det_polarChartFDeriv hα₁ ht_pos, hinner_eq, Complex.real_smul]
    dsimp [F]
    push_cast
    ring
  rw [setIntegral_congr_fun hU₀_meas hcongr_U₀]
  let e : R2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he_mp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hpre : e ⁻¹' (Ioo c d ×ˢ Ioo (0 : ℝ) 1) = U₀ := by
    ext p
    simp [e, U₀, MeasurableEquiv.finTwoArrow]
  have hcoord : ∀ p : R2, F (e p) = F (p 0, p 1) := fun p ↦ rfl
  rw [← hpre]
  have hchange := he_mp.setIntegral_preimage_emb e.measurableEmbedding F (Ioo c d ×ˢ Ioo (0 : ℝ) 1)
  simp_rw [hcoord] at hchange
  rw [hchange]
  have hG_cont : ContinuousOn (sliceG φ ξ'') (Ioo a b) := by
    have hmap : MapsTo (fun s : ℝ ↦ vec2 1 s) (Ioo a b) (sectorV α₁ α₂ a b) := fun s hs ↦ by
      simpa [anisoDil_one] using anisoDil_vec2_mem_sectorV hs zero_lt_one
    have hline : Continuous fun s : ℝ ↦ vec2 1 s :=
      continuous_vec2.comp (continuous_const.prodMk continuous_id)
    have hφ_line : ContinuousOn (fun s : ℝ ↦ φ (vec2 1 s)) (Ioo a b) :=
      hφ.continuousOn.comp hline.continuousOn hmap
    have hG_eq : sliceG φ ξ'' = fun s : ℝ ↦ ⟪φ (vec2 1 s), ξ''⟫_ℝ := funext (sliceG_def φ ξ'')
    rw [hG_eq]
    exact hφ_line.inner continuousOn_const
  have hF_meas : AEStronglyMeasurable F (volume.restrict (Ioo c d ×ˢ Ioo (0 : ℝ) 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioo.prod measurableSet_Ioo)
    intro z hz
    have hz1_ab : z.1 ∈ Ioo a b := ⟨lt_trans hac hz.1.1, lt_trans hz.1.2 hdb⟩
    have hz2_ne : z.2 ≠ 0 := hz.2.1.ne'
    have hphase_real : ContinuousAt
        (fun w : ℝ × ℝ ↦ ξ' 0 * w.2 ^ α₁ + ξ' 1 * w.1 * w.2 ^ α₂ + w.2 ^ m * sliceG φ ξ'' w.1)
        z :=
      ((continuousAt_const.mul (continuous_snd.continuousAt.rpow_const (Or.inl hz2_ne))).add
        ((continuousAt_const.mul continuous_fst.continuousAt).mul
          (continuous_snd.continuousAt.rpow_const (Or.inl hz2_ne)))).add
        ((continuous_snd.continuousAt.rpow_const (Or.inl hz2_ne)).mul
          (ContinuousAt.comp (g := sliceG φ ξ'') (f := Prod.fst) (x := z)
            (hG_cont.continuousAt (isOpen_Ioo.mem_nhds hz1_ab)) continuous_fst.continuousAt))
    have hjac_real : ContinuousAt (fun w : ℝ × ℝ ↦ α₁ * w.2 ^ (α₁ + α₂ - 1)) z :=
      continuousAt_const.mul (continuous_snd.continuousAt.rpow_const (Or.inl hz2_ne))
    have hphase_at : ContinuousAt (fun w : ℝ × ℝ ↦
        -(((ξ' 0 * w.2 ^ α₁ + ξ' 1 * w.1 * w.2 ^ α₂ +
          w.2 ^ m * sliceG φ ξ'' w.1 : ℝ) : ℂ) * Complex.I)) z :=
      ((Complex.continuous_ofReal.continuousAt.comp (x := z) hphase_real).mul
        continuousAt_const).neg
    have hjac_at : ContinuousAt (fun w : ℝ × ℝ ↦ ((α₁ * w.2 ^ (α₁ + α₂ - 1) : ℝ) : ℂ)) z :=
      Complex.continuous_ofReal.continuousAt.comp (x := z) hjac_real
    exact (hphase_at.cexp.mul hjac_at).continuousWithinAt
  have hdom_t : IntegrableOn (fun t : ℝ ↦ α₁ * t ^ (α₁ + α₂ - 1)) (Ioo (0 : ℝ) 1) := by
    have hint0 : IntervalIntegrable (fun t : ℝ ↦ α₁ * t ^ (α₁ + α₂ - 1)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul α₁
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hint0
    exact hint0
  have hdom_s : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo c d) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hdom_prod : Integrable (fun z : ℝ × ℝ ↦ (1 : ℝ) * (α₁ * z.2 ^ (α₁ + α₂ - 1)))
      ((volume.restrict (Ioo c d)).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
    hdom_s.mul_prod hdom_t
  have hF_meas' : AEStronglyMeasurable F
      ((volume.restrict (Ioo c d)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hF_int : Integrable F
      ((volume.restrict (Ioo c d)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    refine hdom_prod.mono' hF_meas' ?_
    have hmem : ∀ᵐ z ∂((volume.restrict (Ioo c d)).prod (volume.restrict (Ioo (0 : ℝ) 1))),
        z ∈ Ioo c d ×ˢ Ioo (0 : ℝ) 1 := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [hmem] with z hz
    have ht_pos : 0 < z.2 := hz.2.1
    dsimp [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hα₁ (Real.rpow_pos_of_pos ht_pos _)), Complex.norm_exp]
    simp
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod F hF_int]
  have hconst_out :
      (∫ s in Ioo c d, ∫ t in Ioo (0 : ℝ) 1, F (s, t)) =
        ∫ s in Ioo c d, (α₁ : ℂ) * ∫ t in Ioo (0 : ℝ) 1,
          Complex.exp (-(((ξ' 0 * t ^ α₁ + ξ' 1 * s * t ^ α₂ +
            t ^ m * sliceG φ ξ'' s : ℝ) : ℂ) * Complex.I)) *
            ((t ^ (α₁ + α₂ - 1) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    dsimp [F]
    push_cast
    ring
  rw [hconst_out, integral_const_mul]

/-! ### Degeneracy orders from Lemma `\ref{eigen functions}` `(iii)` and uniform $L^1$ bound -/

/-- Degeneracy orders $(n_1, n_2)$ from Lemma `\ref{eigen functions}` `(iii)` bounding the
eigenvalues of $K(t \bullet (1, s))$ near $s = \sigma^-$ and $s = \sigma^+$. -/
def HasEigenvalueDegeneracy (φ : R2 → R2) (α₁ α₂ m c d σ : ℝ) (n₁ n₂ : ℕ) : Prop :=
  ∃ D δ₀ : ℝ, 0 < D ∧ 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      (c < σ → ∀ s ∈ Ioo (σ - δ) σ, ∀ t : ℝ, 0 < t →
        D * t ^ homDegBeta α₁ α₂ m * |s - σ| ^ n₁ ≤
          min |eigenvalueK1 φ (anisoDil α₁ α₂ t (vec2 1 s))|
            |eigenvalueK2 φ (anisoDil α₁ α₂ t (vec2 1 s))|) ∧
      (σ < d → ∀ s ∈ Ioo σ (σ + δ), ∀ t : ℝ, 0 < t →
        D * t ^ homDegBeta α₁ α₂ m * |s - σ| ^ n₂ ≤
          min |eigenvalueK1 φ (anisoDil α₁ α₂ t (vec2 1 s))|
            |eigenvalueK2 φ (anisoDil α₁ α₂ t (vec2 1 s))|)

theorem hasEigenvalueDegeneracy_iff (φ : R2 → R2) (α₁ α₂ m c d σ : ℝ) (n₁ n₂ : ℕ) :
    HasEigenvalueDegeneracy φ α₁ α₂ m c d σ n₁ n₂ ↔
      ∃ D δ₀ : ℝ, 0 < D ∧ 0 < δ₀ ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
          (c < σ → ∀ s ∈ Ioo (σ - δ) σ, ∀ t : ℝ, 0 < t →
            D * t ^ homDegBeta α₁ α₂ m * |s - σ| ^ n₁ ≤
              min |eigenvalueK1 φ (anisoDil α₁ α₂ t (vec2 1 s))|
                |eigenvalueK2 φ (anisoDil α₁ α₂ t (vec2 1 s))|) ∧
          (σ < d → ∀ s ∈ Ioo σ (σ + δ), ∀ t : ℝ, 0 < t →
            D * t ^ homDegBeta α₁ α₂ m * |s - σ| ^ n₂ ≤
              min |eigenvalueK1 φ (anisoDil α₁ α₂ t (vec2 1 s))|
                |eigenvalueK2 φ (anisoDil α₁ α₂ t (vec2 1 s))|) :=
  Iff.rfl

/-- Lemma `\ref{eigen functions}` `(iii)` supplies positive integers $(n_1, n_2)$ satisfying
`HasEigenvalueDegeneracy` under hypotheses H1--H3. -/
theorem exists_hasEigenvalueDegeneracy {φ : R2 → R2} {α₁ α₂ m a b c d σ : ℝ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b)
    (hH3 : HasHypH3 φ α₁ α₂ a b c d σ) :
    ∃ n₁ n₂ : ℕ, 1 ≤ n₁ ∧ 1 ≤ n₂ ∧ HasEigenvalueDegeneracy φ α₁ α₂ m c d σ n₁ n₂ := by
  obtain ⟨hac, hcσ, hσd, hdb, _⟩ := (hasHypH3_iff φ α₁ α₂ a b c d σ).mp hH3
  obtain ⟨Λ₁, Λ₂, _, _, _, hΛ_eig, _, _, ⟨n₁, n₂, hn₁, hn₂, D, hD, δ₀, hδ₀, hbd⟩, _⟩ :=
    exists_analytic_eigenfunctions hH1 hH2 hH3
  let δ₀' : ℝ := min δ₀ (min ((σ - a) / 2) ((b - σ) / 2))
  have hδ₀' : 0 < δ₀' := lt_min hδ₀ (lt_min (by linarith) (by linarith))
  refine ⟨n₁, n₂, hn₁, hn₂, D, δ₀', hD, hδ₀', fun δ hδ hδ_le ↦ ?_⟩
  have hδ_le_δ₀ : δ ≤ δ₀ := hδ_le.trans (min_le_left _ _)
  have hδ_le_a : δ ≤ (σ - a) / 2 := hδ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_b : δ ≤ (b - σ) / 2 := hδ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmin_eq : ∀ s ∈ Ioo a b, ∀ t : ℝ, 0 < t →
      min |Λ₁ (anisoDil α₁ α₂ t (vec2 1 s))| |Λ₂ (anisoDil α₁ α₂ t (vec2 1 s))| =
        min |eigenvalueK1 φ (anisoDil α₁ α₂ t (vec2 1 s))|
          |eigenvalueK2 φ (anisoDil α₁ α₂ t (vec2 1 s))| := by
    intro s hs t ht
    rcases hΛ_eig _ (anisoDil_vec2_mem_sectorV hs ht) with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
    · rw [e1, e2, min_comm]
  refine ⟨fun hcσ_lt s hs t ht ↦ ?_, fun hσd_lt s hs t ht ↦ ?_⟩
  · have hs_ab : s ∈ Ioo a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [← hmin_eq s hs_ab t ht]
    exact (hbd δ hδ hδ_le_δ₀).1 hcσ_lt s hs t ht
  · have hs_ab : s ∈ Ioo a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [← hmin_eq s hs_ab t ht]
    exact (hbd δ hδ hδ_le_δ₀).2 hσd_lt s hs t ht

private theorem contDiffOn_sliceG {φ : R2 → R2} {α₁ α₂ a b : ℝ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) (ζ : R2) :
    ContDiffOn ℝ ω (sliceG φ ζ) (Ioo a b) := by
  have hφ := (hasHypH1_iff φ α₁ α₂ a b).mp hH1
  have hmap : MapsTo (fun s : ℝ ↦ vec2 1 s) (Ioo a b) (sectorV α₁ α₂ a b) := fun s hs ↦ by
    simpa [anisoDil_one] using anisoDil_vec2_mem_sectorV hs zero_lt_one
  have hline : ContDiff ℝ ω (fun s : ℝ ↦ vec2 1 s) := by
    have hpi : ContDiff ℝ ω (fun s : ℝ ↦ (![1, s] : Fin 2 → ℝ)) := by
      rw [contDiff_pi]
      intro j
      fin_cases j
      · exact contDiff_const
      · exact contDiff_id
    have hcomp : ContDiff ℝ ω (fun s : ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, s]) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp hpi
    convert hcomp using 1
    ext s j
    rw [vec2_def]
    rfl
  have hcomp := hφ.comp hline.contDiffOn hmap
  have h0 : ContDiffOn ℝ ω (fun s : ℝ ↦ φ (vec2 1 s) 0) (Ioo a b) :=
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hcomp
  have h1 : ContDiffOn ℝ ω (fun s : ℝ ↦ φ (vec2 1 s) 1) (Ioo a b) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hcomp
  have hG_eq : sliceG φ ζ = fun s : ℝ ↦ ζ 0 * φ (vec2 1 s) 0 + ζ 1 * φ (vec2 1 s) 1 := by
    ext s
    rw [sliceG_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial]
  rw [hG_eq]
  exact (contDiffOn_const.mul h0).add (contDiffOn_const.mul h1)

private theorem analyticOnNhd_sliceG {φ : R2 → R2} {α₁ α₂ a b : ℝ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) (ζ : R2) :
    AnalyticOnNhd ℝ (sliceG φ ζ) (Ioo a b) :=
  fun _ hs ↦ ((contDiffOn_sliceG hH1 ζ).contDiffAt (isOpen_Ioo.mem_nhds hs)).analyticAt

private theorem ae_sliceG_ne_zero {φ : R2 → R2} {α₁ α₂ m a b c d σ : ℝ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b)
    (hH3 : HasHypH3 φ α₁ α₂ a b c d σ) {ζ : R2} (hζ : ζ ∈ unitCircle2) :
    ∀ᵐ s ∂volume.restrict (Ioo c d), sliceG φ ζ s ≠ 0 := by
  obtain ⟨hα₁, _, _, _, _⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  obtain ⟨hac, hcσ, hσd, hdb, _⟩ := (hasHypH3_iff φ α₁ α₂ a b c d σ).mp hH3
  rcases eq_or_lt_of_le (le_trans hcσ hσd) with rfl | hcd
  · simp
  · have hG_an := analyticOnNhd_sliceG hH1 ζ
    have hnot_zero : ¬ EqOn (sliceG φ ζ) 0 (Ioo a b) := by
      intro hall0
      obtain ⟨Λ₁, Λ₂, _, _, _, hΛ_eig, _, _, _, hpart_iv⟩ :=
        exists_analytic_eigenfunctions hH1 hH2 hH3
      have hex_pt : ∃ s₁ ∈ Icc c d \ {σ}, True := by
        rcases lt_or_eq_of_le hcσ with hlt | rfl
        · exact ⟨c, ⟨⟨le_rfl, hcd.le⟩, hlt.ne⟩, trivial⟩
        · exact ⟨d, ⟨⟨hcd.le, le_rfl⟩, hcd.ne'⟩, trivial⟩
      obtain ⟨s₁, hs₁, _⟩ := hex_pt
      obtain ⟨D_tilde, hDt, hbd⟩ := hpart_iv {s₁} isCompact_singleton (singleton_subset_iff.mpr hs₁)
      have hH_ge := abs_sliceH_ge_compact hH1 hH2 hH3 hΛ_eig (singleton_subset_iff.mpr hs₁)
        hbd s₁ (mem_singleton s₁) ζ hζ
      have hs₁_ab : s₁ ∈ Ioo a b := ⟨lt_of_lt_of_le hac hs₁.1.1, lt_of_le_of_lt hs₁.1.2 hdb⟩
      have hG_ev : sliceG φ ζ =ᶠ[𝓝 s₁] 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds hs₁_ab] with u hu
        exact hall0 hu
      have hG0 : sliceG φ ζ s₁ = 0 := hall0 hs₁_ab
      have hG1 : deriv (sliceG φ ζ) s₁ = 0 := by
        rw [hG_ev.deriv_eq]; simp
      have hG2 : iteratedDeriv 2 (sliceG φ ζ) s₁ = 0 := by
        rw [hG_ev.iteratedDeriv_eq 2]; simp
      have hH0 : sliceH φ α₁ α₂ m ζ s₁ = 0 := by
        rw [sliceH_def, hG0, hG1, hG2]; ring
      rw [hH0, abs_zero] at hH_ge
      have hpos : 0 < α₁ ^ 2 * D_tilde := mul_pos (sq_pos_of_pos hα₁) hDt
      linarith
    have hfin : ({s ∈ Icc c d | sliceG φ ζ s = 0}).Finite := by
      by_contra hinf
      have hsub_comp : {s ∈ Icc c d | sliceG φ ζ s = 0} ⊆ Icc c d := fun _ h ↦ h.1
      obtain ⟨s₀, hs₀_Icc, hs₀_acc⟩ :=
        (IsCompact.isCountablyCompact (isCompact_Icc (a := c) (b := d))).exists_accPt_of_infinite
          hsub_comp hinf
      have hs₀_ab : s₀ ∈ Ioo a b :=
        ⟨lt_of_lt_of_le hac hs₀_Icc.1, lt_of_le_of_lt hs₀_Icc.2 hdb⟩
      have hfreq : ∃ᶠ s in 𝓝[≠] s₀, sliceG φ ζ s = 0 :=
        (accPt_iff_frequently_nhdsNE.mp hs₀_acc).mono fun _ h ↦ h.2
      have heq0 := hG_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_Ioo hs₀_ab hfreq
      exact hnot_zero heq0
    have hsub : {s ∈ Ioo c d | sliceG φ ζ s = 0} ⊆ {s ∈ Icc c d | sliceG φ ζ s = 0} :=
      fun _ hs ↦ ⟨Ioo_subset_Icc_self hs.1, hs.2⟩
    have hnull : volume {s ∈ Ioo c d | sliceG φ ζ s = 0} = 0 :=
      (hfin.subset hsub).measure_zero volume
    rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
    have hset : {s | ¬ (s ∈ Ioo c d → sliceG φ ζ s ≠ 0)} = {s ∈ Ioo c d | sliceG φ ζ s = 0} := by
      ext s; simp [and_assoc]
    rw [hset]
    exact hnull

private theorem contDiffOn_iteratedDeriv_of_isOpen {g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) :
    ∀ (k : ℕ), ContDiffOn ℝ ω g s → ContDiffOn ℝ ω (iteratedDeriv k g) s
  | 0, hg => by simpa using hg
  | k + 1, hg => by
      rw [iteratedDeriv_succ]
      exact (contDiffOn_iteratedDeriv_of_isOpen hs k hg).deriv_of_isOpen hs le_top

private theorem exists_component_rpow_bound {φ : R2 → R2} {α₁ α₂ m a b c d : ℝ}
    (hH1 : HasHypH1 φ α₁ α₂ a b)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hne : α₁ ≠ α₂) (hm : 3 * (α₁ + α₂) ≤ m)
    {θ₁ θ₂ C₀ : ℝ} (hθ₁_a : a < θ₁) (hθ₂_b : θ₂ < b)
    (hθ₁_c : c ≤ θ₁) (hθ₂_d : θ₂ ≤ d) (hC₀ : 0 < C₀)
    {α : ℝ} (hα0 : 0 ≤ α) (hαγ : α < 2 * (m / (α₁ + α₂)) - 3)
    (isLeftWeight : Bool) (j : Fin 5) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {ζ : R2} {u v : ℝ},
        θ₁ ≤ u → u ≤ v → v ≤ θ₂ →
        (∀ s ∈ Ioo u v,
          sublevelCond φ α₁ α₂ m ζ
            ((C₀ / 4) * (if isLeftWeight then (s - θ₁) ^ α else (θ₂ - s) ^ α)) j s) →
        IntegrableOn (fun s : ℝ ↦ |sliceG φ ζ s| ^ (-(α₁ + α₂) / m)) (Ioo u v) ∧
          ∫ s in Ioo u v, |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) ≤ M := by
  let γ : ℝ := m / (α₁ + α₂)
  have hs₀ : 0 < α₁ + α₂ := add_pos hα₁ hα₂
  have hm_pos : 0 < m := by linarith
  have hγ_ge3 : 3 ≤ γ := (le_div_iff₀ hs₀).mpr (by linarith)
  have hγ : 1 < γ := by linarith
  have hαγ2 : α < 2 * γ - 2 := by dsimp [γ]; linarith
  have hexp_eq : -(α₁ + α₂) / m = -(1 / γ) := by
    dsimp [γ]
    field_simp [hs₀.ne', hm_pos.ne']
  have hm_sub_α₁ : 0 < m * (m - α₁) := mul_pos hm_pos (by linarith)
  have hm_sub_α₂ : 0 < (m - α₂) ^ 2 := sq_pos_of_pos (by linarith)
  let Ms : ℝ := max 1 (max |c| |d|)
  have hMs : 0 < Ms := zero_lt_one.trans_le (le_max_left 1 _)
  have hα_coeff : 0 < |α₂ * (α₁ - α₂)| * Ms :=
    mul_pos (abs_pos.mpr (mul_ne_zero hα₂.ne' (sub_ne_zero.mpr hne))) hMs
  let A₁ : ℝ := (C₀ / 4) / (m * (m - α₁))
  let A₂ : ℝ := (C₀ / 4) / (m - α₂) ^ 2
  let A₃ : ℝ := (C₀ / 4) / (|α₂ * (α₁ - α₂)| * Ms)
  have hA₁ : 0 < A₁ := div_pos (by linarith) hm_sub_α₁
  have hA₂ : 0 < A₂ := div_pos (by linarith) hm_sub_α₂
  have hA₃ : 0 < A₃ := div_pos (by linarith) hα_coeff
  obtain ⟨C₁, hC₁, hb₁⟩ := integral_rpow_neg_inv_le_of_deriv_sq_ge (θ₁ := θ₁) (θ₂ := θ₂)
    hA₂ hα0 hγ hαγ2
  obtain ⟨C₂, hC₂, hb₂⟩ := integral_rpow_neg_inv_le_of_deriv_mul_second_ge (θ₁ := θ₁) (θ₂ := θ₂)
    hA₃ hα0 hγ hαγ
  obtain ⟨C₃, hC₃, hb₃⟩ := integral_rpow_neg_inv_le_of_mul_second_ge (θ₁ := θ₁) (θ₂ := θ₂)
    hA₁ hα0 hγ hαγ2
  obtain ⟨C₄, hC₄, hb₄⟩ := integral_rpow_neg_inv_le_of_mul_second_le (θ₁ := θ₁) (θ₂ := θ₂)
    hA₁ hα0 hγ hαγ2
  let M : ℝ := max (max C₁ C₂) (max C₃ C₄)
  have hM : 0 < M := lt_of_lt_of_le hC₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨M, hM, fun {ζ u v} hu huv hv hcond ↦ ?_⟩
  simp_rw [hexp_eq]
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp only [Ioo_self, integrableOn_empty, setIntegral_empty, true_and]
    exact hM.le
  · have hG_cd := contDiffOn_sliceG hH1 ζ
    have huv_ab : Icc u v ⊆ Ioo a b :=
      Icc_subset_Ioo (lt_of_lt_of_le hθ₁_a hu) (lt_of_le_of_lt hv hθ₂_b)
    let f : ℝ → ℝ := sliceG φ ζ
    let f' : ℝ → ℝ := deriv f
    let f'' : ℝ → ℝ := iteratedDeriv 2 f
    have hf_cont : ContinuousOn f (Icc u v) := hG_cd.continuousOn.mono huv_ab
    have hf'_cd : ContDiffOn ℝ ω f' (Ioo a b) := hG_cd.deriv_of_isOpen isOpen_Ioo le_top
    have hf''_cd : ContDiffOn ℝ ω f'' (Ioo a b) :=
      contDiffOn_iteratedDeriv_of_isOpen isOpen_Ioo 2 hG_cd
    have hf'_cont : ContinuousOn f' (Icc u v) := hf'_cd.continuousOn.mono huv_ab
    have hf''_cont : ContinuousOn f'' (Icc u v) := hf''_cd.continuousOn.mono huv_ab
    have hf_deriv : ∀ s ∈ Ioo u v, HasDerivAt f (f' s) s := by
      intro s hs
      have h1 : ContDiffAt ℝ 1 f s :=
        (hG_cd.contDiffAt (isOpen_Ioo.mem_nhds (huv_ab (Ioo_subset_Icc_self hs)))).of_le le_top
      exact (h1.differentiableAt (by simp)).hasDerivAt
    have hf'_deriv : ∀ s ∈ Ioo u v, HasDerivAt f' (f'' s) s := by
      intro s hs
      have h1 : ContDiffAt ℝ 1 f' s :=
        (hf'_cd.contDiffAt (isOpen_Ioo.mem_nhds (huv_ab (Ioo_subset_Icc_self hs)))).of_le le_top
      have hd := (h1.differentiableAt (by simp)).hasDerivAt
      dsimp [f'', f']
      rwa [iteratedDeriv_succ', iteratedDeriv_one]
    have hw_cont : ContinuousOn
        (fun s : ℝ ↦ (C₀ / 4) * (if isLeftWeight then (s - θ₁) ^ α else (θ₂ - s) ^ α))
        (Icc u v) := by
      cases isLeftWeight
      · refine continuousOn_const.mul ((continuous_const.sub continuous_id).continuousOn.rpow_const
          fun s hs ↦ Or.inr (by linarith [hs.2, hv]))
      · refine continuousOn_const.mul ((continuous_id.sub continuous_const).continuousOn.rpow_const
          fun s hs ↦ Or.inr (by linarith [hs.1, hu]))
    have hclos : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc u v) →
        (∀ s ∈ Ioo u v,
          (C₀ / 4) * (if isLeftWeight then (s - θ₁) ^ α else (θ₂ - s) ^ α) ≤ g s) →
        ∀ s ∈ Icc u v,
          (C₀ / 4) * (if isLeftWeight then (s - θ₁) ^ α else (θ₂ - s) ^ α) ≤ g s := by
      intro g hg_cont hIoo s hs
      have hnhds : Filter.NeBot (𝓝[Ioo u v] s) :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hlt.ne])
      refine le_of_tendsto_of_tendsto ((hw_cont s hs).mono Ioo_subset_Icc_self).tendsto
        ((hg_cont s hs).mono Ioo_subset_Icc_self).tendsto ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hIoo y hy
    have hwrap : ∀ {C : ℝ}, C ≤ M →
        (IntervalIntegrable (fun s : ℝ ↦ |f s| ^ (-(1 / γ))) volume u v ∧
          ∫ s in u..v, |f s| ^ (-(1 / γ)) ≤ C) →
        IntegrableOn (fun s : ℝ ↦ |f s| ^ (-(1 / γ))) (Ioo u v) ∧
          ∫ s in Ioo u v, |f s| ^ (-(1 / γ)) ≤ M := by
      intro C hCM ⟨hint_iv, hle_iv⟩
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le huv] at hint_iv
      rw [intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo] at hle_iv
      exact ⟨hint_iv, hle_iv.trans hCM⟩
    fin_cases j
    · have hF1_eq : sliceF1 φ α₁ m ζ = fun s ↦ (m * (m - α₁)) * f s * f'' s :=
        funext fun s ↦ sliceF1_def φ α₁ m ζ s
      have hF1_cd : ContinuousOn (sliceF1 φ α₁ m ζ) (Icc u v) := by
        rw [hF1_eq]
        exact (continuousOn_const.mul hf_cont).mul hf''_cont
      have hF1_ge : ∀ s ∈ Icc u v,
          (C₀ / 4) * (if isLeftWeight then (s - θ₁) ^ α else (θ₂ - s) ^ α) ≤
            sliceF1 φ α₁ m ζ s :=
        hclos hF1_cd fun s hs ↦ by
          have hc := hcond s hs
          rw [sublevelCond_def] at hc
          exact hc.le
      refine hwrap (le_trans (le_max_left _ _) (le_max_right _ _))
        (hb₃ hu huv hv hf_cont hf_deriv hf'_cont hf'_deriv hf''_cont ?_)
      cases isLeftWeight
      · right
        intro s hs
        have h1 := hF1_ge s hs
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        rw [sliceF1_def, mul_assoc (m * (m - α₁))] at h1
        dsimp [A₁]
        rw [div_mul_eq_mul_div, div_le_iff₀ hm_sub_α₁]
        linarith
      · left
        intro s hs
        have h1 := hF1_ge s hs
        simp only [↓reduceIte] at h1
        rw [sliceF1_def, mul_assoc (m * (m - α₁))] at h1
        dsimp [A₁]
        rw [div_mul_eq_mul_div, div_le_iff₀ hm_sub_α₁]
        linarith
    · have hF1_eq : (fun s ↦ -sliceF1 φ α₁ m ζ s) =
          fun s ↦ -((m * (m - α₁)) * f s * f'' s) :=
        funext fun s ↦ congrArg Neg.neg (sliceF1_def φ α₁ m ζ s)
      have hF1_cd : ContinuousOn (fun s ↦ -sliceF1 φ α₁ m ζ s) (Icc u v) := by
        rw [hF1_eq]
        exact ((continuousOn_const.mul hf_cont).mul hf''_cont).neg
      have hF1_le : ∀ s ∈ Icc u v,
          (C₀ / 4) * (if isLeftWeight then (s - θ₁) ^ α else (θ₂ - s) ^ α) ≤
            -sliceF1 φ α₁ m ζ s :=
        hclos hF1_cd fun s hs ↦ by
          have hc := hcond s hs
          rw [sublevelCond_def] at hc
          dsimp only at hc
          linarith
      refine hwrap (le_trans (le_max_right _ _) (le_max_right _ _))
        (hb₄ hu huv hv hf_cont hf_deriv hf'_cont hf'_deriv hf''_cont ?_)
      cases isLeftWeight
      · right
        intro s hs
        have h1 := hF1_le s hs
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        rw [sliceF1_def, mul_assoc (m * (m - α₁))] at h1
        dsimp [A₁]
        rw [neg_mul, div_mul_eq_mul_div, ← neg_div, le_div_iff₀ hm_sub_α₁]
        linarith
      · left
        intro s hs
        have h1 := hF1_le s hs
        simp only [↓reduceIte] at h1
        rw [sliceF1_def, mul_assoc (m * (m - α₁))] at h1
        dsimp [A₁]
        rw [neg_mul, div_mul_eq_mul_div, ← neg_div, le_div_iff₀ hm_sub_α₁]
        linarith
    · have hF2_eq : sliceF2 φ α₂ m ζ = fun s ↦ (m - α₂) ^ 2 * (f' s) ^ 2 :=
        funext fun s ↦ sliceF2_def φ α₂ m ζ s
      have hF2_cd : ContinuousOn (sliceF2 φ α₂ m ζ) (Icc u v) := by
        rw [hF2_eq]
        exact continuousOn_const.mul (hf'_cont.pow 2)
      have hF2_ge : ∀ s ∈ Icc u v,
          (C₀ / 4) * (if isLeftWeight then (s - θ₁) ^ α else (θ₂ - s) ^ α) ≤
            sliceF2 φ α₂ m ζ s :=
        hclos hF2_cd fun s hs ↦ by
          have hc := hcond s hs
          rw [sublevelCond_def] at hc
          exact hc.le
      refine hwrap (le_trans (le_max_left _ _) (le_max_left _ _))
        (hb₁ hu huv hv hf_cont hf_deriv hf'_cont ?_)
      cases isLeftWeight
      · right
        intro s hs
        have h1 := hF2_ge s hs
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        rw [sliceF2_def] at h1
        dsimp [A₂]
        rw [div_mul_eq_mul_div, div_le_iff₀ hm_sub_α₂]
        linarith
      · left
        intro s hs
        have h1 := hF2_ge s hs
        simp only [↓reduceIte] at h1
        rw [sliceF2_def] at h1
        dsimp [A₂]
        rw [div_mul_eq_mul_div, div_le_iff₀ hm_sub_α₂]
        linarith
    · have hF3_eq : sliceF3 φ α₁ α₂ ζ = fun s ↦ α₂ * (α₁ - α₂) * s * f' s * f'' s :=
        funext fun s ↦ sliceF3_def φ α₁ α₂ ζ s
      have hF3_cd : ContinuousOn (sliceF3 φ α₁ α₂ ζ) (Icc u v) := by
        rw [hF3_eq]
        exact (((continuousOn_const.mul continuousOn_id).mul hf'_cont).mul hf''_cont)
      have hF3_ge : ∀ s ∈ Icc u v,
          (C₀ / 4) * (if isLeftWeight then (s - θ₁) ^ α else (θ₂ - s) ^ α) ≤
            sliceF3 φ α₁ α₂ ζ s :=
        hclos hF3_cd fun s hs ↦ by
          have hc := hcond s hs
          rw [sublevelCond_def] at hc
          exact hc.le
      refine hwrap (le_trans (le_max_right _ _) (le_max_left _ _))
        (hb₂ hu huv hv hf_cont hf_deriv hf'_cont hf'_deriv hf''_cont ?_)
      have hprod_ge : ∀ s ∈ Icc u v,
          (C₀ / 4) * (if isLeftWeight then (s - θ₁) ^ α else (θ₂ - s) ^ α) ≤
            (|α₂ * (α₁ - α₂)| * Ms) * |f' s * f'' s| := by
        intro s hs
        have hs_cd : s ∈ Icc c d := ⟨le_trans hθ₁_c (le_trans hu hs.1),
          le_trans hs.2 (le_trans hv hθ₂_d)⟩
        have hs_abs : |s| ≤ Ms :=
          le_trans (abs_le.mpr ⟨by linarith [hs_cd.1, neg_abs_le c, le_max_left |c| |d|],
            by linarith [hs_cd.2, le_abs_self d, le_max_right |c| |d|]⟩) (le_max_right 1 _)
        have h1 := hF3_ge s hs
        have hle_abs : sliceF3 φ α₁ α₂ ζ s ≤ (|α₂ * (α₁ - α₂)| * Ms) * |f' s * f'' s| := by
          rw [sliceF3_def]
          calc
            α₂ * (α₁ - α₂) * s * f' s * f'' s
              ≤ |α₂ * (α₁ - α₂) * s * f' s * f'' s| := le_abs_self _
            _ = |α₂ * (α₁ - α₂)| * |s| * |f' s * f'' s| := by
                rw [mul_assoc (α₂ * (α₁ - α₂) * s), abs_mul, abs_mul]
            _ ≤ (|α₂ * (α₁ - α₂)| * Ms) * |f' s * f'' s| := by gcongr
        linarith
      cases isLeftWeight
      · right
        intro s hs
        have h1 := hprod_ge s hs
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        dsimp [A₃]
        rw [div_mul_eq_mul_div, div_le_iff₀ hα_coeff]
        linarith
      · left
        intro s hs
        have h1 := hprod_ge s hs
        simp only [↓reduceIte] at h1
        dsimp [A₃]
        rw [div_mul_eq_mul_div, div_le_iff₀ hα_coeff]
        linarith
    · have hF3_eq : (fun s ↦ -sliceF3 φ α₁ α₂ ζ s) =
          fun s ↦ -(α₂ * (α₁ - α₂) * s * f' s * f'' s) :=
        funext fun s ↦ congrArg Neg.neg (sliceF3_def φ α₁ α₂ ζ s)
      have hF3_cd : ContinuousOn (fun s ↦ -sliceF3 φ α₁ α₂ ζ s) (Icc u v) := by
        rw [hF3_eq]
        exact (((continuousOn_const.mul continuousOn_id).mul hf'_cont).mul hf''_cont).neg
      have hF3_le : ∀ s ∈ Icc u v,
          (C₀ / 4) * (if isLeftWeight then (s - θ₁) ^ α else (θ₂ - s) ^ α) ≤
            -sliceF3 φ α₁ α₂ ζ s :=
        hclos hF3_cd fun s hs ↦ by
          have hc := hcond s hs
          rw [sublevelCond_def] at hc
          dsimp only at hc
          linarith
      refine hwrap (le_trans (le_max_right _ _) (le_max_left _ _))
        (hb₂ hu huv hv hf_cont hf_deriv hf'_cont hf'_deriv hf''_cont ?_)
      have hprod_ge : ∀ s ∈ Icc u v,
          (C₀ / 4) * (if isLeftWeight then (s - θ₁) ^ α else (θ₂ - s) ^ α) ≤
            (|α₂ * (α₁ - α₂)| * Ms) * |f' s * f'' s| := by
        intro s hs
        have hs_cd : s ∈ Icc c d := ⟨le_trans hθ₁_c (le_trans hu hs.1),
          le_trans hs.2 (le_trans hv hθ₂_d)⟩
        have hs_abs : |s| ≤ Ms :=
          le_trans (abs_le.mpr ⟨by linarith [hs_cd.1, neg_abs_le c, le_max_left |c| |d|],
            by linarith [hs_cd.2, le_abs_self d, le_max_right |c| |d|]⟩) (le_max_right 1 _)
        have h1 := hF3_le s hs
        have hle_abs : -sliceF3 φ α₁ α₂ ζ s ≤ (|α₂ * (α₁ - α₂)| * Ms) * |f' s * f'' s| := by
          rw [sliceF3_def]
          calc
            -(α₂ * (α₁ - α₂) * s * f' s * f'' s)
              ≤ |α₂ * (α₁ - α₂) * s * f' s * f'' s| := neg_le_abs _
            _ = |α₂ * (α₁ - α₂)| * |s| * |f' s * f'' s| := by
                rw [mul_assoc (α₂ * (α₁ - α₂) * s), abs_mul, abs_mul]
            _ ≤ (|α₂ * (α₁ - α₂)| * Ms) * |f' s * f'' s| := by gcongr
        linarith
      cases isLeftWeight
      · right
        intro s hs
        have h1 := hprod_ge s hs
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        dsimp [A₃]
        rw [div_mul_eq_mul_div, div_le_iff₀ hα_coeff]
        linarith
      · left
        intro s hs
        have h1 := hprod_ge s hs
        simp only [↓reduceIte] at h1
        dsimp [A₃]
        rw [div_mul_eq_mul_div, div_le_iff₀ hα_coeff]
        linarith

private theorem setIntegral_finset_biUnion_le {ι : Type*} (T : Finset ι) {S : ι → Set ℝ}
    (hS_meas : ∀ i ∈ T, MeasurableSet (S i)) {g : ℝ → ℝ} (hg_nn : ∀ s, 0 ≤ g s)
    (hg_int : ∀ i ∈ T, IntegrableOn g (S i)) :
    ∫ s in ⋃ i ∈ T, S i, g s ≤ ∑ i ∈ T, ∫ s in S i, g s := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hiT ih =>
      simp only [Finset.mem_insert, forall_eq_or_imp] at hS_meas hg_int
      rw [Finset.set_biUnion_insert, Finset.sum_insert hiT]
      have hint_T : IntegrableOn g (⋃ j ∈ T, S j) :=
        integrableOn_finset_iUnion.mpr hg_int.2
      have hmeas_T : MeasurableSet (⋃ j ∈ T, S j) := Finset.measurableSet_biUnion T hS_meas.2
      have hunion_eq : S i ∪ ⋃ j ∈ T, S j = S i ∪ ((⋃ j ∈ T, S j) \ S i) :=
        (@union_sdiff_self _ (S i) (⋃ j ∈ T, S j)).symm
      rw [hunion_eq, setIntegral_union disjoint_sdiff_self_right (hmeas_T.diff hS_meas.1)
        hg_int.1 (hint_T.mono_set sdiff_subset)]
      have hdiff_le : ∫ s in (⋃ j ∈ T, S j) \ S i, g s ≤ ∫ s in ⋃ j ∈ T, S j, g s :=
        setIntegral_mono_set hint_T (Eventually.of_forall hg_nn) sdiff_subset.eventuallySubset
      linarith [ih hS_meas.2 hg_int.2]

private theorem integrableOn_rpow_iUnion_fin {g : ℝ → ℝ} (hg_nn : ∀ s, 0 ≤ g s)
    {k : ℕ} {S : Fin k → Set ℝ} (hS_meas : ∀ i, MeasurableSet (S i))
    {M : ℝ} (_hM : 0 ≤ M)
    (hpiece : ∀ i, IntegrableOn g (S i) ∧ ∫ s in S i, g s ≤ M) :
    IntegrableOn g (⋃ i, S i) ∧ ∫ s in ⋃ i, S i, g s ≤ (k : ℝ) * M := by
  refine ⟨integrableOn_finite_iUnion.mpr fun i ↦ (hpiece i).1, ?_⟩
  have hle := setIntegral_finset_biUnion_le Finset.univ (fun i _ ↦ hS_meas i) hg_nn
    fun i _ ↦ (hpiece i).1
  simp only [Finset.mem_univ, iUnion_true] at hle
  calc
    ∫ s in ⋃ i, S i, g s ≤ ∑ i : Fin k, ∫ s in S i, g s := hle
    _ ≤ ∑ _ : Fin k, M := Finset.sum_le_sum fun i _ ↦ (hpiece i).2
    _ = (k : ℝ) * M := by simp

private theorem exists_uniform_sliceG_rpow_bound {φ : R2 → R2} {α₁ α₂ m a b c d σ : ℝ}
    {n₁ n₂ : ℕ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b)
    (hH3 : HasHypH3 φ α₁ α₂ a b c d σ)
    (hdeg : HasEigenvalueDegeneracy φ α₁ α₂ m c d σ n₁ n₂)
    (hH4 : HasHypH4 α₁ α₂ m n₁ n₂) :
    ∃ B : ℝ, 0 < B ∧ ∀ ζ ∈ unitCircle2,
      IntegrableOn (fun s : ℝ ↦ |sliceG φ ζ s| ^ (-(α₁ + α₂) / m)) (Ioo c d) ∧
        ∫ s in Ioo c d, |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) ≤ B := by
  classical
  obtain ⟨hα₁, hα₂, hne, hm, _⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  obtain ⟨hac, hcσ, hσd, hdb, _⟩ := (hasHypH3_iff φ α₁ α₂ a b c d σ).mp hH3
  obtain ⟨hn₁_pos, hn₂_pos, hn_max⟩ := (hasHypH4_iff α₁ α₂ m n₁ n₂).mp hH4
  rw [mul_div_assoc] at hn_max
  obtain ⟨D, δ₀, hD, hδ₀, hdeg_bd⟩ :=
    (hasEigenvalueDegeneracy_iff φ α₁ α₂ m c d σ n₁ n₂).mp hdeg
  have hgnn : ∀ (ζ : R2) (s : ℝ), 0 ≤ |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) := fun _ _ ↦
    Real.rpow_nonneg (abs_nonneg _) _
  have hn₁_lt : (n₁ : ℝ) < 2 * (m / (α₁ + α₂)) - 3 :=
    lt_of_le_of_lt (Nat.cast_le.mpr (le_max_left n₁ n₂)) hn_max
  have hn₂_lt : (n₂ : ℝ) < 2 * (m / (α₁ + α₂)) - 3 :=
    lt_of_le_of_lt (Nat.cast_le.mpr (le_max_right n₁ n₂)) hn_max
  have h0_lt : (0 : ℝ) < 2 * (m / (α₁ + α₂)) - 3 := by
    have : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁_pos
    linarith
  rcases eq_or_lt_of_le (le_trans hcσ hσd) with rfl | hcd
  · exact ⟨1, zero_lt_one, fun _ _ ↦ by simp⟩
  · obtain ⟨Λ₁, Λ₂, _, _, _, hΛ_eig, _, _, _, hpart_iv⟩ :=
      exists_analytic_eigenfunctions hH1 hH2 hH3
    have hΛ_eq_eig : ∀ x ∈ sectorV α₁ α₂ a b,
        min |Λ₁ x| |Λ₂ x| = min |eigenvalueK1 φ x| |eigenvalueK2 φ x| := by
      intro x hx
      rcases hΛ_eig x hx with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]
      · rw [e1, e2, min_comm]
    let D₁ : ℝ := α₁ ^ 2 * D
    have hD₁ : 0 < D₁ := mul_pos (sq_pos_of_pos hα₁) hD
    have hleft_ex : ∃ ε_L B_L : ℝ, 0 < ε_L ∧ 0 < B_L ∧
        (c < σ → ε_L ≤ σ - c ∧ ∀ ζ ∈ unitCircle2,
          IntegrableOn (fun s : ℝ ↦ |sliceG φ ζ s| ^ (-(α₁ + α₂) / m)) (Ioo (σ - ε_L) σ) ∧
            ∫ s in Ioo (σ - ε_L) σ, |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) ≤ B_L) := by
      by_cases hcσ_lt : c < σ
      · let δ₁ : ℝ := min δ₀ (σ - c)
        have hδ₁ : 0 < δ₁ := lt_min hδ₀ (sub_pos.mpr hcσ_lt)
        have hbound_L : ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
            ∀ s ∈ Ioo (σ - δ) σ, ∀ t : ℝ, 0 < t →
              D * t ^ homDegBeta α₁ α₂ m * |s - σ| ^ n₁ ≤
                min |Λ₁ (anisoDil α₁ α₂ t (vec2 1 s))|
                  |Λ₂ (anisoDil α₁ α₂ t (vec2 1 s))| := by
          intro δ hδ hδle s hs t ht
          have hδ_le_δ₀ : δ ≤ δ₀ := le_trans hδle (min_le_left _ _)
          have hδ_le_sc : δ ≤ σ - c := le_trans hδle (min_le_right _ _)
          have hs_ab : s ∈ Ioo a b :=
            ⟨by linarith [hs.1, hac], by linarith [hs.2, hσd, hdb]⟩
          rw [hΛ_eq_eig _ (anisoDil_vec2_mem_sectorV hs_ab ht)]
          exact (hdeg_bd δ hδ hδ_le_δ₀).1 hcσ_lt s hs t ht
        have hH_left := abs_sliceH_ge_left hH1 hH2 hH3 hcσ_lt hΛ_eig
          hbound_L hδ₁ (le_min le_rfl (min_le_right δ₀ (σ - c)))
        have hloc_left : ∀ η : R2, ∃ δ_η M_η : ℝ, 0 < δ_η ∧ δ_η ≤ δ₁ ∧ 0 < M_η ∧
            ∃ W_η : Set R2, IsOpen W_η ∧ (η ∈ unitCircle2 → η ∈ W_η ∧
              ∀ ζ ∈ W_η, ζ ∈ unitCircle2 →
                IntegrableOn (fun s : ℝ ↦ |sliceG φ ζ s| ^ (-(α₁ + α₂) / m)) (Ioo (σ - δ_η) σ) ∧
                  ∫ s in Ioo (σ - δ_η) σ, |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) ≤ M_η) := by
          intro η
          by_cases hη : η ∈ unitCircle2
          · obtain ⟨δ_η, C_η, hδ_η, hδ_le, hC_pos, hC_le, W_η, hW_open, hηW, hcomp⟩ :=
              exists_local_sublevelI_components hH1 hH3 hcσ_lt hn₁_pos hD₁ hδ₁
                (min_le_right δ₀ (σ - c)) hH_left hη
            have hδ_le_sc : δ_η ≤ σ - c := hδ_le.trans (min_le_right _ _)
            have hM_j : ∀ j : Fin 5, ∃ M_j : ℝ, 0 < M_j ∧
                ∀ {ζ : R2} {u v : ℝ},
                  σ - δ_η ≤ u → u ≤ v → v ≤ σ →
                  (∀ s ∈ Ioo u v,
                    sublevelCond φ α₁ α₂ m ζ ((C_η / 4) * (σ - s) ^ (n₁ : ℝ)) j s) →
                  IntegrableOn (fun s : ℝ ↦ |sliceG φ ζ s| ^ (-(α₁ + α₂) / m)) (Ioo u v) ∧
                    ∫ s in Ioo u v, |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) ≤ M_j := by
              intro j
              exact exists_component_rpow_bound hH1 hα₁ hα₂ hne hm (c := c) (d := d)
                (θ₁ := σ - δ_η) (θ₂ := σ) (C₀ := C_η)
                (by linarith) (by linarith) (by linarith) hσd hC_pos
                (Nat.cast_nonneg n₁) hn₁_lt false j
            choose M_j hM_j_pos hM_j_bd using hM_j
            let M_sup : ℝ := (Finset.univ : Finset (Fin 5)).sup' Finset.univ_nonempty M_j
            have hM_sup_pos : 0 < M_sup :=
              lt_of_lt_of_le (hM_j_pos 0) (Finset.le_sup' M_j (Finset.mem_univ 0))
            have hM_j_le : ∀ j : Fin 5, M_j j ≤ M_sup := fun j ↦
              Finset.le_sup' M_j (Finset.mem_univ j)
            refine ⟨δ_η, 5 * ((n₁ : ℝ) * M_sup), hδ_η, hδ_le, by positivity,
              W_η, hW_open, fun _ ↦ ⟨hηW, fun ζ hζW hζ ↦ ?_⟩⟩
            have hj_bd : ∀ j : Fin 5,
                IntegrableOn (fun s : ℝ ↦ |sliceG φ ζ s| ^ (-(α₁ + α₂) / m))
                  (sublevelI φ α₁ α₂ m σ n₁ δ_η ζ C_η j) ∧
                ∫ s in sublevelI φ α₁ α₂ m σ n₁ δ_η ζ C_η j,
                  |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) ≤ (n₁ : ℝ) * M_sup := by
              intro j
              obtain ⟨k, u, v, hk, huv_bd, _, hset_eq⟩ := hcomp ζ hζW j
              rw [hset_eq]
              obtain ⟨hint_u, hle_u⟩ := integrableOn_rpow_iUnion_fin (hgnn ζ)
                (fun _ ↦ measurableSet_Ioo) hM_sup_pos.le fun l ↦ by
                  have hcond_l : ∀ s ∈ Ioo (u l) (v l),
                      sublevelCond φ α₁ α₂ m ζ ((C_η / 4) * (σ - s) ^ (n₁ : ℝ)) j s := by
                    intro s hs
                    have hs_mem : s ∈ sublevelI φ α₁ α₂ m σ n₁ δ_η ζ C_η j := by
                      rw [hset_eq]
                      exact mem_iUnion.mpr ⟨l, hs⟩
                    rw [sublevelI_def] at hs_mem
                    have hc := hs_mem.2
                    rw [abs_of_neg (sub_neg.mpr hs_mem.1.2), neg_sub] at hc
                    simpa only [Real.rpow_natCast] using hc
                  obtain ⟨hi, hl⟩ := hM_j_bd j (huv_bd l).1 (huv_bd l).2.1.le (huv_bd l).2.2
                    hcond_l
                  exact ⟨hi, hl.trans (hM_j_le j)⟩
              refine ⟨hint_u, hle_u.trans ?_⟩
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hM_sup_pos.le
            have hcov_sub :
                Ioo (σ - δ_η) σ ⊆ ⋃ j : Fin 5, sublevelI φ α₁ α₂ m σ n₁ δ_η ζ C_η j :=
              Ioo_subset_iUnion_sublevelI hC_pos fun s hs ↦
                le_trans (mul_le_mul_of_nonneg_right hC_le (pow_nonneg (abs_nonneg _) n₁))
                  (hH_left s ⟨by linarith [hs.1], hs.2⟩ ζ hζ)
            have hS_meas : ∀ j : Fin 5, MeasurableSet (sublevelI φ α₁ α₂ m σ n₁ δ_η ζ C_η j) :=
              fun j ↦ by
                obtain ⟨_, _, _, _, _, _, heq⟩ := hcomp ζ hζW j
                rw [heq]
                exact MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo
            obtain ⟨hint_all, hle_all⟩ := integrableOn_rpow_iUnion_fin (hgnn ζ) hS_meas
              (mul_nonneg (Nat.cast_nonneg _) hM_sup_pos.le) hj_bd
            refine ⟨hint_all.mono_set hcov_sub, ?_⟩
            refine (setIntegral_mono_set hint_all (Eventually.of_forall (hgnn ζ))
              hcov_sub.eventuallySubset).trans ?_
            simpa using hle_all
          · exact ⟨δ₁, 1, hδ₁, le_rfl, zero_lt_one, ∅, isOpen_empty, fun h ↦ absurd h hη⟩
        choose δ_of M_of hδ_of_pos hδ_of_le hM_of_pos W_of hW_open hW_spec using hloc_left
        have hcover : unitCircle2 ⊆ ⋃ η : unitCircle2, W_of η := fun η hη ↦
          mem_iUnion.mpr ⟨⟨η, hη⟩, (hW_spec η hη).1⟩
        obtain ⟨S_L, hSL_cov⟩ := isCompact_unitCircle2.elim_finite_subcover
          (fun η : unitCircle2 ↦ W_of η) (fun η ↦ hW_open η) hcover
        have hSL_ne : S_L.Nonempty := by
          rcases nonempty_unitCircle2 with ⟨ζ₀, hζ₀⟩
          have hz := hSL_cov hζ₀
          simp only [mem_iUnion, exists_prop] at hz
          rcases hz with ⟨η, hηS, _⟩
          exact ⟨η, hηS⟩
        let ε_L : ℝ := S_L.inf' hSL_ne (fun η ↦ δ_of η)
        let B_L : ℝ := S_L.sup' hSL_ne (fun η ↦ M_of η)
        have hε_L_pos : 0 < ε_L := (Finset.lt_inf'_iff hSL_ne).mpr fun η _ ↦ hδ_of_pos η
        have hB_L_pos : 0 < B_L :=
          lt_of_lt_of_le (hM_of_pos _)
            (Finset.le_sup' (fun η : unitCircle2 ↦ M_of η) hSL_ne.choose_spec)
        have hε_L_le_δ₁ : ε_L ≤ δ₁ :=
          le_trans (Finset.inf'_le (fun η : unitCircle2 ↦ δ_of η) hSL_ne.choose_spec)
            (hδ_of_le _)
        refine ⟨ε_L, B_L, hε_L_pos, hB_L_pos, fun _ ↦
          ⟨le_trans hε_L_le_δ₁ (min_le_right δ₀ (σ - c)), fun ζ hζ ↦ ?_⟩⟩
        have hz := hSL_cov hζ
        simp only [mem_iUnion, exists_prop] at hz
        rcases hz with ⟨η, hηS, hζW⟩
        have hε_le_η : ε_L ≤ δ_of η := Finset.inf'_le (fun η : unitCircle2 ↦ δ_of η) hηS
        have hM_le_B : M_of η ≤ B_L := Finset.le_sup' (fun η : unitCircle2 ↦ M_of η) hηS
        have hsub_iv : Ioo (σ - ε_L) σ ⊆ Ioo (σ - δ_of η) σ := fun s hs ↦
          ⟨by linarith [hs.1], hs.2⟩
        obtain ⟨hint_η, hle_η⟩ := (hW_spec η η.2).2 ζ hζW hζ
        refine ⟨hint_η.mono_set hsub_iv, ?_⟩
        exact (setIntegral_mono_set hint_η (Eventually.of_forall (hgnn ζ))
          hsub_iv.eventuallySubset).trans (hle_η.trans hM_le_B)
      · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun hlt ↦ absurd hlt hcσ_lt⟩
    have hright_ex : ∃ ε_R B_R : ℝ, 0 < ε_R ∧ 0 < B_R ∧
        (σ < d → ε_R ≤ d - σ ∧ ∀ ζ ∈ unitCircle2,
          IntegrableOn (fun s : ℝ ↦ |sliceG φ ζ s| ^ (-(α₁ + α₂) / m)) (Ioo σ (σ + ε_R)) ∧
            ∫ s in Ioo σ (σ + ε_R), |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) ≤ B_R) := by
      by_cases hσd_lt : σ < d
      · let δ₂ : ℝ := min δ₀ (d - σ)
        have hδ₂ : 0 < δ₂ := lt_min hδ₀ (sub_pos.mpr hσd_lt)
        have hbound_R : ∀ δ : ℝ, 0 < δ → δ ≤ δ₂ →
            ∀ s ∈ Ioo σ (σ + δ), ∀ t : ℝ, 0 < t →
              D * t ^ homDegBeta α₁ α₂ m * |s - σ| ^ n₂ ≤
                min |Λ₁ (anisoDil α₁ α₂ t (vec2 1 s))|
                  |Λ₂ (anisoDil α₁ α₂ t (vec2 1 s))| := by
          intro δ hδ hδle s hs t ht
          have hδ_le_δ₀ : δ ≤ δ₀ := le_trans hδle (min_le_left _ _)
          have hδ_le_ds : δ ≤ d - σ := le_trans hδle (min_le_right _ _)
          have hs_ab : s ∈ Ioo a b :=
            ⟨by linarith [hac, hcσ, hs.1], by linarith [hs.2, hdb]⟩
          rw [hΛ_eq_eig _ (anisoDil_vec2_mem_sectorV hs_ab ht)]
          exact (hdeg_bd δ hδ hδ_le_δ₀).2 hσd_lt s hs t ht
        have hH_right := abs_sliceH_ge_right hH1 hH2 hH3 hσd_lt hΛ_eig
          hbound_R hδ₂ (le_min le_rfl (min_le_right δ₀ (d - σ)))
        have hloc_right : ∀ η : R2, ∃ δ_η M_η : ℝ, 0 < δ_η ∧ δ_η ≤ δ₂ ∧ 0 < M_η ∧
            ∃ W_η : Set R2, IsOpen W_η ∧ (η ∈ unitCircle2 → η ∈ W_η ∧
              ∀ ζ ∈ W_η, ζ ∈ unitCircle2 →
                IntegrableOn (fun s : ℝ ↦ |sliceG φ ζ s| ^ (-(α₁ + α₂) / m)) (Ioo σ (σ + δ_η)) ∧
                  ∫ s in Ioo σ (σ + δ_η), |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) ≤ M_η) := by
          intro η
          by_cases hη : η ∈ unitCircle2
          · obtain ⟨δ_η, C_η, hδ_η, hδ_le, hC_pos, hC_le, W_η, hW_open, hηW, hcomp⟩ :=
              exists_local_sublevelJ_components hH1 hH3 hσd_lt hn₂_pos hD₁ hδ₂
                (min_le_right δ₀ (d - σ)) hH_right hη
            have hδ_le_ds : δ_η ≤ d - σ := hδ_le.trans (min_le_right _ _)
            have hM_j : ∀ j : Fin 5, ∃ M_j : ℝ, 0 < M_j ∧
                ∀ {ζ : R2} {u v : ℝ},
                  σ ≤ u → u ≤ v → v ≤ σ + δ_η →
                  (∀ s ∈ Ioo u v,
                    sublevelCond φ α₁ α₂ m ζ ((C_η / 4) * (s - σ) ^ (n₂ : ℝ)) j s) →
                  IntegrableOn (fun s : ℝ ↦ |sliceG φ ζ s| ^ (-(α₁ + α₂) / m)) (Ioo u v) ∧
                    ∫ s in Ioo u v, |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) ≤ M_j := by
              intro j
              exact exists_component_rpow_bound hH1 hα₁ hα₂ hne hm (c := c) (d := d)
                (θ₁ := σ) (θ₂ := σ + δ_η) (C₀ := C_η)
                (by linarith) (by linarith) hcσ (by linarith) hC_pos
                (Nat.cast_nonneg n₂) hn₂_lt true j
            choose M_j hM_j_pos hM_j_bd using hM_j
            let M_sup : ℝ := (Finset.univ : Finset (Fin 5)).sup' Finset.univ_nonempty M_j
            have hM_sup_pos : 0 < M_sup :=
              lt_of_lt_of_le (hM_j_pos 0) (Finset.le_sup' M_j (Finset.mem_univ 0))
            have hM_j_le : ∀ j : Fin 5, M_j j ≤ M_sup := fun j ↦
              Finset.le_sup' M_j (Finset.mem_univ j)
            refine ⟨δ_η, 5 * ((n₂ : ℝ) * M_sup), hδ_η, hδ_le, by positivity,
              W_η, hW_open, fun _ ↦ ⟨hηW, fun ζ hζW hζ ↦ ?_⟩⟩
            have hj_bd : ∀ j : Fin 5,
                IntegrableOn (fun s : ℝ ↦ |sliceG φ ζ s| ^ (-(α₁ + α₂) / m))
                  (sublevelJ φ α₁ α₂ m σ n₂ δ_η ζ C_η j) ∧
                ∫ s in sublevelJ φ α₁ α₂ m σ n₂ δ_η ζ C_η j,
                  |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) ≤ (n₂ : ℝ) * M_sup := by
              intro j
              obtain ⟨k, u, v, hk, huv_bd, _, hset_eq⟩ := hcomp ζ hζW j
              rw [hset_eq]
              obtain ⟨hint_u, hle_u⟩ := integrableOn_rpow_iUnion_fin (hgnn ζ)
                (fun _ ↦ measurableSet_Ioo) hM_sup_pos.le fun l ↦ by
                  have hcond_l : ∀ s ∈ Ioo (u l) (v l),
                      sublevelCond φ α₁ α₂ m ζ ((C_η / 4) * (s - σ) ^ (n₂ : ℝ)) j s := by
                    intro s hs
                    have hs_mem : s ∈ sublevelJ φ α₁ α₂ m σ n₂ δ_η ζ C_η j := by
                      rw [hset_eq]
                      exact mem_iUnion.mpr ⟨l, hs⟩
                    rw [sublevelJ_def] at hs_mem
                    have hc := hs_mem.2
                    rw [abs_of_pos (sub_pos.mpr hs_mem.1.1)] at hc
                    simpa only [Real.rpow_natCast] using hc
                  obtain ⟨hi, hl⟩ := hM_j_bd j (huv_bd l).1 (huv_bd l).2.1.le (huv_bd l).2.2
                    hcond_l
                  exact ⟨hi, hl.trans (hM_j_le j)⟩
              refine ⟨hint_u, hle_u.trans ?_⟩
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hM_sup_pos.le
            have hcov_sub :
                Ioo σ (σ + δ_η) ⊆ ⋃ j : Fin 5, sublevelJ φ α₁ α₂ m σ n₂ δ_η ζ C_η j :=
              Ioo_subset_iUnion_sublevelJ hC_pos fun s hs ↦
                le_trans (mul_le_mul_of_nonneg_right hC_le (pow_nonneg (abs_nonneg _) n₂))
                  (hH_right s ⟨hs.1, by linarith [hs.2]⟩ ζ hζ)
            have hS_meas : ∀ j : Fin 5, MeasurableSet (sublevelJ φ α₁ α₂ m σ n₂ δ_η ζ C_η j) :=
              fun j ↦ by
                obtain ⟨_, _, _, _, _, _, heq⟩ := hcomp ζ hζW j
                rw [heq]
                exact MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo
            obtain ⟨hint_all, hle_all⟩ := integrableOn_rpow_iUnion_fin (hgnn ζ) hS_meas
              (mul_nonneg (Nat.cast_nonneg _) hM_sup_pos.le) hj_bd
            refine ⟨hint_all.mono_set hcov_sub, ?_⟩
            refine (setIntegral_mono_set hint_all (Eventually.of_forall (hgnn ζ))
              hcov_sub.eventuallySubset).trans ?_
            simpa using hle_all
          · exact ⟨δ₂, 1, hδ₂, le_rfl, zero_lt_one, ∅, isOpen_empty, fun h ↦ absurd h hη⟩
        choose δ_of M_of hδ_of_pos hδ_of_le hM_of_pos W_of hW_open hW_spec using hloc_right
        have hcover : unitCircle2 ⊆ ⋃ η : unitCircle2, W_of η := fun η hη ↦
          mem_iUnion.mpr ⟨⟨η, hη⟩, (hW_spec η hη).1⟩
        obtain ⟨S_R, hSR_cov⟩ := isCompact_unitCircle2.elim_finite_subcover
          (fun η : unitCircle2 ↦ W_of η) (fun η ↦ hW_open η) hcover
        have hSR_ne : S_R.Nonempty := by
          rcases nonempty_unitCircle2 with ⟨ζ₀, hζ₀⟩
          have hz := hSR_cov hζ₀
          simp only [mem_iUnion, exists_prop] at hz
          rcases hz with ⟨η, hηS, _⟩
          exact ⟨η, hηS⟩
        let ε_R : ℝ := S_R.inf' hSR_ne (fun η ↦ δ_of η)
        let B_R : ℝ := S_R.sup' hSR_ne (fun η ↦ M_of η)
        have hε_R_pos : 0 < ε_R := (Finset.lt_inf'_iff hSR_ne).mpr fun η _ ↦ hδ_of_pos η
        have hB_R_pos : 0 < B_R :=
          lt_of_lt_of_le (hM_of_pos _)
            (Finset.le_sup' (fun η : unitCircle2 ↦ M_of η) hSR_ne.choose_spec)
        have hε_R_le_δ₂ : ε_R ≤ δ₂ :=
          le_trans (Finset.inf'_le (fun η : unitCircle2 ↦ δ_of η) hSR_ne.choose_spec)
            (hδ_of_le _)
        refine ⟨ε_R, B_R, hε_R_pos, hB_R_pos, fun _ ↦
          ⟨le_trans hε_R_le_δ₂ (min_le_right δ₀ (d - σ)), fun ζ hζ ↦ ?_⟩⟩
        have hz := hSR_cov hζ
        simp only [mem_iUnion, exists_prop] at hz
        rcases hz with ⟨η, hηS, hζW⟩
        have hε_le_η : ε_R ≤ δ_of η := Finset.inf'_le (fun η : unitCircle2 ↦ δ_of η) hηS
        have hM_le_B : M_of η ≤ B_R := Finset.le_sup' (fun η : unitCircle2 ↦ M_of η) hηS
        have hsub_iv : Ioo σ (σ + ε_R) ⊆ Ioo σ (σ + δ_of η) := fun s hs ↦
          ⟨hs.1, by linarith [hs.2]⟩
        obtain ⟨hint_η, hle_η⟩ := (hW_spec η η.2).2 ζ hζW hζ
        refine ⟨hint_η.mono_set hsub_iv, ?_⟩
        exact (setIntegral_mono_set hint_η (Eventually.of_forall (hgnn ζ))
          hsub_iv.eventuallySubset).trans (hle_η.trans hM_le_B)
      · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun hlt ↦ absurd hlt hσd_lt⟩
    obtain ⟨ε_L, B_L, hε_L, hB_L, hleft_bd⟩ := hleft_ex
    obtain ⟨ε_R, B_R, hε_R, hB_R, hright_bd⟩ := hright_ex
    let ε : ℝ := min (min ε_L ε_R) ((d - c) / 2)
    have hε : 0 < ε := lt_min (lt_min hε_L hε_R) (half_pos (sub_pos.mpr hcd))
    let I_near : Set ℝ := Icc c d ∩ Ioo (σ - ε) (σ + ε)
    have hnear_bd : ∀ ζ ∈ unitCircle2,
        IntegrableOn (fun s : ℝ ↦ |sliceG φ ζ s| ^ (-(α₁ + α₂) / m)) I_near ∧
          ∫ s in I_near, |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) ≤ B_L + B_R := by
      intro ζ hζ
      let Lset : Set ℝ := if c < σ then Ioo (σ - ε_L) σ else ∅
      let Rset : Set ℝ := if σ < d then Ioo σ (σ + ε_R) else ∅
      have hL_int : IntegrableOn (fun s : ℝ ↦ |sliceG φ ζ s| ^ (-(α₁ + α₂) / m)) Lset ∧
          ∫ s in Lset, |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) ≤ B_L := by
        by_cases hlt : c < σ
        · simp only [Lset, hlt, ↓reduceIte]
          exact (hleft_bd hlt).2 ζ hζ
        · simp only [Lset, hlt, ↓reduceIte, integrableOn_empty, setIntegral_empty, true_and]
          exact hB_L.le
      have hR_int : IntegrableOn (fun s : ℝ ↦ |sliceG φ ζ s| ^ (-(α₁ + α₂) / m)) Rset ∧
          ∫ s in Rset, |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) ≤ B_R := by
        by_cases hlt : σ < d
        · simp only [Rset, hlt, ↓reduceIte]
          exact (hright_bd hlt).2 ζ hζ
        · simp only [Rset, hlt, ↓reduceIte, integrableOn_empty, setIntegral_empty, true_and]
          exact hB_R.le
      have hε_L_le : ε ≤ ε_L := (min_le_left _ _).trans (min_le_left _ _)
      have hε_R_le : ε ≤ ε_R := (min_le_left _ _).trans (min_le_right _ _)
      have hsub_union : I_near \ {σ} ⊆ Lset ∪ Rset := by
        intro s hs
        rcases hs with ⟨⟨hs_cd, hs_oo⟩, hs_ne⟩
        rcases lt_or_gt_of_ne hs_ne with hlt | hgt
        · left
          have hcσ' : c < σ := lt_of_le_of_lt hs_cd.1 hlt
          simp only [Lset, hcσ', ↓reduceIte, mem_Ioo]
          exact ⟨by linarith [hs_oo.1, hε_L_le], hlt⟩
        · right
          have hσd' : σ < d := lt_of_lt_of_le hgt hs_cd.2
          simp only [Rset, hσd', ↓reduceIte, mem_Ioo]
          exact ⟨hgt, by linarith [hs_oo.2, hε_R_le]⟩
      have hae_eq : I_near =ᵐ[volume] I_near \ {σ} :=
        (sdiff_null_ae_eq_self (measure_singleton σ)).symm
      have hint_union :
          IntegrableOn (fun s : ℝ ↦ |sliceG φ ζ s| ^ (-(α₁ + α₂) / m)) (Lset ∪ Rset) :=
        hL_int.1.union hR_int.1
      have hdisj_LR : Disjoint Lset Rset := by
        rw [disjoint_left]
        intro s hs1 hs2
        by_cases h1 : c < σ <;> by_cases h2 : σ < d <;>
          simp only [Lset, Rset, h1, h2, ↓reduceIte, mem_empty_iff_false] at hs1 hs2
        linarith [hs1.2, hs2.1]
      have hL_meas : MeasurableSet Lset := by
        by_cases h1 : c < σ <;> simp [Lset, h1, measurableSet_Ioo]
      have hR_meas : MeasurableSet Rset := by
        by_cases h2 : σ < d <;> simp [Rset, h2, measurableSet_Ioo]
      have hint_near : IntegrableOn (fun s : ℝ ↦ |sliceG φ ζ s| ^ (-(α₁ + α₂) / m)) I_near :=
        (hint_union.mono_set hsub_union).congr_set_ae hae_eq
      refine ⟨hint_near, ?_⟩
      calc
        ∫ s in I_near, |sliceG φ ζ s| ^ (-(α₁ + α₂) / m)
          = ∫ s in I_near \ {σ}, |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) :=
              setIntegral_congr_set hae_eq
        _ ≤ ∫ s in Lset ∪ Rset, |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) :=
              setIntegral_mono_set hint_union (Eventually.of_forall (hgnn ζ))
                hsub_union.eventuallySubset
        _ = (∫ s in Lset, |sliceG φ ζ s| ^ (-(α₁ + α₂) / m)) +
              ∫ s in Rset, |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) :=
              setIntegral_union hdisj_LR hR_meas hL_int.1 hR_int.1
        _ ≤ B_L + B_R := add_le_add hL_int.2 hR_int.2
    let F₀ : Set ℝ := Icc c d \ Ioo (σ - ε / 2) (σ + ε / 2)
    let F : Set ℝ := Icc c d \ Ioo (σ - ε) (σ + ε)
    have hF₀_comp : IsCompact F₀ :=
      isCompact_Icc.diff isOpen_Ioo
    have hF_comp : IsCompact F :=
      isCompact_Icc.diff isOpen_Ioo
    have hF₀_sub : F₀ ⊆ Icc c d \ {σ} := by
      intro s hs
      refine ⟨hs.1, fun hσ_eq ↦ hs.2 ?_⟩
      rw [mem_singleton_iff] at hσ_eq
      subst hσ_eq
      exact ⟨by linarith, by linarith⟩
    obtain ⟨D_tilde, hDt, hbd_F₀⟩ := hpart_iv F₀ hF₀_comp hF₀_sub
    have hH_F₀ := abs_sliceH_ge_compact hH1 hH2 hH3 hΛ_eig hF₀_sub hbd_F₀
    let D₂ : ℝ := α₁ ^ 2 * D_tilde
    have hD₂ : 0 < D₂ := mul_pos (sq_pos_of_pos hα₁) hDt
    have hloc_F : ∀ τ : ℝ, ∃ δ_τ M_τ : ℝ, 0 < δ_τ ∧ 0 < M_τ ∧
        (τ ∈ F → ∀ ζ ∈ unitCircle2,
          IntegrableOn (fun s : ℝ ↦ |sliceG φ ζ s| ^ (-(α₁ + α₂) / m))
            (Ioo (τ - δ_τ) (τ + δ_τ) ∩ Icc c d) ∧
          ∫ s in Ioo (τ - δ_τ) (τ + δ_τ) ∩ Icc c d,
            |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) ≤ M_τ) := by
      intro τ
      by_cases hτ : τ ∈ F
      · have hτ_F₀ : τ ∈ F₀ := by
          refine ⟨hτ.1, fun hmem ↦ hτ.2 ?_⟩
          exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        have hloc_η : ∀ η : R2, ∃ δ_ητ M_ητ : ℝ, 0 < δ_ητ ∧ δ_ητ ≤ ε / 2 ∧ 0 < M_ητ ∧
            ∃ W_ητ : Set R2, IsOpen W_ητ ∧ (η ∈ unitCircle2 → η ∈ W_ητ ∧
              ∀ ζ ∈ W_ητ, ζ ∈ unitCircle2 →
                IntegrableOn (fun s : ℝ ↦ |sliceG φ ζ s| ^ (-(α₁ + α₂) / m))
                  (Ioo (τ - δ_ητ) (τ + δ_ητ) ∩ Icc c d) ∧
                ∫ s in Ioo (τ - δ_ητ) (τ + δ_ητ) ∩ Icc c d,
                  |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) ≤ M_ητ) := by
          intro η
          by_cases hη : η ∈ unitCircle2
          · obtain ⟨δ_ητ, C_ητ, hδ_ητ, hδ_le_half, hC_pos, hC_le, W_ητ, hW_open, hηW, hconn⟩ :=
              exists_local_sublevelK_connected hH1 hH3 hF₀_sub hD₂ hH_F₀ hτ_F₀ (half_pos hε) hη
            let θ₁ : ℝ := max (τ - δ_ητ) c
            let θ₂ : ℝ := min (τ + δ_ητ) d
            have hθ₁_le_θ₂ : θ₁ ≤ θ₂ := by
              dsimp [θ₁, θ₂]
              exact max_le (le_min (by linarith) (by linarith [hτ.1.2]))
                (le_min (by linarith [hτ.1.1]) hcd.le)
            have hM_j : ∀ j : Fin 5, ∃ M_j : ℝ, 0 < M_j ∧
                ∀ {ζ : R2} {u v : ℝ},
                  θ₁ ≤ u → u ≤ v → v ≤ θ₂ →
                  (∀ s ∈ Ioo u v,
                    sublevelCond φ α₁ α₂ m ζ ((C_ητ / 4) * (s - θ₁) ^ (0 : ℝ)) j s) →
                  IntegrableOn (fun s : ℝ ↦ |sliceG φ ζ s| ^ (-(α₁ + α₂) / m)) (Ioo u v) ∧
                    ∫ s in Ioo u v, |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) ≤ M_j := by
              intro j
              exact exists_component_rpow_bound hH1 hα₁ hα₂ hne hm (c := c) (d := d)
                (θ₁ := θ₁) (θ₂ := θ₂) (C₀ := C_ητ)
                (lt_of_lt_of_le hac (le_max_right _ _))
                (lt_of_le_of_lt (min_le_right _ _) hdb)
                (le_max_right _ _) (min_le_right _ _) hC_pos
                le_rfl h0_lt true j
            choose M_j hM_j_pos hM_j_bd using hM_j
            let M_sup : ℝ := (Finset.univ : Finset (Fin 5)).sup' Finset.univ_nonempty M_j
            have hM_sup_pos : 0 < M_sup :=
              lt_of_lt_of_le (hM_j_pos 0) (Finset.le_sup' M_j (Finset.mem_univ 0))
            have hM_j_le : ∀ j : Fin 5, M_j j ≤ M_sup := fun j ↦
              Finset.le_sup' M_j (Finset.mem_univ j)
            refine ⟨δ_ητ, 5 * M_sup, hδ_ητ, hδ_le_half, by positivity,
              W_ητ, hW_open, fun _ ↦ ⟨hηW, fun ζ hζW hζ ↦ ?_⟩⟩
            let I_τ : Set ℝ := Ioo (τ - δ_ητ) (τ + δ_ητ) ∩ Icc c d
            have hI_ae : I_τ =ᵐ[volume] Ioo θ₁ θ₂ := by
              have hrfl : Ioo (τ - δ_ητ) (τ + δ_ητ) =ᵐ[volume] Ioo (τ - δ_ητ) (τ + δ_ητ) :=
                Eventually.of_forall fun _ ↦ Iff.rfl
              have hae1 : Ioo (τ - δ_ητ) (τ + δ_ητ) ∩ Icc c d =ᵐ[volume]
                  Ioo (τ - δ_ητ) (τ + δ_ητ) ∩ Ioo c d :=
                ae_eq_set_inter hrfl Ioo_ae_eq_Icc.symm
              have hset_eq : Ioo (τ - δ_ητ) (τ + δ_ητ) ∩ Ioo c d = Ioo θ₁ θ₂ := by
                ext s
                simp [θ₁, θ₂, mem_inter_iff, mem_Ioo, max_lt_iff, lt_min_iff]
                tauto
              rwa [hset_eq] at hae1
            have hj_bd : ∀ j : Fin 5,
                IntegrableOn (fun s : ℝ ↦ |sliceG φ ζ s| ^ (-(α₁ + α₂) / m))
                  (sublevelK φ α₁ α₂ m c d τ δ_ητ ζ C_ητ j) ∧
                ∫ s in sublevelK φ α₁ α₂ m c d τ δ_ητ ζ C_ητ j,
                  |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) ≤ M_sup := by
              intro j
              rcases hconn ζ hζW j with hemp | hfull
              · rw [hemp]
                simp only [integrableOn_empty, setIntegral_empty, true_and]
                exact hM_sup_pos.le
              · rw [hfull]
                have hcond_full : ∀ s ∈ Ioo θ₁ θ₂,
                    sublevelCond φ α₁ α₂ m ζ ((C_ητ / 4) * (s - θ₁) ^ (0 : ℝ)) j s := by
                  intro s hs
                  have hs_mem : s ∈ sublevelK φ α₁ α₂ m c d τ δ_ητ ζ C_ητ j := by
                    rw [hfull]
                    simp only [θ₁, θ₂, mem_Ioo, max_lt_iff, lt_min_iff] at hs
                    exact ⟨⟨hs.1.1, hs.2.1⟩, Ioo_subset_Icc_self ⟨hs.1.2, hs.2.2⟩⟩
                  rw [sublevelK_def] at hs_mem
                  simpa using hs_mem.2
                obtain ⟨hi_oo, hl_oo⟩ := hM_j_bd j le_rfl hθ₁_le_θ₂ le_rfl hcond_full
                refine ⟨hi_oo.congr_set_ae hI_ae, ?_⟩
                rw [setIntegral_congr_set hI_ae]
                exact hl_oo.trans (hM_j_le j)
            have hI_sub_F₀ : I_τ ⊆ F₀ := by
              intro s hs
              refine ⟨hs.2, fun hmem ↦ hτ.2 ?_⟩
              have h1 := hs.1.1
              have h2 := hs.1.2
              exact ⟨by linarith [hmem.1, hδ_le_half], by linarith [hmem.2, hδ_le_half]⟩
            have hcov_sub : I_τ ⊆ ⋃ j : Fin 5, sublevelK φ α₁ α₂ m c d τ δ_ητ ζ C_ητ j :=
              Ioo_inter_Icc_subset_iUnion_sublevelK hC_pos fun s hs ↦
                le_trans hC_le (hH_F₀ s (hI_sub_F₀ hs) ζ hζ)
            have hS_meas :
                ∀ j : Fin 5, MeasurableSet (sublevelK φ α₁ α₂ m c d τ δ_ητ ζ C_ητ j) :=
              fun j ↦ by
                rcases hconn ζ hζW j with hemp | hfull
                · rw [hemp]; exact MeasurableSet.empty
                · rw [hfull]; exact measurableSet_Ioo.inter measurableSet_Icc
            obtain ⟨hint_all, hle_all⟩ := integrableOn_rpow_iUnion_fin (hgnn ζ) hS_meas
              hM_sup_pos.le hj_bd
            refine ⟨hint_all.mono_set hcov_sub, ?_⟩
            refine (setIntegral_mono_set hint_all (Eventually.of_forall (hgnn ζ))
              hcov_sub.eventuallySubset).trans ?_
            simpa using hle_all
          · exact ⟨ε / 2, 1, half_pos hε, le_rfl, zero_lt_one, ∅, isOpen_empty,
              fun h ↦ absurd h hη⟩
        choose δ_of M_of hδ_of_pos _ hM_of_pos W_of hW_open hW_spec using hloc_η
        have hcover : unitCircle2 ⊆ ⋃ η : unitCircle2, W_of η := fun η hη ↦
          mem_iUnion.mpr ⟨⟨η, hη⟩, (hW_spec η hη).1⟩
        obtain ⟨S_τ, hSτ_cov⟩ := isCompact_unitCircle2.elim_finite_subcover
          (fun η : unitCircle2 ↦ W_of η) (fun η ↦ hW_open η) hcover
        have hSτ_ne : S_τ.Nonempty := by
          rcases nonempty_unitCircle2 with ⟨ζ₀, hζ₀⟩
          have hz := hSτ_cov hζ₀
          simp only [mem_iUnion, exists_prop] at hz
          rcases hz with ⟨η, hηS, _⟩
          exact ⟨η, hηS⟩
        let δ_τ : ℝ := S_τ.inf' hSτ_ne (fun η ↦ δ_of η)
        let M_τ : ℝ := S_τ.sup' hSτ_ne (fun η ↦ M_of η)
        have hδ_τ_pos : 0 < δ_τ := (Finset.lt_inf'_iff hSτ_ne).mpr fun η _ ↦ hδ_of_pos η
        have hM_τ_pos : 0 < M_τ :=
          lt_of_lt_of_le (hM_of_pos _)
            (Finset.le_sup' (fun η : unitCircle2 ↦ M_of η) hSτ_ne.choose_spec)
        refine ⟨δ_τ, M_τ, hδ_τ_pos, hM_τ_pos, fun _ ζ hζ ↦ ?_⟩
        have hz := hSτ_cov hζ
        simp only [mem_iUnion, exists_prop] at hz
        rcases hz with ⟨η, hηS, hζW⟩
        have hδ_le_η : δ_τ ≤ δ_of η := Finset.inf'_le (fun η : unitCircle2 ↦ δ_of η) hηS
        have hM_le_τ : M_of η ≤ M_τ := Finset.le_sup' (fun η : unitCircle2 ↦ M_of η) hηS
        have hsub_iv : Ioo (τ - δ_τ) (τ + δ_τ) ∩ Icc c d ⊆
            Ioo (τ - δ_of η) (τ + δ_of η) ∩ Icc c d := fun s hs ↦
          ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩, hs.2⟩
        obtain ⟨hint_η, hle_η⟩ := (hW_spec η η.2).2 ζ hζW hζ
        refine ⟨hint_η.mono_set hsub_iv, ?_⟩
        exact (setIntegral_mono_set hint_η (Eventually.of_forall (hgnn ζ))
          hsub_iv.eventuallySubset).trans (hle_η.trans hM_le_τ)
      · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun h ↦ absurd h hτ⟩
    choose δ_F M_F hδ_F_pos hM_F_pos hF_bd using hloc_F
    have hF_cov : F ⊆ ⋃ τ : F, Ioo (τ.1 - δ_F τ) (τ.1 + δ_F τ) := fun τ hτ ↦
      mem_iUnion.mpr ⟨⟨τ, hτ⟩, ⟨by linarith [hδ_F_pos τ], by linarith [hδ_F_pos τ]⟩⟩
    obtain ⟨T, hT_cov⟩ := hF_comp.elim_finite_subcover
      (fun τ : F ↦ Ioo (τ.1 - δ_F τ) (τ.1 + δ_F τ)) (fun _ ↦ isOpen_Ioo) hF_cov
    let B_far : ℝ := ∑ τ ∈ T, M_F τ
    have hB_far_nn : 0 ≤ B_far := Finset.sum_nonneg fun τ _ ↦ (hM_F_pos τ).le
    have hfar_bd : ∀ ζ ∈ unitCircle2,
        IntegrableOn (fun s : ℝ ↦ |sliceG φ ζ s| ^ (-(α₁ + α₂) / m)) F ∧
          ∫ s in F, |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) ≤ B_far := by
      intro ζ hζ
      have hsub_T : F ⊆ ⋃ τ ∈ T, (Ioo (τ.1 - δ_F τ) (τ.1 + δ_F τ) ∩ Icc c d) := by
        intro s hs
        have h1 := hT_cov hs
        simp only [mem_iUnion, exists_prop] at h1 ⊢
        rcases h1 with ⟨τ, hτT, hs_oo⟩
        exact ⟨τ, hτT, hs_oo, hs.1⟩
      have hint_T : IntegrableOn (fun s : ℝ ↦ |sliceG φ ζ s| ^ (-(α₁ + α₂) / m))
          (⋃ τ ∈ T, (Ioo (τ.1 - δ_F τ) (τ.1 + δ_F τ) ∩ Icc c d)) :=
        integrableOn_finset_iUnion.mpr fun τ _ ↦ (hF_bd τ τ.2 ζ hζ).1
      have hsum_le : ∫ s in ⋃ τ ∈ T, (Ioo (τ.1 - δ_F τ) (τ.1 + δ_F τ) ∩ Icc c d),
          |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) ≤ B_far := by
        refine (setIntegral_finset_biUnion_le T
          (fun _ _ ↦ measurableSet_Ioo.inter measurableSet_Icc)
          (hgnn ζ) fun τ _ ↦ (hF_bd τ τ.2 ζ hζ).1).trans
            (Finset.sum_le_sum fun τ _ ↦ (hF_bd τ τ.2 ζ hζ).2)
      refine ⟨hint_T.mono_set hsub_T, ?_⟩
      exact (setIntegral_mono_set hint_T (Eventually.of_forall (hgnn ζ))
        hsub_T.eventuallySubset).trans hsum_le
    refine ⟨(B_L + B_R) + B_far + 1, by linarith, fun ζ hζ ↦ ?_⟩
    obtain ⟨hint_near, hle_near⟩ := hnear_bd ζ hζ
    obtain ⟨hint_far, hle_far⟩ := hfar_bd ζ hζ
    have hIoo_sub : Ioo c d ⊆ I_near ∪ F := by
      intro s hs
      have hs_cd : s ∈ Icc c d := Ioo_subset_Icc_self hs
      by_cases hmem : s ∈ Ioo (σ - ε) (σ + ε)
      · exact Or.inl ⟨hs_cd, hmem⟩
      · exact Or.inr ⟨hs_cd, hmem⟩
    have hint_union : IntegrableOn (fun s : ℝ ↦ |sliceG φ ζ s| ^ (-(α₁ + α₂) / m)) (I_near ∪ F) :=
      hint_near.union hint_far
    have hdisj_NF : Disjoint I_near F := by
      rw [disjoint_left]
      intro s hs1 hs2
      exact hs2.2 hs1.2
    have hF_meas : MeasurableSet F := measurableSet_Icc.diff measurableSet_Ioo
    refine ⟨hint_union.mono_set hIoo_sub, ?_⟩
    calc
      ∫ s in Ioo c d, |sliceG φ ζ s| ^ (-(α₁ + α₂) / m)
        ≤ ∫ s in I_near ∪ F, |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) :=
            setIntegral_mono_set hint_union (Eventually.of_forall (hgnn ζ))
              hIoo_sub.eventuallySubset
      _ = (∫ s in I_near, |sliceG φ ζ s| ^ (-(α₁ + α₂) / m)) +
            ∫ s in F, |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) :=
            setIntegral_union hdisj_NF hF_meas hint_near hint_far
      _ ≤ (B_L + B_R) + B_far := add_le_add hle_near hle_far
      _ ≤ (B_L + B_R) + B_far + 1 := by linarith

/-! ### Main Fourier decay estimate — Theorem 1 (`\ref{muhat estimate}`, `\ref{muhat2}`) -/

/-- **Theorem 1 (`\ref{muhat estimate}`, equation `\ref{muhat2}`)**: under hypotheses H1--H4 on
$\varphi : V^{a,b} \to \mathbb{R}^2$ with $\sigma \in [c, d] \subset (a, b)$, there exists a
constant $C > 0$ such that
$$\|\widehat{\mu}(\xi', \xi'')\| \le C \|\xi''\|^{-(\alpha_1 + \alpha_2)/m}$$
for all $\xi' \in \mathbb{R}^2$ and all $\xi'' \in \mathbb{R}^2 \setminus \{0\}$. -/
theorem exists_fourierMeasureUnnorm_singularMeasure_bound
    {φ : R2 → R2} {α₁ α₂ m a b c d σ : ℝ} {n₁ n₂ : ℕ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b)
    (hH3 : HasHypH3 φ α₁ α₂ a b c d σ)
    (hdeg : HasEigenvalueDegeneracy φ α₁ α₂ m c d σ n₁ n₂)
    (hH4 : HasHypH4 α₁ α₂ m n₁ n₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ' ξ'' : R2, ξ'' ≠ 0 →
      ‖fourierMeasureUnnorm (singularMeasure φ α₁ α₂ c d) (joinR2 ξ' ξ'')‖ ≤
        C * ‖ξ''‖ ^ (-(α₁ + α₂) / m) := by
  obtain ⟨hα₁, hα₂, hne, hm, _⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  obtain ⟨hac, hcσ, hσd, hdb, _⟩ := (hasHypH3_iff φ α₁ α₂ a b c d σ).mp hH3
  have hs₀ : 0 < α₁ + α₂ := add_pos hα₁ hα₂
  have hm_pos : 0 < m := by linarith
  have hcd : c ≤ d := le_trans hcσ hσd
  obtain ⟨C_osc, hC_osc, hosc⟩ := norm_integral_oscillatory_three_term_le hα₁ hα₂ hne hm
  obtain ⟨B, hB, hB_bd⟩ := exists_uniform_sliceG_rpow_bound hH1 hH2 hH3 hdeg hH4
  refine ⟨α₁ * C_osc * B, by positivity, fun ξ' ξ'' hξ'' ↦ ?_⟩
  let r : ℝ := ‖ξ''‖
  have hr : 0 < r := norm_pos_iff.mpr hξ''
  let ζ : R2 := r⁻¹ • ξ''
  have hζ : ζ ∈ unitCircle2 := by
    rw [mem_unitCircle2_iff]
    dsimp [ζ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
  have hξ''_eq : ξ'' = r • ζ := by
    dsimp [ζ]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hslice_smul : ∀ s : ℝ, sliceG φ ξ'' s = r * sliceG φ ζ s := by
    intro s
    rw [sliceG_def, sliceG_def, hξ''_eq, inner_smul_right]
  obtain ⟨hint_G, hle_G⟩ := hB_bd ζ hζ
  have hae_nz := ae_sliceG_ne_zero hH1 hH2 hH3 hζ
  rw [fourierMeasureUnnorm_singularMeasure_eq_iterated_integral hH1 hH2 hac hcd hdb ξ' ξ'',
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα₁]
  have hrhs_int : IntegrableOn
      (fun s : ℝ ↦ (C_osc * r ^ (-(α₁ + α₂) / m)) * |sliceG φ ζ s| ^ (-(α₁ + α₂) / m))
      (Ioo c d) :=
    hint_G.const_mul _
  have hae_bound : ∀ᵐ s ∂volume.restrict (Ioo c d),
      ‖∫ t in Ioo (0 : ℝ) 1,
        Complex.exp (-(((ξ' 0 * t ^ α₁ + ξ' 1 * s * t ^ α₂ +
          t ^ m * sliceG φ ξ'' s : ℝ) : ℂ) * Complex.I)) *
          ((t ^ (α₁ + α₂ - 1) : ℝ) : ℂ)‖ ≤
        (C_osc * r ^ (-(α₁ + α₂) / m)) * |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) := by
    filter_upwards [hae_nz] with s hs_nz
    have hA₃_ne : sliceG φ ξ'' s ≠ 0 := by
      rw [hslice_smul]
      exact mul_ne_zero hr.ne' hs_nz
    have hinner_eq :
        (∫ t in Ioo (0 : ℝ) 1,
          Complex.exp (-(((ξ' 0 * t ^ α₁ + ξ' 1 * s * t ^ α₂ +
            t ^ m * sliceG φ ξ'' s : ℝ) : ℂ) * Complex.I)) *
            ((t ^ (α₁ + α₂ - 1) : ℝ) : ℂ)) =
        ∫ t in (0 : ℝ)..1,
          Complex.exp (-(((ξ' 0) * t ^ α₁ + (ξ' 1 * s) * t ^ α₂ +
            (sliceG φ ξ'' s) * t ^ m : ℝ) : ℂ) * Complex.I) *
            ((t ^ (α₁ + α₂ - 1) : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      ring_nf
    rw [hinner_eq]
    have hosc_s := hosc (ξ' 0) (ξ' 1 * s) (sliceG φ ξ'' s) hA₃_ne
    have hrhs_eq :
        C_osc * |sliceG φ ξ'' s| ^ (-(α₁ + α₂) / m) =
          (C_osc * r ^ (-(α₁ + α₂) / m)) * |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) := by
      rw [hslice_smul s, abs_mul, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg _)]
      ring
    exact hosc_s.trans_eq hrhs_eq
  have hint_le :
      ‖∫ s in Ioo c d, ∫ t in Ioo (0 : ℝ) 1,
        Complex.exp (-(((ξ' 0 * t ^ α₁ + ξ' 1 * s * t ^ α₂ +
          t ^ m * sliceG φ ξ'' s : ℝ) : ℂ) * Complex.I)) *
          ((t ^ (α₁ + α₂ - 1) : ℝ) : ℂ)‖ ≤
        ∫ s in Ioo c d,
          (C_osc * r ^ (-(α₁ + α₂) / m)) * |sliceG φ ζ s| ^ (-(α₁ + α₂) / m) :=
    norm_integral_le_of_norm_le hrhs_int hae_bound
  rw [integral_const_mul] at hint_le
  have hmul_le : α₁ *
      ‖∫ s in Ioo c d, ∫ t in Ioo (0 : ℝ) 1,
        Complex.exp (-(((ξ' 0 * t ^ α₁ + ξ' 1 * s * t ^ α₂ +
          t ^ m * sliceG φ ξ'' s : ℝ) : ℂ) * Complex.I)) *
          ((t ^ (α₁ + α₂ - 1) : ℝ) : ℂ)‖ ≤
      α₁ * ((C_osc * r ^ (-(α₁ + α₂) / m)) * B) := by
    refine mul_le_mul_of_nonneg_left (hint_le.trans ?_) hα₁.le
    exact mul_le_mul_of_nonneg_left hle_G (by positivity)
  have hrearr : α₁ * ((C_osc * r ^ (-(α₁ + α₂) / m)) * B) =
      (α₁ * C_osc * B) * ‖ξ''‖ ^ (-(α₁ + α₂) / m) := by
    dsimp [r]
    ring
  linarith

end Papers.arxiv_2204_11347

end
