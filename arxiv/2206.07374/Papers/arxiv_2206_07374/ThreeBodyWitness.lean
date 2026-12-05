module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. L. Yakovlev, "Wave function asymptotics
   for scattering of three-particles with Coulomb interaction", arXiv:2206.07374,
   https://arxiv.org/abs/2206.07374, DOI: https://doi.org/10.1134/S0021364022601348. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07374.CoulombMatrix
public import Papers.arxiv_2206_07374.Hyperspherical
public import Mathlib.Analysis.Matrix.Spectrum

import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Non-Commuting Two-Channel Three-Body Coulomb Witness

Formalization under standard Lean axioms of a genuine two-channel three-body Coulomb configuration
whose charge matrix $\mathbb{C}$ fails to commute with the centrifugal matrix $\mathbb{L}$
(`C * L ≠ L * C`) and has strictly distinct eigenvalues, from Section 3 of S. L. Yakovlev,
*Wave function asymptotics for scattering of three particles with Coulomb interaction*
(`arXiv:2206.07374`).

## Main declarations

* `exists_noncommuting_threeBody_coulomb_twoChannel`.

## Source correspondence

* `3B-Coulomb-en.tex` (Section 3, lines 369–376):
  - Non-commutation $[\mathbb{C}, \mathbb{L}] \ne 0$:
    `exists_noncommuting_threeBody_coulomb_twoChannel`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Real

namespace Papers.arxiv_2206_07374

private lemma integral_ball_rpow_mul_exp_neg_sq (k : ℤ) (hk : (-1 : ℝ) < (2 + k : ℤ)) :
    ∫ x : EuclideanSpace ℝ (Fin 3), (‖x‖ ^ k) * Real.exp (-‖x‖ ^ 2) =
      3 * (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 1) *
        ((1 / 2 : ℝ) * Real.Gamma (((2 + k : ℤ) + 1 : ℝ) / 2)) := by
  rw [MeasureTheory.integral_fun_norm_addHaar volume
      (f := fun r : ℝ ↦ (r ^ k) * Real.exp (-r ^ 2)),
    finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    show (((3 : ℕ) : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 1)) =
      3 * (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 1) by norm_num]
  congr 1
  have hcongr : ∫ y : ℝ in Ioi 0, y ^ (3 - 1) • (y ^ k * Real.exp (-y ^ 2)) =
      ∫ y : ℝ in Ioi 0, y ^ ((2 + k : ℤ) : ℝ) * Real.exp (-y ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [smul_eq_mul, Real.rpow_intCast, Real.rpow_two, show (2 + k : ℤ) = (2 : ℤ) + k from rfl,
      zpow_add₀ (Set.mem_Ioi.mp hy).ne', zpow_two, show (3 - 1 : ℕ) = 2 by norm_num]
    ring
  rw [hcongr]; exact integral_rpow_mul_exp_neg_rpow two_pos hk

private lemma integrable_threeD_norm_zpow_mul_exp_neg_sq (k : ℤ)
    (hk : (-1 : ℝ) < (2 + k : ℤ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (‖x‖ ^ k) * Real.exp (-‖x‖ ^ 2)) volume := by
  rw [MeasureTheory.integrable_fun_norm_addHaar volume
      (f := fun r : ℝ ↦ (r ^ k) * Real.exp (-r ^ 2)), finrank_euclideanSpace_fin]
  refine (integrableOn_rpow_mul_exp_neg_mul_sq one_pos hk).congr_fun (fun y hy ↦ ?_)
    measurableSet_Ioi
  dsimp only
  rw [smul_eq_mul, Real.rpow_intCast, neg_one_mul, show (2 + k : ℤ) = (2 : ℤ) + k from rfl,
    zpow_add₀ (Set.mem_Ioi.mp hy).ne', zpow_two, show (3 - 1 : ℕ) = 2 by norm_num]
  ring

private lemma integral_sphereEval_mul_eq_zero_of_ne (p q : MvPolynomial (Fin 6) ℝ) {a b : ℕ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 6) ℝ a)
    (hq : q ∈ MvPolynomial.harmonicSubmodule (Fin 6) ℝ b) (hab : a ≠ b) :
    ∫ u : HyperSphere, MvPolynomial.sphereEval p u * MvPolynomial.sphereEval q u
      ∂hyperSphereMeasure = 0 := by
  rw [hyperSphereMeasure_def]
  exact MvPolynomial.integral_sphereEval_mul_toSphere_eq_zero_of_ne hp hq hab

private lemma inner_harmonic_ofReal_zero (B : HypersphericalHarmonicBasis) (K : ℕ)
    {q : MvPolynomial (Fin 6) ℝ} {d : ℕ}
    (hq : q ∈ MvPolynomial.harmonicSubmodule (Fin 6) ℝ d) (hne : B.deg K ≠ d) :
    ⟪ContinuousMap.toLp 2 hyperSphereMeasure ℂ ⟨B.Y K, B.continuous K⟩,
      ContinuousMap.toLp 2 hyperSphereMeasure ℂ
        ⟨fun u ↦ (MvPolynomial.sphereEval q u : ℂ),
          Complex.continuous_ofReal.comp (MvPolynomial.sphereEval q).continuous⟩⟫_ℂ = 0 := by
  have hre := integral_sphereEval_mul_eq_zero_of_ne (B.polyRe K) q (B.polyRe_mem K) hq hne
  have him := integral_sphereEval_mul_eq_zero_of_ne (B.polyIm K) q (B.polyIm_mem K) hq hne
  have hre_int : Integrable (fun u : HyperSphere ↦
      MvPolynomial.sphereEval (B.polyRe K) u * MvPolynomial.sphereEval q u) hyperSphereMeasure :=
    ((MvPolynomial.sphereEval (B.polyRe K)).continuous.mul
      (MvPolynomial.sphereEval q).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have him_int : Integrable (fun u : HyperSphere ↦
      MvPolynomial.sphereEval (B.polyIm K) u * MvPolynomial.sphereEval q u) hyperSphereMeasure :=
    ((MvPolynomial.sphereEval (B.polyIm K)).continuous.mul
      (MvPolynomial.sphereEval q).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let qC : C(HyperSphere, ℂ) :=
    ⟨fun u ↦ (MvPolynomial.sphereEval q u : ℂ),
      Complex.continuous_ofReal.comp (MvPolynomial.sphereEval q).continuous⟩
  rw [MeasureTheory.L2.inner_def]
  have hcongr : (fun u : HyperSphere ↦
        ⟪(ContinuousMap.toLp 2 hyperSphereMeasure ℂ ⟨B.Y K, B.continuous K⟩) u,
          (ContinuousMap.toLp 2 hyperSphereMeasure ℂ qC) u⟫_ℂ) =ᵐ[hyperSphereMeasure]
      fun u : HyperSphere ↦
        Complex.ofRealCLM (MvPolynomial.sphereEval (B.polyRe K) u *
          MvPolynomial.sphereEval q u) +
        (-Complex.I) * Complex.ofRealCLM (MvPolynomial.sphereEval (B.polyIm K) u *
          MvPolynomial.sphereEval q u) := by
    filter_upwards [(⟨B.Y K, B.continuous K⟩ : C(HyperSphere, ℂ)).coeFn_toLp
        (p := 2) (𝕜 := ℂ) hyperSphereMeasure,
      qC.coeFn_toLp (p := 2) (𝕜 := ℂ) hyperSphereMeasure] with u hu1 hu2
    rw [hu1, hu2, RCLike.inner_apply']
    change star (B.Y K u) * (MvPolynomial.sphereEval q u : ℂ) = _
    rw [B.Y_eq K u]
    simp only [Complex.ofRealCLM_apply, MvPolynomial.sphereEval_apply]
    rw [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I]
    push_cast; ring
  rw [integral_congr_ae hcongr,
    integral_add (Complex.ofRealCLM.integrable_comp hre_int)
      ((Complex.ofRealCLM.integrable_comp him_int).const_mul _),
    integral_const_mul, Complex.ofRealCLM.integral_comp_comm hre_int,
    Complex.ofRealCLM.integral_comp_comm him_int, hre, him, map_zero, mul_zero, add_zero]

private lemma exists_deg_zero_mode_const :
    ∃ (K₀ : ℕ) (c₀ : ℂ), c₀ ≠ 0 ∧ completeHypersphericalHarmonics.deg K₀ = 0 ∧
      ∀ u : HyperSphere, completeHypersphericalHarmonics.Y K₀ u = c₀ := by
  let B := completeHypersphericalHarmonics
  let oneC : C(HyperSphere, ℂ) :=
    ⟨fun u ↦ (MvPolynomial.sphereEval (1 : MvPolynomial (Fin 6) ℝ) u : ℂ),
      Complex.continuous_ofReal.comp (MvPolynomial.sphereEval 1).continuous⟩
  let oneLp : Lp ℂ 2 hyperSphereMeasure := ContinuousMap.toLp 2 hyperSphereMeasure ℂ oneC
  have hne0 : oneLp ≠ 0 := fun h0 ↦ by
    have hL2 : (⟪oneLp, oneLp⟫_ℂ).re = hyperSphereMeasure.real Set.univ := by
      rw [MeasureTheory.L2.inner_def]
      have hcongr : (fun u : HyperSphere ↦ ⟪oneLp u, oneLp u⟫_ℂ) =ᵐ[hyperSphereMeasure]
          fun _ : HyperSphere ↦ (1 : ℂ) := by
        filter_upwards [oneC.coeFn_toLp (p := 2) (𝕜 := ℂ) hyperSphereMeasure] with u hu
        rw [hu]; simp [oneC]
      rw [integral_congr_ae hcongr, integral_const, Complex.real_smul, mul_one, Complex.ofReal_re]
    rw [h0, inner_zero_left, Complex.zero_re] at hL2
    have hpos : (0 : ℝ) < hyperSphereMeasure.real Set.univ := by
      rw [Measure.real_def]
      exact ENNReal.toReal_pos (isOpen_univ.measure_pos hyperSphereMeasure
        ⟨⟨EuclideanSpace.single 0 1, by simp⟩, Set.mem_univ _⟩).ne' (measure_ne_top _ _)
    linarith
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, ⟪ContinuousMap.toLp 2 hyperSphereMeasure ℂ
      ⟨B.Y K₀, B.continuous K₀⟩, oneLp⟫_ℂ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne0 (completeHypersphericalHarmonics_complete oneLp hall)
  have hdeg0 : B.deg K₀ = 0 := by
    by_contra hne
    exact hK₀ (inner_harmonic_ofReal_zero B K₀
      (MvPolynomial.mem_harmonicSubmodule_iff.mpr ⟨MvPolynomial.isHomogeneous_C _ 1, by
        rw [MvPolynomial.laplacian_apply]; simp⟩) hne)
  have hom_const : ∀ (p : MvPolynomial (Fin 6) ℝ), p.IsHomogeneous 0 →
      ∀ x : Fin 6 → ℝ, MvPolynomial.eval x p = p.coeff 0 := fun p hp x ↦ by
    conv_lhs => rw [← p.support_sum_monomial_coeff]
    rw [map_sum, Finset.sum_eq_single (0 : Fin 6 →₀ ℕ)]
    · simp
    · intro d hd hd0
      have hd_zero : d = 0 := Finsupp.ext fun i ↦ Finset.sum_eq_zero_iff.mp
        (by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using
          hp (MvPolynomial.mem_support_iff.mp hd)) i (Finset.mem_univ i)
      exact (hd0 hd_zero).elim
    · intro h0; simp [MvPolynomial.notMem_support_iff.mp h0]
  have hre0 := (MvPolynomial.mem_harmonicSubmodule_iff.mp (hdeg0 ▸ B.polyRe_mem K₀)).1
  have him0 := (MvPolynomial.mem_harmonicSubmodule_iff.mp (hdeg0 ▸ B.polyIm_mem K₀)).1
  let c₀ : ℂ := ((B.polyRe K₀).coeff 0 : ℂ) + Complex.I * ((B.polyIm K₀).coeff 0 : ℂ)
  have hc₀_eq : ∀ u : HyperSphere, B.Y K₀ u = c₀ := fun u ↦ by
    rw [B.Y_eq K₀ u, hom_const _ hre0, hom_const _ him0]
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
    have hnorm := B.orthonormal K₀ K₀; simp only [↓reduceIte] at hnorm
    rw [integral_eq_zero_of_ae (Eventually.of_forall fun u ↦ by simp [hc₀_eq u, h0])] at hnorm
    exact zero_ne_one hnorm
  exact ⟨K₀, c₀, hc₀_ne, hdeg0, hc₀_eq⟩

private noncomputable def diffNormSqPoly : MvPolynomial (Fin 6) ℝ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 -
    MvPolynomial.X 3 ^ 2 - MvPolynomial.X 4 ^ 2 - MvPolynomial.X 5 ^ 2

private lemma diffNormSqPoly_mem_harmonic :
    diffNormSqPoly ∈ MvPolynomial.harmonicSubmodule (Fin 6) ℝ 2 := by
  rw [MvPolynomial.mem_harmonicSubmodule_iff]
  refine ⟨?_, ?_⟩
  · dsimp [diffNormSqPoly]
    refine (((((MvPolynomial.isHomogeneous_X_pow (0 : Fin 6) 2).add ?_).add ?_).sub ?_).sub
      ?_).sub ?_ <;> exact MvPolynomial.isHomogeneous_X_pow _ 2
  · rw [MvPolynomial.laplacian_apply, Fin.sum_univ_six]
    have hpd : ∀ (j k : Fin 6), MvPolynomial.pderiv j (MvPolynomial.X k ^ 2 :
        MvPolynomial (Fin 6) ℝ) = if j = k then 2 * MvPolynomial.X k else 0 := fun j k ↦ by
      rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
      by_cases h : j = k
      · subst h; simp
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h, Pi.single_eq_of_ne (Ne.symm h), mul_zero]
    have h2 : ∀ j k : Fin 6, MvPolynomial.pderiv j (2 * MvPolynomial.X k :
        MvPolynomial (Fin 6) ℝ) = if j = k then 2 else 0 := fun j k ↦ by
      rw [MvPolynomial.pderiv_mul, show (MvPolynomial.pderiv j) (2 : MvPolynomial (Fin 6) ℝ) = 0
          from (MvPolynomial.pderiv j).map_natCast 2, zero_mul, zero_add, MvPolynomial.pderiv_X]
      by_cases h : j = k
      · subst h; simp
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h, Pi.single_eq_of_ne (Ne.symm h), mul_zero]
    have hp2 : ∀ i : Fin 6, MvPolynomial.pderiv i (MvPolynomial.pderiv i diffNormSqPoly) =
        if i.1 < 3 then (2 : MvPolynomial (Fin 6) ℝ) else -2 := fun i ↦ by
      dsimp [diffNormSqPoly]; simp only [Derivation.map_sub, Derivation.map_add, hpd]
      fin_cases i <;> simp [h2]
    simp_rw [hp2]; norm_num

private lemma sphereEval_diffNormSqPoly (u : HyperSphere) :
    MvPolynomial.sphereEval diffNormSqPoly u =
      ‖jacobiX (u : ConfigSpace)‖ ^ 2 - ‖jacobiY (u : ConfigSpace)‖ ^ 2 := by
  rw [MvPolynomial.sphereEval_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_three]
  dsimp [diffNormSqPoly]
  simp only [map_sub, map_add, map_pow, MvPolynomial.eval_X, sq_abs, jacobiX_apply, jacobiY_apply]
  change (u : ConfigSpace) 0 ^ 2 + (u : ConfigSpace) 1 ^ 2 + (u : ConfigSpace) 2 ^ 2 -
      (u : ConfigSpace) 3 ^ 2 - (u : ConfigSpace) 4 ^ 2 - (u : ConfigSpace) 5 ^ 2 =
    ((u : ConfigSpace) 0 ^ 2 + (u : ConfigSpace) 1 ^ 2 + (u : ConfigSpace) 2 ^ 2) -
      ((u : ConfigSpace) 3 ^ 2 + (u : ConfigSpace) 4 ^ 2 + (u : ConfigSpace) 5 ^ 2)
  ring

private lemma integral_sphereEval_diffNormSqPoly_div_jacobiX_neg :
    ∫ u : HyperSphere, MvPolynomial.sphereEval diffNormSqPoly u / ‖jacobiX (u : ConfigSpace)‖
      ∂hyperSphereMeasure < 0 := by
  let emb : ConfigSpace ≃ᵐ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
    jacobiSplit.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 _).symm
  have hmp : MeasurePreserving emb volume volume :=
    (jacobiSplit.measurePreserving).trans
      (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
  let g : ℤ → ℤ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ := fun a b p ↦
    (‖p.1‖ ^ a * Real.exp (-‖p.1‖ ^ 2)) * (‖p.2‖ ^ b * Real.exp (-‖p.2‖ ^ 2))
  let F₁ : ConfigSpace → ℝ := g 1 0 ∘ emb
  let F₂ : ConfigSpace → ℝ := g (-1) 2 ∘ emb
  have hg_int : ∀ a b : ℤ, (-1 : ℝ) < (2 + a : ℤ) → (-1 : ℝ) < (2 + b : ℤ) →
      Integrable (g a b ∘ emb) volume := fun a b ha hb ↦ by
    refine (hmp.integrable_comp_emb emb.measurableEmbedding).mpr ?_
    rw [Measure.volume_eq_prod]
    exact (integrable_threeD_norm_zpow_mul_exp_neg_sq a ha).mul_prod
      (integrable_threeD_norm_zpow_mul_exp_neg_sq b hb)
  have hF1_int : Integrable F₁ volume := hg_int 1 0 (by norm_num) (by norm_num)
  have hF2_int : Integrable F₂ volume := hg_int (-1) 2 (by norm_num) (by norm_num)
  let F : ConfigSpace → ℝ := fun X ↦
    Real.exp (-‖X‖ ^ 2) * (‖jacobiX X‖ ^ 2 - ‖jacobiY X‖ ^ 2) / ‖jacobiX X‖
  have hF_ae : F =ᵐ[volume] fun X ↦ F₁ X - F₂ X := by
    have hnull : volume {X : ConfigSpace | jacobiX X = 0} = 0 := by
      have hpre : {X : ConfigSpace | jacobiX X = 0} =
          emb ⁻¹' (({0} : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ Set.univ) := by
        ext X; simp [emb, jacobiX_def, LinearIsometryEquiv.coe_toMeasurableEquiv]
      rw [hpre, hmp.measure_preimage
          (measurableSet_singleton 0 |>.prod MeasurableSet.univ).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
    rw [EventuallyEq, ae_iff]; refine measure_mono_null (fun X hX ↦ ?_) hnull
    by_contra hne
    have hx0 : ‖jacobiX X‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    have hexp : Real.exp (-‖X‖ ^ 2) =
        Real.exp (-‖jacobiX X‖ ^ 2) * Real.exp (-‖jacobiY X‖ ^ 2) := by
      rw [← Real.exp_add, norm_sq_eq_jacobi_norm_sq]; congr 1; ring
    have hg_ev : ∀ a b : ℤ, g a b (emb X) =
        (‖jacobiX X‖ ^ a * Real.exp (-‖jacobiX X‖ ^ 2)) *
          (‖jacobiY X‖ ^ b * Real.exp (-‖jacobiY X‖ ^ 2)) := fun a b ↦ by
      simp [g, emb, jacobiX_def, jacobiY_def, LinearIsometryEquiv.coe_toMeasurableEquiv]
    apply hX; dsimp [F, F₁, F₂, Function.comp_apply]
    rw [hg_ev 1 0, hg_ev (-1) 2, hexp, zpow_one, zpow_neg_one, zpow_zero, zpow_two]; field_simp
  have hF_int : Integrable F volume := (hF1_int.sub hF2_int).congr hF_ae.symm
  let ω := 3 * (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 1)
  have hg_int_val : ∀ a b : ℤ, (-1 : ℝ) < (2 + a : ℤ) → (-1 : ℝ) < (2 + b : ℤ) →
      ∫ X : ConfigSpace, (g a b ∘ emb) X = ω ^ 2 * ((1 / 4 : ℝ) *
        Real.Gamma (((2 + a : ℤ) + 1 : ℝ) / 2) *
          Real.Gamma (((2 + b : ℤ) + 1 : ℝ) / 2)) := fun a b ha hb ↦ by
    rw [Function.comp_def, hmp.integral_comp' (g a b), Measure.volume_eq_prod,
      integral_prod_mul (f := fun x : EuclideanSpace ℝ (Fin 3) ↦
        ‖x‖ ^ a * Real.exp (-‖x‖ ^ 2)) (g := fun y : EuclideanSpace ℝ (Fin 3) ↦
        ‖y‖ ^ b * Real.exp (-‖y‖ ^ 2)),
      integral_ball_rpow_mul_exp_neg_sq a ha, integral_ball_rpow_mul_exp_neg_sq b hb]
    dsimp [ω]; ring
  have hI1 : ∫ X : ConfigSpace, F₁ X = ω ^ 2 * ((1 / 4 : ℝ) * Real.Gamma (3 / 2 : ℝ)) := by
    rw [hg_int_val 1 0 (by norm_num) (by norm_num),
      show ((2 + (1 : ℤ) : ℤ) + 1 : ℝ) / 2 = (1 : ℝ) + 1 by norm_num,
      show ((2 + (0 : ℤ) : ℤ) + 1 : ℝ) / 2 = 3 / 2 by norm_num,
      Real.Gamma_add_one one_ne_zero, Real.Gamma_one]; ring
  have hI2 : ∫ X : ConfigSpace, F₂ X = ω ^ 2 * ((3 / 8 : ℝ) * Real.Gamma (3 / 2 : ℝ)) := by
    rw [hg_int_val (-1) 2 (by norm_num) (by norm_num),
      show ((2 + (-1 : ℤ) : ℤ) + 1 : ℝ) / 2 = 1 by norm_num,
      show ((2 + (2 : ℤ) : ℤ) + 1 : ℝ) / 2 = (3 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0), Real.Gamma_one]; ring
  have hball_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 1) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos
      (isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
      measure_ball_lt_top.ne
  have hgam_pos : 0 < Real.Gamma (3 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hF_neg : ∫ X : ConfigSpace, F X < 0 := by
    rw [integral_congr_ae hF_ae, integral_sub hF1_int hF2_int, hI1, hI2]
    have hcoeff_pos : 0 < ω ^ 2 * Real.Gamma (3 / 2 : ℝ) := by dsimp [ω]; positivity
    nlinarith
  have hpolar_eq : ∫ X : ConfigSpace, F X =
      (∫ r : ℝ in Ioi 0, r ^ (6 : ℝ) * Real.exp (-r ^ (2 : ℝ))) *
        ∫ u : HyperSphere, MvPolynomial.sphereEval diffNormSqPoly u / ‖jacobiX (u : ConfigSpace)‖
          ∂hyperSphereMeasure := by
    rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere F hF_int, finrank_euclideanSpace_fin,
      hyperSphereMeasure_def, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := Set.mem_Ioi.mp hr
    have hfu : ∀ u : HyperSphere, F (r • (u : ConfigSpace)) = (r * Real.exp (-r ^ 2)) *
        (MvPolynomial.sphereEval diffNormSqPoly u / ‖jacobiX (u : ConfigSpace)‖) := fun u ↦ by
      dsimp [F]
      rw [sphereEval_diffNormSqPoly, norm_smul, mem_sphere_zero_iff_norm.mp u.2, mul_one,
        Real.norm_of_nonneg hr0.le, jacobiX_smul, jacobiY_smul, norm_smul, norm_smul,
        Real.norm_of_nonneg hr0.le]
      by_cases hx0 : ‖jacobiX (u : ConfigSpace)‖ = 0 <;> [simp [hx0]; field_simp]
    rw [integral_congr_ae (Eventually.of_forall hfu), integral_const_mul, smul_eq_mul,
      ← mul_assoc]
    congr 1; rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_two,
      show (6 - 1 : ℕ) = 5 by norm_num]; ring
  rw [hpolar_eq, integral_rpow_mul_exp_neg_rpow two_pos (by norm_num : (-1 : ℝ) < 6)] at hF_neg
  have hrad_pos : 0 < (1 / 2 : ℝ) * Real.Gamma ((6 + 1) / 2) :=
    mul_pos (by norm_num) (Real.Gamma_pos_of_pos (by norm_num))
  nlinarith

/-- Existence of a genuine two-channel three-body Coulomb configuration whose charge matrix
$\mathbb{C}$ fails to commute with the centrifugal matrix $\mathbb{L}$ (`[C, L] ≠ 0`, Section 3
lines 369–370) and possesses strictly distinct eigenvalues. -/
theorem exists_noncommuting_threeBody_coulomb_twoChannel :
    ∃ (K₀ K₁ : ℕ),
      completeHypersphericalHarmonics.deg K₀ = 0 ∧
      completeHypersphericalHarmonics.deg K₁ = 2 ∧
      K₀ ≠ K₁ ∧
      let modes : Fin 2 → ℕ := ![K₀, K₁]
      let deg : Fin 2 → ℕ := fun i ↦ completeHypersphericalHarmonics.deg (modes i)
      let C := coulombChargeMatrix canonicalJacobiFrame completeHypersphericalHarmonics
        ![1, 0, 0] modes
      let L := centrifugalMatrix deg
      C.IsHermitian ∧
      C * L ≠ L * C ∧
      (coulombChargeMatrix_isHermitian canonicalJacobiFrame completeHypersphericalHarmonics
          ![1, 0, 0] modes).eigenvalues 0 ≠
        (coulombChargeMatrix_isHermitian canonicalJacobiFrame completeHypersphericalHarmonics
          ![1, 0, 0] modes).eigenvalues 1 := by
  let B := completeHypersphericalHarmonics
  let b := completeHypersphericalHilbertBasis
  obtain ⟨K₀, c₀, hc₀_ne, hdeg₀, hY₀⟩ := exists_deg_zero_mode_const
  let f₂C : C(HyperSphere, ℂ) :=
    ⟨fun u ↦ (MvPolynomial.sphereEval diffNormSqPoly u : ℂ),
      Complex.continuous_ofReal.comp (MvPolynomial.sphereEval diffNormSqPoly).continuous⟩
  let f₂Lp : Lp ℂ 2 hyperSphereMeasure := ContinuousMap.toLp 2 hyperSphereMeasure ℂ f₂C
  have hg_meas : Measurable
      (fun u : HyperSphere ↦ ((‖jacobiX (u : ConfigSpace)‖⁻¹ : ℝ) : ℂ)) := by
    have hsplit : Continuous (fun X : ConfigSpace ↦ jacobiX X) := by
      have hc := ((WithLp.prod_continuous_ofLp 2 (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).comp jacobiSplit.isometry.continuous).fst
      simpa [funext fun X ↦ (jacobiX_def X).symm] using hc
    exact Complex.continuous_ofReal.measurable.comp
      (continuous_norm.comp (hsplit.comp continuous_subtype_val)).measurable.inv
  have hg_mem : MemLp (fun u : HyperSphere ↦ ((‖jacobiX (u : ConfigSpace)‖⁻¹ : ℝ) : ℂ)) 2
      hyperSphereMeasure := by
    rw [MeasureTheory.memLp_two_iff_integrable_sq_norm hg_meas.aestronglyMeasurable]
    have heq : (fun u : HyperSphere ↦ ‖((‖jacobiX (u : ConfigSpace)‖⁻¹ : ℝ) : ℂ)‖ ^ 2) =
        fun u : HyperSphere ↦ (‖jacobiX (u : ConfigSpace)‖)⁻¹ ^ 2 := by
      ext u; rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    rw [heq]; exact integrable_inv_jacobiX_sq_on_sphere
  let gLp : Lp ℂ 2 hyperSphereMeasure := hg_mem.toLp _
  have hinner_gf_ne : ⟪gLp, f₂Lp⟫_ℂ ≠ 0 := by
    have hreal : Integrable (fun u : HyperSphere ↦
        MvPolynomial.sphereEval diffNormSqPoly u / ‖jacobiX (u : ConfigSpace)‖)
        hyperSphereMeasure := by
      obtain ⟨M, _, hM⟩ := isCompact_univ.exists_isMaxOn
        ⟨⟨EuclideanSpace.single 0 1, by simp⟩, Set.mem_univ _⟩
        (MvPolynomial.sphereEval diffNormSqPoly).continuous.norm.continuousOn
      exact (integrable_inv_jacobiX_on_sphere.bdd_mul
        (MvPolynomial.sphereEval diffNormSqPoly).continuous.aestronglyMeasurable
        (Eventually.of_forall fun u ↦ hM (Set.mem_univ u))).congr
        (Eventually.of_forall fun u ↦ by simp [div_eq_mul_inv])
    have hint_eq : ⟪gLp, f₂Lp⟫_ℂ =
        ((∫ u : HyperSphere, MvPolynomial.sphereEval diffNormSqPoly u /
          ‖jacobiX (u : ConfigSpace)‖ ∂hyperSphereMeasure : ℝ) : ℂ) := by
      rw [MeasureTheory.L2.inner_def]
      have hcongr : (fun u : HyperSphere ↦ ⟪gLp u, f₂Lp u⟫_ℂ) =ᵐ[hyperSphereMeasure]
          fun u : HyperSphere ↦ Complex.ofRealCLM
            (MvPolynomial.sphereEval diffNormSqPoly u / ‖jacobiX (u : ConfigSpace)‖) := by
        filter_upwards [hg_mem.coeFn_toLp,
          f₂C.coeFn_toLp (p := 2) (𝕜 := ℂ) hyperSphereMeasure] with u hu1 hu2
        rw [hu1, hu2, RCLike.inner_apply', Complex.conj_ofReal]
        dsimp [f₂C]
        rw [← Complex.ofReal_mul, div_eq_mul_inv, mul_comm]
      rw [integral_congr_ae hcongr, Complex.ofRealCLM.integral_comp_comm hreal,
        Complex.ofRealCLM_apply]
    rw [hint_eq]
    exact Complex.ofReal_ne_zero.mpr integral_sphereEval_diffNormSqPoly_div_jacobiX_neg.ne
  have hhasSum : HasSum (fun K : ℕ ↦ ⟪b K, f₂Lp⟫_ℂ * ⟪gLp, b K⟫_ℂ) ⟪gLp, f₂Lp⟫_ℂ := by
    refine ((innerSL ℂ gLp).hasSum (b.hasSum_repr f₂Lp)).congr_fun fun K ↦ ?_
    change ⟪b K, f₂Lp⟫_ℂ * ⟪gLp, b K⟫_ℂ = ⟪gLp, (b.repr f₂Lp K) • b K⟫_ℂ
    rw [inner_smul_right, b.repr_apply_apply f₂Lp K]
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℕ, ⟪b K₁, f₂Lp⟫_ℂ * ⟪gLp, b K₁⟫_ℂ ≠ 0 := by
    by_contra hall; push Not at hall
    rw [funext hall] at hhasSum; exact hinner_gf_ne (hhasSum.unique hasSum_zero)
  have hK₁_deg_eq : B.deg K₁ = 2 := by
    by_contra hne
    have hbK₁ : ⟪b K₁, f₂Lp⟫_ℂ = 0 := by
      change ⟪completeHypersphericalHilbertBasis K₁, f₂Lp⟫_ℂ = 0
      rw [completeHypersphericalHilbertBasis_apply]
      exact inner_harmonic_ofReal_zero B K₁ diffNormSqPoly_mem_harmonic hne
    rw [hbK₁, zero_mul] at hK₁; exact hK₁ rfl
  have hinner_gK₁_ne : ⟪gLp, b K₁⟫_ℂ ≠ 0 := right_ne_zero_of_mul hK₁
  have hC01_ne : coulombChargeEntry canonicalJacobiFrame B ![1, 0, 0] K₀ K₁ ≠ 0 := by
    rw [coulombChargeEntry_def, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Nat.succ_eq_add_one, Nat.reduceAdd,
      Fin.succ_zero_eq_one, Function.comp_apply, Complex.ofReal_one, one_mul,
      Complex.ofReal_zero, zero_mul, add_zero]
    have hgb_eq : ∫ u : HyperSphere, (star (B.Y K₀ u) * B.Y K₁ u) /
          (Real.cos (hyperangle (jacobiXβ canonicalJacobiFrame 0 u)
            (jacobiYβ canonicalJacobiFrame 0 u)) : ℂ) ∂hyperSphereMeasure =
        star c₀ * ⟪gLp, b K₁⟫_ℂ := by
      have hcongr1 : (fun u : HyperSphere ↦ (star (B.Y K₀ u) * B.Y K₁ u) /
            (Real.cos (hyperangle (jacobiXβ canonicalJacobiFrame 0 u)
              (jacobiYβ canonicalJacobiFrame 0 u)) : ℂ)) =
          fun u : HyperSphere ↦
            star c₀ * (((‖jacobiX (u : ConfigSpace)‖⁻¹ : ℝ) : ℂ) * B.Y K₁ u) := by
        ext u
        rw [hY₀ u, (cos_sin_hyperangle_on_sphere canonicalJacobiFrame 0 u).1, jacobiXβ_zero,
          div_eq_mul_inv, ← Complex.ofReal_inv]
        ring
      rw [hcongr1, integral_const_mul, MeasureTheory.L2.inner_def]
      congr 1; refine integral_congr_ae ?_
      have hb_coe : b K₁ = ContinuousMap.toLp 2 hyperSphereMeasure ℂ ⟨B.Y K₁, B.continuous K₁⟩ :=
        completeHypersphericalHilbertBasis_apply K₁
      filter_upwards [hg_mem.coeFn_toLp, hb_coe ▸
          (⟨B.Y K₁, B.continuous K₁⟩ : C(HyperSphere, ℂ)).coeFn_toLp
            (p := 2) (𝕜 := ℂ) hyperSphereMeasure] with u hu1 hu2
      rw [hu1, hu2, RCLike.inner_apply', Complex.conj_ofReal]
      rfl
    rw [hgb_eq]
    exact mul_ne_zero (star_ne_zero.mpr hc₀_ne) hinner_gK₁_ne
  have hK₀_ne_K₁ : K₀ ≠ K₁ := fun h ↦ by rw [h, hK₁_deg_eq] at hdeg₀; norm_num at hdeg₀
  refine ⟨K₀, K₁, hdeg₀, hK₁_deg_eq, hK₀_ne_K₁, ?_⟩
  dsimp only
  let modes : Fin 2 → ℕ := ![K₀, K₁]
  let deg : Fin 2 → ℕ := fun i ↦ B.deg (modes i)
  let C := coulombChargeMatrix canonicalJacobiFrame B ![1, 0, 0] modes
  let L := centrifugalMatrix deg
  have hC : C.IsHermitian :=
    coulombChargeMatrix_isHermitian canonicalJacobiFrame B ![1, 0, 0] modes
  have hCL_ne : C * L ≠ L * C := fun hcomm ↦ by
    have h01 := congrFun (congrFun hcomm 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, L, centrifugalMatrix_apply_same,
      centrifugalMatrix_apply_ne deg (by decide : (0 : Fin 2) ≠ 1),
      mul_zero, zero_mul, add_zero, zero_add] at h01
    have hL_diff : ((hyperEll (deg 1) * (hyperEll (deg 1) + 1) : ℝ) : ℂ) -
        ((hyperEll (deg 0) * (hyperEll (deg 0) + 1) : ℝ) : ℂ) ≠ 0 := by
      change ((hyperEll (B.deg K₁) * (hyperEll (B.deg K₁) + 1) : ℝ) : ℂ) -
        ((hyperEll (B.deg K₀) * (hyperEll (B.deg K₀) + 1) : ℝ) : ℂ) ≠ 0
      rw [hdeg₀, hK₁_deg_eq, hyperEll_def, hyperEll_def]
      norm_num [← Complex.ofReal_sub]
    have hmul0 : C 0 1 * (((hyperEll (deg 1) * (hyperEll (deg 1) + 1) : ℝ) : ℂ) -
        ((hyperEll (deg 0) * (hyperEll (deg 0) + 1) : ℝ) : ℂ)) = 0 := by
      linear_combination h01
    rcases mul_eq_zero.mp hmul0 with hC01 | hL0
    · exact hC01_ne (by simpa [C, coulombChargeMatrix_apply, modes] using hC01)
    · exact hL_diff hL0
  have heig_ne : hC.eigenvalues 0 ≠ hC.eigenvalues 1 := fun heq ↦ by
    have hdiag_scalar : Matrix.diagonal (RCLike.ofReal ∘ hC.eigenvalues) =
        (hC.eigenvalues 0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Function.comp_def, heq]
    have hC_scalar : C = (hC.eigenvalues 0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      calc C = (Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) hC.eigenvectorUnitary)
            (Matrix.diagonal (RCLike.ofReal ∘ hC.eigenvalues)) := hC.spectral_theorem
        _ = (Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) hC.eigenvectorUnitary)
              ((hC.eigenvalues 0 : ℂ) • 1) := by rw [hdiag_scalar]
        _ = (hC.eigenvalues 0 : ℂ) • 1 := by rw [map_smul, map_one]
    have hC01_zero : C 0 1 = 0 := by rw [hC_scalar]; simp
    exact hC01_ne (by simpa [C, coulombChargeMatrix_apply, modes] using hC01_zero)
  exact ⟨hC, hCL_ne, heig_ne⟩

end Papers.arxiv_2206_07374
