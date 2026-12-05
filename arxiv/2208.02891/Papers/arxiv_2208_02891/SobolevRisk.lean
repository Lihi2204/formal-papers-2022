module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jebalia, Abderrazek Karoui, "A
   Stable Jacobi polynomials based least squares regression estimator associated with an ANOVA
   decomposition model", arXiv:2208.02891, https://arxiv.org/abs/2208.02891. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02891.Defs
public import Papers.arxiv_2208_02891.WeightedSobolev

import Papers.arxiv_2208_02891.L2Risk
import Papers.arxiv_2208_02891.QualityL2
import Papers.arxiv_2208_02891.QualityLInf
import Papers.arxiv_2208_02891.Stability

/-!
# Sobolev `L²`-Risk Corollaries (`arXiv:2208.02891`)

This module formalizes the combined Sobolev `L²`-risk corollaries of Remark 3
(lines 1424–1428) of `arXiv:2208.02891` under standard Lean axioms, combining Theorem 2 with
Theorem 3, the
dominance rate estimate, and the strict rate bound under Remark 3's hypothesis (which implies
the dominance bound).

## Main declarations

* `Papers.arxiv_2208_02891.expected_weightedL2NormSq_sub_truncEstimator_sobolev_le`:
  Sobolev `L²`-risk corollary combining Theorem 2 and Theorem 3.
* `Papers.arxiv_2208_02891.expected_weightedL2NormSq_sub_truncEstimator_sobolev_of_dom_le`:
  Sobolev `L²`-risk corollary combining Theorem 2 and the dominance estimate
  `weightedL2NormComplex_sub_jacobiProj_of_dom_le`.
* `Papers.arxiv_2208_02891.expected_weightedL2NormSq_sub_truncEstimator_sobolev_remark3`:
  Remark 3 strict rate corollary combining Theorem 2 and Theorem 3 under Remark 3's literal
  hypothesis, which implies the dominance bound.

## Source correspondence

* `Paper1_Jebalia_Karoui_2022.tex` (lines 1424–1428):
  Remark 3 (`L²`-risk combination with Theorem 2).
-/

public section

namespace Papers.arxiv_2208_02891

open MeasureTheory

noncomputable section

/-- Remark 3 Sobolev `L²`-risk corollary (lines 1426–1428): combining Theorem 2 with the
weighted `L²` bound of Theorem 3. -/
theorem expected_weightedL2NormSq_sub_truncEstimator_sobolev_le {d : ℕ} (hd : 1 ≤ d)
    {α s : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) (hs : 0 < s) {Ω : Type*} :
    ∃ C > 0, ∀ [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {N m n : ℕ}, 1 ≤ m → m ≤ d → m ≤ N → 0 < n → (m : ℝ) + 1 < s + (d : ℝ) / 2 →
      ∀ {δ K_f σ : ℝ}, 0 < δ → δ < 1 → 0 ≤ K_f →
      ∀ {f : UnitAddTorus (Fin d) → ℂ}, Continuous f →
        (∀ z : UnitAddTorus (Fin d), (f z).im = 0) →
        MemWeightedSobolev d (s + (d : ℝ) / 2) f →
        (∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) →
          |(f (torusEmbed d x)).re| ≤ K_f) →
      ∀ {X : Fin n → Ω → Fin d → ℝ} {ε : Fin n → Ω → ℝ},
        ProbabilityTheory.iIndepFun X P →
        ProbabilityTheory.iIndepFun ε P →
        ProbabilityTheory.IndepFun (fun ω p ↦ X p ω) (fun ω p ↦ ε p ω) P →
        (∀ p, Measurable (X p)) →
        (∀ p, P.map (X p) = prodJacobiProbMeasure d α) →
        (∀ p, Measurable (ε p)) →
        (∀ p, Integrable (fun ω ↦ ε p ω ^ 2) P) →
        (∀ p, ∫ ω, ε p ω ∂P = 0) →
        (∀ p, ∫ ω, ε p ω ^ 2 ∂P = σ ^ 2) →
      ∫ ω, weightedL2NormSq d α
          (fun x ↦ (f (torusEmbed d x)).re - truncEstimator K_f d N m n α
            (fun p ↦ X p ω) (fun p ↦ (f (torusEmbed d (X p ω))).re + ε p ω) x) ∂P ≤
        4 * K_f ^ 2 * (hAlpha α 0) ^ d * (MDim N m d : ℝ) *
          Real.exp (-(δ ^ 2) * (n : ℝ) / (2 * (DConst N α) ^ (2 * m) * (MDim N m d : ℝ))) +
        (MDim N m d : ℝ) / ((n : ℝ) * (1 - δ) ^ 2) *
          ((DConst N α) ^ (2 * m) *
            (C * (2 ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1)) * sobolevNorm d (s + (d : ℝ) / 2) f +
              ((m : ℝ) * (torusL2Norm d f + sobolevNorm d (s + (d : ℝ) / 2) f) /
                (s + (d : ℝ) / 2 - m)) *
                (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
                ((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m)) ^ 2) +
            σ ^ 2 * (hAlpha α 0) ^ d) +
        C * (2 ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1)) * sobolevNorm d (s + (d : ℝ) / 2) f +
          ((m : ℝ) * (torusL2Norm d f + sobolevNorm d (s + (d : ℝ) / 2) f) /
            (s + (d : ℝ) / 2 - m)) *
            (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
            ((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m)) ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := weightedL2Norm_sub_jacobiProjReal_le hd hα hs
  refine ⟨C₀ ^ 2, sq_pos_of_pos hC₀_pos, ?_⟩
  intro _ P _ N m n hm hmd hmN hn hmr δ K_f σ hδ0 hδ1 hK f hf_cont hf_im hf_sob hf_bdd
    X ε hX_ind hε_ind hXε_ind hX_meas hX_law hε_meas hε_sq_int hε_mean hε_var
  let f_r : (Fin d → ℝ) → ℝ := fun x ↦ (f (torusEmbed d x)).re
  have hf_meas : Measurable f_r :=
    (Complex.continuous_re.comp (hf_cont.comp (continuous_torusEmbed d))).measurable
  have hrisk := expected_weightedL2NormSq_sub_truncEstimator_le hm hmd hmN hn hα hδ0 hδ1 hK
    hf_meas hf_bdd hX_ind hε_ind hXε_ind hX_meas hX_law hε_meas hε_sq_int hε_mean hε_var
  have hbias_norm := hC₀ m N hm hmd hmN hmr f hf_cont hf_im hf_sob
  let g : (Fin d → ℝ) → ℝ := fun x ↦ f_r x - jacobiProjReal N m α f_r x
  have hg_sq : weightedL2NormSq d α g = (weightedL2Norm d α g) ^ 2 := by
    rw [weightedL2Norm_def, Real.sq_sqrt]
    rw [weightedL2NormSq_def]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hbias_sq : weightedL2NormSq d α g ≤ C₀ ^ 2 *
      (2 ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1)) * sobolevNorm d (s + (d : ℝ) / 2) f +
        ((m : ℝ) * (torusL2Norm d f + sobolevNorm d (s + (d : ℝ) / 2) f) /
          (s + (d : ℝ) / 2 - m)) *
          (2 + (m : ℝ) / ((N : ℝ) + 1)) ^ d *
          ((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m)) ^ 2 := by
    have hnn : 0 ≤ weightedL2Norm d α g := by
      rw [weightedL2Norm_def]; exact Real.sqrt_nonneg _
    have hsq := pow_le_pow_left₀ hnn hbias_norm 2
    rwa [← hg_sq, mul_pow] at hsq
  have hD_nn : 0 ≤ (DConst N α) ^ (2 * m) :=
    pow_nonneg (zero_le_one.trans (one_le_DConst hα (Or.inl (hm.trans hmN)))) _
  refine hrisk.trans ?_
  gcongr

/-- Sobolev `L²`-risk corollary under the dominance bound
`2 ^ (-(s + d/2) * (m + 1)) ≤ (m / (N + 1)) ^ (s + d/2 - m)`, combining Theorem 2 with
`weightedL2NormComplex_sub_jacobiProj_of_dom_le`. -/
theorem expected_weightedL2NormSq_sub_truncEstimator_sobolev_of_dom_le {d : ℕ} (hd : 1 ≤ d)
    {α s : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) (hs : 0 < s) {Ω : Type*} :
    ∃ C > 0, ∀ [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {N m n : ℕ}, 1 ≤ m → m ≤ d → m ≤ N → 0 < n → (m : ℝ) + 1 < s + (d : ℝ) / 2 →
      (2 : ℝ) ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1)) ≤
        ((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m) →
      ∀ {δ K_f σ : ℝ}, 0 < δ → δ < 1 → 0 ≤ K_f →
      ∀ {f : UnitAddTorus (Fin d) → ℂ}, Continuous f →
        (∀ z : UnitAddTorus (Fin d), (f z).im = 0) →
        MemWeightedSobolev d (s + (d : ℝ) / 2) f →
        (∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) →
          |(f (torusEmbed d x)).re| ≤ K_f) →
      ∀ {X : Fin n → Ω → Fin d → ℝ} {ε : Fin n → Ω → ℝ},
        ProbabilityTheory.iIndepFun X P →
        ProbabilityTheory.iIndepFun ε P →
        ProbabilityTheory.IndepFun (fun ω p ↦ X p ω) (fun ω p ↦ ε p ω) P →
        (∀ p, Measurable (X p)) →
        (∀ p, P.map (X p) = prodJacobiProbMeasure d α) →
        (∀ p, Measurable (ε p)) →
        (∀ p, Integrable (fun ω ↦ ε p ω ^ 2) P) →
        (∀ p, ∫ ω, ε p ω ∂P = 0) →
        (∀ p, ∫ ω, ε p ω ^ 2 ∂P = σ ^ 2) →
      ∫ ω, weightedL2NormSq d α
          (fun x ↦ (f (torusEmbed d x)).re - truncEstimator K_f d N m n α
            (fun p ↦ X p ω) (fun p ↦ (f (torusEmbed d (X p ω))).re + ε p ω) x) ∂P ≤
        4 * K_f ^ 2 * (hAlpha α 0) ^ d * (MDim N m d : ℝ) *
          Real.exp (-(δ ^ 2) * (n : ℝ) / (2 * (DConst N α) ^ (2 * m) * (MDim N m d : ℝ))) +
        (MDim N m d : ℝ) / ((n : ℝ) * (1 - δ) ^ 2) *
          ((DConst N α) ^ (2 * m) *
            (C * (((m : ℝ) * (torusL2Norm d f + sobolevNorm d (s + (d : ℝ) / 2) f) /
              (s + (d : ℝ) / 2 - m)) *
              (3 : ℝ) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m)) ^ 2) +
            σ ^ 2 * (hAlpha α 0) ^ d) +
        C * (((m : ℝ) * (torusL2Norm d f + sobolevNorm d (s + (d : ℝ) / 2) f) /
          (s + (d : ℝ) / 2 - m)) *
          (3 : ℝ) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m)) ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := weightedL2NormComplex_sub_jacobiProj_of_dom_le hd hα hs
  refine ⟨C₀ ^ 2, sq_pos_of_pos hC₀_pos, ?_⟩
  intro _ P _ N m n hm hmd hmN hn hmr hdom δ K_f σ hδ0 hδ1 hK f hf_cont hf_im hf_sob hf_bdd
    X ε hX_ind hε_ind hXε_ind hX_meas hX_law hε_meas hε_sq_int hε_mean hε_var
  let f_r : (Fin d → ℝ) → ℝ := fun x ↦ (f (torusEmbed d x)).re
  have hf_meas : Measurable f_r :=
    (Complex.continuous_re.comp (hf_cont.comp (continuous_torusEmbed d))).measurable
  have hrisk := expected_weightedL2NormSq_sub_truncEstimator_le hm hmd hmN hn hα hδ0 hδ1 hK
    hf_meas hf_bdd hX_ind hε_ind hXε_ind hX_meas hX_law hε_meas hε_sq_int hε_mean hε_var
  have hcomplex := hC₀ m N hm hmd hmN hmr hdom f hf_cont hf_sob
  have hα' : -1 < α := by linarith
  let g : (Fin d → ℝ) → ℝ := fun x ↦ f_r x - jacobiProjReal N m α f_r x
  have heq_norm : weightedL2Norm d α g = weightedL2NormComplex d α
      (fun x ↦ f (torusEmbed d x) - jacobiProj N m α (fun y ↦ f (torusEmbed d y)) x) := by
    rw [← weightedL2NormComplex_ofReal]
    congr 1; ext x
    exact jacobiProjReal_sub_eq_complex_sub hα' hf_cont hf_im x
  have hbias_norm : weightedL2Norm d α g ≤
      C₀ * ((m : ℝ) * (torusL2Norm d f + sobolevNorm d (s + (d : ℝ) / 2) f) /
          (s + (d : ℝ) / 2 - m)) *
        (3 : ℝ) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m) :=
    heq_norm ▸ hcomplex
  have hg_sq : weightedL2NormSq d α g = (weightedL2Norm d α g) ^ 2 := by
    rw [weightedL2Norm_def, Real.sq_sqrt]
    rw [weightedL2NormSq_def]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hbias_sq : weightedL2NormSq d α g ≤ C₀ ^ 2 *
      (((m : ℝ) * (torusL2Norm d f + sobolevNorm d (s + (d : ℝ) / 2) f) /
        (s + (d : ℝ) / 2 - m)) *
        (3 : ℝ) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m)) ^ 2 := by
    have hnn : 0 ≤ weightedL2Norm d α g := by
      rw [weightedL2Norm_def]; exact Real.sqrt_nonneg _
    have h1 : weightedL2Norm d α g ≤ C₀ *
        (((m : ℝ) * (torusL2Norm d f + sobolevNorm d (s + (d : ℝ) / 2) f) /
          (s + (d : ℝ) / 2 - m)) *
          (3 : ℝ) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m)) := by
      linarith [hbias_norm]
    have hsq := pow_le_pow_left₀ hnn h1 2
    rwa [← hg_sq, mul_pow] at hsq
  have hD_nn : 0 ≤ (DConst N α) ^ (2 * m) :=
    pow_nonneg (zero_le_one.trans (one_le_DConst hα (Or.inl (hm.trans hmN)))) _
  refine hrisk.trans ?_
  gcongr

/-- Remark 3 Sobolev `L²`-risk corollary (lines 1424–1428): under Remark 3's strict rate
hypothesis `3 ^ d * (m / (N + 1)) ^ (m - d / 2 - s) < 2 ^ ((s + d / 2) * (m + 1))`, which
implies the dominance bound of `expected_weightedL2NormSq_sub_truncEstimator_sobolev_of_dom_le`,
Theorem 2 and Theorem 3 yield
the `O(3 ^ d (m / (N + 1)) ^ (s + d / 2 - m))` bias rate in the `L²`-risk bound. -/
theorem expected_weightedL2NormSq_sub_truncEstimator_sobolev_remark3 {d : ℕ} (hd : 1 ≤ d)
    {α s : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) (hs : 0 < s) {Ω : Type*} :
    ∃ C > 0, ∀ [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {N m n : ℕ}, 1 ≤ m → m ≤ d → m ≤ N → 0 < n → (m : ℝ) + 1 < s + (d : ℝ) / 2 →
      (3 : ℝ) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ ((m : ℝ) - (d : ℝ) / 2 - s) <
        (2 : ℝ) ^ ((s + (d : ℝ) / 2) * ((m : ℝ) + 1)) →
      ∀ {δ K_f σ : ℝ}, 0 < δ → δ < 1 → 0 ≤ K_f →
      ∀ {f : UnitAddTorus (Fin d) → ℂ}, Continuous f →
        (∀ z : UnitAddTorus (Fin d), (f z).im = 0) →
        MemWeightedSobolev d (s + (d : ℝ) / 2) f →
        (∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) →
          |(f (torusEmbed d x)).re| ≤ K_f) →
      ∀ {X : Fin n → Ω → Fin d → ℝ} {ε : Fin n → Ω → ℝ},
        ProbabilityTheory.iIndepFun X P →
        ProbabilityTheory.iIndepFun ε P →
        ProbabilityTheory.IndepFun (fun ω p ↦ X p ω) (fun ω p ↦ ε p ω) P →
        (∀ p, Measurable (X p)) →
        (∀ p, P.map (X p) = prodJacobiProbMeasure d α) →
        (∀ p, Measurable (ε p)) →
        (∀ p, Integrable (fun ω ↦ ε p ω ^ 2) P) →
        (∀ p, ∫ ω, ε p ω ∂P = 0) →
        (∀ p, ∫ ω, ε p ω ^ 2 ∂P = σ ^ 2) →
      ∫ ω, weightedL2NormSq d α
          (fun x ↦ (f (torusEmbed d x)).re - truncEstimator K_f d N m n α
            (fun p ↦ X p ω) (fun p ↦ (f (torusEmbed d (X p ω))).re + ε p ω) x) ∂P ≤
        4 * K_f ^ 2 * (hAlpha α 0) ^ d * (MDim N m d : ℝ) *
          Real.exp (-(δ ^ 2) * (n : ℝ) / (2 * (DConst N α) ^ (2 * m) * (MDim N m d : ℝ))) +
        (MDim N m d : ℝ) / ((n : ℝ) * (1 - δ) ^ 2) *
          ((DConst N α) ^ (2 * m) *
            (C * (((m : ℝ) * (torusL2Norm d f + sobolevNorm d (s + (d : ℝ) / 2) f) /
              (s + (d : ℝ) / 2 - m)) *
              (3 : ℝ) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m)) ^ 2) +
            σ ^ 2 * (hAlpha α 0) ^ d) +
        C * (((m : ℝ) * (torusL2Norm d f + sobolevNorm d (s + (d : ℝ) / 2) f) /
          (s + (d : ℝ) / 2 - m)) *
          (3 : ℝ) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m)) ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ :=
    expected_weightedL2NormSq_sub_truncEstimator_sobolev_of_dom_le hd hα hs (Ω := Ω)
  refine ⟨C, hC_pos, ?_⟩
  intro _ P _ N m n hm hmd hmN hn hmr hrem3 δ K_f σ hδ0 hδ1 hK f hf_cont hf_im hf_sob hf_bdd
    X ε hX_ind hε_ind hXε_ind hX_meas hX_law hε_meas hε_sq_int hε_mean hε_var
  have hm_pos : (0 : ℝ) < m := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hγ_pos : 0 < (m : ℝ) / ((N : ℝ) + 1) := div_pos hm_pos (by positivity)
  have hpow_pos : 0 < ((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m) :=
    Real.rpow_pos_of_pos hγ_pos _
  have hexp_eq : (m : ℝ) - (d : ℝ) / 2 - s = -(s + (d : ℝ) / 2 - (m : ℝ)) := by ring
  have hinv_lt :
      (((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m))⁻¹ <
        (2 : ℝ) ^ ((s + (d : ℝ) / 2) * ((m : ℝ) + 1)) := by
    calc (((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m))⁻¹
        = ((m : ℝ) / ((N : ℝ) + 1)) ^ ((m : ℝ) - (d : ℝ) / 2 - s) := by
          rw [hexp_eq, Real.rpow_neg hγ_pos.le]
      _ = 1 * ((m : ℝ) / ((N : ℝ) + 1)) ^ ((m : ℝ) - (d : ℝ) / 2 - s) := (one_mul _).symm
      _ ≤ (3 : ℝ) ^ d * ((m : ℝ) / ((N : ℝ) + 1)) ^ ((m : ℝ) - (d : ℝ) / 2 - s) :=
          mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) (Real.rpow_nonneg hγ_pos.le _)
      _ < (2 : ℝ) ^ ((s + (d : ℝ) / 2) * ((m : ℝ) + 1)) := hrem3
  have hdom :
      (2 : ℝ) ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1)) ≤
        ((m : ℝ) / ((N : ℝ) + 1)) ^ (s + (d : ℝ) / 2 - m) := by
    rw [neg_mul, Real.rpow_neg zero_le_two]
    exact (inv_lt_of_inv_lt₀ hpow_pos hinv_lt).le
  exact hC P hm hmd hmN hn hmr hdom hδ0 hδ1 hK hf_cont hf_im hf_sob hf_bdd
    hX_ind hε_ind hXε_ind hX_meas hX_law hε_meas hε_sq_int hε_mean hε_var

end

end Papers.arxiv_2208_02891
