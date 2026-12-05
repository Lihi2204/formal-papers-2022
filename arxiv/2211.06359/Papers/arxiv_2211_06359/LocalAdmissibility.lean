module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Flores, Gustavo Garrigós,
   Teresa Signes, Beatriz Viviani, "Pointwise convergence of fractional powers of Hermite type
   operators", arXiv:2211.06359 (v1), https://arxiv.org/abs/2211.06359. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06359.Defs

/-!
# Local Fractional Admissibility and Eigenfunction Admissibility

Operator-independent local `L^σ`-admissibility criteria from local Dini smoothness (`𝒟_st^{2σ}`
and radial `𝒟^{2σ}`) via the even-odd integral decomposition, together with global
`L^σ`-admissibility of regular positive eigenfunctions of heat semigroups on `ℝ^d`.

## Main declarations

* `Papers.«arxiv-2211.06359».integral_mul_eq_even_add_odd`: even-odd decomposition of the integral
  of a
  product over a centered ball.
* `Papers.«arxiv-2211.06359».integrableOn_localHeatDiffIntegral_of_isStrictlyAlphaSmoothAt`,
  `Papers.«arxiv-2211.06359».isLocallyFractionalAdmissible_of_isStrictlyAlphaSmoothAt`: local
  `L^σ`-admissibility for strictly `2 σ`-smooth functions under kernel size and difference bounds.
* `Papers.«arxiv-2211.06359».integrableOn_localHeatDiffIntegral_of_radial_isAlphaSmoothAt`,
  `Papers.«arxiv-2211.06359».isLocallyFractionalAdmissible_of_radial_isAlphaSmoothAt`: local
  `L^σ`-admissibility for `2 σ`-smooth functions and symmetric heat kernels.
* `Papers.«arxiv-2211.06359».integrableOn_abs_exp_neg_sub_one_div_rpow`,
  `Papers.«arxiv-2211.06359».isFractionalAdmissible_of_isRegularPositiveEigenfunction`: global
  `L^σ`-admissibility of regular positive eigenfunctions.

## Source correspondence

* `main.tex` (`arXiv:2211.06359v1`):
  `\label{evenodd}` (`integral_mul_eq_even_add_odd`),
  Proposition 2.4 / `\label{Kernel prop.}`
  (`integrableOn_localHeatDiffIntegral_of_isStrictlyAlphaSmoothAt`,
  `isLocallyFractionalAdmissible_of_isStrictlyAlphaSmoothAt`),
  Remark 2.6 / `\label{convolution kernel}`
  (`integrableOn_localHeatDiffIntegral_of_radial_isAlphaSmoothAt`,
  `isLocallyFractionalAdmissible_of_radial_isAlphaSmoothAt`),
  Lemma 3.5 / `\label{L_psi}` (`integrableOn_abs_exp_neg_sub_one_div_rpow`,
  `isFractionalAdmissible_of_isRegularPositiveEigenfunction`).

-/

public section

noncomputable section

namespace Papers.arxiv_2211_06359

open MeasureTheory Real Set

/-! ### Even-odd decomposition and local admissibility -/

section LocalAdmissibility

private lemma setIntegral_neg_ball {d : ℕ} (r : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in Metric.ball 0 r, φ (-x) = ∫ x in Metric.ball 0 r, φ x := by
  have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ -x) ⁻¹' Metric.ball 0 r = Metric.ball 0 r := by
    ext x; simp [Metric.mem_ball]
  have hmp := Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hme := (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding
  have h1 := hmp.setIntegral_preimage_emb hme φ (Metric.ball 0 r)
  rwa [hpre] at h1

/-- Even-odd decomposition of the integral of a product `F * G` over a centered ball
`Metric.ball 0 r`. -/
theorem integral_mul_eq_even_add_odd {d : ℕ} (r : ℝ)
    {F G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hFG : IntegrableOn (fun x ↦ F x * G x) (Metric.ball 0 r) volume)
    (hFnegG : IntegrableOn (fun x ↦ F (-x) * G x) (Metric.ball 0 r) volume) :
    ∫ x in Metric.ball 0 r, F x * G x =
      (∫ x in Metric.ball 0 r, evenPart F x * evenPart G x) +
        ∫ x in Metric.ball 0 r, oddPart F x * oddPart G x := by
  have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ -x) ⁻¹' Metric.ball 0 r = Metric.ball 0 r := by
    ext x; simp [Metric.mem_ball]
  have hmp := Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hme := (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding
  have hFG_neg : IntegrableOn (fun x ↦ F (-x) * G (-x)) (Metric.ball 0 r) volume := by
    have h := (hmp.integrableOn_comp_preimage hme).mpr hFG; rwa [hpre] at h
  have hF_Gneg : IntegrableOn (fun x ↦ F x * G (-x)) (Metric.ball 0 r) volume := by
    have h := (hmp.integrableOn_comp_preimage hme).mpr hFnegG; rw [hpre] at h
    exact IntegrableOn.congr_fun h (fun x _ ↦ by dsimp [Function.comp_def]; rw [neg_neg])
      measurableSet_ball
  have heven_int : IntegrableOn (fun x ↦ evenPart F x * evenPart G x) (Metric.ball 0 r) volume :=
    IntegrableOn.congr_fun (((hFG.add hF_Gneg).add (hFnegG.add hFG_neg)).smul (1 / 4 : ℝ))
      (fun x _ ↦ by simp only [evenPart_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
      measurableSet_ball
  have hodd_int : IntegrableOn (fun x ↦ oddPart F x * oddPart G x) (Metric.ball 0 r) volume :=
    IntegrableOn.congr_fun (((hFG.sub hF_Gneg).sub (hFnegG.sub hFG_neg)).smul (1 / 4 : ℝ))
      (fun x _ ↦ by simp only [oddPart_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
      measurableSet_ball
  have heq_pt : ∀ x, evenPart F x * evenPart G x + oddPart F x * oddPart G x =
      (F x * G x + F (-x) * G (-x)) / 2 := fun x ↦ by simp only [evenPart_def, oddPart_def]; ring
  have hadd_fg : (∫ x in Metric.ball 0 r, F x * G x + F (-x) * G (-x)) =
      2 * ∫ x in Metric.ball 0 r, F x * G x := by
    rw [integral_add hFG hFG_neg, setIntegral_neg_ball r (fun x ↦ F x * G x)]; ring
  rw [← integral_add heven_int hodd_int,
    setIntegral_congr_fun measurableSet_ball (fun x _ ↦ heq_pt x), integral_div, hadd_fg]
  ring

private lemma localHeatDiffIntegral_eq_even_odd {d : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {δ s : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf : LocallyIntegrable f volume) (h_meas : Measurable (fun y ↦ h s x₀ y))
    (h_bdd : ∃ M, ∀ y ∈ Metric.ball x₀ δ, |h s x₀ y| ≤ M) :
    localHeatDiffIntegral h δ f x₀ s =
      (1 / 2 : ℝ) * (∫ z in Metric.ball 0 δ, h s x₀ (x₀ + z) * secondSymmDiff f x₀ z) +
        (1 / 4 : ℝ) * (∫ z in Metric.ball 0 δ,
          (h s x₀ (x₀ + z) - h s x₀ (x₀ - z)) * firstSymmDiff f x₀ z) := by
  rw [localHeatDiffIntegral_def]
  have hpre : (fun z : EuclideanSpace ℝ (Fin d) ↦ x₀ + z) ⁻¹' Metric.ball x₀ δ =
      Metric.ball 0 δ := by ext z; simp [Metric.mem_ball, dist_eq_norm]
  have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d))) x₀
  have hme := (MeasurableEquiv.addLeft x₀).measurableEmbedding
  rw [show ∫ y in Metric.ball x₀ δ, h s x₀ y * (f y - f x₀) =
      ∫ z in Metric.ball 0 δ, h s x₀ (x₀ + z) * (f (x₀ + z) - f x₀) from by
    have h1 := hmp.setIntegral_preimage_emb hme (fun y ↦ h s x₀ y * (f y - f x₀)) (Metric.ball x₀ δ)
    rw [hpre] at h1; exact h1.symm]
  obtain ⟨M, hM⟩ := h_bdd
  have hf_ball : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ f (x₀ + z) - f x₀)
      (Metric.ball 0 δ) volume := by
    have h1 := (hmp.integrableOn_comp_preimage hme).mpr
      ((hf.integrableOn_isCompact (isCompact_closedBall x₀ δ)).mono_set
        Metric.ball_subset_closedBall)
    rw [hpre] at h1
    exact h1.sub (integrableOn_const (by simp [measure_ball_lt_top.ne]))
  have hint_pos : IntegrableOn (fun z ↦ h s x₀ (x₀ + z) * (f (x₀ + z) - f x₀))
      (Metric.ball 0 δ) volume := by
    refine (hf_ball.norm.const_mul (max M 0)).mono'
      ((h_meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable.mul
        hf_ball.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z (hz : z ∈ Metric.ball 0 δ)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      ((hM _ (by simpa [Metric.mem_ball, dist_eq_norm] using hz)).trans (le_max_left _ _))
      (norm_nonneg _)
  have hint_neg : IntegrableOn (fun z ↦ h s x₀ (x₀ - z) * (f (x₀ + z) - f x₀))
      (Metric.ball 0 δ) volume := by
    refine (hf_ball.norm.const_mul (max M 0)).mono'
      ((h_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
        hf_ball.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z (hz : z ∈ Metric.ball 0 δ)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      ((hM _ (by simpa [Metric.mem_ball, dist_eq_norm, norm_neg] using hz)).trans (le_max_left _ _))
      (norm_nonneg _)
  have h_eo := integral_mul_eq_even_add_odd δ
    (F := fun z ↦ h s x₀ (x₀ + z)) (G := fun z ↦ f (x₀ + z) - f x₀)
    hint_pos (by simpa [sub_eq_add_neg] using hint_neg)
  have hpre_neg : (fun z : EuclideanSpace ℝ (Fin d) ↦ -z) ⁻¹' Metric.ball 0 δ =
      Metric.ball 0 δ := by ext z; simp [Metric.mem_ball]
  have hmp_neg := Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hme_neg := (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding
  have hint_second : IntegrableOn (fun z ↦ h s x₀ (x₀ + z) * secondSymmDiff f x₀ z)
      (Metric.ball 0 δ) volume := by
    have h1 := (hmp_neg.integrableOn_comp_preimage hme_neg).mpr hint_neg; rw [hpre_neg] at h1
    have h1' : IntegrableOn (fun z ↦ h s x₀ (x₀ + z) * (f (x₀ - z) - f x₀))
        (Metric.ball 0 δ) volume :=
      IntegrableOn.congr_fun h1 (fun z _ ↦ by
        dsimp [Function.comp_def]; rw [sub_neg_eq_add, ← sub_eq_add_neg]) measurableSet_ball
    exact (hint_pos.add h1').congr_fun (fun z _ ↦ by
      simp only [secondSymmDiff_def, Pi.add_apply]; ring) measurableSet_ball
  have hint_second_neg : IntegrableOn (fun z ↦ h s x₀ (x₀ - z) * secondSymmDiff f x₀ z)
      (Metric.ball 0 δ) volume := by
    have h1 := (hmp_neg.integrableOn_comp_preimage hme_neg).mpr hint_second; rw [hpre_neg] at h1
    exact IntegrableOn.congr_fun h1 (fun z _ ↦ by
      dsimp [Function.comp_def]; rw [← sub_eq_add_neg, secondSymmDiff_neg]) measurableSet_ball
  have heven_eq : ∫ z in Metric.ball 0 δ,
        evenPart (fun z ↦ h s x₀ (x₀ + z)) z * evenPart (fun z ↦ f (x₀ + z) - f x₀) z =
      (1 / 2 : ℝ) * (∫ z in Metric.ball 0 δ, h s x₀ (x₀ + z) * secondSymmDiff f x₀ z) := by
    have hswap_even : ∫ z in Metric.ball 0 δ, h s x₀ (x₀ - z) * secondSymmDiff f x₀ z =
        ∫ z in Metric.ball 0 δ, h s x₀ (x₀ + z) * secondSymmDiff f x₀ z := by
      rw [← setIntegral_neg_ball δ (fun z ↦ h s x₀ (x₀ + z) * secondSymmDiff f x₀ z)]
      exact setIntegral_congr_fun measurableSet_ball fun z _ ↦ by
        rw [← sub_eq_add_neg, secondSymmDiff_neg]
    have hadd_even : (∫ z in Metric.ball 0 δ,
          h s x₀ (x₀ + z) * secondSymmDiff f x₀ z + h s x₀ (x₀ - z) * secondSymmDiff f x₀ z) =
        2 * ∫ z in Metric.ball 0 δ, h s x₀ (x₀ + z) * secondSymmDiff f x₀ z := by
      rw [integral_add hint_second hint_second_neg, hswap_even]; ring
    have hpt_even : ∀ z, evenPart (fun z ↦ h s x₀ (x₀ + z)) z *
        evenPart (fun z ↦ f (x₀ + z) - f x₀) z = (1 / 4 : ℝ) *
        (h s x₀ (x₀ + z) * secondSymmDiff f x₀ z + h s x₀ (x₀ - z) * secondSymmDiff f x₀ z) :=
      fun z ↦ by simp only [evenPart_def, secondSymmDiff_def, sub_eq_add_neg]; ring
    rw [setIntegral_congr_fun measurableSet_ball (fun z _ ↦ hpt_even z),
      integral_const_mul, hadd_even]; ring
  have hodd_eq : ∫ z in Metric.ball 0 δ,
        oddPart (fun z ↦ h s x₀ (x₀ + z)) z * oddPart (fun z ↦ f (x₀ + z) - f x₀) z =
      (1 / 4 : ℝ) * (∫ z in Metric.ball 0 δ,
        (h s x₀ (x₀ + z) - h s x₀ (x₀ - z)) * firstSymmDiff f x₀ z) := by
    have hpt_odd : ∀ z, oddPart (fun z ↦ h s x₀ (x₀ + z)) z *
        oddPart (fun z ↦ f (x₀ + z) - f x₀) z = (1 / 4 : ℝ) *
        ((h s x₀ (x₀ + z) - h s x₀ (x₀ - z)) * firstSymmDiff f x₀ z) :=
      fun z ↦ by simp only [oddPart_def, firstSymmDiff_def, sub_eq_add_neg]; ring
    rw [setIntegral_congr_fun measurableSet_ball (fun z _ ↦ hpt_odd z), integral_const_mul]
  rw [h_eo, heven_eq, hodd_eq]

private lemma integrable_kernel_mul_symmDiff_prod {d : ℕ} (hd : 0 < d) {σ δ : ℝ}
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_pos : S ⊆ Set.Ioi 0)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Metric.ball 0 δ)))
    (hK_meas : Measurable (Function.uncurry fun s z ↦ K z s))
    (hK_nonneg : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ, ∀ s ∈ S, 0 ≤ K z s)
    {p c : ℝ}
    (hg_int : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ |g z| / ‖z‖ ^ p)
      (Metric.ball 0 δ) volume)
    (hK_est : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ, z ≠ 0 →
      IntegrableOn (fun s ↦ K z s / s ^ (1 + σ)) S volume ∧
        (∫ s in S, K z s / s ^ (1 + σ)) ≤ c / ‖z‖ ^ p) :
    Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (K q.2 q.1 * g q.2) / q.1 ^ (1 + σ))
      ((volume.restrict S).prod (volume.restrict (Metric.ball 0 δ))) := by
  let Φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ (K q.2 q.1 * g q.2) / q.1 ^ (1 + σ)
  have hΦ_meas : AEStronglyMeasurable Φ
      ((volume.restrict S).prod (volume.restrict (Metric.ball 0 δ))) :=
    ((hK_meas.aestronglyMeasurable.mul hg_meas.comp_snd).mul
      (measurable_fst.pow_const _).inv.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun q ↦ (div_eq_mul_inv _ _).symm)
  rw [integrable_prod_iff' hΦ_meas]
  have h_nontriv : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h; simp at h0⟩⟩
  have h_ae_ne : ∀ᵐ z ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)),
      z ∈ Metric.ball 0 δ ∧ z ≠ 0 := by
    refine (ae_restrict_mem measurableSet_ball).and ?_
    rw [ae_restrict_iff' measurableSet_ball]
    have hns : NullSingletonClass (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      Measure.IsAddHaarMeasure.nullSingletonClass volume
    have hcomp : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set _) ∈ ae volume :=
      mem_ae_iff.mpr (by rw [compl_compl]; exact @measure_singleton _ _ _ hns 0)
    filter_upwards [hcomp] with z hz _; exact hz
  refine ⟨?_, ?_⟩
  · filter_upwards [h_ae_ne] with z ⟨hz_ball, hz0⟩
    exact ((hK_est z (Metric.ball_subset_closedBall hz_ball) hz0).1.const_mul (g z)).congr
      (Filter.Eventually.of_forall fun s ↦ by dsimp only [Φ]; ring)
  · refine (hg_int.const_mul c).mono' hΦ_meas.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [h_ae_ne] with z ⟨hz_ball, hz0⟩
    have hKz := hK_est z (Metric.ball_subset_closedBall hz_ball) hz0
    have heq : (∫ s in S, ‖Φ (s, z)‖) = |g z| * ∫ s in S, K z s / s ^ (1 + σ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hS_meas fun s (hs : s ∈ S) ↦ ?_
      dsimp only [Φ]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos (hS_pos hs) _), abs_mul,
        abs_of_nonneg (hK_nonneg z hz_ball s hs)]; ring
    rw [Real.norm_of_nonneg (setIntegral_nonneg hS_meas fun _ _ ↦ norm_nonneg _), heq]
    calc |g z| * ∫ s in S, K z s / s ^ (1 + σ)
        ≤ |g z| * (c / ‖z‖ ^ p) := mul_le_mul_of_nonneg_left hKz.2 (abs_nonneg _)
      _ = c * (|g z| / ‖z‖ ^ p) := by ring

private lemma integrableOn_even_term {d : ℕ} (hd : 0 < d)
    {h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ δ : ℝ} (hδ : 0 < δ) {x₀ : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_pos : S ⊆ Set.Ioi 0)
    (h_meas : Measurable (Function.uncurry fun s y ↦ h s x₀ y))
    (h_nonneg : ∀ s ∈ S, ∀ y, 0 ≤ h s x₀ y)
    (h_size : ∃ c₁ > 0, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ, y ≠ 0 →
      IntegrableOn (fun s : ℝ ↦ h s x₀ (x₀ + y) / s ^ (1 + σ)) S volume ∧
        (∫ s in S, h s x₀ (x₀ + y) / s ^ (1 + σ)) ≤ c₁ / ‖y‖ ^ ((d : ℝ) + 2 * σ))
    (hf : IsAlphaSmoothAt (2 * σ) f x₀) :
    IntegrableOn (fun s : ℝ ↦ (1 / 2 : ℝ) *
        (∫ z in Metric.ball 0 δ, h s x₀ (x₀ + z) * secondSymmDiff f x₀ z) / s ^ (1 + σ))
      S volume := by
  obtain ⟨_, _, h_sz⟩ := h_size
  have hK1 : Measurable (Function.uncurry fun s (z : EuclideanSpace ℝ (Fin d)) ↦
      h s x₀ (x₀ + z)) :=
    h_meas.comp (measurable_fst.prodMk (measurable_const.add measurable_snd))
  have hΦ1 := integrable_kernel_mul_symmDiff_prod hd hS_meas hS_pos
    ((integrableOn_secondSymmDiff_closedBall hf.locallyIntegrable x₀ δ).mono_set
      Metric.ball_subset_closedBall).aestronglyMeasurable
    hK1 (fun z _ s hs ↦ h_nonneg s hs (x₀ + z)) (hf.integrableOn_secondSymmDiff_ball hδ) h_sz
  refine IntegrableOn.congr_fun (hΦ1.integral_prod_left.const_mul (1 / 2 : ℝ))
    (fun s _ ↦ ?_) hS_meas
  change 1 / 2 * (∫ z in Metric.ball 0 δ,
      h s x₀ (x₀ + z) * secondSymmDiff f x₀ z / s ^ (1 + σ)) = _
  rw [show (fun z ↦ (h s x₀ (x₀ + z) * secondSymmDiff f x₀ z) / s ^ (1 + σ)) =
      fun z ↦ (s ^ (1 + σ))⁻¹ * (h s x₀ (x₀ + z) * secondSymmDiff f x₀ z) by ext z; ring,
    integral_const_mul]
  ring

/-- Local integrability of `|Δ^1_h f(x₀)| / ‖h‖^{max p 0}` on every centered ball `Metric.ball 0 δ`
(`δ > 0`) follows from local integrability of `f` together with integrability of
`h ↦ Δ^1_h f(x₀) / ‖h‖^p` on some neighborhood `Metric.ball 0 δ₀`. -/
theorem integrableOn_firstSymmDiff_div_rpow_max_of_local {d : ℕ} {p : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf_loc : LocallyIntegrable f volume) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h_loc : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
      firstSymmDiff f x₀ h / ‖h‖ ^ p) (Metric.ball 0 δ₀) volume)
    {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
      |firstSymmDiff f x₀ h| / ‖h‖ ^ max p 0) (Metric.ball 0 δ) volume := by
  rcases le_or_gt p 0 with hle | hgt
  · rw [max_eq_right hle]
    exact IntegrableOn.congr_fun
      ((integrableOn_firstSymmDiff_closedBall hf_loc x₀ δ).mono_set
        Metric.ball_subset_closedBall).norm
      (fun h _ ↦ by simp only [Real.rpow_zero, div_one, Real.norm_eq_abs]) measurableSet_ball
  · rw [max_eq_left hgt.le]
    set r : ℝ := min δ δ₀
    have hr : 0 < r := lt_min hδ hδ₀
    have h1 : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
        |firstSymmDiff f x₀ h| / ‖h‖ ^ p) (Metric.ball 0 r) volume :=
      IntegrableOn.congr_fun
        ((h_loc.mono_set (Metric.ball_subset_ball (min_le_right _ _))).norm)
        (fun h _ ↦ by
          rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)])
        measurableSet_ball
    have hball_int : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖firstSymmDiff f x₀ h‖)
        (Metric.ball 0 δ \ Metric.ball 0 r) volume :=
      ((integrableOn_firstSymmDiff_closedBall hf_loc x₀ δ).mono_set
        (Set.sdiff_subset.trans Metric.ball_subset_closedBall)).norm
    have h2 : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
        |firstSymmDiff f x₀ h| / ‖h‖ ^ p) (Metric.ball 0 δ \ Metric.ball 0 r) volume := by
      refine (hball_int.const_mul (r ^ (-p))).mono'
        ((hball_int.aestronglyMeasurable.mul
          (continuous_norm.measurable.pow_const p).inv.aestronglyMeasurable).congr
          (Filter.Eventually.of_forall fun h ↦ (div_eq_mul_inv _ _).symm)) ?_
      filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with h hh
      have hge : r ≤ ‖h‖ := by simpa [Metric.mem_ball, dist_zero_right] using hh.2
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _),
        abs_abs, div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg h), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hr hge (neg_nonpos.mpr hgt.le)) (abs_nonneg _)
    rw [← Set.union_sdiff_cancel (Metric.ball_subset_ball (min_le_left δ δ₀))]
    exact h1.union h2

/-- Local `L^σ`-admissibility integral bound on any measurable set `S ⊆ (0, ∞)` for a
`2 σ`-smooth function at `x₀` whose first symmetric difference satisfies
`y ↦ |Δ^1_y f(x₀)| / ‖y‖^p ∈ L¹(B(0, δ))`, under size and symmetric-difference kernel estimates. -/
theorem integrableOn_localHeatDiffIntegral_of_isAlphaSmoothAt_firstDiff {d : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ δ p : ℝ} (hδ : 0 < δ)
    {x₀ : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_pos : S ⊆ Set.Ioi 0)
    (h_meas : Measurable (Function.uncurry fun s y ↦ h s x₀ y))
    (h_nonneg : ∀ s ∈ S, ∀ y, 0 ≤ h s x₀ y)
    (h_bdd : ∀ s ∈ S, ∃ M, ∀ y ∈ Metric.ball x₀ δ, h s x₀ y ≤ M)
    (h_size : ∃ c₁ > 0, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ, y ≠ 0 →
      IntegrableOn (fun s : ℝ ↦ h s x₀ (x₀ + y) / s ^ (1 + σ)) S volume ∧
        (∫ s in S, h s x₀ (x₀ + y) / s ^ (1 + σ)) ≤ c₁ / ‖y‖ ^ ((d : ℝ) + 2 * σ))
    (h_smooth : ∃ c₂ > 0, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ, y ≠ 0 →
      IntegrableOn (fun s : ℝ ↦ |h s x₀ (x₀ + y) - h s x₀ (x₀ - y)| / s ^ (1 + σ)) S volume ∧
        (∫ s in S, |h s x₀ (x₀ + y) - h s x₀ (x₀ - y)| / s ^ (1 + σ)) ≤
          c₂ / ‖y‖ ^ p)
    (hf_alpha : IsAlphaSmoothAt (2 * σ) f x₀)
    (hf_first : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
      |firstSymmDiff f x₀ y| / ‖y‖ ^ p) (Metric.ball 0 δ) volume) :
    IntegrableOn (fun s : ℝ ↦ localHeatDiffIntegral h δ f x₀ s / s ^ (1 + σ)) S volume := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine IntegrableOn.congr_fun (integrableOn_zero (μ := volume) (s := S)) (fun s _ ↦ ?_) hS_meas
    rw [localHeatDiffIntegral_def, setIntegral_eq_zero_of_forall_eq_zero (fun y _ ↦ by
      simp [Subsingleton.elim y x₀]), zero_div]
  · obtain ⟨_, _, h_sm⟩ := h_smooth
    have hI1 := integrableOn_even_term hd hδ hS_meas hS_pos h_meas h_nonneg h_size hf_alpha
    have hK_sub : Measurable (Function.uncurry fun s (z : EuclideanSpace ℝ (Fin d)) ↦
        h s x₀ (x₀ + z) - h s x₀ (x₀ - z)) :=
      (h_meas.comp (measurable_fst.prodMk (measurable_const.add measurable_snd))).sub
        (h_meas.comp (measurable_fst.prodMk (measurable_const.sub measurable_snd)))
    have hK2 : Measurable (Function.uncurry fun s (z : EuclideanSpace ℝ (Fin d)) ↦
        |h s x₀ (x₀ + z) - h s x₀ (x₀ - z)|) := continuous_abs.measurable.comp hK_sub
    have h_first_meas :=
      ((integrableOn_firstSymmDiff_closedBall hf_alpha.locallyIntegrable x₀ δ).mono_set
        Metric.ball_subset_closedBall).aestronglyMeasurable
    have hΦ2 := integrable_kernel_mul_symmDiff_prod hd hS_meas hS_pos h_first_meas hK2
      (fun _ _ _ _ ↦ abs_nonneg _) hf_first h_sm
    let Φ2_raw : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      ((h q.1 x₀ (x₀ + q.2) - h q.1 x₀ (x₀ - q.2)) * firstSymmDiff f x₀ q.2) / q.1 ^ (1 + σ)
    have hΦ2_raw : Integrable Φ2_raw
        ((volume.restrict S).prod (volume.restrict (Metric.ball 0 δ))) := by
      refine hΦ2.norm.mono' (((hK_sub.aestronglyMeasurable.mul h_first_meas.comp_snd).mul
        (measurable_fst.pow_const _).inv.aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun q ↦ (div_eq_mul_inv _ _).symm)) ?_
      filter_upwards with q
      dsimp only [Φ2_raw]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_mul, abs_mul, abs_abs]
    have hI2 : IntegrableOn (fun s : ℝ ↦ (1 / 4 : ℝ) * (∫ z in Metric.ball 0 δ,
          (h s x₀ (x₀ + z) - h s x₀ (x₀ - z)) * firstSymmDiff f x₀ z) / s ^ (1 + σ)) S volume := by
      refine IntegrableOn.congr_fun (hΦ2_raw.integral_prod_left.const_mul (1 / 4 : ℝ))
        (fun s _ ↦ ?_) hS_meas
      change 1 / 4 * (∫ z in Metric.ball 0 δ, Φ2_raw (s, z)) = _
      rw [show (fun z ↦ Φ2_raw (s, z)) = fun z ↦ (s ^ (1 + σ))⁻¹ *
          ((h s x₀ (x₀ + z) - h s x₀ (x₀ - z)) * firstSymmDiff f x₀ z) by
          ext z; dsimp only [Φ2_raw]; ring, integral_const_mul]
      ring
    refine IntegrableOn.congr_fun (hI1.add hI2) (fun s (hs : s ∈ S) ↦ ?_) hS_meas
    obtain ⟨M, hM⟩ := h_bdd s hs
    have hm_s : Measurable (fun y ↦ h s x₀ y) := h_meas.comp (measurable_const.prodMk measurable_id)
    change (1 / 2 : ℝ) * (∫ z in Metric.ball 0 δ, h s x₀ (x₀ + z) * secondSymmDiff f x₀ z) /
          s ^ (1 + σ) +
        (1 / 4 : ℝ) * (∫ z in Metric.ball 0 δ,
          (h s x₀ (x₀ + z) - h s x₀ (x₀ - z)) * firstSymmDiff f x₀ z) / s ^ (1 + σ) =
      localHeatDiffIntegral h δ f x₀ s / s ^ (1 + σ)
    rw [localHeatDiffIntegral_eq_even_odd hf_alpha.locallyIntegrable hm_s
      ⟨M, fun y hy ↦ by rw [abs_of_nonneg (h_nonneg s hs y)]; exact hM y hy⟩]
    ring

/-- Local `L^σ`-admissibility integral bound on any measurable set `S ⊆ (0, ∞)` for a strictly
`2 σ`-smooth function at `x₀`, under size and symmetric-difference kernel estimates. -/
theorem integrableOn_localHeatDiffIntegral_of_isStrictlyAlphaSmoothAt {d : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ δ : ℝ} (hδ : 0 < δ)
    {x₀ : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_pos : S ⊆ Set.Ioi 0)
    (h_meas : Measurable (Function.uncurry fun s y ↦ h s x₀ y))
    (h_nonneg : ∀ s ∈ S, ∀ y, 0 ≤ h s x₀ y)
    (h_bdd : ∀ s ∈ S, ∃ M, ∀ y ∈ Metric.ball x₀ δ, h s x₀ y ≤ M)
    (h_size : ∃ c₁ > 0, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ, y ≠ 0 →
      IntegrableOn (fun s : ℝ ↦ h s x₀ (x₀ + y) / s ^ (1 + σ)) S volume ∧
        (∫ s in S, h s x₀ (x₀ + y) / s ^ (1 + σ)) ≤ c₁ / ‖y‖ ^ ((d : ℝ) + 2 * σ))
    (h_smooth : ∃ c₂ > 0, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ, y ≠ 0 →
      IntegrableOn (fun s : ℝ ↦ |h s x₀ (x₀ + y) - h s x₀ (x₀ - y)| / s ^ (1 + σ)) S volume ∧
        (∫ s in S, |h s x₀ (x₀ + y) - h s x₀ (x₀ - y)| / s ^ (1 + σ)) ≤
          c₂ / ‖y‖ ^ max ((d : ℝ) + 2 * σ - 3) 0)
    (hf : IsStrictlyAlphaSmoothAt (2 * σ) f x₀) :
    IntegrableOn (fun s : ℝ ↦ localHeatDiffIntegral h δ f x₀ s / s ^ (1 + σ)) S volume :=
  integrableOn_localHeatDiffIntegral_of_isAlphaSmoothAt_firstDiff hδ hS_meas hS_pos h_meas
    h_nonneg h_bdd h_size h_smooth hf.isAlphaSmoothAt (hf.integrableOn_firstSymmDiff_ball_max hδ)

/-- Local `L^σ`-admissibility on `(0, A)` for a strictly `2 σ`-smooth function at `x₀`, under
size and symmetric-difference kernel estimates. -/
theorem isLocallyFractionalAdmissible_of_isStrictlyAlphaSmoothAt {d : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ δ A : ℝ} (hδ : 0 < δ) (hA : 0 < A)
    {x₀ : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_meas : Measurable (Function.uncurry fun s y ↦ h s x₀ y))
    (h_nonneg : ∀ s ∈ Set.Ioo 0 A, ∀ y, 0 ≤ h s x₀ y)
    (h_bdd : ∀ s ∈ Set.Ioo 0 A, ∃ M, ∀ y ∈ Metric.ball x₀ δ, h s x₀ y ≤ M)
    (h_size : ∃ c₁ > 0, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ, y ≠ 0 →
      IntegrableOn (fun s : ℝ ↦ h s x₀ (x₀ + y) / s ^ (1 + σ)) (Set.Ioo 0 A) volume ∧
        (∫ s in Set.Ioo 0 A, h s x₀ (x₀ + y) / s ^ (1 + σ)) ≤ c₁ / ‖y‖ ^ ((d : ℝ) + 2 * σ))
    (h_smooth : ∃ c₂ > 0, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ, y ≠ 0 →
      IntegrableOn (fun s : ℝ ↦ |h s x₀ (x₀ + y) - h s x₀ (x₀ - y)| / s ^ (1 + σ))
        (Set.Ioo 0 A) volume ∧
        (∫ s in Set.Ioo 0 A, |h s x₀ (x₀ + y) - h s x₀ (x₀ - y)| / s ^ (1 + σ)) ≤
          c₂ / ‖y‖ ^ max ((d : ℝ) + 2 * σ - 3) 0)
    (hf : IsStrictlyAlphaSmoothAt (2 * σ) f x₀) :
    IntegrableOn (fun s : ℝ ↦ localHeatDiffIntegral h δ f x₀ s / s ^ (1 + σ))
        (Set.Ioo 0 A) volume ∧ IsLocallyFractionalAdmissible h σ f x₀ := by
  have hint := integrableOn_localHeatDiffIntegral_of_isStrictlyAlphaSmoothAt hδ
    measurableSet_Ioo (fun _ hs ↦ hs.1) h_meas h_nonneg h_bdd h_size h_smooth hf
  exact ⟨hint, (isLocallyFractionalAdmissible_def _ _ _ _).mpr ⟨δ, hδ, A, hA, hint⟩⟩

/-- Local `L^σ`-admissibility integral bound on any measurable set `S ⊆ (0, ∞)` for a
`2 σ`-smooth function at `x₀` when the heat kernel `h` is symmetric around `x₀`. -/
theorem integrableOn_localHeatDiffIntegral_of_radial_isAlphaSmoothAt {d : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ δ : ℝ} (hδ : 0 < δ)
    {x₀ : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_pos : S ⊆ Set.Ioi 0)
    (h_meas : Measurable (Function.uncurry fun s y ↦ h s x₀ y))
    (h_nonneg : ∀ s ∈ S, ∀ y, 0 ≤ h s x₀ y)
    (h_radial : ∀ s ∈ S, ∀ z, h s x₀ (x₀ + z) = h s x₀ (x₀ - z))
    (h_bdd : ∀ s ∈ S, ∃ M, ∀ y ∈ Metric.ball x₀ δ, h s x₀ y ≤ M)
    (h_size : ∃ c₁ > 0, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ, y ≠ 0 →
      IntegrableOn (fun s : ℝ ↦ h s x₀ (x₀ + y) / s ^ (1 + σ)) S volume ∧
        (∫ s in S, h s x₀ (x₀ + y) / s ^ (1 + σ)) ≤ c₁ / ‖y‖ ^ ((d : ℝ) + 2 * σ))
    (hf : IsAlphaSmoothAt (2 * σ) f x₀) :
    IntegrableOn (fun s : ℝ ↦ localHeatDiffIntegral h δ f x₀ s / s ^ (1 + σ)) S volume := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine IntegrableOn.congr_fun (integrableOn_zero (μ := volume) (s := S)) (fun s _ ↦ ?_) hS_meas
    rw [localHeatDiffIntegral_def, setIntegral_eq_zero_of_forall_eq_zero (fun y _ ↦ by
      simp [Subsingleton.elim y x₀]), zero_div]
  · refine IntegrableOn.congr_fun
      (integrableOn_even_term hd hδ hS_meas hS_pos h_meas h_nonneg h_size hf)
      (fun s (hs : s ∈ S) ↦ ?_) hS_meas
    obtain ⟨M, hM⟩ := h_bdd s hs
    have hm_s : Measurable (fun y ↦ h s x₀ y) := h_meas.comp (measurable_const.prodMk measurable_id)
    change (1 / 2 : ℝ) * (∫ z in Metric.ball 0 δ, h s x₀ (x₀ + z) * secondSymmDiff f x₀ z) /
        s ^ (1 + σ) = localHeatDiffIntegral h δ f x₀ s / s ^ (1 + σ)
    have hodd_zero : (∫ z in Metric.ball 0 δ,
        (h s x₀ (x₀ + z) - h s x₀ (x₀ - z)) * firstSymmDiff f x₀ z) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun z _ ↦ by rw [h_radial s hs z, sub_self, zero_mul]
    rw [localHeatDiffIntegral_eq_even_odd hf.locallyIntegrable hm_s
      ⟨M, fun y hy ↦ by rw [abs_of_nonneg (h_nonneg s hs y)]; exact hM y hy⟩,
      hodd_zero, mul_zero, add_zero]

/-- Local `L^σ`-admissibility on `(0, A)` for a `2 σ`-smooth function at `x₀` when the heat
kernel `h` is symmetric around `x₀`. -/
theorem isLocallyFractionalAdmissible_of_radial_isAlphaSmoothAt {d : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ δ A : ℝ} (hδ : 0 < δ) (hA : 0 < A)
    {x₀ : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_meas : Measurable (Function.uncurry fun s y ↦ h s x₀ y))
    (h_nonneg : ∀ s ∈ Set.Ioo 0 A, ∀ y, 0 ≤ h s x₀ y)
    (h_radial : ∀ s ∈ Set.Ioo 0 A, ∀ z, h s x₀ (x₀ + z) = h s x₀ (x₀ - z))
    (h_bdd : ∀ s ∈ Set.Ioo 0 A, ∃ M, ∀ y ∈ Metric.ball x₀ δ, h s x₀ y ≤ M)
    (h_size : ∃ c₁ > 0, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ, y ≠ 0 →
      IntegrableOn (fun s : ℝ ↦ h s x₀ (x₀ + y) / s ^ (1 + σ)) (Set.Ioo 0 A) volume ∧
        (∫ s in Set.Ioo 0 A, h s x₀ (x₀ + y) / s ^ (1 + σ)) ≤ c₁ / ‖y‖ ^ ((d : ℝ) + 2 * σ))
    (hf : IsAlphaSmoothAt (2 * σ) f x₀) :
    IntegrableOn (fun s : ℝ ↦ localHeatDiffIntegral h δ f x₀ s / s ^ (1 + σ))
        (Set.Ioo 0 A) volume ∧ IsLocallyFractionalAdmissible h σ f x₀ := by
  have hint := integrableOn_localHeatDiffIntegral_of_radial_isAlphaSmoothAt hδ
    measurableSet_Ioo (fun _ hs ↦ hs.1) h_meas h_nonneg h_radial h_bdd h_size hf
  exact ⟨hint, (isLocallyFractionalAdmissible_def _ _ _ _).mpr ⟨δ, hδ, A, hA, hint⟩⟩

end LocalAdmissibility

/-! ### Admissibility of regular positive eigenfunctions -/

section RegularEigenfunction

/-- Integrability of `t ↦ |Real.exp (-t * lam) - 1| / t ^ (1 + σ)` on `(0, ∞)` whenever
`σ ∈ (0, 1)` and `0 ≤ lam`. -/
theorem integrableOn_abs_exp_neg_sub_one_div_rpow {σ lam : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hlam : 0 ≤ lam) :
    IntegrableOn (fun t : ℝ ↦ |Real.exp (-t * lam) - 1| / t ^ (1 + σ)) (Set.Ioi 0) volume := by
  rcases eq_or_lt_of_le hlam with rfl | _
  · simp only [mul_zero, Real.exp_zero, sub_self, abs_zero, zero_div]; exact integrableOn_zero
  · have hm : ∀ c : ℝ, AEStronglyMeasurable
        (fun t : ℝ ↦ |Real.exp (-t * lam) - 1| / t ^ (1 + σ)) (volume.restrict (Set.Ioi c)) :=
      fun _ ↦ ((continuous_abs.measurable.comp (by fun_prop)).mul
        (measurable_id.pow_const _).inv).aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun t ↦ (div_eq_mul_inv _ _).symm)
    have h_small : IntegrableOn (fun t : ℝ ↦ |Real.exp (-t * lam) - 1| / t ^ (1 + σ))
        (Set.Ioo 0 1) volume := by
      refine ((by rw [intervalIntegral.integrableOn_Ioo_rpow_iff] <;> linarith :
        IntegrableOn (fun t : ℝ ↦ t ^ (-σ)) (Set.Ioo 0 1) volume).const_mul lam).mono'
        ((hm 0).mono_set Set.Ioo_subset_Ioi_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t (ht : t ∈ Set.Ioo 0 1)
      have h2 : Real.exp (-t * lam) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.1.le) hlam)
      have habs : |Real.exp (-t * lam) - 1| ≤ t * lam := by
        rw [abs_of_nonpos (sub_nonpos.mpr h2)]; linarith [Real.add_one_le_exp (-t * lam)]
      rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos ht.1 _).le)]
      calc |Real.exp (-t * lam) - 1| / t ^ (1 + σ)
          ≤ (t * lam) / (t * t ^ σ) := by
              rw [Real.rpow_add ht.1, Real.rpow_one]
              exact div_le_div_of_nonneg_right habs
                (mul_nonneg ht.1.le (Real.rpow_nonneg ht.1.le _))
        _ = lam * t ^ (-σ) := by rw [Real.rpow_neg ht.1.le]; field_simp [ht.1.ne']
    have h_large : IntegrableOn (fun t : ℝ ↦ |Real.exp (-t * lam) - 1| / t ^ (1 + σ))
        (Set.Ioi 1) volume := by
      refine ((integrableOn_Ioi_rpow_of_lt (a := -(1 + σ)) (by linarith) zero_lt_one).const_mul
        2).mono' (hm 1) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have h2 : Real.exp (-t * lam) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht0.le) hlam)
      have habs : |Real.exp (-t * lam) - 1| ≤ 2 := by
        rw [abs_of_nonpos (sub_nonpos.mpr h2)]; linarith [Real.exp_pos (-t * lam)]
      rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos ht0 _).le),
        Real.rpow_neg ht0.le, ← div_eq_mul_inv]; gcongr
    rw [show Set.Ioi (0 : ℝ) = Set.Ioo 0 1 ∪ Set.Ici 1 by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      exact ⟨fun ht ↦ by
          by_cases h : t < 1 <;> [exact Or.inl ⟨ht, h⟩; exact Or.inr (le_of_not_gt h)],
        fun h ↦ h.elim And.left (lt_of_lt_of_le zero_lt_one)⟩]
    exact h_small.union ((integrableOn_Ici_iff_integrableOn_Ioi (hb := by finiteness)).mpr h_large)

/-- Every regular positive eigenfunction `ψ` of `e^{-t L}` is globally `L^σ`-admissible at every
point `x ∈ ℝ^d` for `σ ∈ (0, 1)`. -/
theorem isFractionalAdmissible_of_isRegularPositiveEigenfunction {d : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {lam : ℝ}
    (hψ : IsRegularPositiveEigenfunction h ψ lam) (x : EuclideanSpace ℝ (Fin d)) :
    IsFractionalAdmissible h σ ψ x := by
  rw [isFractionalAdmissible_def]
  obtain ⟨_, _, hlam, heig⟩ := (isRegularPositiveEigenfunction_def h ψ lam).mp hψ
  have hc : ContinuousOn (fun t : ℝ ↦ ψ x * ((Real.exp (-t * lam) - 1) / t ^ (1 + σ)))
      (Set.Ioi 0) :=
    continuousOn_const.mul (ContinuousOn.div (by fun_prop)
      (ContinuousOn.rpow_const continuousOn_id fun t (ht : 0 < t) ↦ Or.inl ht.ne')
      fun t (ht : 0 < t) ↦ (Real.rpow_pos_of_pos ht _).ne')
  refine ((integrableOn_abs_exp_neg_sub_one_div_rpow hσ0 hσ1 hlam).const_mul |ψ x|).mono'
    ((hc.aestronglyMeasurable measurableSet_Ioi).congr ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun t (ht : 0 < t) ↦ by dsimp only; rw [heig t ht x]; ring))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [heig t ht x, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht _),
    show Real.exp (-t * lam) * ψ x - ψ x = ψ x * (Real.exp (-t * lam) - 1) by ring,
    abs_mul, mul_div_assoc]

end RegularEigenfunction

end Papers.arxiv_2211_06359

end
