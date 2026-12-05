module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weili Meng, Chao Zhang, "Asymptotic mean
   value properties for the elliptic and parabolic double phase equations", arXiv:2211.16003,
   https://arxiv.org/abs/2211.16003, DOI: https://doi.org/10.1007/s00030-023-00884-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16003.EllipticAsymptotics
public import Papers.arxiv_2211_16003.ParabolicSelection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Group.Integral

/-!
# Parabolic Asymptotic Mean Value Expansions for Smooth Test Functions

Establishes the parabolic second-order asymptotic expansions at scale $\varepsilon \to 0^+$ for
time-averaged closed-ball extrema, space-time ball averages, and symmetric spatial
shift-difference ball averages of $C^2$ test functions on $\mathbb{R}^N \times \mathbb{R}$,
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_16003.parabolic_extremum_lower_bound`,
  `Papers.arxiv_2211_16003.parabolic_extremum_upper_bound`: one-sided parabolic Hessian bounds
  for the time-averaged closed-ball mid-range.
* `Papers.arxiv_2211_16003.tendsto_parabolicBallMinPoint_sub_div`,
  `Papers.arxiv_2211_16003.tendsto_parabolicBallMaxPoint_sub_div`,
  `Papers.arxiv_2211_16003.parabolic_extremum_asymptotic`,
  `Papers.arxiv_2211_16003.parabolic_extremum_stationary_asymptotic`: asymptotic direction of
  spatial extremum points and exact second-order expansions of the time-averaged mid-range.
* `Papers.arxiv_2211_16003.parabolic_ballTimeAverage_asymptotic`: second-order parabolic
  asymptotic expansion of the space-time ball average.
* `Papers.arxiv_2211_16003.parabolic_shiftDiff_ballAverage_asymptotic`: asymptotic expansion of
  the symmetric spatial shift-difference average on a time slice.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.16003`), Section 4:
* : `parabolic_extremum_lower_bound`, `parabolic_extremum_upper_bound`.
* : `tendsto_parabolicBallMinPoint_sub_div`,
  `tendsto_parabolicBallMaxPoint_sub_div`, `parabolic_extremum_asymptotic`,
  `parabolic_extremum_stationary_asymptotic`.
* : `parabolic_ballTimeAverage_asymptotic`.
* : `parabolic_shiftDiff_ballAverage_asymptotic`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_16003

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient Laplacian Pointwise

/-! ### Two-Sided Parabolic Extremum Bounds -/

section ParabolicExtremumBounds

variable {N : ℕ}

private def parabolicSupRem (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t A ε : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ y ∈ Metric.closedBall x ε, ∃ s ∈ Set.Icc (t - ε ^ 2 / A) t,
    r = |parabolicTaylorRem φ x t y s|}

private lemma parabolicSupRem_spec {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {t A : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (x, t)) (hA : 0 < A) :
    Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0))
      (parabolicSupRem φ x t A) (fun ε ↦ ε ^ 2) ∧
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ∀ y ∈ Metric.closedBall x ε, ∀ s ∈ Set.Icc (t - ε ^ 2 / A) t,
        |parabolicTaylorRem φ x t y s| ≤ parabolicSupRem φ x t A ε := by
  have h_bdd : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      BddAbove {r : ℝ | ∃ y ∈ Metric.closedBall x ε, ∃ s ∈ Set.Icc (t - ε ^ 2 / A) t,
        r = |parabolicTaylorRem φ x t y s|} := by
    filter_upwards [parabolic_uniform_taylor hφ hA 1 zero_lt_one] with ε hε
    exact ⟨1 * ε ^ 2, by rintro _ ⟨y, hy, s, hs, rfl⟩; exact hε y hy s hs⟩
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [self_mem_nhdsWithin, parabolic_uniform_taylor hφ hA c hc, h_bdd] with
      ε hεpos hεc hbdd
    have hε0 : 0 ≤ ε := le_of_lt hεpos
    have hL0 : 0 ≤ ε ^ 2 / A := div_nonneg (sq_nonneg ε) (le_of_lt hA)
    have h0_mem : |parabolicTaylorRem φ x t x t| ∈
        {r : ℝ | ∃ y ∈ Metric.closedBall x ε, ∃ s ∈ Set.Icc (t - ε ^ 2 / A) t,
          r = |parabolicTaylorRem φ x t y s|} :=
      ⟨x, Metric.mem_closedBall_self hε0, t, ⟨by linarith, le_rfl⟩, rfl⟩
    dsimp only [parabolicSupRem]
    rw [Real.norm_of_nonneg ((abs_nonneg _).trans (le_csSup hbdd h0_mem)),
      Real.norm_of_nonneg (sq_nonneg ε)]
    exact csSup_le ⟨_, h0_mem⟩ (by rintro _ ⟨y, hy, s, hs, rfl⟩; exact hεc y hy s hs)
  · filter_upwards [h_bdd] with ε hbdd y hy s hs
    exact le_csSup hbdd ⟨y, hy, s, hs, rfl⟩

private lemma setAverage_Icc_sub_eq (t : ℝ) {L : ℝ} (hL : 0 < L) :
    (⨍ s in Set.Icc (t - L) t, (s - t)) = -L / 2 := by
  rw [setAverage_eq, smul_eq_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hint : (∫ s in (t - L)..t, (s - t)) = -L ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
        intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hint, Measure.real, Real.volume_Icc, show t - (t - L) = L by ring,
    ENNReal.toReal_ofReal (le_of_lt hL)]
  field_simp [ne_of_gt hL]

private lemma integrableOn_hessian_quad_Icc
    (T : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) {p : ℝ → EuclideanSpace ℝ (Fin N)} (hp : Measurable p)
    {a b ε : ℝ} (hmem : ∀ s ∈ Set.Icc a b, p s ∈ Metric.closedBall x ε) :
    IntegrableOn (fun s ↦ ⟪T (p s - x), p s - x⟫_ℝ) (Set.Icc a b) volume := by
  have hmeas : Measurable (fun s ↦ ⟪T (p s - x), p s - x⟫_ℝ) :=
    ((T.continuous.comp (continuous_id.sub continuous_const)).inner
      (continuous_id.sub continuous_const)).measurable.comp hp
  refine Integrable.mono' (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := ‖T‖ * ε ^ 2))
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hnorm : ‖p s - x‖ ≤ ε := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hmem s hs)
  rw [Real.norm_eq_abs]
  calc |⟪T (p s - x), p s - x⟫_ℝ|
      ≤ ‖T (p s - x)‖ * ‖p s - x‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖T‖ * ‖p s - x‖) * ‖p s - x‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖T‖ * ‖p s - x‖ ^ 2 := by ring
    _ ≤ ‖T‖ * ε ^ 2 := by gcongr

private lemma setAverage_Icc_mono {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc a b) volume) (hg : IntegrableOn g (Set.Icc a b) volume)
    (hfg : ∀ s ∈ Set.Icc a b, f s ≤ g s) :
    (⨍ s in Set.Icc a b, f s) ≤ ⨍ s in Set.Icc a b, g s := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hvol_pos : 0 < volume.real (Set.Icc a b) := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; linarith
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on hf hg measurableSet_Icc hfg)
    (inv_nonneg.mpr (le_of_lt hvol_pos))

private lemma setAverage_Icc_const_mul {a b c : ℝ} (f : ℝ → ℝ) :
    (⨍ s in Set.Icc a b, c * f s) = c * ⨍ s in Set.Icc a b, f s := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, integral_const_mul]; ring

private lemma parabolic_extremum_bound_aux {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {t A : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (x, t)) (hA : 0 < A)
    (pt : ℝ → ℝ → EuclideanSpace ℝ (Fin N)) (hpt_meas : ∀ ε, Measurable (pt ε))
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (hpt_mem : ∀ (ε : ℝ) (a b : ℚ),
      ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc (a : ℝ) b) → 0 ≤ ε →
      ∀ s ∈ Set.Icc (a : ℝ) b, pt ε s ∈ Metric.closedBall x ε)
    (hpt_ineq : ∀ (ε : ℝ) (a b : ℚ),
      ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc (a : ℝ) b) → 0 ≤ ε →
      ∀ s ∈ Set.Icc (a : ℝ) b, ∀ z ∈ Metric.closedBall x ε,
        sgn * (φ (z, s) + φ (pt ε s, s)) ≤
          sgn * (ballMax (spaceSlice φ s) x ε + ballMin (spaceSlice φ s) x ε)) :
    ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
        sgn *
          ((1 / 2 : ℝ) *
            (⨍ s in Set.Icc (t - ε ^ 2 / A) t,
              ⟪spaceHessian φ x t (pt ε s - x), pt ε s - x⟫_ℝ) -
            (ε ^ 2 / (2 * A)) * timeDeriv φ x t) + g ε ≤
          sgn *
            ((1 / 2 : ℝ) *
              (⨍ s in Set.Icc (t - ε ^ 2 / A) t,
                (ballMax (spaceSlice φ s) x ε + ballMin (spaceSlice φ s) x ε)) -
              φ (x, t)) := by
  obtain ⟨hsup_o, hsup_le⟩ := parabolicSupRem_spec hφ hA
  refine ⟨fun ε ↦ -parabolicSupRem φ x t A ε, hsup_o.neg_left, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_rat_Icc_continuousOn A hφ, hsup_le] with
    ε hεpos ⟨a, b, hεa, htb, hcont⟩ hrem
  have hε0 : 0 ≤ ε := le_of_lt hεpos
  have hL : 0 < ε ^ 2 / A := div_pos (sq_pos_of_pos hεpos) hA
  have hsub_Icc : Set.Icc (t - ε ^ 2 / A) t ⊆ Set.Icc (a : ℝ) b :=
    fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let yExt : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ pt ε s
  let zOpp : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ x - (yExt s - x)
  have hy_mem : ∀ s ∈ Set.Icc (t - ε ^ 2 / A) t, yExt s ∈ Metric.closedBall x ε :=
    fun s hs ↦ hpt_mem ε a b hcont hε0 s (hsub_Icc hs)
  have hz_mem : ∀ s ∈ Set.Icc (t - ε ^ 2 / A) t, zOpp s ∈ Metric.closedBall x ε := by
    intro s hs
    have hy := hy_mem s hs
    rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
    rw [show zOpp s - x = -(yExt s - x) by simp [zOpp], norm_neg]
    exact hy
  have hint_hess : IntegrableOn
      (fun s ↦ ⟪spaceHessian φ x t (yExt s - x), yExt s - x⟫_ℝ)
      (Set.Icc (t - ε ^ 2 / A) t) volume :=
    integrableOn_hessian_quad_Icc (spaceHessian φ x t) x (hpt_meas ε) hy_mem
  have hint_time : IntegrableOn (fun s ↦ timeDeriv φ x t * (s - t))
      (Set.Icc (t - ε ^ 2 / A) t) volume :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn).integrableOn_Icc
  have hint_sup : IntegrableOn (fun _ : ℝ ↦ parabolicSupRem φ x t A ε)
      (Set.Icc (t - ε ^ 2 / A) t) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hint_ext : IntegrableOn
      (fun s ↦ ballMax (spaceSlice φ s) x ε + ballMin (spaceSlice φ s) x ε)
      (Set.Icc (t - ε ^ 2 / A) t) volume :=
    (integrableOn_ballMax_add_ballMin_Icc hcont hε0).mono_set hsub_Icc
  have hpt : ∀ s ∈ Set.Icc (t - ε ^ 2 / A) t,
      sgn * ((1 / 2 : ℝ) * ⟪spaceHessian φ x t (yExt s - x), yExt s - x⟫_ℝ +
        timeDeriv φ x t * (s - t)) - parabolicSupRem φ x t A ε ≤
        sgn * ((1 / 2 : ℝ) * (ballMax (spaceSlice φ s) x ε + ballMin (spaceSlice φ s) x ε) -
          φ (x, t)) := by
    intro s hs
    have hmid := hpt_ineq ε a b hcont hε0 s (hsub_Icc hs) (zOpp s) (hz_mem s hs)
    have hr1 := abs_le.mp (hrem (yExt s) (hy_mem s hs) s hs)
    have hr2 := abs_le.mp (hrem (zOpp s) (hz_mem s hs) s hs)
    have hsub : zOpp s - x = -(yExt s - x) := by simp [zOpp]
    rw [parabolicTaylorRem_def] at hr1 hr2
    rw [hsub, inner_neg_right, map_neg, inner_neg_left, inner_neg_right, neg_neg] at hr2
    rcases hsgn with rfl | rfl
    · linarith [hr1.1, hr2.1]
    · linarith [hr1.2, hr2.2]
  have havg_mono := setAverage_Icc_mono (by linarith : t - ε ^ 2 / A < t)
    ((((hint_hess.const_mul (1 / 2 : ℝ)).add hint_time).const_mul sgn).sub hint_sup)
    (((hint_ext.const_mul (1 / 2 : ℝ)).sub
      (integrableOn_const (hs := measure_Icc_lt_top.ne))).const_mul sgn) hpt
  have hne_null : volume (Set.Icc (t - ε ^ 2 / A) t) ≠ 0 := by
    rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hlt_top : volume (Set.Icc (t - ε ^ 2 / A) t) ≠ ⊤ := measure_Icc_lt_top.ne
  have havg_lhs :
      (⨍ s in Set.Icc (t - ε ^ 2 / A) t,
        sgn * ((1 / 2 : ℝ) * ⟪spaceHessian φ x t (yExt s - x), yExt s - x⟫_ℝ +
          timeDeriv φ x t * (s - t)) - parabolicSupRem φ x t A ε) =
      sgn * ((1 / 2 : ℝ) * (⨍ s in Set.Icc (t - ε ^ 2 / A) t,
          ⟪spaceHessian φ x t (yExt s - x), yExt s - x⟫_ℝ) -
        (ε ^ 2 / (2 * A)) * timeDeriv φ x t) - parabolicSupRem φ x t A ε := by
    have h1 := setAverage_sub
      (((hint_hess.const_mul (1 / 2 : ℝ)).add hint_time).const_mul sgn) hint_sup
    have h2 := setAverage_Icc_const_mul (a := t - ε ^ 2 / A) (b := t) (c := sgn)
      (fun s ↦ (1 / 2 : ℝ) * ⟪spaceHessian φ x t (yExt s - x), yExt s - x⟫_ℝ +
        timeDeriv φ x t * (s - t))
    have h3 := setAverage_add (hint_hess.const_mul (1 / 2 : ℝ)) hint_time
    have h4 := setAverage_Icc_const_mul (a := t - ε ^ 2 / A) (b := t) (c := (1 / 2 : ℝ))
      (fun s ↦ ⟪spaceHessian φ x t (yExt s - x), yExt s - x⟫_ℝ)
    have h5 := setAverage_Icc_const_mul (a := t - ε ^ 2 / A) (b := t) (c := timeDeriv φ x t)
      (fun s ↦ s - t)
    have h6 := setAverage_Icc_sub_eq t hL
    have h7 := setAverage_const (μ := volume) (s := Set.Icc (t - ε ^ 2 / A) t) hne_null hlt_top
      (parabolicSupRem φ x t A ε)
    dsimp only [Pi.sub_apply, Pi.add_apply] at h1 h3
    rw [h1, h2, h3, h4, h5, h6, h7]
    ring
  have havg_rhs :
      (⨍ s in Set.Icc (t - ε ^ 2 / A) t,
        sgn * ((1 / 2 : ℝ) * (ballMax (spaceSlice φ s) x ε + ballMin (spaceSlice φ s) x ε) -
          φ (x, t))) =
      sgn * ((1 / 2 : ℝ) * (⨍ s in Set.Icc (t - ε ^ 2 / A) t,
          (ballMax (spaceSlice φ s) x ε + ballMin (spaceSlice φ s) x ε)) - φ (x, t)) := by
    have h1 := setAverage_Icc_const_mul (a := t - ε ^ 2 / A) (b := t) (c := sgn)
      (fun s ↦ (1 / 2 : ℝ) * (ballMax (spaceSlice φ s) x ε + ballMin (spaceSlice φ s) x ε) -
        φ (x, t))
    have h2 := setAverage_sub (hint_ext.const_mul (1 / 2 : ℝ))
      (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := φ (x, t)))
    have h3 := setAverage_Icc_const_mul (a := t - ε ^ 2 / A) (b := t) (c := (1 / 2 : ℝ))
      (fun s ↦ ballMax (spaceSlice φ s) x ε + ballMin (spaceSlice φ s) x ε)
    have h4 := setAverage_const (μ := volume) (s := Set.Icc (t - ε ^ 2 / A) t) hne_null hlt_top
      (φ (x, t))
    dsimp only [Pi.sub_apply] at h2
    rw [h1, h2, h3, h4]
  dsimp only [Pi.sub_apply, Pi.add_apply] at havg_mono
  rw [havg_lhs, havg_rhs] at havg_mono
  linarith

/-- Parabolic lower bound for the time-averaged closed-ball extremum combination in terms of the
spatial Hessian at the slice minimizer. -/
theorem parabolic_extremum_lower_bound {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {t A : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (x, t)) (hA : 0 < A) :
    ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
        (1 / 2 : ℝ) *
          (⨍ s in Set.Icc (t - ε ^ 2 / A) t,
            ⟪spaceHessian φ x t (parabolicBallMinPoint φ x ε s - x),
              parabolicBallMinPoint φ x ε s - x⟫_ℝ) -
          (ε ^ 2 / (2 * A)) * timeDeriv φ x t + g ε ≤
          (1 / 2 : ℝ) *
            (⨍ s in Set.Icc (t - ε ^ 2 / A) t,
              (ballMax (spaceSlice φ s) x ε + ballMin (spaceSlice φ s) x ε)) -
            φ (x, t) := by
  simpa using parabolic_extremum_bound_aux hφ hA (parabolicBallMinPoint φ x)
    (measurable_parabolicBallMinPoint φ x) 1 (Or.inl rfl)
    (fun _ _ _ hcont hε0 _ hs ↦ parabolicBallMinPoint_mem_of_Icc hcont hε0 hs)
    (fun ε _ _ hcont hε0 s hs z hz ↦ by
      have hmin_eq := phi_parabolicBallMinPoint_eq_ballMin_of_Icc hcont hε0 hs
      have hmax_ge : φ (z, s) ≤ ballMax (spaceSlice φ s) x ε := by
        simpa [spaceSlice_def] using
          le_ballMax_of_mem_closedBall (continuousOn_spaceSlice_of_prod hcont hs) hε0 hz
      linarith)

/-- Parabolic upper bound for the time-averaged closed-ball extremum combination in terms of the
spatial Hessian at the slice maximizer. -/
theorem parabolic_extremum_upper_bound {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {t A : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (x, t)) (hA : 0 < A) :
    ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
        (1 / 2 : ℝ) *
          (⨍ s in Set.Icc (t - ε ^ 2 / A) t,
            (ballMax (spaceSlice φ s) x ε + ballMin (spaceSlice φ s) x ε)) -
          φ (x, t) + g ε ≤
          (1 / 2 : ℝ) *
            (⨍ s in Set.Icc (t - ε ^ 2 / A) t,
              ⟪spaceHessian φ x t (parabolicBallMaxPoint φ x ε s - x),
                parabolicBallMaxPoint φ x ε s - x⟫_ℝ) -
            (ε ^ 2 / (2 * A)) * timeDeriv φ x t := by
  obtain ⟨g, hgo, h⟩ := parabolic_extremum_bound_aux hφ hA (parabolicBallMaxPoint φ x)
    (measurable_parabolicBallMaxPoint φ x) (-1) (Or.inr rfl)
    (fun _ _ _ hcont hε0 _ hs ↦ parabolicBallMaxPoint_mem_of_Icc hcont hε0 hs)
    (fun ε _ _ hcont hε0 s hs z hz ↦ by
      have hmax_eq := phi_parabolicBallMaxPoint_eq_ballMax_of_Icc hcont hε0 hs
      have hmin_le : ballMin (spaceSlice φ s) x ε ≤ φ (z, s) := by
        simpa [spaceSlice_def] using
          ballMin_le_of_mem_closedBall (continuousOn_spaceSlice_of_prod hcont hs) hε0 hz
      linarith)
  exact ⟨g, hgo, h.mono fun ε hε ↦ by linarith⟩

end ParabolicExtremumBounds

/-! ### Parabolic Extremum Direction Limits and Asymptotics -/

section ParabolicExtremumDirection

variable {N : ℕ}

private lemma tendsto_parabolicBallExtremum_sub_div
    {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)} {t A : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (x, t)) (hA : 0 < A) (hgrad : spaceGrad φ x t ≠ 0)
    (pt : ℝ → ℝ → EuclideanSpace ℝ (Fin N)) (sgn : ℝ) (hsgn : sgn = -1 ∨ sgn = 1)
    (hpt_mem : ∀ (ε : ℝ) (a b : ℚ),
      ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc (a : ℝ) b) → 0 ≤ ε →
      ∀ s ∈ Set.Icc (a : ℝ) b, pt ε s ∈ Metric.closedBall x ε)
    (hpt_cmp : ∀ (ε : ℝ) (a b : ℚ),
      ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc (a : ℝ) b) → 0 ≤ ε →
      ∀ s ∈ Set.Icc (a : ℝ) b, ∀ y ∈ Metric.closedBall x ε,
        sgn * φ (y, s) ≤ sgn * φ (pt ε s, s)) :
    ∀ δ > 0, ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ∀ s ∈ Set.Icc (t - ε ^ 2 / A) t,
        ‖ε⁻¹ • (pt ε s - x) - sgn • (‖spaceGrad φ x t‖⁻¹ • spaceGrad φ x t)‖ < δ := by
  intro δ hδ
  have hg_pos : 0 < ‖spaceGrad φ x t‖ := norm_pos_iff.mpr hgrad
  have hg_ne : ‖spaceGrad φ x t‖ ≠ 0 := ne_of_gt hg_pos
  let d : EuclideanSpace ℝ (Fin N) := ‖spaceGrad φ x t‖⁻¹ • spaceGrad φ x t
  have hd_norm : ‖d‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hg_pos)), inv_mul_cancel₀ hg_ne]
  have hd_inner : ⟪d, spaceGrad φ x t⟫_ℝ = ‖spaceGrad φ x t‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hg_ne, one_mul]
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  let C₁ : ℝ := 1 + (1 / 2 : ℝ) * ‖spaceHessian φ x t‖
  have hC₁ : 0 < C₁ := by positivity
  let K : ℝ := 4 * C₁ / ‖spaceGrad φ x t‖
  have hK : 0 < K := by positivity
  have hε_small : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), K * ε < δ ^ 2 :=
    nhdsWithin_le_nhds ((by fun_prop : Continuous fun ε : ℝ ↦ K * ε).continuousAt.eventually
      (Iio_mem_nhds (by simpa using sq_pos_of_pos hδ)))
  filter_upwards [self_mem_nhdsWithin, eventually_rat_Icc_continuousOn A hφ,
    parabolic_uniform_taylor hφ hA 1 zero_lt_one, hε_small] with
    ε hεpos ⟨a, b, hεa, htb, hcont⟩ htaylor hKε s hs
  have hε0 : 0 ≤ ε := le_of_lt hεpos
  have hε_ne : ε ≠ 0 := ne_of_gt hεpos
  have hsub_Icc : Set.Icc (t - ε ^ 2 / A) t ⊆ Set.Icc (a : ℝ) b :=
    fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  let yExt : EuclideanSpace ℝ (Fin N) := pt ε s
  let pProbe : EuclideanSpace ℝ (Fin N) := x + (sgn * ε) • d
  have hy_mem : yExt ∈ Metric.closedBall x ε := hpt_mem ε a b hcont hε0 s (hsub_Icc hs)
  have hp_mem : pProbe ∈ Metric.closedBall x ε := by
    rw [Metric.mem_closedBall, dist_eq_norm, show pProbe - x = (sgn * ε) • d by simp [pProbe],
      norm_smul, Real.norm_eq_abs, abs_mul, hsgn_abs, abs_of_pos hεpos, hd_norm, one_mul, mul_one]
  have hcmp : sgn * φ (pProbe, s) ≤ sgn * φ (yExt, s) :=
    hpt_cmp ε a b hcont hε0 s (hsub_Icc hs) pProbe hp_mem
  have hfirst_bound : ∀ y ∈ Metric.closedBall x ε,
      |φ (y, s) - φ (x, t) - ⟪spaceGrad φ x t, y - x⟫_ℝ - timeDeriv φ x t * (s - t)| ≤
        C₁ * ε ^ 2 := by
    intro y hy
    have h2 := htaylor y hy s hs
    rw [parabolicTaylorRem_def] at h2
    have hy_norm : ‖y - x‖ ≤ ε := by simpa [dist_eq_norm] using hy
    have hhess : |(1 / 2 : ℝ) * ⟪spaceHessian φ x t (y - x), y - x⟫_ℝ| ≤
        (1 / 2 : ℝ) * ‖spaceHessian φ x t‖ * ε ^ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) * |⟪spaceHessian φ x t (y - x), y - x⟫_ℝ|
          ≤ (1 / 2 : ℝ) * (‖spaceHessian φ x t (y - x)‖ * ‖y - x‖) := by
            gcongr; exact abs_real_inner_le_norm _ _
        _ ≤ (1 / 2 : ℝ) * ((‖spaceHessian φ x t‖ * ‖y - x‖) * ‖y - x‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = (1 / 2 : ℝ) * ‖spaceHessian φ x t‖ * ‖y - x‖ ^ 2 := by ring
        _ ≤ (1 / 2 : ℝ) * ‖spaceHessian φ x t‖ * ε ^ 2 := by gcongr
    have hsplit : φ (y, s) - φ (x, t) - ⟪spaceGrad φ x t, y - x⟫_ℝ - timeDeriv φ x t * (s - t) =
        (φ (y, s) - φ (x, t) - ⟪spaceGrad φ x t, y - x⟫_ℝ - timeDeriv φ x t * (s - t) -
          (1 / 2 : ℝ) * ⟪spaceHessian φ x t (y - x), y - x⟫_ℝ) +
        (1 / 2 : ℝ) * ⟪spaceHessian φ x t (y - x), y - x⟫_ℝ := by ring
    rw [hsplit]
    calc |(φ (y, s) - φ (x, t) - ⟪spaceGrad φ x t, y - x⟫_ℝ - timeDeriv φ x t * (s - t) -
            (1 / 2 : ℝ) * ⟪spaceHessian φ x t (y - x), y - x⟫_ℝ) +
          (1 / 2 : ℝ) * ⟪spaceHessian φ x t (y - x), y - x⟫_ℝ|
        ≤ |φ (y, s) - φ (x, t) - ⟪spaceGrad φ x t, y - x⟫_ℝ - timeDeriv φ x t * (s - t) -
            (1 / 2 : ℝ) * ⟪spaceHessian φ x t (y - x), y - x⟫_ℝ| +
          |(1 / 2 : ℝ) * ⟪spaceHessian φ x t (y - x), y - x⟫_ℝ| := abs_add_le _ _
      _ ≤ 1 * ε ^ 2 + (1 / 2 : ℝ) * ‖spaceHessian φ x t‖ * ε ^ 2 := add_le_add h2 hhess
      _ = C₁ * ε ^ 2 := by dsimp [C₁]; ring
  have hy_fb := abs_le.mp (hfirst_bound yExt hy_mem)
  have hp_fb := abs_le.mp (hfirst_bound pProbe hp_mem)
  have hp_inner : ⟪spaceGrad φ x t, pProbe - x⟫_ℝ = sgn * ε * ‖spaceGrad φ x t‖ := by
    rw [show pProbe - x = (sgn * ε) • d by simp [pProbe], real_inner_smul_right,
      real_inner_comm, hd_inner]
  have hgrad_ineq :
      ε * ‖spaceGrad φ x t‖ - 2 * C₁ * ε ^ 2 ≤ sgn * ⟪spaceGrad φ x t, yExt - x⟫_ℝ := by
    rcases hsgn with rfl | rfl
    · linarith [hy_fb.1, hp_fb.2]
    · linarith [hy_fb.2, hp_fb.1]
  have hd_ineq :
      1 - 2 * C₁ * ‖spaceGrad φ x t‖⁻¹ * ε ≤ ⟪sgn • d, ε⁻¹ • (yExt - x)⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]
    have hmul := mul_le_mul_of_nonneg_left hgrad_ineq
      (by positivity : 0 ≤ ‖spaceGrad φ x t‖⁻¹ * ε⁻¹)
    have hleft : ‖spaceGrad φ x t‖⁻¹ * ε⁻¹ * (ε * ‖spaceGrad φ x t‖ - 2 * C₁ * ε ^ 2) =
        1 - 2 * C₁ * ‖spaceGrad φ x t‖⁻¹ * ε := by field_simp [hg_ne, hε_ne]
    linarith
  have hy_norm : ‖yExt - x‖ ≤ ε := by simpa [dist_eq_norm] using hy_mem
  have hv_norm : ‖ε⁻¹ • (yExt - x)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε0)]
    calc ε⁻¹ * ‖yExt - x‖ ≤ ε⁻¹ * ε := mul_le_mul_of_nonneg_left hy_norm (inv_nonneg.mpr hε0)
      _ = 1 := inv_mul_cancel₀ hε_ne
  have hv_sq : ‖ε⁻¹ • (yExt - x)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ε⁻¹ • (yExt - x))]
  have hsd_norm : ‖sgn • d‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hsgn_abs, hd_norm, mul_one]
  have hsq_lt : ‖ε⁻¹ • (yExt - x) - sgn • d‖ ^ 2 < δ ^ 2 := by
    have hK_eq : 4 * C₁ * ‖spaceGrad φ x t‖⁻¹ * ε = K * ε := by dsimp [K]; ring
    rw [norm_sub_sq_real, real_inner_comm, hsd_norm, one_pow]
    linarith
  nlinarith [norm_nonneg (ε⁻¹ • (yExt - x) - sgn • d)]

/-- Uniform convergence in $s \in [t - \varepsilon^2 / A, t]$ of the normalized spatial
minimizer displacement $\varepsilon^{-1}(x^{\varepsilon, s}_1 - x)$ to
$-\nabla_x \phi(x, t) / \|\nabla_x \phi(x, t)\|$ as $\varepsilon \to 0^+$ when
$\nabla_x \phi(x, t) \neq 0$. -/
theorem tendsto_parabolicBallMinPoint_sub_div
    {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)} {t A : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (x, t)) (hA : 0 < A) (hgrad : spaceGrad φ x t ≠ 0) :
    ∀ δ > 0, ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ∀ s ∈ Set.Icc (t - ε ^ 2 / A) t,
        ‖ε⁻¹ • (parabolicBallMinPoint φ x ε s - x) -
          (-(‖spaceGrad φ x t‖⁻¹ • spaceGrad φ x t))‖ < δ := by
  intro δ hδ
  simpa using tendsto_parabolicBallExtremum_sub_div hφ hA hgrad (parabolicBallMinPoint φ x) (-1)
    (Or.inl rfl) (fun _ _ _ hcont hε0 _ hs ↦ parabolicBallMinPoint_mem_of_Icc hcont hε0 hs)
    (fun ε _ _ hcont hε0 s hs y hy ↦ by
      have hmin : φ (parabolicBallMinPoint φ x ε s, s) ≤ φ (y, s) := by
        simpa [spaceSlice_def] using isMinOn_parabolicBallMinPoint_of_Icc hcont hε0 hs hy
      linarith) δ hδ

/-- Uniform convergence in $s \in [t - \varepsilon^2 / A, t]$ of the normalized spatial
maximizer displacement $\varepsilon^{-1}(x^{\varepsilon, s}_2 - x)$ to
$\nabla_x \phi(x, t) / \|\nabla_x \phi(x, t)\|$ as $\varepsilon \to 0^+$ when
$\nabla_x \phi(x, t) \neq 0$. -/
theorem tendsto_parabolicBallMaxPoint_sub_div
    {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)} {t A : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (x, t)) (hA : 0 < A) (hgrad : spaceGrad φ x t ≠ 0) :
    ∀ δ > 0, ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ∀ s ∈ Set.Icc (t - ε ^ 2 / A) t,
        ‖ε⁻¹ • (parabolicBallMaxPoint φ x ε s - x) -
          (‖spaceGrad φ x t‖⁻¹ • spaceGrad φ x t)‖ < δ := by
  intro δ hδ
  simpa using tendsto_parabolicBallExtremum_sub_div hφ hA hgrad (parabolicBallMaxPoint φ x) 1
    (Or.inr rfl) (fun _ _ _ hcont hε0 _ hs ↦ parabolicBallMaxPoint_mem_of_Icc hcont hε0 hs)
    (fun ε _ _ hcont hε0 s hs y hy ↦ by
      have hmax : φ (y, s) ≤ φ (parabolicBallMaxPoint φ x ε s, s) := by
        simpa [spaceSlice_def] using isMaxOn_parabolicBallMaxPoint_of_Icc hcont hε0 hs hy
      linarith) δ hδ

private lemma isLittleO_parabolic_hessian_avg
    {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)} {t A : ℝ}
    (hA : 0 < A) (hgrad : spaceGrad φ x t ≠ 0)
    (p : ℝ → ℝ → EuclideanSpace ℝ (Fin N)) (hp_meas : ∀ ε, Measurable (p ε))
    (sgn : ℝ) (hsgn : sgn ^ 2 = 1)
    (hp_mem : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ∀ s ∈ Set.Icc (t - ε ^ 2 / A) t, p ε s ∈ Metric.closedBall x ε)
    (hp_unif : ∀ δ > 0, ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ∀ s ∈ Set.Icc (t - ε ^ 2 / A) t,
        ‖ε⁻¹ • (p ε s - x) - sgn • (‖spaceGrad φ x t‖⁻¹ • spaceGrad φ x t)‖ < δ) :
    Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0))
      (fun ε ↦ (1 / 2 : ℝ) *
        (⨍ s in Set.Icc (t - ε ^ 2 / A) t,
          ⟪spaceHessian φ x t (p ε s - x), p ε s - x⟫_ℝ) -
        (ε ^ 2 / 2) * spaceNormalizedInfLaplacian φ x t)
      (fun ε ↦ ε ^ 2) := by
  let H := spaceHessian φ x t
  let d := ‖spaceGrad φ x t‖⁻¹ • spaceGrad φ x t
  have hlim_eq : ⟪H (sgn • d), sgn • d⟫_ℝ = spaceNormalizedInfLaplacian φ x t := by
    dsimp only [H, d]
    rw [spaceNormalizedInfLaplacian_def, EllipticPDE.normalizedInfinityLaplacian_def,
      TauCeti.PDE.infinityLaplacian_def, div_eq_inv_mul, spaceGrad_def, spaceHessian_def]
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
    linear_combination
      ⟪TauCeti.hessianOperator (spaceSlice φ t) x (∇ (spaceSlice φ t) x),
        ∇ (spaceSlice φ t) x⟫_ℝ * (‖∇ (spaceSlice φ t) x‖⁻¹) ^ 2 * hsgn
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((ProperSpace.isCompact_closedBall
      (0 : EuclideanSpace ℝ (Fin N)) 1).uniformContinuousOn_of_continuous
      (show Continuous fun z : EuclideanSpace ℝ (Fin N) ↦ ⟪H z, z⟫_ℝ by fun_prop).continuousOn)
    (2 * c) (by positivity)
  have hsd_mem : sgn • d ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs]
    have habs : |sgn| = 1 := by nlinarith [abs_nonneg sgn, sq_abs sgn]
    have hg_pos : 0 < ‖spaceGrad φ x t‖ := norm_pos_iff.mpr hgrad
    have hd_norm : ‖d‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hg_pos)),
        inv_mul_cancel₀ (ne_of_gt hg_pos)]
    rw [habs, hd_norm, mul_one]
  filter_upwards [self_mem_nhdsWithin, hp_mem, hp_unif δ hδ0] with ε hεpos hmem hunif
  have hε0 : 0 ≤ ε := le_of_lt hεpos
  have hε_ne : ε ≠ 0 := ne_of_gt hεpos
  have hint_hess := integrableOn_hessian_quad_Icc H x (hp_meas ε) hmem
  have hint_const : IntegrableOn (fun _ : ℝ ↦ ε ^ 2 * spaceNormalizedInfLaplacian φ x t)
      (Set.Icc (t - ε ^ 2 / A) t) volume := integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hne_null : volume (Set.Icc (t - ε ^ 2 / A) t) ≠ 0 := by
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (by linarith [div_pos (sq_pos_of_pos hεpos) hA])).ne'
  have hpt : ∀ s ∈ Set.Icc (t - ε ^ 2 / A) t,
      -(2 * c * ε ^ 2) ≤
        ⟪H (p ε s - x), p ε s - x⟫_ℝ - ε ^ 2 * spaceNormalizedInfLaplacian φ x t ∧
      ⟪H (p ε s - x), p ε s - x⟫_ℝ - ε ^ 2 * spaceNormalizedInfLaplacian φ x t ≤
        2 * c * ε ^ 2 := by
    intro s hs
    have hv_mem : ε⁻¹ • (p ε s - x) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hε0)]
      have hn : ‖p ε s - x‖ ≤ ε := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hmem s hs)
      calc ε⁻¹ * ‖p ε s - x‖ ≤ ε⁻¹ * ε := mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hε0)
        _ = 1 := inv_mul_cancel₀ hε_ne
    have hclose := hδ (ε⁻¹ • (p ε s - x)) hv_mem (sgn • d) hsd_mem (hunif s hs)
    rw [Real.dist_eq, hlim_eq, abs_sub_lt_iff] at hclose
    have hscale : ⟪H (p ε s - x), p ε s - x⟫_ℝ - ε ^ 2 * spaceNormalizedInfLaplacian φ x t =
        ε ^ 2 * (⟪H (ε⁻¹ • (p ε s - x)), ε⁻¹ • (p ε s - x)⟫_ℝ -
          spaceNormalizedInfLaplacian φ x t) := by
      simp only [map_smul, real_inner_smul_left, real_inner_smul_right]; field_simp [hε_ne]
    rw [hscale]
    constructor <;> nlinarith [sq_nonneg ε, hclose.1, hclose.2]
  have hIcc_lt : t - ε ^ 2 / A < t := by linarith [div_pos (sq_pos_of_pos hεpos) hA]
  have hlow := setAverage_Icc_mono hIcc_lt
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (hint_hess.sub hint_const)
    fun s hs ↦ (hpt s hs).1
  have hupp := setAverage_Icc_mono hIcc_lt
    (hint_hess.sub hint_const) (integrableOn_const (hs := measure_Icc_lt_top.ne))
    fun s hs ↦ (hpt s hs).2
  rw [setAverage_const hne_null measure_Icc_lt_top.ne,
    setAverage_sub hint_hess hint_const,
    setAverage_const hne_null measure_Icc_lt_top.ne] at hlow hupp
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ε), abs_le]
  constructor <;> linarith

/-- Exact second-order parabolic asymptotic expansion of the time-averaged closed-ball extremum
combination in terms of $\Delta_{\infty, x} \phi(x, t)$ and $\phi_t(x, t)$ when
$\nabla_x \phi(x, t) \neq 0$. -/
theorem parabolic_extremum_asymptotic
    {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)} {t A : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (x, t)) (hA : 0 < A) (hgrad : spaceGrad φ x t ≠ 0) :
    Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0))
      (fun ε ↦
        (1 / 2 : ℝ) *
          (⨍ s in Set.Icc (t - ε ^ 2 / A) t,
            (ballMax (spaceSlice φ s) x ε + ballMin (spaceSlice φ s) x ε)) -
          φ (x, t) -
          (ε ^ 2 / 2) * spaceNormalizedInfLaplacian φ x t +
          (ε ^ 2 / (2 * A)) * timeDeriv φ x t)
      (fun ε ↦ ε ^ 2) := by
  obtain ⟨g₁, hg₁o, hg₁⟩ := parabolic_extremum_lower_bound hφ hA
  obtain ⟨g₂, hg₂o, hg₂⟩ := parabolic_extremum_upper_bound hφ hA
  have hmem_min : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ∀ s ∈ Set.Icc (t - ε ^ 2 / A) t, parabolicBallMinPoint φ x ε s ∈ Metric.closedBall x ε := by
    filter_upwards [self_mem_nhdsWithin, eventually_rat_Icc_continuousOn A hφ] with
      ε hεpos ⟨a, b, hεa, htb, hcont⟩ s hs
    exact parabolicBallMinPoint_mem_of_Icc hcont (le_of_lt hεpos)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmem_max : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ∀ s ∈ Set.Icc (t - ε ^ 2 / A) t, parabolicBallMaxPoint φ x ε s ∈ Metric.closedBall x ε := by
    filter_upwards [self_mem_nhdsWithin, eventually_rat_Icc_continuousOn A hφ] with
      ε hεpos ⟨a, b, hεa, htb, hcont⟩ s hs
    exact parabolicBallMaxPoint_mem_of_Icc hcont (le_of_lt hεpos)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hlow_o := (isLittleO_parabolic_hessian_avg hA hgrad
    (parabolicBallMinPoint φ x) (measurable_parabolicBallMinPoint φ x) (-1 : ℝ) (by norm_num)
    hmem_min
    (fun δ hδ ↦ by simpa using tendsto_parabolicBallMinPoint_sub_div hφ hA hgrad δ hδ)).add hg₁o
  have hupp_o := (isLittleO_parabolic_hessian_avg hA hgrad
    (parabolicBallMaxPoint φ x) (measurable_parabolicBallMaxPoint φ x) (1 : ℝ) (by norm_num)
    hmem_max
    (fun δ hδ ↦ by simpa using tendsto_parabolicBallMaxPoint_sub_div hφ hA hgrad δ hδ)).sub hg₂o
  rw [Asymptotics.isLittleO_iff] at hlow_o hupp_o ⊢
  intro c hc
  filter_upwards [hlow_o hc, hupp_o hc, hg₁, hg₂] with ε hl hu h1 h2
  rw [Real.norm_eq_abs, abs_le] at hl hu ⊢
  constructor <;> linarith

/-- Second-order parabolic asymptotic expansion of the time-averaged closed-ball extremum
combination when $D^2_x \phi(x, t) = 0$ (in particular at reduced stationary test points where
$\nabla_x \phi(x, t) = 0$ and $D^2_x \phi(x, t) = 0$). -/
theorem parabolic_extremum_stationary_asymptotic
    {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)} {t A : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (x, t)) (hA : 0 < A) (hhess : spaceHessian φ x t = 0) :
    Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0))
      (fun ε ↦
        (1 / 2 : ℝ) *
          (⨍ s in Set.Icc (t - ε ^ 2 / A) t,
            (ballMax (spaceSlice φ s) x ε + ballMin (spaceSlice φ s) x ε)) -
          φ (x, t) +
          (ε ^ 2 / (2 * A)) * timeDeriv φ x t)
      (fun ε ↦ ε ^ 2) := by
  obtain ⟨g₁, hg₁o, hg₁⟩ := parabolic_extremum_lower_bound hφ hA
  obtain ⟨g₂, hg₂o, hg₂⟩ := parabolic_extremum_upper_bound hφ hA
  rw [Asymptotics.isLittleO_iff] at hg₁o hg₂o ⊢
  intro c hc
  filter_upwards [hg₁o hc, hg₂o hc, hg₁, hg₂] with ε h1o h2o h1 h2
  have hz1 : (⨍ s in Set.Icc (t - ε ^ 2 / A) t,
      ⟪spaceHessian φ x t (parabolicBallMinPoint φ x ε s - x),
        parabolicBallMinPoint φ x ε s - x⟫_ℝ) = 0 := by simp [hhess]
  have hz2 : (⨍ s in Set.Icc (t - ε ^ 2 / A) t,
      ⟪spaceHessian φ x t (parabolicBallMaxPoint φ x ε s - x),
        parabolicBallMaxPoint φ x ε s - x⟫_ℝ) = 0 := by simp [hhess]
  rw [hz1] at h1; rw [hz2] at h2
  rw [Real.norm_eq_abs, abs_le] at h1o h2o ⊢
  constructor <;> linarith

end ParabolicExtremumDirection

/-! ### Space-Time Ball Average Asymptotic Expansion -/

section ParabolicBallTimeAverage

variable {N : ℕ}

private lemma continuous_integrableOn_unitBall {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin N) → F} (hf : Continuous f) :
    IntegrableOn f (Metric.ball 0 1) volume :=
  (hf.continuousOn.integrableOn_compact (ProperSpace.isCompact_closedBall 0 1)).mono_set
    Metric.ball_subset_closedBall

private lemma ballAverage_eq_unitBall_average (hN : 1 ≤ N) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) {ε : ℝ} (hε : 0 < ε) :
    TauCeti.ballAverage volume ε φ x =
      ⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, φ (x + ε • z) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  have hε0 : 0 ≤ ε := le_of_lt hε
  have hε_ne : ε ≠ 0 := ne_of_gt hε
  rw [TauCeti.ballAverage_eq_setAverage_ball_zero, setAverage_eq, setAverage_eq,
    smul_eq_mul, smul_eq_mul]
  have hsmul_ball : ε • Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 =
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ε := by
    ext y
    simp only [Set.mem_smul_set, Metric.mem_ball, dist_eq_norm, sub_zero]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨z, hz, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hε0]; nlinarith
    · refine ⟨ε⁻¹ • y, ?_, smul_inv_smul₀ hε_ne y⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε0)]
      calc ε⁻¹ * ‖y‖ < ε⁻¹ * ε := mul_lt_mul_of_pos_left hy (inv_pos.mpr hε)
        _ = 1 := inv_mul_cancel₀ hε_ne
  have hscale := Measure.setIntegral_comp_smul_of_pos
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin N))))
    (fun w ↦ φ (w + x)) (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) hε
  rw [hsmul_ball] at hscale
  have hvol_ball : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ε) =
      ε ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
    have hball := Measure.addHaar_ball (μ := (volume : Measure (EuclideanSpace ℝ (Fin N))))
      (0 : EuclideanSpace ℝ (Fin N)) hε0
    simp only [Measure.real, hball, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hε0 _)]
  have hcongr1 :
      (∫ e in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ε, φ (x + e)) =
        ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ε, φ (w + x) :=
    setIntegral_congr_fun measurableSet_ball fun w _ ↦ by rw [add_comm]
  have hcongr2 :
      (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, φ (x + ε • z)) =
        ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, φ (ε • z + x) :=
    setIntegral_congr_fun measurableSet_ball fun z _ ↦ by rw [add_comm]
  rw [hcongr1, hcongr2, hscale, hvol_ball, smul_eq_mul]
  field_simp [pow_ne_zero _ hε_ne]

private lemma setAverage_unitBall_spaceHessian (hN : 1 ≤ N)
    {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (x, t)) :
    (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        ⟪spaceHessian φ x t z, z⟫_ℝ) =
      (1 / ((N : ℝ) + 2)) * spaceLaplacian φ x t := by
  have hslice_cd : ContDiffAt ℝ 2 (spaceSlice φ t) x := by
    have h2 : spaceSlice φ t = fun y ↦ φ (y, t) := funext fun y ↦ spaceSlice_def φ t y
    rw [h2]; exact hφ.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hH_symm : ∀ u v : EuclideanSpace ℝ (Fin N),
      ⟪spaceHessian φ x t u, v⟫_ℝ = ⟪spaceHessian φ x t v, u⟫_ℝ := by
    intro u v
    simpa [spaceHessian_def, real_inner_comm] using
      hslice_cd.isSelfAdjoint_hessianOperator.isSymmetric u v
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ (1 / 2 : ℝ) * ⟪spaceHessian φ x t (y - x), y - x⟫_ℝ
  have hψ_fderiv : ∀ y : EuclideanSpace ℝ (Fin N),
      HasFDerivAt ψ
        (toDual ℝ (EuclideanSpace ℝ (Fin N)) (spaceHessian φ x t (y - x))) y := by
    intro y
    have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ w - x)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) y :=
      (hasFDerivAt_id y).sub_const x
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ spaceHessian φ x t (w - x))
        ((spaceHessian φ x t).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) y :=
      (spaceHessian φ x t).hasFDerivAt.comp y hsub
    refine ((h1.inner ℝ hsub).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq, Pi.smul_apply,
      smul_eq_mul, toDual_apply_apply]
    rw [hH_symm v (y - x)]
    ring
  have hfd_eq : fderiv ℝ ψ = fun y ↦
      (toDual ℝ (EuclideanSpace ℝ (Fin N))).toContinuousLinearMap
        (spaceHessian φ x t (y - x)) :=
    funext fun y ↦ (hψ_fderiv y).fderiv
  have hψ_cd : ContDiff ℝ 2 ψ := by
    have hfd_cd : ContDiff ℝ (1 : ℕ) (fderiv ℝ ψ) := by
      rw [hfd_eq]
      exact (toDual ℝ (EuclideanSpace ℝ (Fin N))).toContinuousLinearMap.contDiff.comp
        ((spaceHessian φ x t).contDiff.comp (contDiff_id.sub contDiff_const))
    exact contDiff_succ_iff_fderiv.mpr ⟨fun y ↦ (hψ_fderiv y).differentiableAt,
      by simp, hfd_cd⟩
  have hψ_fderiv2 : fderiv ℝ (fderiv ℝ ψ) x =
      (toDual ℝ (EuclideanSpace ℝ (Fin N))).toContinuousLinearMap.comp (spaceHessian φ x t) := by
    rw [hfd_eq]
    have h1 := ((toDual ℝ (EuclideanSpace ℝ (Fin N))).toContinuousLinearMap.comp
      (spaceHessian φ x t)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
    exact h1.fderiv
  have hlap_eq : Δ ψ x = spaceLaplacian φ x t := by
    rw [spaceLaplacian_def,
      congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
        ψ (EuclideanSpace.basisFun (Fin N) ℝ)) x,
      congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
        (spaceSlice φ t) (EuclideanSpace.basisFun (Fin N) ℝ)) x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hψ_fderiv2]
    simp [spaceHessian_def, toDual_apply_apply, TauCeti.inner_hessianOperator_left]
  have hasymp := elliptic_ballAverage_asymptotic hN (hψ_cd.contDiffAt (x := x))
  let I : ℝ := ⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
    ⟪spaceHessian φ x t z, z⟫_ℝ
  let D : ℝ := (1 / 2 : ℝ) * I - (1 / (2 * ((N : ℝ) + 2))) * spaceLaplacian φ x t
  have hD_zero : D = 0 := by
    rw [← abs_eq_zero, le_antisymm_iff]
    refine ⟨le_of_forall_pos_le_add fun c hc ↦ ?_, abs_nonneg D⟩
    rw [zero_add]
    have : NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨ε, hε, hεpos⟩ :=
      (((Asymptotics.isLittleO_iff.mp hasymp) hc).and self_mem_nhdsWithin).exists
    have hmean : TauCeti.ballAverage volume ε ψ x = ε ^ 2 * ((1 / 2 : ℝ) * I) := by
      rw [ballAverage_eq_unitBall_average hN ψ x hεpos, setAverage_eq, smul_eq_mul]
      have hcongr :
          (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ψ (x + ε • z)) =
            (ε ^ 2 * (1 / 2 : ℝ)) *
              ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
                ⟪spaceHessian φ x t z, z⟫_ℝ := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
        simp only [ψ, add_sub_cancel_left, map_smul, real_inner_smul_left, real_inner_smul_right]
        ring
      dsimp only [I]
      rw [hcongr, setAverage_eq, smul_eq_mul]
      ring
    have hψx : ψ x = 0 := by simp [ψ]
    rw [hψx, hmean, hlap_eq, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ε)] at hε
    have heq_D : -0 + ε ^ 2 * ((1 / 2 : ℝ) * I) -
        (ε ^ 2 / (2 * ((N : ℝ) + 2))) * spaceLaplacian φ x t = D * ε ^ 2 := by dsimp [D]; ring
    rw [heq_D, abs_mul, abs_of_pos (sq_pos_of_pos hεpos)] at hε
    exact le_of_mul_le_mul_right hε (sq_pos_of_pos hεpos)
  have h1 : (1 / (2 * ((N : ℝ) + 2))) = (1 / 2 : ℝ) * (1 / ((N : ℝ) + 2)) := by
    field_simp [(by positivity : (N : ℝ) + 2 ≠ 0)]
  dsimp only [D, I] at hD_zero
  rw [h1] at hD_zero
  linarith

private lemma continuousOn_ballAverage_Icc (hN : 1 ≤ N)
    {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    {ε a b : ℝ} (hφ : ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc a b)) (hε : 0 < ε) :
    ContinuousOn (fun s ↦ TauCeti.ballAverage volume ε (spaceSlice φ s) x) (Set.Icc a b) := by
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ η hη
  have hcomp : IsCompact (Metric.closedBall x ε ×ˢ Set.Icc a b) :=
    (ProperSpace.isCompact_closedBall x ε).prod isCompact_Icc
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous hφ) (η / 2) (half_pos hη)
  refine ⟨δ, hδ0, fun s hs hdist ↦ ?_⟩
  rw [ballAverage_eq_unitBall_average hN _ x hε, ballAverage_eq_unitBall_average hN _ x hε]
  have hmaps : Set.MapsTo (fun z : EuclideanSpace ℝ (Fin N) ↦ x + ε • z)
      (Metric.closedBall 0 1) (Metric.closedBall x ε) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (le_of_lt hε)]
    have hz1 : ‖z‖ ≤ 1 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
    nlinarith
  have hint : ∀ τ ∈ Set.Icc a b,
      IntegrableOn (fun z ↦ spaceSlice φ τ (x + ε • z)) (Metric.ball 0 1) volume := fun τ hτ ↦
    ((continuousOn_spaceSlice_of_prod hφ hτ).comp
      (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin N) ↦ x + ε • z).continuousOn
      hmaps).integrableOn_compact (ProperSpace.isCompact_closedBall 0 1) |>.mono_set
        Metric.ball_subset_closedBall
  have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  rw [Real.dist_eq, ← setAverage_sub (hint s hs) (hint s₀ hs₀), setAverage_eq, smul_eq_mul,
    abs_mul, abs_of_pos (inv_pos.mpr hvol_pos)]
  have hint_le :
      |∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          (spaceSlice φ s (x + ε • z) - spaceSlice φ s₀ (x + ε • z))| ≤
        (η / 2) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
    calc |∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            (spaceSlice φ s (x + ε • z) - spaceSlice φ s₀ (x + ε • z))|
        ≤ ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            ‖spaceSlice φ s (x + ε • z) - spaceSlice φ s₀ (x + ε • z)‖ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun z : EuclideanSpace ℝ (Fin N) ↦
              spaceSlice φ s (x + ε • z) - spaceSlice φ s₀ (x + ε • z))
      _ ≤ ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, (η / 2) := by
          refine setIntegral_mono_on ((hint s hs).sub (hint s₀ hs₀)).norm
            (integrableOn_const (hs := measure_ball_lt_top.ne) (C := η / 2))
            measurableSet_ball fun z hz ↦ ?_
          have hz_mem : x + ε • z ∈ Metric.closedBall x ε :=
            hmaps (Metric.ball_subset_closedBall hz)
          have hclose := hδ (x + ε • z, s) ⟨hz_mem, hs⟩ (x + ε • z, s₀) ⟨hz_mem, hs₀⟩
            (by simpa [Prod.dist_eq] using hdist)
          simpa [spaceSlice_def, Real.dist_eq] using le_of_lt hclose
      _ = (η / 2) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  calc (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ *
        |∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          (spaceSlice φ s (x + ε • z) - spaceSlice φ s₀ (x + ε • z))|
      ≤ (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ *
          ((η / 2) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (le_of_lt hvol_pos))
    _ = η / 2 := by field_simp [ne_of_gt hvol_pos]
    _ < η := half_lt_self hη

/-- Second-order parabolic asymptotic expansion of the space-time ball average in terms of
$\Delta_x \phi(x, t)$ and $\phi_t(x, t)$. -/
theorem parabolic_ballTimeAverage_asymptotic (hN : 1 ≤ N)
    {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)} {t A : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (x, t)) (hA : 0 < A) :
    Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0))
      (fun ε ↦
        (⨍ s in Set.Icc (t - ε ^ 2 / A) t, TauCeti.ballAverage volume ε (spaceSlice φ s) x) -
          φ (x, t) -
          (ε ^ 2 / (2 * ((N : ℝ) + 2))) * spaceLaplacian φ x t +
          (ε ^ 2 / (2 * A)) * timeDeriv φ x t)
      (fun ε ↦ ε ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [self_mem_nhdsWithin, eventually_rat_Icc_continuousOn A hφ,
    parabolic_uniform_taylor hφ hA c hc] with
    ε hεpos ⟨a, b, hεa, htb, hcont⟩ htaylor
  have hε0 : 0 ≤ ε := le_of_lt hεpos
  have hL : 0 < ε ^ 2 / A := div_pos (sq_pos_of_pos hεpos) hA
  have hsub_Icc : Set.Icc (t - ε ^ 2 / A) t ⊆ Set.Icc (a : ℝ) b :=
    fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmaps : Set.MapsTo (fun z : EuclideanSpace ℝ (Fin N) ↦ x + ε • z)
      (Metric.closedBall 0 1) (Metric.closedBall x ε) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hε0]
    have hz1 : ‖z‖ ≤ 1 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
    nlinarith
  have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hlin_zero : (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      ⟪spaceGrad φ x t, ε • z⟫_ℝ) = 0 := by
    rw [setAverage_eq, smul_eq_mul]
    have hcongr :
        (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ⟪spaceGrad φ x t, ε • z⟫_ℝ) =
          ⟪spaceGrad φ x t, ε • ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, z⟫_ℝ := by
      have h1 :
          (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ⟪spaceGrad φ x t, ε • z⟫_ℝ) =
            ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
              (toDual ℝ (EuclideanSpace ℝ (Fin N)) (spaceGrad φ x t)) (ε • z) :=
        setIntegral_congr_fun measurableSet_ball fun z _ ↦ toDual_apply_apply.symm
      rw [h1, ContinuousLinearMap.integral_comp_comm _
        (continuous_integrableOn_unitBall (by fun_prop)), integral_smul, toDual_apply_apply]
    have hz0 : (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, z) = 0 := by
      simpa using TauCeti.setIntegral_ball_sub_eq_zero
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin N))))
        (x₀ := (0 : EuclideanSpace ℝ (Fin N))) (R := 1)
    rw [hcongr, hz0, smul_zero, inner_zero_right, mul_zero]
  have hquad_val :
      (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          (1 / 2 : ℝ) * ⟪spaceHessian φ x t (ε • z), ε • z⟫_ℝ) =
        (ε ^ 2 / (2 * ((N : ℝ) + 2))) * spaceLaplacian φ x t := by
    rw [setAverage_eq, smul_eq_mul]
    have hcongr :
        (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            (1 / 2 : ℝ) * ⟪spaceHessian φ x t (ε • z), ε • z⟫_ℝ) =
          ((1 / 2 : ℝ) * ε ^ 2) *
            ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
              ⟪spaceHessian φ x t z, z⟫_ℝ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
      simp only [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    have havg_eq :
        (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ *
          ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            ⟪spaceHessian φ x t z, z⟫_ℝ =
          ⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            ⟪spaceHessian φ x t z, z⟫_ℝ := by
      rw [setAverage_eq, smul_eq_mul]
    rw [hcongr, ← mul_assoc, mul_comm (volume.real (Metric.ball 0 1))⁻¹ _, mul_assoc,
      havg_eq, setAverage_unitBall_spaceHessian hN hφ]
    field_simp [(by positivity : (N : ℝ) + 2 ≠ 0)]
  have hs_bound : ∀ s ∈ Set.Icc (t - ε ^ 2 / A) t,
      |TauCeti.ballAverage volume ε (spaceSlice φ s) x - φ (x, t) -
        (ε ^ 2 / (2 * ((N : ℝ) + 2))) * spaceLaplacian φ x t - timeDeriv φ x t * (s - t)| ≤
        c * ε ^ 2 := by
    intro s hs
    rw [ballAverage_eq_unitBall_average hN _ x hεpos]
    have hint_phi : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦ spaceSlice φ s (x + ε • z))
        (Metric.ball 0 1) volume :=
      ((continuousOn_spaceSlice_of_prod hcont (hsub_Icc hs)).comp
        (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin N) ↦ x + ε • z).continuousOn
        hmaps).integrableOn_compact (ProperSpace.isCompact_closedBall 0 1) |>.mono_set
          Metric.ball_subset_closedBall
    have hint_lin : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦ ⟪spaceGrad φ x t, ε • z⟫_ℝ)
        (Metric.ball 0 1) volume := continuous_integrableOn_unitBall (by fun_prop)
    have hint_quad : IntegrableOn
        (fun z : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ⟪spaceHessian φ x t (ε • z), ε • z⟫_ℝ)
        (Metric.ball 0 1) volume := continuous_integrableOn_unitBall (by fun_prop)
    have hint_c : IntegrableOn
        (fun _ : EuclideanSpace ℝ (Fin N) ↦ φ (x, t) + timeDeriv φ x t * (s - t))
        (Metric.ball 0 1) volume := integrableOn_const (hs := measure_ball_lt_top.ne)
    have hint_rem : IntegrableOn
        (fun z : EuclideanSpace ℝ (Fin N) ↦ parabolicTaylorRem φ x t (x + ε • z) s)
        (Metric.ball 0 1) volume := by
      have hfun : (fun z : EuclideanSpace ℝ (Fin N) ↦ parabolicTaylorRem φ x t (x + ε • z) s) =
          fun z ↦ spaceSlice φ s (x + ε • z) -
            (φ (x, t) + timeDeriv φ x t * (s - t)) -
            ⟪spaceGrad φ x t, ε • z⟫_ℝ -
            (1 / 2 : ℝ) * ⟪spaceHessian φ x t (ε • z), ε • z⟫_ℝ := by
        ext z; simp [parabolicTaylorRem_def, spaceSlice_def]; ring
      rw [hfun]; exact ((hint_phi.sub hint_c).sub hint_lin).sub hint_quad
    have hsplit :
        (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, spaceSlice φ s (x + ε • z)) =
          (⨍ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            φ (x, t) + timeDeriv φ x t * (s - t)) +
          (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ⟪spaceGrad φ x t, ε • z⟫_ℝ) +
          (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            (1 / 2 : ℝ) * ⟪spaceHessian φ x t (ε • z), ε • z⟫_ℝ) +
          (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            parabolicTaylorRem φ x t (x + ε • z) s) := by
      have hsum_fn :
          (fun z : EuclideanSpace ℝ (Fin N) ↦ spaceSlice φ s (x + ε • z)) =
            (fun _ ↦ φ (x, t) + timeDeriv φ x t * (s - t)) +
            (fun z ↦ ⟪spaceGrad φ x t, ε • z⟫_ℝ) +
            (fun z ↦ (1 / 2 : ℝ) * ⟪spaceHessian φ x t (ε • z), ε • z⟫_ℝ) +
            (fun z ↦ parabolicTaylorRem φ x t (x + ε • z) s) := by
        ext z
        simp only [Pi.add_apply, parabolicTaylorRem_def, spaceSlice_def, add_sub_cancel_left]
        ring
      rw [hsum_fn, setAverage_add ((hint_c.add hint_lin).add hint_quad) hint_rem,
        setAverage_add (hint_c.add hint_lin) hint_quad, setAverage_add hint_c hint_lin]
    rw [hsplit,
      setAverage_const (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne,
      hlin_zero, hquad_val]
    have hrem_eq :
        (φ (x, t) + timeDeriv φ x t * (s - t) + 0 +
          (ε ^ 2 / (2 * ((N : ℝ) + 2))) * spaceLaplacian φ x t +
          ⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            parabolicTaylorRem φ x t (x + ε • z) s) -
          φ (x, t) - (ε ^ 2 / (2 * ((N : ℝ) + 2))) * spaceLaplacian φ x t -
          timeDeriv φ x t * (s - t) =
          ⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            parabolicTaylorRem φ x t (x + ε • z) s := by ring
    rw [hrem_eq, setAverage_eq, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hvol_pos)]
    have hint_le :
        |∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            parabolicTaylorRem φ x t (x + ε • z) s| ≤
          (c * ε ^ 2) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
      calc |∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
              parabolicTaylorRem φ x t (x + ε • z) s|
          ≤ ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
              ‖parabolicTaylorRem φ x t (x + ε • z) s‖ := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun z : EuclideanSpace ℝ (Fin N) ↦ parabolicTaylorRem φ x t (x + ε • z) s)
        _ ≤ ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, (c * ε ^ 2) := by
            refine setIntegral_mono_on hint_rem.norm
              (integrableOn_const (hs := measure_ball_lt_top.ne) (C := c * ε ^ 2))
              measurableSet_ball fun z hz ↦ ?_
            have hz_mem : x + ε • z ∈ Metric.closedBall x ε :=
              hmaps (Metric.ball_subset_closedBall hz)
            simpa [Real.norm_eq_abs] using htaylor (x + ε • z) hz_mem s hs
        _ = (c * ε ^ 2) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    calc (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ *
          |∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            parabolicTaylorRem φ x t (x + ε • z) s|
        ≤ (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ *
            ((c * ε ^ 2) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (le_of_lt hvol_pos))
      _ = c * ε ^ 2 := by field_simp [ne_of_gt hvol_pos]
  have hint_mean : IntegrableOn (fun s ↦ TauCeti.ballAverage volume ε (spaceSlice φ s) x)
      (Set.Icc (t - ε ^ 2 / A) t) volume :=
    ((continuousOn_ballAverage_Icc hN hcont hεpos).integrableOn_Icc).mono_set hsub_Icc
  have hint_c1 : IntegrableOn
      (fun _ : ℝ ↦ φ (x, t) + (ε ^ 2 / (2 * ((N : ℝ) + 2))) * spaceLaplacian φ x t)
      (Set.Icc (t - ε ^ 2 / A) t) volume := integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hint_td : IntegrableOn (fun s ↦ timeDeriv φ x t * (s - t))
      (Set.Icc (t - ε ^ 2 / A) t) volume :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn).integrableOn_Icc
  have hne_null : volume (Set.Icc (t - ε ^ 2 / A) t) ≠ 0 := by
    rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hlow := setAverage_Icc_mono (by linarith : t - ε ^ 2 / A < t)
    (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := -(c * ε ^ 2)))
    ((hint_mean.sub hint_c1).sub hint_td)
    fun s hs ↦ by simp only [Pi.sub_apply]; linarith [(abs_le.mp (hs_bound s hs)).1]
  have hupp := setAverage_Icc_mono (by linarith : t - ε ^ 2 / A < t)
    ((hint_mean.sub hint_c1).sub hint_td)
    (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := c * ε ^ 2))
    fun s hs ↦ by simp only [Pi.sub_apply]; linarith [(abs_le.mp (hs_bound s hs)).2]
  rw [setAverage_const hne_null measure_Icc_lt_top.ne,
    setAverage_sub (hint_mean.sub hint_c1) hint_td,
    setAverage_sub hint_mean hint_c1,
    setAverage_const hne_null measure_Icc_lt_top.ne,
    setAverage_Icc_const_mul, setAverage_Icc_sub_eq t hL] at hlow hupp
  have htd : timeDeriv φ x t * (-(ε ^ 2 / A) / 2) = -(ε ^ 2 / (2 * A)) * timeDeriv φ x t := by
    ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ε), abs_le]
  constructor <;> linarith

end ParabolicBallTimeAverage

/-! ### Symmetric Spatial Shift-Difference Ball Average Expansion -/

section ParabolicShiftDiffAverage

variable {N : ℕ}

/-- Symmetric spatial shift-difference ball average expansion on the time slice $t$ for a $C^2$
function at $(x, t)$. -/
theorem parabolic_shiftDiff_ballAverage_asymptotic (hN : 1 ≤ N)
    {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (x, t)) (v : EuclideanSpace ℝ (Fin N)) :
    Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0))
      (fun ε ↦ shiftDiffBallMean (spaceSlice φ t) x ε v - 2 * ε * ⟪spaceGrad φ x t, v⟫_ℝ)
      (fun ε ↦ ε ^ 2) := by
  have hslice : ContDiffAt ℝ 2 (spaceSlice φ t) x := by
    have h2 : spaceSlice φ t = fun y ↦ φ (y, t) := funext fun y ↦ spaceSlice_def φ t y
    rw [h2]; exact hφ.comp x (contDiffAt_id.prodMk contDiffAt_const)
  simpa [spaceGrad_def] using elliptic_shiftDiff_ballAverage_asymptotic hN hslice v

end ParabolicShiftDiffAverage

end Papers.arxiv_2211_16003
