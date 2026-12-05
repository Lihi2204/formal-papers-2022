module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Falini, Tadej Kanduc, Maria Lucia
   Sampoli, Alessandra Sestini, "IgA-BEM for 3D Helmholtz problems on multi-patch domains using
   B-spline tailored numerical integration", arXiv:2204.03940 (v1),
   https://arxiv.org/abs/2204.03940. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03940.KernelAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Uniform Boundedness and Integrability of Weakly Singular BEM Kernels

This module formalizes the uniform off-diagonal boundedness, normal-derivative Helmholtz kernel
decomposition, Bochner integrability, and linear subrectangle diameter bounds for weakly singular
boundary element kernels on regular $C^2$ parametric surface patches from `arXiv:2204.03940v1`:

1. **Uniform boundedness of `g1` and `g2` and diagonal limit of the imaginary normal kernel**:
   uniform bi-Lipschitz chord lower bound on `unitSquare`, uniform boundedness of `g1` and `g2`
   across `(s, t) ∈ D × D` with `t ≠ s`, real/imaginary kernel decomposition of
   `helmholtzNormalGreen`, and vanishing of its imaginary part as `t → s` in `D \ {s}`.
2. **Weakly singular kernel factorizations, Bochner integrability, and linear diameter bound**:
   exact factorizations of `singleLayerSelfKernel` and `doubleLayerSelfKernel` via `g1` and `g2`,
   uniform `O(‖t - s‖⁻¹)` majorants, disk inclusion and Borel measurability for `paramRect`,
   genuine `IntegrableOn` theorems, the linear `C * max H₁ H₂` singular integral bound, and a
   concrete curved-surface instantiation with `coeffL ≠ 0`, `coeffM ≠ 0`, and `coeffN ≠ 0`.

## Main declarations

* `Papers.arxiv_2204_03940.exists_chordDist_lower_bound`,
  `Papers.arxiv_2204_03940.corollary_g1_g2_uniformly_bounded`,
  `Papers.arxiv_2204_03940.helmholtzNormalGreen_re_im`,
  `Papers.arxiv_2204_03940.tendsto_im_helmholtzNormalGreen_nhdsWithin_zero`
* `Papers.arxiv_2204_03940.singleLayerSelfKernel_eq_g1_div`,
  `Papers.arxiv_2204_03940.doubleLayerSelfKernel_eq_neg_g1_mul_g2_div`,
  `Papers.arxiv_2204_03940.exists_selfKernel_pointwise_bound`,
  `Papers.arxiv_2204_03940.paramRect_subset_closedBall`,
  `Papers.arxiv_2204_03940.measurableSet_paramRect`,
  `Papers.arxiv_2204_03940.integrableOn_singleLayerSelfKernel`,
  `Papers.arxiv_2204_03940.integrableOn_doubleLayerSelfKernel`,
  `Papers.arxiv_2204_03940.integrableOn_abs_singleLayerSelfKernel`,
  `Papers.arxiv_2204_03940.integrableOn_abs_doubleLayerSelfKernel`,
  `Papers.arxiv_2204_03940.prop2_singular_integral_bound`,
  `Papers.arxiv_2204_03940.curvedWitnessPatch_satisfies_singularKernel_theory`

## Source correspondence

`Main_rev_all.tex` (`arXiv:2204.03940v1`), proved under standard
Lean axioms:
* Section 2 (, lines 241–244, ) and Section 4.1
  (, line 412, ): `helmholtzNormalGreen_re_im`,
  `tendsto_im_helmholtzNormalGreen_nhdsWithin_zero`.
* Section 7 Appendix (, lines 941–954, `Corollary`):
  `exists_chordDist_lower_bound`, `corollary_g1_g2_uniformly_bounded`.
* Section 7 Appendix (, lines 957–971, , ):
  `singleLayerSelfKernel_eq_g1_div`, `doubleLayerSelfKernel_eq_neg_g1_mul_g2_div`,
  `exists_selfKernel_pointwise_bound`, `paramRect_subset_closedBall`, `measurableSet_paramRect`,
  `integrableOn_singleLayerSelfKernel`, `integrableOn_doubleLayerSelfKernel`,
  `integrableOn_abs_singleLayerSelfKernel`, `integrableOn_abs_doubleLayerSelfKernel`,
  `prop2_singular_integral_bound`, `curvedWitnessPatch_satisfies_singularKernel_theory`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_03940

open Filter InnerProductSpace MeasureTheory Metric ParametricSurface Set WithLp
open scoped ContDiff RealInnerProductSpace Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

noncomputable section

/-! ### 1. Uniform Boundedness of `g1` and `g2` and Vanishing Imaginary Normal Kernel -/

private lemma convex_unitSquare : Convex ℝ unitSquare := by
  intro x hx y hy a b ha hb hab
  rw [mem_unitSquare_iff] at hx hy ⊢
  exact ⟨convex_Icc 0 1 hx.1 hy.1 ha hb hab, convex_Icc 0 1 hx.2 hy.2 ha hb hab⟩

private lemma isClosed_unitSquare : IsClosed unitSquare := by
  rw [unitSquare_def]
  have h0 := (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).continuous
  have h1 := (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).continuous
  exact (isClosed_Icc.preimage h0).inter (isClosed_Icc.preimage h1)

private lemma isCompact_unitSquare : IsCompact unitSquare := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_unitSquare ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨2, fun p hp ↦ ?_⟩
  rw [mem_unitSquare_iff] at hp
  rw [EuclideanSpace.norm_eq]
  have hp0 : p 0 ^ 2 ≤ 1 := by nlinarith [hp.1.1, hp.1.2]
  have hp1 : p 1 ^ 2 ≤ 1 := by nlinarith [hp.2.1, hp.2.2]
  calc
    Real.sqrt (∑ i : Fin 2, ‖p i‖ ^ 2) = Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
      simp [Fin.sum_univ_two]
    _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma zero_mem_unitSquare : (0 : ℝ²) ∈ unitSquare := by simp [mem_unitSquare_iff]

/-- On any regular $C^2$ injective surface patch `IsRegularPatch F`, the Euclidean chord distance
is uniformly bounded below by a positive multiple of the parametric Euclidean distance across
$D \times D$. -/
theorem exists_chordDist_lower_bound {F : ℝ² → ℝ³} (hF : IsRegularPatch F) :
    ∃ c > 0, ∀ s ∈ unitSquare, ∀ t ∈ unitSquare, c * ‖t - s‖ ≤ chordDist F s t := by
  rw [isRegularPatch_iff] at hF
  rcases hF with ⟨hC2, hreg, hinj⟩
  have hcont_df : ContinuousOn (fderiv ℝ F) unitSquare := fun p hp ↦
    ((hC2 p hp).continuousAt_fderiv (by simp)).continuousWithinAt
  let S := unitSquare ×ˢ sphere (0 : ℝ²) 1
  have hS_compact : IsCompact S := isCompact_unitSquare.prod (isCompact_sphere 0 1)
  have hS_nonempty : S.Nonempty := ⟨(0, unitDir 0), zero_mem_unitSquare, by simp⟩
  let φ : ℝ² × ℝ² → ℝ := fun q ↦ ‖fderiv ℝ F q.1 q.2‖
  have hφ_cont : ContinuousOn φ S :=
    ((hcont_df.comp continuousOn_fst (fun q (hq : q ∈ S) ↦ hq.1)).clm_apply
      continuousOn_snd).norm
  obtain ⟨q₀, hq₀S, hq₀min⟩ := hS_compact.exists_isMinOn hS_nonempty hφ_cont
  let c₀ := φ q₀
  have hc₀_pos : 0 < c₀ := by
    have hinj_f := (injective_fderiv_iff_normalCross_ne_zero F q₀.1).mpr (hreg q₀.1 hq₀S.1)
    have hq2_ne : q₀.2 ≠ 0 := by intro h0; have := hq₀S.2; simp [h0] at this
    exact norm_pos_iff.mpr fun h0 ↦ hq2_ne (hinj_f (by simpa using h0))
  have hdf_lower : ∀ s ∈ unitSquare, ∀ v : ℝ², c₀ * ‖v‖ ≤ ‖fderiv ℝ F s v‖ := by
    intro s hs v
    by_cases hv : v = 0
    · simp [hv]
    · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu_mem : ‖v‖⁻¹ • v ∈ sphere (0 : ℝ²) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
      have hmin := isMinOn_iff.mp hq₀min (s, ‖v‖⁻¹ • v) ⟨hs, hu_mem⟩
      simp only [φ, map_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)] at hmin
      exact mul_comm ‖v‖ c₀ ▸ (le_inv_mul_iff₀ hnorm_pos).mp hmin
  have hunif := isCompact_unitSquare.uniformContinuousOn_of_continuous hcont_df
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (c₀ / 2) (half_pos hc₀_pos)
  have hnear : ∀ s ∈ unitSquare, ∀ t ∈ unitSquare, ‖t - s‖ < δ →
      (c₀ / 2) * ‖t - s‖ ≤ chordDist F s t := by
    intro s hs t ht hts
    have hseg_D : segment ℝ s t ⊆ unitSquare := convex_unitSquare.segment_subset hs ht
    have hdiff_seg : ∀ w ∈ segment ℝ s t, DifferentiableAt ℝ F w := fun w hw ↦
      (hC2 w (hseg_D hw)).differentiableAt (by simp)
    have hbound_seg : ∀ w ∈ segment ℝ s t, ‖fderiv ℝ F w - fderiv ℝ F s‖ ≤ c₀ / 2 := by
      intro w hw
      have hws : dist w s < δ := by
        rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
        rw [dist_eq_norm]
        have heq : a • s + b • t - s = b • (t - s) := by
          rw [show a • s + b • t - s = a • s + b • t - (a + b) • s by rw [hab, one_smul],
            add_smul, smul_sub]; abel
        rw [heq, norm_smul, Real.norm_of_nonneg hb]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (by linarith)) hts
      exact le_of_lt (by simpa [dist_eq_norm] using hδ w (hseg_D hw) s hs hws)
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le' hdiff_seg hbound_seg
      (convex_segment s t) (left_mem_segment ℝ s t) (right_mem_segment ℝ s t)
    have hlow := hdf_lower s hs (t - s)
    have hrev : ‖fderiv ℝ F s (t - s)‖ - ‖F t - F s‖ ≤ ‖F t - F s - fderiv ℝ F s (t - s)‖ := by
      rw [norm_sub_rev (F t - F s)]; exact norm_sub_norm_le _ _
    rw [chordDist_apply]; linarith
  let K := (unitSquare ×ˢ unitSquare) ∩ {q : ℝ² × ℝ² | δ ≤ ‖q.2 - q.1‖}
  by_cases hK_ne : K.Nonempty
  · have hK_compact : IsCompact K :=
      (isCompact_unitSquare.prod isCompact_unitSquare).inter_right
        (isClosed_le continuous_const (continuous_snd.sub continuous_fst).norm)
    have hF_cont : ContinuousOn F unitSquare := fun p hp ↦
      (hC2 p hp).continuousAt.continuousWithinAt
    let ψ : ℝ² × ℝ² → ℝ := fun q ↦ ‖F q.2 - F q.1‖ / ‖q.2 - q.1‖
    have hψ_cont : ContinuousOn ψ K :=
      (((hF_cont.comp continuousOn_snd (fun q (hq : q ∈ K) ↦ hq.1.2)).sub
        (hF_cont.comp continuousOn_fst (fun q (hq : q ∈ K) ↦ hq.1.1))).norm).div
        (continuousOn_snd.sub continuousOn_fst).norm fun q hq ↦
          ne_of_gt (lt_of_lt_of_le hδ_pos hq.2)
    obtain ⟨q₁, hq₁K, hq₁min⟩ := hK_compact.exists_isMinOn hK_ne hψ_cont
    have hc₁_pos : 0 < ψ q₁ := by
      have hden_pos : 0 < ‖q₁.2 - q₁.1‖ := lt_of_lt_of_le hδ_pos hq₁K.2
      have hq_ne : q₁.2 ≠ q₁.1 := sub_ne_zero.mp (norm_ne_zero_iff.mp hden_pos.ne')
      have hF_ne : F q₁.2 ≠ F q₁.1 := fun heq ↦ hq_ne (hinj hq₁K.1.2 hq₁K.1.1 heq)
      exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hF_ne)) hden_pos
    refine ⟨min (c₀ / 2) (ψ q₁), lt_min (half_pos hc₀_pos) hc₁_pos, fun s hs t ht ↦ ?_⟩
    by_cases hts : ‖t - s‖ < δ
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans
        (hnear s hs t ht hts)
    · push Not at hts
      have hmin := isMinOn_iff.mp hq₁min (s, t) ⟨⟨hs, ht⟩, hts⟩
      have hden_pos : 0 < ‖t - s‖ := lt_of_lt_of_le hδ_pos hts
      calc
        min (c₀ / 2) (ψ q₁) * ‖t - s‖ ≤ ψ q₁ * ‖t - s‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hden_pos.le
        _ ≤ ψ (s, t) * ‖t - s‖ := mul_le_mul_of_nonneg_right hmin hden_pos.le
        _ = chordDist F s t := by simp [ψ, chordDist_apply, div_mul_cancel₀ _ hden_pos.ne']
  · rw [not_nonempty_iff_eq_empty] at hK_ne
    refine ⟨c₀ / 2, half_pos hc₀_pos, fun s hs t ht ↦ hnear s hs t ht ?_⟩
    by_contra hge; push Not at hge
    have : (s, t) ∈ K := ⟨⟨hs, ht⟩, hge⟩
    rw [hK_ne] at this; exact this

private lemma continuousOn_normalCross_unitSquare {F : ℝ² → ℝ³}
    (hC2 : ∀ p ∈ unitSquare, ContDiffAt ℝ 2 F p) :
    ContinuousOn (normalCross F) unitSquare := fun p hp ↦
  (continuousAt_normalCross (hC2 p hp)).continuousWithinAt

/-- Uniform boundedness of both $g_{1,\mathbf{s}}(\mathbf{t})$ and $g_{2,\mathbf{s}}(\mathbf{t})$
on $D \setminus \{\mathbf{s}\}$, uniformly with respect to $\mathbf{s} \in D$, for any regular
$C^2$ injective surface patch `IsRegularPatch F`. -/
theorem corollary_g1_g2_uniformly_bounded {F : ℝ² → ℝ³} (hF : IsRegularPatch F) :
    (∃ B₁ > 0, ∀ s ∈ unitSquare, ∀ t ∈ unitSquare, t ≠ s → |g1 F s t| ≤ B₁) ∧
      (∃ B₂ ≥ 0, ∀ s ∈ unitSquare, ∀ t ∈ unitSquare, t ≠ s → |g2 F s t| ≤ B₂) := by
  obtain ⟨c, hc_pos, hc_low⟩ := exists_chordDist_lower_bound hF
  rw [isRegularPatch_iff] at hF; rcases hF with ⟨hC2, _, _⟩
  refine ⟨⟨1 / c, one_div_pos.mpr hc_pos, fun s hs t ht hts ↦ ?_⟩, ?_⟩
  · have hnorm_pos : 0 < ‖t - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hts)
    have hch_pos : 0 < chordDist F s t :=
      lt_of_lt_of_le (mul_pos hc_pos hnorm_pos) (hc_low s hs t ht)
    rw [g1_def, abs_div, abs_of_pos hnorm_pos, abs_of_pos hch_pos, div_le_iff₀ hch_pos]
    calc
      ‖t - s‖ = (1 / c) * (c * ‖t - s‖) := by field_simp [hc_pos.ne']
      _ ≤ (1 / c) * chordDist F s t :=
        mul_le_mul_of_nonneg_left (hc_low s hs t ht) (one_div_nonneg.mpr hc_pos.le)
  · have hcont_d2 : ContinuousOn (fun p ↦ ‖iteratedFDeriv ℝ 2 F p‖) unitSquare := fun p hp ↦
      ((hC2 p hp).continuousAt_iteratedFDeriv (k := 2) le_rfl).norm.continuousWithinAt
    have hne : unitSquare.Nonempty := ⟨0, zero_mem_unitSquare⟩
    obtain ⟨p₂, _, hp₂_max⟩ := isCompact_unitSquare.exists_isMaxOn hne hcont_d2
    obtain ⟨pν, _, hpν_max⟩ := isCompact_unitSquare.exists_isMaxOn hne
      (continuousOn_normalCross_unitSquare hC2).norm
    let M₂ := ‖iteratedFDeriv ℝ 2 F p₂‖
    let Mν := ‖normalCross F pν‖
    refine ⟨(5 / 2) * M₂ * Mν / c ^ 2, by positivity, fun s hs t ht hts ↦ ?_⟩
    have hseg_D : segment ℝ t s ⊆ unitSquare := convex_unitSquare.segment_subset ht hs
    have hB_bound : ∀ w ∈ segment ℝ t s,
        ‖fderiv ℝ (fderiv ℝ F) w - fderiv ℝ (fderiv ℝ F) t‖ ≤ 2 * M₂ := fun w hw ↦ by
      rw [TauCeti.norm_fderiv_fderiv_sub]
      linarith [isMaxOn_iff.mp hp₂_max w (hseg_D hw), isMaxOn_iff.mp hp₂_max t ht,
        norm_sub_le (iteratedFDeriv ℝ 2 F w) (iteratedFDeriv ℝ 2 F t)]
    have hT := norm_sub_secondOrderTaylor_le (by positivity)
      (fun w hw ↦ hC2 w (hseg_D hw)) hB_bound
    let R := F s - F t - fderiv ℝ F t (s - t) -
      (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) t (s - t) (s - t)
    have horth : inner ℝ (fderiv ℝ F t (s - t)) (normalCross F t) = 0 :=
      ((Submodule.mem_orthogonal _ _).mp (normalCross_mem_orthogonal_range_fderiv F t)) _
        ⟨s - t, rfl⟩
    have hrel_inner : inner ℝ (relDisp F s t) (normalCross F t) =
        -inner ℝ (R + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) t (s - t) (s - t))
          (normalCross F t) := by
      have hrel : relDisp F s t =
          -((R + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) t (s - t) (s - t)) +
            fderiv ℝ F t (s - t)) := by rw [relDisp_apply]; simp only [R]; abel
      rw [hrel, inner_neg_left, inner_add_left, horth, add_zero]
    have hquad_norm : ‖(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) t (s - t) (s - t)‖ ≤
        (1 / 2) * M₂ * ‖t - s‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), norm_sub_rev t s]
      have htM : ‖fderiv ℝ (fderiv ℝ F) t‖ ≤ M₂ := by
        rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two F t,
          LinearIsometryEquiv.norm_map]
        exact isMaxOn_iff.mp hp₂_max t ht
      have h1 := (fderiv ℝ (fderiv ℝ F) t (s - t)).le_opNorm (s - t)
      have h2 := (fderiv ℝ (fderiv ℝ F) t).le_opNorm (s - t)
      have h3 : ‖fderiv ℝ (fderiv ℝ F) t (s - t) (s - t)‖ ≤ M₂ * ‖s - t‖ ^ 2 :=
        h1.trans ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans (by
          simpa [sq, mul_assoc] using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right htM (norm_nonneg _)) (norm_nonneg _)))
      nlinarith
    have hnum_le : |inner ℝ (relDisp F s t) (normalCross F t)| ≤
        (5 / 2) * M₂ * Mν * ‖t - s‖ ^ 2 := by
      have htν : ‖normalCross F t‖ ≤ Mν := isMaxOn_iff.mp hpν_max t ht
      have hR_le : ‖R‖ ≤ 2 * M₂ * ‖t - s‖ ^ 2 := by simpa [R, norm_sub_rev s t] using hT
      rw [hrel_inner, abs_neg]
      calc
        |inner ℝ (R + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) t (s - t) (s - t)) (normalCross F t)|
            ≤ ‖R + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) t (s - t) (s - t)‖ *
              ‖normalCross F t‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖R‖ + ‖(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) t (s - t) (s - t)‖) *
              ‖normalCross F t‖ := mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
        _ ≤ (2 * M₂ * ‖t - s‖ ^ 2 + (1 / 2) * M₂ * ‖t - s‖ ^ 2) * Mν :=
            mul_le_mul (add_le_add hR_le hquad_norm) htν (norm_nonneg _) (by positivity)
        _ = (5 / 2) * M₂ * Mν * ‖t - s‖ ^ 2 := by ring
    have hnorm_pos : 0 < ‖t - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hts)
    have hch_low : c * ‖t - s‖ ≤ chordDist F s t := hc_low s hs t ht
    have hch_sq_pos : 0 < chordDist F s t ^ 2 :=
      sq_pos_of_pos (lt_of_lt_of_le (mul_pos hc_pos hnorm_pos) hch_low)
    have hch_sq_low : c ^ 2 * ‖t - s‖ ^ 2 ≤ chordDist F s t ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hch_low 2
    rw [g2_def, abs_div, abs_of_pos hch_sq_pos, div_le_iff₀ hch_sq_pos]
    calc
      |inner ℝ (relDisp F s t) (normalCross F t)|
          ≤ (5 / 2) * M₂ * Mν * ‖t - s‖ ^ 2 := hnum_le
      _ = ((5 / 2) * M₂ * Mν / c ^ 2) * (c ^ 2 * ‖t - s‖ ^ 2) := by field_simp [hc_pos.ne']
      _ ≤ ((5 / 2) * M₂ * Mν / c ^ 2) * chordDist F s t ^ 2 :=
          mul_le_mul_of_nonneg_left hch_sq_low (by positivity)

/-- Decomposition of $\partial \mathcal{G}_\kappa / \partial \mathbf{n}_{\mathbf{y}}$ into its
explicit real and imaginary parts for distinct points $\mathbf{x} \ne \mathbf{y}$. -/
theorem helmholtzNormalGreen_re_im (κ : ℝ) {x y : ℝ³} (hxy : x ≠ y) (ny : ℝ³) :
    (helmholtzNormalGreen κ x y ny).re =
        (4 * Real.pi)⁻¹ * (inner ℝ (x - y) ny / ‖x - y‖ ^ 3 *
          (Real.cos (κ * ‖x - y‖) + κ * ‖x - y‖ * Real.sin (κ * ‖x - y‖))) ∧
      (helmholtzNormalGreen κ x y ny).im =
        (4 * Real.pi)⁻¹ * (inner ℝ (x - y) ny / ‖x - y‖ ^ 2 *
          (Real.sin (κ * ‖x - y‖) / ‖x - y‖ - κ * Real.cos (κ * ‖x - y‖))) := by
  let r := ‖x - y‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hexp : Complex.exp (Complex.I * (κ : ℂ) * (r : ℂ)) =
      (Real.cos (κ * r) : ℂ) + (Real.sin (κ * r) : ℂ) * Complex.I := by
    have hmul : Complex.I * (κ : ℂ) * (r : ℂ) = ((κ * r : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  let a : ℝ := (4 * Real.pi)⁻¹ * (inner ℝ (x - y) ny / r ^ 3 *
    (Real.cos (κ * r) + κ * r * Real.sin (κ * r)))
  let b : ℝ := (4 * Real.pi)⁻¹ * (inner ℝ (x - y) ny / r ^ 2 *
    (Real.sin (κ * r) / r - κ * Real.cos (κ * r)))
  have hval : helmholtzNormalGreen κ x y ny = (a : ℂ) + (b : ℂ) * Complex.I := by
    dsimp only [a, b]
    rw [helmholtzNormalGreen_def, helmholtzGreen_def]
    change Complex.exp (Complex.I * (κ : ℂ) * (r : ℂ)) / (4 * (Real.pi : ℂ) * (r : ℂ)) *
        (-(r : ℂ)⁻¹ + Complex.I * (κ : ℂ)) * (-(inner ℝ (x - y) ny : ℂ) / (r : ℂ)) = _
    rw [hexp]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hrC, hpiC]; ring_nf; rw [Complex.I_sq]; ring
  rw [hval]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add,
    sub_zero]
  exact ⟨rfl, rfl⟩

/-- On any regular $C^2$ injective surface patch `IsRegularPatch F`, the imaginary part of
$(\partial \mathcal{G}_\kappa / \partial \mathbf{n}_{\mathbf{y}})(\mathbf{F}(\mathbf{s}),
\mathbf{F}(\mathbf{t}))$ tends to $0$ as $\mathbf{t} \to \mathbf{s}$ in
$D \setminus \{\mathbf{s}\}$. -/
theorem tendsto_im_helmholtzNormalGreen_nhdsWithin_zero {F : ℝ² → ℝ³} (hF : IsRegularPatch F)
    (κ : ℝ) {s : ℝ²} (hs : s ∈ unitSquare) :
    Tendsto (fun t : ℝ² ↦ (helmholtzNormalGreen κ (F s) (F t) (unitNormal F t)).im)
      (nhdsWithin s (unitSquare \ {s})) (nhds 0) := by
  obtain ⟨_, B₂, hB₂_nn, hB₂⟩ := corollary_g1_g2_uniformly_bounded hF
  rw [isRegularPatch_iff] at hF; rcases hF with ⟨hC2, hreg, hinj⟩
  obtain ⟨p₀, hp₀, hp₀_min⟩ := isCompact_unitSquare.exists_isMinOn ⟨s, hs⟩
    (continuousOn_normalCross_unitSquare hC2).norm
  let mν := ‖normalCross F p₀‖
  have hmν_pos : 0 < mν := norm_pos_iff.mpr (hreg p₀ hp₀)
  have hsin_lim : Tendsto (fun r : ℝ ↦ Real.sin (κ * r) / r - κ * Real.cos (κ * r))
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hd : HasDerivAt (fun r : ℝ ↦ Real.sin (κ * r)) κ 0 :=
      ((Real.hasDerivAt_sin (κ * 0)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_mul κ)).congr_deriv (by simp)
    have hsl : Tendsto (fun r : ℝ ↦ Real.sin (κ * r) / r) (nhdsWithin 0 {0}ᶜ) (nhds κ) :=
      (hasDerivAt_iff_tendsto_slope.mp hd).congr fun r ↦ by
        simp [slope_def_field, div_eq_mul_inv, mul_comm]
    have hc : Continuous (fun r : ℝ ↦ κ * Real.cos (κ * r)) := by fun_prop
    have hcos : Tendsto (fun r : ℝ ↦ κ * Real.cos (κ * r)) (nhdsWithin 0 {0}ᶜ) (nhds κ) := by
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa using hsl.sub hcos
  have hr_tendsto : Tendsto (fun t : ℝ² ↦ ‖F s - F t‖)
      (nhdsWithin s (unitSquare \ {s})) (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hrc : ContinuousAt (fun t : ℝ² ↦ ‖F s - F t‖) s :=
        (continuousAt_const.sub (hC2 s hs).continuousAt).norm
      simpa using hrc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [mem_compl_singleton_iff, norm_ne_zero_iff, sub_ne_zero]
      exact fun heq ↦ ht.2 (mem_singleton_iff.mpr (hinj ht.1 hs heq.symm))
  have hfac_zero := hsin_lim.comp hr_tendsto
  refine squeeze_zero_norm' ?_
    (((hfac_zero.norm).const_mul ((4 * Real.pi)⁻¹ * (B₂ / mν))).trans (by simp))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hts : t ≠ s := ht.2
  have hFsFt : F s ≠ F t := fun heq ↦ hts (hinj ht.1 hs heq.symm)
  rw [(helmholtzNormalGreen_re_im κ hFsFt (unitNormal F t)).2]
  have hrel_un : inner ℝ (F s - F t) (unitNormal F t) / ‖F s - F t‖ ^ 2 =
      -(g2 F s t / ‖normalCross F t‖) := by
    rw [unitNormal_def, real_inner_smul_right, g2_apply, norm_sub_rev (F s) (F t)]
    have hsub : F s - F t = -(F t - F s) := by abel
    rw [hsub, inner_neg_left]; ring
  rw [hrel_un, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (inv_pos.mpr (by positivity : 0 < 4 * Real.pi)), abs_neg, abs_div,
    abs_of_pos (norm_pos_iff.mpr (hreg t ht.1))]
  have hquot_le : |g2 F s t| / ‖normalCross F t‖ ≤ B₂ / mν :=
    div_le_div₀ hB₂_nn (hB₂ s hs t ht.1 hts) hmν_pos (isMinOn_iff.mp hp₀_min t ht.1)
  simp only [Function.comp_apply, Real.norm_eq_abs]
  calc
    (4 * Real.pi)⁻¹ * (|g2 F s t| / ‖normalCross F t‖ *
        |Real.sin (κ * ‖F s - F t‖) / ‖F s - F t‖ - κ * Real.cos (κ * ‖F s - F t‖)|)
        ≤ (4 * Real.pi)⁻¹ * (B₂ / mν *
          |Real.sin (κ * ‖F s - F t‖) / ‖F s - F t‖ - κ * Real.cos (κ * ‖F s - F t‖)|) := by
          gcongr
    _ = (4 * Real.pi)⁻¹ * (B₂ / mν) *
          |Real.sin (κ * ‖F s - F t‖) / ‖F s - F t‖ - κ * Real.cos (κ * ‖F s - F t‖)| := by ring

/-! ### 2. Singular Kernel Factorizations, Bochner Integrability, and Linear Diameter Bound -/

/-- Exact factorization $U_{\mathrm{SL}}(\mathbf{s}, \mathbf{t}) =
g_{1,\mathbf{s}}(\mathbf{t}) / \|\mathbf{t} - \mathbf{s}\|_2$ for $\mathbf{t} \ne \mathbf{s}$. -/
theorem singleLayerSelfKernel_eq_g1_div {F : ℝ² → ℝ³} {s t : ℝ²} (hts : t ≠ s) :
    singleLayerSelfKernel F s t = g1 F s t / ‖t - s‖ := by
  have hn : ‖t - s‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hts)
  rw [singleLayerSelfKernel_apply, g1_apply, norm_sub_rev (F s) (F t)]; field_simp [hn]

/-- Exact factorization $U_{\mathrm{DL}}(\mathbf{s}, \mathbf{t}) =
-(g_{1,\mathbf{s}}(\mathbf{t})\, g_{2,\mathbf{s}}(\mathbf{t})) / \|\mathbf{t} - \mathbf{s}\|_2$
for $\mathbf{t} \ne \mathbf{s}$. -/
theorem doubleLayerSelfKernel_eq_neg_g1_mul_g2_div {F : ℝ² → ℝ³} {s t : ℝ²} (hts : t ≠ s) :
    doubleLayerSelfKernel F s t = -(g1 F s t * g2 F s t) / ‖t - s‖ := by
  have hn : ‖t - s‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hts)
  rw [doubleLayerSelfKernel_apply, g1_apply, g2_apply, norm_sub_rev (F s) (F t)]
  have hsub : F s - F t = -(F t - F s) := by abel
  rw [hsub, inner_neg_left]; field_simp [hn]

/-- Uniform pointwise majorant $|U(\mathbf{s}, \mathbf{t})| \le Q / \|\mathbf{t} - \mathbf{s}\|_2$
across $(\mathbf{s}, \mathbf{t}) \in D \times D$ with $\mathbf{s} \ne \mathbf{t}$ for both
`singleLayerSelfKernel` and `doubleLayerSelfKernel`. -/
theorem exists_selfKernel_pointwise_bound {F : ℝ² → ℝ³} (hF : IsRegularPatch F) :
    ∃ Q > 0, ∀ s ∈ unitSquare, ∀ t ∈ unitSquare, s ≠ t →
      |singleLayerSelfKernel F s t| ≤ Q / ‖t - s‖ ∧
        |doubleLayerSelfKernel F s t| ≤ Q / ‖t - s‖ := by
  obtain ⟨⟨B₁, hB₁_pos, hB₁⟩, ⟨B₂, hB₂_nn, hB₂⟩⟩ := corollary_g1_g2_uniformly_bounded hF
  refine ⟨B₁ + B₁ * B₂, by positivity, fun s hs t ht hst ↦ ?_⟩
  have hts : t ≠ s := hst.symm
  have hn_pos : 0 < ‖t - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hts)
  have hb1 := hB₁ s hs t ht hts
  have hb2 := hB₂ s hs t ht hts
  constructor
  · rw [singleLayerSelfKernel_eq_g1_div hts, abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
  · rw [doubleLayerSelfKernel_eq_neg_g1_mul_g2_div hts, abs_div, abs_neg, abs_mul,
      abs_of_pos hn_pos]
    have hmul : |g1 F s t| * |g2 F s t| ≤ B₁ * B₂ :=
      mul_le_mul hb1 hb2 (abs_nonneg _) hB₁_pos.le
    exact div_le_div_of_nonneg_right (by linarith) hn_pos.le

/-- Any axis-aligned parametric rectangle `paramRect a₁ a₂ H₁ H₂` containing $\mathbf{s}$ is
contained in the closed Euclidean disk around $\mathbf{s}$ of radius
$\sqrt{2} \max(H_1, H_2)$. -/
theorem paramRect_subset_closedBall {a₁ a₂ H₁ H₂ : ℝ} {s : ℝ²}
    (hs : s ∈ paramRect a₁ a₂ H₁ H₂) :
    paramRect a₁ a₂ H₁ H₂ ⊆ closedBall s (Real.sqrt 2 * max H₁ H₂) := by
  intro t ht
  rw [mem_paramRect_iff] at hs ht
  rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
  have hm : 0 ≤ max H₁ H₂ := le_trans (by linarith [hs.1.1, hs.1.2] : 0 ≤ H₁) (le_max_left H₁ H₂)
  have hd0 : |t 0 - s 0| ≤ max H₁ H₂ :=
    (abs_sub_le_iff.mpr ⟨by linarith [ht.1.2, hs.1.1], by linarith [ht.1.1, hs.1.2]⟩).trans
      (le_max_left H₁ H₂)
  have hd1 : |t 1 - s 1| ≤ max H₁ H₂ :=
    (abs_sub_le_iff.mpr ⟨by linarith [ht.2.2, hs.2.1], by linarith [ht.2.1, hs.2.2]⟩).trans
      (le_max_right H₁ H₂)
  have hsq0 : (t 0 - s 0) ^ 2 ≤ max H₁ H₂ ^ 2 := by
    simpa [sq_abs] using sq_le_sq.mpr (by simpa [abs_of_nonneg hm] using hd0)
  have hsq1 : (t 1 - s 1) ^ 2 ≤ max H₁ H₂ ^ 2 := by
    simpa [sq_abs] using sq_le_sq.mpr (by simpa [abs_of_nonneg hm] using hd1)
  calc
    Real.sqrt (∑ i : Fin 2, ‖(t - s) i‖ ^ 2)
        = Real.sqrt ((t 0 - s 0) ^ 2 + (t 1 - s 1) ^ 2) := by simp [Fin.sum_univ_two]
    _ ≤ Real.sqrt (2 * max H₁ H₂ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt 2 * max H₁ H₂ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hm]

/-- Every axis-aligned parametric rectangle `paramRect a₁ a₂ H₁ H₂` is Borel measurable in
$\mathbb{R}^2$. -/
theorem measurableSet_paramRect (a₁ a₂ H₁ H₂ : ℝ) :
    MeasurableSet (paramRect a₁ a₂ H₁ H₂) := by
  rw [paramRect_def]
  have h0 := (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).continuous
  have h1 := (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).continuous
  exact ((isClosed_Icc.preimage h0).inter (isClosed_Icc.preimage h1)).measurableSet

private lemma unitSquare_subset_ball_three {s : ℝ²} (hs : s ∈ unitSquare) :
    unitSquare ⊆ ball s 3 := by
  intro t ht
  rw [mem_unitSquare_iff] at hs ht
  rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
  have h0 : (t 0 - s 0) ^ 2 ≤ 1 := by nlinarith [hs.1.1, hs.1.2, ht.1.1, ht.1.2]
  have h1 : (t 1 - s 1) ^ 2 ≤ 1 := by nlinarith [hs.2.1, hs.2.2, ht.2.1, ht.2.2]
  calc
    Real.sqrt (∑ i : Fin 2, ‖(t - s) i‖ ^ 2)
        = Real.sqrt ((t 0 - s 0) ^ 2 + (t 1 - s 1) ^ 2) := by simp [Fin.sum_univ_two]
    _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
    _ < Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma neg_finrank_lt_neg_one : -(Module.finrank ℝ ℝ² : ℝ) < -1 := by
  simp [finrank_euclideanSpace]

private lemma ae_restrict_mem_and_ne {S : Set ℝ²} (hS : MeasurableSet S) (s : ℝ²) :
    ∀ᵐ t ∂volume.restrict S, t ∈ S ∧ t ≠ s := by
  have hne : ∀ᵐ t : ℝ² ∂volume, t ≠ s := ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae hne] with t ht1 ht2 using ⟨ht1, ht2⟩

/-- Bochner integrability of `singleLayerSelfKernel F s` on any subrectangle
`paramRect a₁ a₂ H₁ H₂ ⊆ unitSquare` for $\mathbf{s} \in D$ under `IsRegularPatch F`. -/
theorem integrableOn_singleLayerSelfKernel {F : ℝ² → ℝ³} (hF : IsRegularPatch F)
    {a₁ a₂ H₁ H₂ : ℝ} (hR : paramRect a₁ a₂ H₁ H₂ ⊆ unitSquare) {s : ℝ²} (hs : s ∈ unitSquare) :
    IntegrableOn (singleLayerSelfKernel F s) (paramRect a₁ a₂ H₁ H₂) volume := by
  obtain ⟨Q, _, hQ⟩ := exists_selfKernel_pointwise_bound hF
  have hF_cont : ContinuousOn F (paramRect a₁ a₂ H₁ H₂) :=
    (show ContinuousOn F unitSquare from fun p hp ↦
      ((isRegularPatch_iff F).mp hF |>.1 p hp).continuousAt.continuousWithinAt).mono hR
  have hmeas_R := measurableSet_paramRect a₁ a₂ H₁ H₂
  have haesm : AEStronglyMeasurable (singleLayerSelfKernel F s)
      (volume.restrict (paramRect a₁ a₂ H₁ H₂)) := by
    have hnorm : ContinuousOn (fun t : ℝ² ↦ ‖F s - F t‖) (paramRect a₁ a₂ H₁ H₂) :=
      (continuousOn_const.sub hF_cont).norm
    have hfun : singleLayerSelfKernel F s = fun t ↦ (‖F s - F t‖)⁻¹ := by
      funext t; exact singleLayerSelfKernel_apply F s t
    rw [hfun]
    exact (hnorm.aestronglyMeasurable hmeas_R).aemeasurable.inv.aestronglyMeasurable
  have hball : IntegrableOn (fun t : ℝ² ↦ Q * ‖s - t‖ ^ (-1 : ℝ)) (ball s 3) volume :=
    (TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) neg_finrank_lt_neg_one s
      (R := 3)).const_mul Q
  refine (hball.mono_set (hR.trans (unitSquare_subset_ball_three hs))).mono' haesm ?_
  filter_upwards [ae_restrict_mem_and_ne hmeas_R s] with t ⟨htR, hts⟩
  rw [Real.norm_eq_abs, norm_sub_rev s t, Real.rpow_neg_one, ← div_eq_mul_inv]
  exact (hQ s hs t (hR htR) hts.symm).1

/-- Bochner integrability of `doubleLayerSelfKernel F s` on any subrectangle
`paramRect a₁ a₂ H₁ H₂ ⊆ unitSquare` for $\mathbf{s} \in D$ under `IsRegularPatch F`. -/
theorem integrableOn_doubleLayerSelfKernel {F : ℝ² → ℝ³} (hF : IsRegularPatch F)
    {a₁ a₂ H₁ H₂ : ℝ} (hR : paramRect a₁ a₂ H₁ H₂ ⊆ unitSquare) {s : ℝ²} (hs : s ∈ unitSquare) :
    IntegrableOn (doubleLayerSelfKernel F s) (paramRect a₁ a₂ H₁ H₂) volume := by
  obtain ⟨Q, _, hQ⟩ := exists_selfKernel_pointwise_bound hF
  have hC2 := (isRegularPatch_iff F).mp hF |>.1
  have hF_cont : ContinuousOn F (paramRect a₁ a₂ H₁ H₂) :=
    (show ContinuousOn F unitSquare from fun p hp ↦
      (hC2 p hp).continuousAt.continuousWithinAt).mono hR
  have hnc_cont : ContinuousOn (normalCross F) (paramRect a₁ a₂ H₁ H₂) :=
    (continuousOn_normalCross_unitSquare hC2).mono hR
  have hmeas_R := measurableSet_paramRect a₁ a₂ H₁ H₂
  have haesm : AEStronglyMeasurable (doubleLayerSelfKernel F s)
      (volume.restrict (paramRect a₁ a₂ H₁ H₂)) := by
    have hnum : ContinuousOn (fun t : ℝ² ↦ inner ℝ (F s - F t) (normalCross F t))
        (paramRect a₁ a₂ H₁ H₂) := (continuousOn_const.sub hF_cont).inner hnc_cont
    have hden : ContinuousOn (fun t : ℝ² ↦ ‖F s - F t‖ ^ 3) (paramRect a₁ a₂ H₁ H₂) :=
      (continuousOn_const.sub hF_cont).norm.pow 3
    have hfun : doubleLayerSelfKernel F s =
        fun t ↦ inner ℝ (F s - F t) (normalCross F t) / ‖F s - F t‖ ^ 3 := by
      funext t; exact doubleLayerSelfKernel_apply F s t
    rw [hfun]
    exact ((hnum.aestronglyMeasurable hmeas_R).aemeasurable.div
      (hden.aestronglyMeasurable hmeas_R).aemeasurable).aestronglyMeasurable
  have hball : IntegrableOn (fun t : ℝ² ↦ Q * ‖s - t‖ ^ (-1 : ℝ)) (ball s 3) volume :=
    (TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) neg_finrank_lt_neg_one s
      (R := 3)).const_mul Q
  refine (hball.mono_set (hR.trans (unitSquare_subset_ball_three hs))).mono' haesm ?_
  filter_upwards [ae_restrict_mem_and_ne hmeas_R s] with t ⟨htR, hts⟩
  rw [Real.norm_eq_abs, norm_sub_rev s t, Real.rpow_neg_one, ← div_eq_mul_inv]
  exact (hQ s hs t (hR htR) hts.symm).2

/-- Integrability of `t ↦ |singleLayerSelfKernel F s t|` on any subrectangle
`paramRect a₁ a₂ H₁ H₂ ⊆ unitSquare`. -/
theorem integrableOn_abs_singleLayerSelfKernel {F : ℝ² → ℝ³} (hF : IsRegularPatch F)
    {a₁ a₂ H₁ H₂ : ℝ} (hR : paramRect a₁ a₂ H₁ H₂ ⊆ unitSquare) {s : ℝ²} (hs : s ∈ unitSquare) :
    IntegrableOn (fun t ↦ |singleLayerSelfKernel F s t|) (paramRect a₁ a₂ H₁ H₂) volume :=
  (integrableOn_singleLayerSelfKernel hF hR hs).norm

/-- Integrability of `t ↦ |doubleLayerSelfKernel F s t|` on any subrectangle
`paramRect a₁ a₂ H₁ H₂ ⊆ unitSquare`. -/
theorem integrableOn_abs_doubleLayerSelfKernel {F : ℝ² → ℝ³} (hF : IsRegularPatch F)
    {a₁ a₂ H₁ H₂ : ℝ} (hR : paramRect a₁ a₂ H₁ H₂ ⊆ unitSquare) {s : ℝ²} (hs : s ∈ unitSquare) :
    IntegrableOn (fun t ↦ |doubleLayerSelfKernel F s t|) (paramRect a₁ a₂ H₁ H₂) volume :=
  (integrableOn_doubleLayerSelfKernel hF hR hs).norm

/-- Linear diameter upper bound on singular subrectangle integrals: there exists $C > 0$ depending
only on the regular patch $\mathbf{F}$ such that for every subrectangle
$R = [a_1, a_1 + H_1] \times [a_2, a_2 + H_2] \subseteq D$ and every $\mathbf{s} \in R$, both
$\int_R |U_{\mathrm{SL}}(\mathbf{s}, \mathbf{t})|\, d\mathbf{t}$ and
$\int_R |U_{\mathrm{DL}}(\mathbf{s}, \mathbf{t})|\, d\mathbf{t}$ are bounded by
$C \max(H_1, H_2)$. -/
theorem prop2_singular_integral_bound {F : ℝ² → ℝ³} (hF : IsRegularPatch F) :
    ∃ C > 0, ∀ a₁ a₂ H₁ H₂ : ℝ, 0 ≤ H₁ → 0 ≤ H₂ →
      paramRect a₁ a₂ H₁ H₂ ⊆ unitSquare →
      ∀ s ∈ paramRect a₁ a₂ H₁ H₂,
        (∫ t in paramRect a₁ a₂ H₁ H₂, |singleLayerSelfKernel F s t|) ≤ C * max H₁ H₂ ∧
          (∫ t in paramRect a₁ a₂ H₁ H₂, |doubleLayerSelfKernel F s t|) ≤ C * max H₁ H₂ := by
  obtain ⟨Q, hQ_pos, hQ⟩ := exists_selfKernel_pointwise_bound hF
  have hvol_pos : 0 < volume.real (ball (0 : ℝ²) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : ℝ²) one_pos).ne'
      measure_ball_lt_top.ne
  let C := Q * (2 * volume.real (ball (0 : ℝ²) 1) * Real.sqrt 2)
  refine ⟨C, by positivity, fun a₁ a₂ H₁ H₂ hH₁ _ hR s hsR ↦ ?_⟩
  have hs : s ∈ unitSquare := hR hsR
  let r := Real.sqrt 2 * max H₁ H₂
  have hr_nn : 0 ≤ r := mul_nonneg (Real.sqrt_nonneg 2) (le_trans hH₁ (le_max_left H₁ H₂))
  have hsub : paramRect a₁ a₂ H₁ H₂ ⊆ closedBall s r := paramRect_subset_closedBall hsR
  have hae_ball : (closedBall s r : Set ℝ²) =ᵐ[volume] ball s r :=
    MeasureTheory.Measure.addHaar_closedBall_ae_eq_ball volume s r
  have hball : IntegrableOn (fun t : ℝ² ↦ Q * ‖s - t‖ ^ (-1 : ℝ)) (ball s r) volume :=
    (TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) neg_finrank_lt_neg_one s
      (R := r)).const_mul Q
  have hmaj_cb := hball.congr_set_ae hae_ball
  have hmaj_R := hmaj_cb.mono_set hsub
  have hint_cb : ∫ t in closedBall s r, Q * ‖s - t‖ ^ (-1 : ℝ) = C * max H₁ H₂ := by
    rw [setIntegral_congr_set hae_ball, integral_const_mul,
      TauCeti.integral_norm_sub_rpow_ball (mu := volume) neg_finrank_lt_neg_one hr_nn s]
    simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat]
    norm_num; simp only [C, r]; ring
  have hne_ae := ae_restrict_mem_and_ne (measurableSet_paramRect a₁ a₂ H₁ H₂) s
  have hmaj_mono : ∫ t in paramRect a₁ a₂ H₁ H₂, Q * ‖s - t‖ ^ (-1 : ℝ) ≤ C * max H₁ H₂ := by
    rw [← hint_cb]
    exact setIntegral_mono_set hmaj_cb
      (Eventually.of_forall fun _ ↦ mul_nonneg hQ_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
      hsub.eventuallySubset
  constructor
  · refine (setIntegral_mono_ae_restrict (integrableOn_abs_singleLayerSelfKernel hF hR hs)
      hmaj_R ?_).trans hmaj_mono
    filter_upwards [hne_ae] with t ⟨htR, hts⟩
    rw [norm_sub_rev s t, Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (hQ s hs t (hR htR) hts.symm).1
  · refine (setIntegral_mono_ae_restrict (integrableOn_abs_doubleLayerSelfKernel hF hR hs)
      hmaj_R ?_).trans hmaj_mono
    filter_upwards [hne_ae] with t ⟨htR, hts⟩
    rw [norm_sub_rev s t, Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (hQ s hs t (hR htR) hts.symm).2

/-- Joint curved-surface witness theorem: `curvedWitnessPatch` is a genuine non-planar regular
$C^2$ injective surface patch in $\mathbb{R}^3$ whose second fundamental form coefficients satisfy
$L \ne 0$, $M \ne 0$, and $N \ne 0$ everywhere on $D$ while simultaneously satisfying the polar
limit formulas, uniform boundedness of $g_1$ and $g_2$, and the linear singular integral bound. -/
theorem curvedWitnessPatch_satisfies_singularKernel_theory :
    IsRegularPatch curvedWitnessPatch ∧
      (∀ s ∈ unitSquare, coeffL curvedWitnessPatch s ≠ 0 ∧
        coeffM curvedWitnessPatch s ≠ 0 ∧ coeffN curvedWitnessPatch s ≠ 0) ∧
      (∀ s ∈ unitSquare, ∀ θ : ℝ,
        Tendsto (fun ρ : ℝ ↦ ρ / chordDist curvedWitnessPatch s (s + ρ • unitDir θ))
          (nhdsWithin 0 (Ioi 0))
          (nhds (1 / Real.sqrt (coeffE curvedWitnessPatch s * Real.cos θ ^ 2 +
            2 * coeffF curvedWitnessPatch s * Real.sin θ * Real.cos θ +
            coeffG curvedWitnessPatch s * Real.sin θ ^ 2)))) ∧
      ((∃ B₁ > 0, ∀ s ∈ unitSquare, ∀ t ∈ unitSquare, t ≠ s →
          |g1 curvedWitnessPatch s t| ≤ B₁) ∧
        (∃ B₂ ≥ 0, ∀ s ∈ unitSquare, ∀ t ∈ unitSquare, t ≠ s →
          |g2 curvedWitnessPatch s t| ≤ B₂)) ∧
      (∃ C > 0, ∀ a₁ a₂ H₁ H₂ : ℝ, 0 ≤ H₁ → 0 ≤ H₂ →
        paramRect a₁ a₂ H₁ H₂ ⊆ unitSquare →
        ∀ s ∈ paramRect a₁ a₂ H₁ H₂,
          (∫ t in paramRect a₁ a₂ H₁ H₂, |singleLayerSelfKernel curvedWitnessPatch s t|) ≤
            C * max H₁ H₂ ∧
          (∫ t in paramRect a₁ a₂ H₁ H₂, |doubleLayerSelfKernel curvedWitnessPatch s t|) ≤
            C * max H₁ H₂) := by
  refine ⟨isRegularPatch_curvedWitnessPatch, ?_,
    fun s hs θ ↦ prop1_lim1_of_isRegularPatch isRegularPatch_curvedWitnessPatch hs θ,
    corollary_g1_g2_uniformly_bounded isRegularPatch_curvedWitnessPatch,
    prop2_singular_integral_bound isRegularPatch_curvedWitnessPatch⟩
  intro s _
  obtain ⟨hL, hM, hN⟩ := curvedWitness_coeffs s
  rw [hL, hM, hN]; norm_num

end

end Papers.arxiv_2204_03940

