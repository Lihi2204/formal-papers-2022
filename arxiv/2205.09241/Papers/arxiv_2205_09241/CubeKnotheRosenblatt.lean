module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Elamvazhuthi, Bahman Gharesifard,
   Andrea Bertozzi, Stanley Osher, "Neural ODE Control for Trajectory Approximation of
   Continuity Equation", arXiv:2205.09241 (v1), https://arxiv.org/abs/2205.09241. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2205_09241.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Support
import PaperLib.Analysis.ODE.NonautonomousFlow
import PaperLib.MeasureTheory.OptimalTransport.ContinuityEquationSource
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Smooth Density Approximation and Knothe–Rosenblatt Cube Diffeomorphisms

Provides $L^1$-approximation of compactly supported Lebesgue-absolutely-continuous measures by
smooth densities, Wasserstein transport stability under $L^1$ density perturbation, and
triangular $C^\infty$ Knothe–Rosenblatt diffeomorphisms on $(-M, M)^d$ backing Corollary 4.2
(`\label{cor:appctr}`) of Elamvazhuthi, Gharesifard, Bertozzi, and Osher (`arXiv:2205.09241v1`).

## Main declarations

* `Papers.«arxiv-2205.09241».exists_smooth_density_l1_approx`
* `Papers.«arxiv-2205.09241».wasserstein_dist_map_le_of_l1`
* `Papers.«arxiv-2205.09241».CubeDensity`
* `Papers.«arxiv-2205.09241».IsCubeTriangularDiff`
* `Papers.«arxiv-2205.09241».exists_cube_knotheRosenblatt`
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set Topology
open scoped BoundedContinuousFunction CompactlySupported ContDiff Convolution ENNReal NNReal

namespace Papers.arxiv_2205_09241

/-- `d`-dimensional Euclidean space `EuclideanSpace ℝ (Fin d)`. -/
abbrev Eucl (d : ℕ) := EuclideanSpace ℝ (Fin d)
/-- Measure with real-valued density `f` truncated at zero. -/
noncomputable abbrev wdReal {H : Type*} [MeasurableSpace H]
    (μ : Measure H) (f : H → ℝ) : Measure H := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
/-- Smoothness order `⊤` (`C^∞`). -/
abbrev CInf : ℕ∞ := ⊤
/-- `d`-tuple coordinate space `Fin d → ℝ`. -/
abbrev FinR (d : ℕ) := Fin d → ℝ
/-- Canonical continuous linear equivalence between `EuclideanSpace ℝ (Fin d)` and `Fin d → ℝ`. -/
noncomputable abbrev eLpD (d : ℕ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)

/-! ### Shared calculus helpers -/

private theorem fderiv_prod_apply {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E × F → G} {a : E} {b : F} (hf : DifferentiableAt ℝ f (a, b)) (da : E) (db : F) :
    fderiv ℝ f (a, b) (da, db) =
      fderiv ℝ (fun x ↦ f (x, b)) a da + fderiv ℝ (fun y ↦ f (a, y)) b db := by
  have h1 : fderiv ℝ (fun x ↦ f (x, b)) a =
      (fderiv ℝ f (a, b)).comp (ContinuousLinearMap.inl ℝ E F) :=
    (hf.hasFDerivAt.comp (g := f) a ((hasFDerivAt_id a).prodMk (hasFDerivAt_const b a))).fderiv
  have h2 : fderiv ℝ (fun y ↦ f (a, y)) b =
      (fderiv ℝ f (a, b)).comp (ContinuousLinearMap.inr ℝ E F) :=
    (hf.hasFDerivAt.comp (g := f) b ((hasFDerivAt_const a b).prodMk (hasFDerivAt_id b))).fderiv
  have hpair : (da, db) =
      ContinuousLinearMap.inl ℝ E F da + ContinuousLinearMap.inr ℝ E F db := by ext <;> simp
  rw [hpair, map_add, ← ContinuousLinearMap.comp_apply, ← h1,
    ← ContinuousLinearMap.comp_apply, ← h2]

/-- Smoothness of an implicit inverse branch via the inverse function theorem. -/
theorem contDiffAt_implicit_snd {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [CompleteSpace U] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {G : U × Z → Z} {T : U → Z} {U₀ : Set U} (hU₀ : IsOpen U₀)
    {u₀ : U} (hu₀ : u₀ ∈ U₀) (hG_cd : ContDiffAt ℝ (⊤ : ℕ∞) G (u₀, T u₀))
    (hT_eq : ∀ u ∈ U₀, G (u, T u) = 0)
    (hT_uniq : ∀ u ∈ U₀, ∀ z, G (u, z) = 0 → z = T u)
    (e_z : Z ≃L[ℝ] Z) (he_z : (e_z : Z →L[ℝ] Z) = fderiv ℝ (fun z ↦ G (u₀, z)) (T u₀)) :
    ContDiffAt ℝ (⊤ : ℕ∞) T u₀ := by
  let z₀ := T u₀; let g₀ : U →L[ℝ] Z := fderiv ℝ (fun u ↦ G (u, z₀)) u₀
  let D₀ : Z →L[ℝ] Z := fderiv ℝ (fun z ↦ G (u₀, z)) z₀
  have hG_at := (hG_cd.differentiableAt (by decide)).hasFDerivAt
  have hG_fd : HasFDerivAt G (g₀.comp (ContinuousLinearMap.fst ℝ U Z) +
      D₀.comp (ContinuousLinearMap.snd ℝ U Z)) (u₀, z₀) :=
    hG_at.congr_fderiv (ContinuousLinearMap.ext fun ⟨du, dz⟩ ↦
      fderiv_prod_apply (hG_cd.differentiableAt (by decide)) du dz)
  let df₀ : (U × Z) →L[ℝ] (U × Z) := (ContinuousLinearMap.fst ℝ U Z).prod
    (g₀.comp (ContinuousLinearMap.fst ℝ U Z) + D₀.comp (ContinuousLinearMap.snd ℝ U Z))
  let B₀ : (U × Z) →L[ℝ] (U × Z) := (ContinuousLinearMap.fst ℝ U Z).prod
    (e_z.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ U Z - g₀.comp (ContinuousLinearMap.fst ℝ U Z)))
  let e_F : (U × Z) ≃L[ℝ] (U × Z) :=
    { toLinearEquiv := LinearEquiv.ofLinearMap df₀.toLinearMap B₀.toLinearMap
        (LinearMap.ext fun q ↦ by ext <;> simp [df₀, B₀, D₀, z₀, ← he_z])
        (LinearMap.ext fun q ↦ by ext <;> simp [df₀, B₀, D₀, z₀, ← he_z])
      continuous_toFun := df₀.cont, continuous_invFun := B₀.cont }
  have hF_fd : HasFDerivAt (fun r : U × Z ↦ (r.1, G r)) (e_F : (U × Z) →L[ℝ] (U × Z)) (u₀, z₀) :=
    (hasFDerivAt_fst (𝕜 := ℝ)).prodMk hG_fd
  have hfa : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : U × Z ↦ (r.1, G r)) (u₀, z₀) :=
    contDiffAt_fst.prodMk hG_cd
  let φ_loc := hfa.localInverse hF_fd (by simp)
  have hFz₀ : (u₀, G (u₀, z₀)) = (u₀, (0 : Z)) := Prod.ext rfl (hT_eq u₀ hu₀)
  refine ((contDiffAt_snd (𝕜 := ℝ) (p := φ_loc (u₀, (0 : Z)))).comp u₀
    ((by simpa [hFz₀] using hfa.to_localInverse hF_fd (by simp) :
      ContDiffAt ℝ (⊤ : ℕ∞) φ_loc (u₀, (0 : Z))).comp u₀
      (contDiffAt_id.prodMk contDiffAt_const))).congr_of_eventuallyEq ?_
  have hmem : (u₀, (0 : Z)) ∈ (hfa.toOpenPartialHomeomorph _ hF_fd (by simp)).target := by
    rw [← hFz₀]; exact hfa.image_mem_toOpenPartialHomeomorph_target hF_fd (by simp)
  filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
    ((hfa.toOpenPartialHomeomorph _ hF_fd (by simp)).open_target.mem_nhds hmem),
    hU₀.mem_nhds hu₀] with u hu huU
  have hrinv := (hfa.toOpenPartialHomeomorph _ hF_fd (by simp)).right_inv hu
  have h1 := congrArg Prod.snd hrinv
  have h2 := congrArg Prod.fst hrinv
  dsimp only at h1 h2
  have hG0 : G (u, (φ_loc (u, 0)).2) = 0 := by
    have hfst : (φ_loc (u, 0)).1 = u := h2
    have hpair : ((φ_loc (u, 0)).1, G (φ_loc (u, 0))) = (u, (0 : Z)) := hrinv
    have hsnd : G (φ_loc (u, 0)) = 0 := h1
    have hpt : (u, (φ_loc (u, 0)).2) = φ_loc (u, 0) := Prod.ext hfst.symm rfl
    rwa [hpt]
  exact (hT_uniq u huU _ hG0).symm

/-- Chain rule for conjugation of a map `S` by a continuous linear equivalence `e`. -/
theorem fderiv_conj_equiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {S : F → F} {z : E}
    (hS : DifferentiableAt ℝ S (e z)) :
    fderiv ℝ (fun w ↦ e.symm (S (e w))) z =
      (e.symm : F →L[ℝ] E).comp ((fderiv ℝ S (e z)).comp (e : E →L[ℝ] F)) :=
  (e.symm.hasFDerivAt.comp z (hS.hasFDerivAt.comp z e.hasFDerivAt)).fderiv

/-! ### 1. `L¹` density approximation by smooth compactly supported densities -/

private theorem withDensity_ofReal_univ {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f : E → ℝ} (hf_int : Integrable f μ) (hf_nn : ∀ x, 0 ≤ f x) :
    (wdReal μ f) univ = ENNReal.ofReal (∫ x, f x ∂μ) := by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn)]

private theorem withDensity_ofReal_compl_ball_eq_zero {E : Type*} [PseudoMetricSpace E] [Zero E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {f : E → ℝ} (hf_int : Integrable f
      μ)
    {R : ℝ} (hf_supp : ∀ x, x ∉ closedBall (0 : E) R → f x = 0) :
    (wdReal μ f) (closedBall (0 : E) R)ᶜ = 0 := by
  rw [withDensity_apply _ isClosed_closedBall.measurableSet.compl]
  exact (setLIntegral_eq_zero_iff' isClosed_closedBall.measurableSet.compl
    (ENNReal.measurable_ofReal.comp_aemeasurable hf_int.aemeasurable).restrict).mpr
    (Eventually.of_forall fun x hx ↦ by simp [hf_supp x hx])

/-- Smooth compactly supported $L^1$ density approximation of a compactly supported
Lebesgue-absolutely-continuous probability measure in $\mathcal{P}_2(\mathbb{R}^d)$. -/
theorem exists_smooth_density_l1_approx {d : ℕ}
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    (hμ_supp : HasCompactSupportMeasure μ)
    (hμ_ac : (((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) ≪ volume)) :
    ∃ R : ℝ, 0 < R ∧ ∀ {ε : ℝ}, 0 < ε → ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ x, 0 ≤ g x) ∧
        (∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) R → g x = 0) ∧ (∫ x, g x ∂volume = 1) ∧
        (∫ x, |(((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))).rnDeriv volume x).toReal - g x| ∂volume ≤ ε) := by
  let m : Measure (Eucl d) := (μ : ProbabilityMeasure (Eucl d))
  let f : Eucl d → ℝ := fun x ↦ (m.rnDeriv volume x).toReal
  have hf_int : Integrable f volume := Measure.integrable_toReal_rnDeriv
  have hf_nn : ∀ x, 0 ≤ f x := fun _ ↦ ENNReal.toReal_nonneg
  have hf_mass : ∫ x, f x ∂volume = 1 := by
    rw [Measure.integral_toReal_rnDeriv hμ_ac]; simp [measureReal_def]
  obtain ⟨R', hR'⟩ := hμ_supp.isBounded.subset_closedBall (0 : Eucl d)
  let R₀ : ℝ := max R' 1; have hR₀_pos : 0 < R₀ := by positivity
  have hR₀_sub : m.support ⊆ closedBall (0 : Eucl d) R₀ :=
    hR'.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hf_ae_zero : ∀ᵐ x ∂volume, x ∉ closedBall (0 : Eucl d) R₀ → f x = 0 := by
    have hm_null : m (closedBall (0 : Eucl d) R₀)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hR₀_sub) m.measure_compl_support
    have hwd : wdReal volume f = m := by
      dsimp [wdReal, f]
      rw [withDensity_congr_ae ((m.rnDeriv_ne_top volume).mono fun _ hx ↦ ENNReal.ofReal_toReal hx),
        m.withDensity_rnDeriv_eq volume hμ_ac]
    rw [← hwd, withDensity_apply _ isClosed_closedBall.measurableSet.compl] at hm_null
    exact ((setLIntegral_eq_zero_iff' isClosed_closedBall.measurableSet.compl
      (ENNReal.measurable_ofReal.comp_aemeasurable hf_int.aemeasurable).restrict).mp hm_null).mono
      fun x hx hnot ↦ (ENNReal.ofReal_eq_zero.mp (hx hnot)).antisymm (hf_nn x)
  refine ⟨R₀ + 2, by linarith, fun {ε} hε ↦ ?_⟩
  let ε₁ : ℝ := min (ε / 4) (1 / 4); have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨h₀, _, hh₀_l1, hh₀_cont, hh₀_int⟩ := hf_int.exists_hasCompactSupport_integral_sub_le hε₁
  let χ : ContDiffBump (0 : Eucl d) := ⟨R₀, R₀ + 1, hR₀_pos, by linarith⟩
  let h : Eucl d → ℝ := fun x ↦ max (h₀ x) 0 * χ x
  have hh_cont : Continuous h := (hh₀_cont.max continuous_const).mul χ.continuous
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ mul_nonneg (le_max_right _ _) χ.nonneg
  have hh_supp : ∀ x, x ∉ closedBall (0 : Eucl d) (R₀ + 1) → h x = 0 := fun x hx ↦ by
    have hχ0 : χ x = 0 := by
      by_contra hne; exact hx (ball_subset_closedBall (χ.support_eq ▸ Function.mem_support.mpr hne))
    simp [h, hχ0]
  have hh_csupp : HasCompactSupport h :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Eucl d) (R₀ + 1)) hh_supp
  have hh_int : Integrable h volume := hh_cont.integrable_of_hasCompactSupport hh_csupp
  have hf_h_l1 : ∫ x, |f x - h x| ∂volume ≤ ε₁ := by
    refine (integral_mono_ae (hf_int.sub hh_int).norm (hf_int.sub hh₀_int).norm ?_).trans hh₀_l1
    filter_upwards [hf_ae_zero] with x hx; simp only [Pi.sub_apply, Real.norm_eq_abs]
    by_cases hxR : x ∈ closedBall (0 : Eucl d) R₀
    · change |f x - max (h₀ x) 0 * χ x| ≤ |f x - h₀ x|; rw [χ.one_of_mem_closedBall hxR, mul_one]
      rcases le_total (h₀ x) 0 with hle | hle
      · rw [max_eq_right hle, sub_zero, abs_of_nonneg (hf_nn x),
          abs_of_nonneg (by linarith [hf_nn x])]; linarith
      · rw [max_eq_left hle]
    · change |f x - h x| ≤ |f x - h₀ x|
      rw [hx hxR, zero_sub, zero_sub, abs_neg, abs_neg, abs_of_nonneg (hh_nn x)]
      exact (mul_le_mul_of_nonneg_left χ.le_one (le_max_right _ _)).trans
        (by rw [mul_one]; exact max_le (le_abs_self _) (abs_nonneg _))
  let V_ball : ℝ := volume.real (closedBall (0 : Eucl d) (R₀ + 2))
  have hV_nn : 0 ≤ V_ball := measureReal_nonneg
  let ε₂ : ℝ := ε₁ / (V_ball + 1); have hε₂ : 0 < ε₂ := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp
    (hh_csupp.uniformContinuous_of_continuous hh_cont) ε₂ hε₂
  let δ : ℝ := min (δ₀ / 2) 1; have hδ_pos : 0 < δ := by positivity
  let φ : ContDiffBump (0 : Eucl d) := ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
  let g₀ : Eucl d → ℝ := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
  have hg₀_cd : ContDiff ℝ CInf g₀ :=
    φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      φ.contDiff_normed hh_cont.locallyIntegrable
  have hg₀_nn : ∀ y, 0 ≤ g₀ y := fun y ↦ by
    simp only [g₀, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    exact integral_nonneg fun x ↦ mul_nonneg (φ.nonneg_normed x) (hh_nn (y - x))
  have hg₀_supp : ∀ y, y ∉ closedBall (0 : Eucl d) (R₀ + 2) → g₀ y = 0 := fun y hy ↦ by
    simp only [g₀, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
    by_cases ht : t ∈ ball (0 : Eucl d) δ
    · have hyx : y - t ∉ closedBall (0 : Eucl d) (R₀ + 1) := by
        simp only [mem_closedBall, dist_zero_right, mem_ball] at hy ht ⊢; push Not at hy
        have := norm_le_norm_add_norm_sub' y t; linarith [show δ ≤ 1 from min_le_right _ _]
      exact mul_eq_zero_of_right _ (hh_supp (y - t) hyx)
    · have hφ0 : φ.normed volume t = 0 := by
        by_contra hne; exact ht ((φ.support_normed_eq (μ := volume)) ▸ Function.mem_support.mpr hne)
      exact mul_eq_zero_of_left hφ0 _
  have hg₀_int : Integrable g₀ volume := hg₀_cd.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : Eucl d) (R₀ + 2)) hg₀_supp)
  have hg₀_h_l1 : ∫ y, |g₀ y - h y| ∂volume ≤ ε₁ := by
    have h1 := integral_mono (hg₀_int.sub hh_int).norm
      ((integrableOn_const (C := ε₂) (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        isClosed_closedBall.measurableSet) fun y ↦ by
      simp only [Pi.sub_apply, Real.norm_eq_abs]
      by_cases hy : y ∈ closedBall (0 : Eucl d) (R₀ + 2)
      · rw [indicator_of_mem hy, ← Real.dist_eq]
        refine φ.dist_normed_convolution_le hh_cont.aestronglyMeasurable fun x hx ↦ ?_
        rw [mem_ball, dist_eq_norm] at hx
        exact (hδ₀ (by
          rw [dist_eq_norm]
          linarith [min_le_left (δ₀ / 2) 1, half_lt_self hδ₀_pos])).le
      · rw [indicator_of_notMem hy, hg₀_supp y hy,
          hh_supp y fun hm ↦ hy (closedBall_subset_closedBall (by linarith) hm), sub_zero, abs_zero]
    simp only [Pi.sub_apply, Real.norm_eq_abs] at h1
    rw [integral_indicator isClosed_closedBall.measurableSet,
      setIntegral_const, smul_eq_mul, mul_comm] at h1
    refine h1.trans ?_; dsimp [ε₂]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have htri_l1 : ∀ {u v w : Eucl d → ℝ}, Integrable u volume → Integrable v volume →
      Integrable w volume → (∫ x, |u x - v x| ∂volume) + (∫ x, |v x - w x| ∂volume) ≥
        ∫ x, |u x - w x| ∂volume := fun {u v w} hu hv hw ↦ by
    have h1 := integral_mono (hu.sub hw).norm ((hu.sub hv).norm.add (hv.sub hw).norm)
      fun x ↦ abs_sub_le (u x) (v x) (w x)
    have h2 := integral_add (hu.sub hv).norm (hv.sub hw).norm
    simp only [Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs] at h1 h2; linarith
  have hf_g₀_l1 : ∫ y, |f y - g₀ y| ∂volume ≤ 2 * ε₁ := by
    have h1 := htri_l1 hf_int hh_int hg₀_int
    simp_rw [abs_sub_comm (h _) (g₀ _)] at h1; linarith
  set Z : ℝ := ∫ y, g₀ y ∂volume
  have hZ_close : |1 - Z| ≤ 2 * ε₁ := (by rw [integral_sub hf_int hg₀_int, hf_mass] :
      |1 - Z| = |∫ y, (f y - g₀ y) ∂volume|).trans_le (abs_integral_le_integral_abs.trans hf_g₀_l1)
  have hZ_pos : 0 < Z := by
    have : ε₁ ≤ 1 / 4 := min_le_right _ _; have := (abs_le.mp hZ_close).2; linarith
  let g : Eucl d → ℝ := fun y ↦ g₀ y / Z
  refine ⟨g, hg₀_cd.div_const Z, fun y ↦ div_nonneg (hg₀_nn y) hZ_pos.le,
    fun y hy ↦ by simp [g, hg₀_supp y hy], ?_, ?_⟩
  · simp only [g, div_eq_mul_inv, MeasureTheory.integral_mul_const]
    exact mul_inv_cancel₀ hZ_pos.ne'
  have hg₀_g_l1 : ∫ y, |g₀ y - g y| ∂volume = |1 - Z| := by
    simp_rw [show ∀ y, |g₀ y - g y| = |1 - Z⁻¹| * g₀ y from fun y ↦ by
        simp only [g, div_eq_mul_inv]
        rw [show g₀ y - g₀ y * Z⁻¹ = (1 - Z⁻¹) * g₀ y by ring, abs_mul, abs_of_nonneg (hg₀_nn y)],
      MeasureTheory.integral_const_mul]
    change |1 - Z⁻¹| * Z = |1 - Z|
    rw [← abs_of_pos hZ_pos, ← abs_mul, sub_mul, one_mul, abs_of_pos hZ_pos,
      inv_mul_cancel₀ hZ_pos.ne', abs_sub_comm]
  have h2 := htri_l1 hf_int hg₀_int (hg₀_int.div_const Z)
  have : 4 * ε₁ ≤ ε := by have : ε₁ ≤ ε / 4 := min_le_left _ _; linarith
  linarith

/-! ### 2. Smooth cube bump densities and `W₂` transport bounds -/

/-- Normalized 1D smooth bump density supported on `(-M, M)`. -/
noncomputable def cubeBump1D (M : ℝ) (hM : 0 < M) : ℝ → ℝ :=
  let χ : ContDiffBump (0 : ℝ) := ⟨M / 2, M, half_pos hM, half_lt_self hM⟩
  fun y ↦ χ y / ∫ t : ℝ, χ t ∂volume

private theorem cubeBump1D_properties {M : ℝ} (hM : 0 < M) :
    ContDiff ℝ CInf (cubeBump1D M hM) ∧ (∀ y, 0 ≤ cubeBump1D M hM y) ∧
    (∀ y ∈ Ioo (-M) M, 0 < cubeBump1D M hM y) ∧ (∀ y, y ∉ Ioo (-M) M → cubeBump1D M hM y = 0) ∧
    Integrable (cubeBump1D M hM) volume ∧ ∫ y : ℝ, cubeBump1D M hM y ∂volume = 1 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨M / 2, M, half_pos hM, half_lt_self hM⟩
  have hχ_supp : ∀ y, y ∉ closedBall (0 : ℝ) M → χ y = 0 := fun y hy ↦ by
    by_contra hne; exact hy (ball_subset_closedBall (χ.support_eq ▸ Function.mem_support.mpr hne))
  have hχ_int : Integrable χ volume := χ.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) M) hχ_supp)
  have hZ_pos : 0 < ∫ t : ℝ, χ t ∂volume := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ χ.nonneg) hχ_int, χ.support_eq,
      Real.ball_eq_Ioo, volume_Ioo]; simp only [ENNReal.ofReal_pos]; linarith
  refine ⟨χ.contDiff.div_const _, fun y ↦ div_nonneg χ.nonneg hZ_pos.le,
    fun y hy ↦ div_pos
      (χ.pos_of_mem_ball (by rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hy)) hZ_pos,
    fun y hy ↦ by
      have h0 : χ y = 0 := by
        by_contra hne; apply hy
        have hm := mem_ball.mp (χ.support_eq ▸ Function.mem_support.mpr hne)
        rwa [Real.dist_eq, sub_zero, abs_lt] at hm
      simp [cubeBump1D, χ, h0], hχ_int.div_const _, ?_⟩
  simp only [cubeBump1D, div_eq_mul_inv, MeasureTheory.integral_mul_const]
  exact mul_inv_cancel₀ hZ_pos.ne'

/-- The open coordinate cube `(-M, M)^d` in `Fin d → ℝ`. -/
abbrev Q_pi (d : ℕ) (M : ℝ) : Set (FinR d) := Set.pi univ (fun _ : Fin d ↦ Ioo (-M) M)

/-- Product of normalized 1D smooth bump functions supported on `(-M, M)^d`. -/
noncomputable def cubeBumpPi (d : ℕ) (M : ℝ) (hM : 0 < M) (x : FinR d) : ℝ :=
  ∏ i : Fin d, cubeBump1D M hM (x i)

/-- Append a real coordinate `y` to a `k`-tuple `x'`. -/
abbrev snocR {k : ℕ} (x' : FinR k) (y : ℝ) : FinR (k + 1) :=
  Fin.snoc (α := fun _ : Fin (k + 1) ↦ ℝ) x' y

private theorem piFinSuccAbove_last_symm (k : ℕ) (p : ℝ × FinR k) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).symm p =
      snocR p.2 p.1 := by
  ext i; exact Fin.lastCases (by simp [snocR]) (fun j ↦ by simp [snocR]) i

/-- Smoothness, positivity, support, integrability, and unit-mass properties of `cubeBumpPi`. -/
theorem cubeBumpPi_properties (d : ℕ) {M : ℝ} (hM : 0 < M) :
    ContDiff ℝ CInf (cubeBumpPi d M hM) ∧ (∀ x, 0 ≤ cubeBumpPi d M hM x) ∧
    (∀ x ∈ Q_pi d M, 0 < cubeBumpPi d M hM x) ∧ (∀ x, x ∉ Q_pi d M → cubeBumpPi d M hM x = 0) ∧
    Integrable (cubeBumpPi d M hM) volume ∧ ∫ x : FinR d, cubeBumpPi d M hM x ∂volume = 1 := by
  obtain ⟨h1_cd, h1_nn, h1_pos, h1_supp, h1_int, h1_mass⟩ := cubeBump1D_properties hM
  refine ⟨contDiff_prod fun i _ ↦ h1_cd.comp ((contDiff_pi.mp contDiff_id) i),
    fun x ↦ Finset.prod_nonneg fun i _ ↦ h1_nn (x i),
    fun x hx ↦ Finset.prod_pos fun i _ ↦ h1_pos (x i) (hx i (mem_univ i)),
    fun x hx ↦ by
      simp only [Q_pi, Set.mem_pi, mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx; exact Finset.prod_eq_zero (Finset.mem_univ i) (h1_supp (x i) hi),
    ?_⟩
  induction d with
  | zero =>
    refine ⟨integrableOn_univ.mp (by simp), ?_⟩
    have huniv : (volume : Measure (FinR 0)) univ = 1 := by
      change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) univ = 1; simp
    have hconst : (fun x : FinR 0 ↦ cubeBumpPi 0 M hM x) = fun _ ↦ 1 :=
      funext fun x ↦ by simp [cubeBumpPi]
    rw [hconst, integral_const, measureReal_def, huniv, ENNReal.toReal_one, one_smul]
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
    have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).symm
    have heq : ∀ p : ℝ × FinR k,
        cubeBumpPi (k + 1) M hM (e.symm p) = cubeBump1D M hM p.1 * cubeBumpPi k M hM p.2 :=
      fun p ↦ by
        rw [piFinSuccAbove_last_symm, cubeBumpPi, Fin.prod_univ_castSucc, mul_comm]
        simp [snocR, cubeBumpPi]
    refine ⟨(hmp.integrable_comp_emb e.symm.measurableEmbedding).1
      ((h1_int.mul_prod ih.1).congr (Eventually.of_forall fun p ↦ (heq p).symm)), ?_⟩
    rw [← hmp.integral_comp']; simp_rw [heq]
    rw [MeasureTheory.integral_prod_mul, h1_mass, ih.2, one_mul]

/-- Second-moment upper bound for a measure supported a.e. in `closedBall 0 R`. -/
theorem lintegral_norm_sq_le_of_ball {d : ℕ} {μ : Measure (Eucl d)} {R : ℝ}
    (hsupp : ∀ᵐ x ∂μ, x ∈ closedBall (0 : Eucl d) R) :
    ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂μ ≤ ENNReal.ofReal (R ^ 2) * μ univ :=
  (lintegral_mono_ae (hsupp.mono fun _ hx ↦ by
    simp only [mem_closedBall, dist_zero_right] at hx
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hx 2))).trans_eq
    (lintegral_const _)

/-- `W₂` distance bound for pushforwards of measures sharing a diagonal core. -/
theorem wasserstein_dist_map_le_of_diag_add_prod {d : ℕ}
    {μ₀ μ₁ μ₂ : Measure (Eucl d)} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {c₁ c₂ c : ℝ≥0∞} (hc₂_top : c₂ ≠ ⊤) (hc₁ : c₂ * μ₂ univ = c) (hc₂ : c₂ * μ₁ univ = c)
    {S : Eucl d → Eucl d} (hS_cont : Continuous S)
    {C₀ : ℝ} (hS_disp : ∀ x, ‖S x - x‖ ≤ C₀)
    {M₁ M₂ : ℝ} (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂)
    (hM₁ : ∫⁻ x : Eucl d, ENNReal.ofReal (‖x‖ ^ 2) ∂μ₁ ≤ ENNReal.ofReal M₁ * μ₁ univ)
    (hM₂ : ∫⁻ y : Eucl d, ENNReal.ofReal (‖y‖ ^ 2) ∂μ₂ ≤ ENNReal.ofReal M₂ * μ₂ univ)
    (ν₁ ν₂ : TauCeti.WassersteinSpace 2 (Eucl d))
    (hν₁ : ((ν₁ : ProbabilityMeasure (Eucl d)) : Measure (Eucl d)) = (c₁ • μ₀ + c • μ₁).map S)
    (hν₂ : ((ν₂ : ProbabilityMeasure (Eucl d)) : Measure (Eucl d)) = (c₁ • μ₀ + c • μ₂).map S) :
    dist ν₁ ν₂ ≤ Real.sqrt (c₂.toReal * (μ₁ univ).toReal * (μ₂ univ).toReal *
      (3 * (4 * C₀ ^ 2 + M₁ + M₂))) := by
  let diag : Eucl d → Eucl d × Eucl d := fun x ↦ (x, x)
  have hdiag : Measurable diag := measurable_id.prodMk measurable_id
  have hd_meas : Measurable (fun z : Eucl d × Eucl d ↦ edist z.1 z.2) := continuous_edist.measurable
  have hmeas_S : Measurable (fun q : Eucl d × Eucl d ↦ edist (S q.1) (S q.2) ^ (2 : ℝ)) :=
    (hd_meas.comp (hS_cont.prodMap hS_cont).measurable).pow_const _
  have hmeas_nsq : Measurable (fun x : Eucl d ↦ ENNReal.ofReal (‖x‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (continuous_norm.pow 2).measurable
  let plan₀ : Measure (Eucl d × Eucl d) := c₁ • μ₀.map diag + c₂ • (μ₁.prod μ₂)
  have hcoup : TauCeti.IsCoupling plan₀ (c₁ • μ₀ + c • μ₁) (c₁ • μ₀ + c • μ₂) := ⟨by
    dsimp [Measure.fst, plan₀]; rw [Measure.map_add _ _ measurable_fst,
      Measure.map_smul (hf := measurable_fst.aemeasurable),
      Measure.map_smul (hf := measurable_fst.aemeasurable),
      Measure.map_map measurable_fst hdiag, Measure.map_fst_prod, smul_smul, hc₁,
      show Prod.fst ∘ diag = id from rfl, Measure.map_id], by
    dsimp [Measure.snd, plan₀]; rw [Measure.map_add _ _ measurable_snd,
      Measure.map_smul (hf := measurable_snd.aemeasurable),
      Measure.map_smul (hf := measurable_snd.aemeasurable),
      Measure.map_map measurable_snd hdiag, Measure.map_snd_prod, smul_smul, hc₂,
      show Prod.snd ∘ diag = id from rfl, Measure.map_id]⟩
  let K : ℝ := 3 * (4 * C₀ ^ 2 + M₁ + M₂)
  have hpt_xy : ∀ q : Eucl d × Eucl d, edist (S q.1) (S q.2) ^ (2 : ℝ) ≤
      ENNReal.ofReal (3 * (4 * C₀ ^ 2)) + ENNReal.ofReal 3 * ENNReal.ofReal (‖q.1‖ ^ 2) +
        ENNReal.ofReal 3 * ENNReal.ofReal (‖q.2‖ ^ 2) := fun q ↦ by
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hd_le : dist (S q.1) (S q.2) ≤ 2 * C₀ + ‖q.1‖ + ‖q.2‖ := by
      have h1 := dist_triangle4 (S q.1) q.1 q.2 (S q.2)
      rw [dist_comm q.2 (S q.2)] at h1; simp only [dist_eq_norm] at h1 ⊢
      linarith [hS_disp q.1, hS_disp q.2, norm_sub_le q.1 q.2]
    norm_cast; refine (pow_le_pow_left₀ dist_nonneg hd_le 2).trans ?_
    linarith [sq_nonneg (2 * C₀ - ‖q.1‖), sq_nonneg (‖q.1‖ - ‖q.2‖), sq_nonneg (‖q.2‖ - 2 * C₀)]
  have hprod_lint : ∫⁻ q : Eucl d × Eucl d, edist (S q.1) (S q.2) ^ (2 : ℝ) ∂(μ₁.prod μ₂) ≤
      ENNReal.ofReal K * (μ₁ univ * μ₂ univ) := by
    rw [MeasureTheory.lintegral_prod _ hmeas_S.aemeasurable]
    refine (lintegral_mono (g := fun x : Eucl d ↦ (ENNReal.ofReal (3 * (4 * C₀ ^ 2 + M₂)) +
        ENNReal.ofReal 3 * ENNReal.ofReal (‖x‖ ^ 2)) * μ₂ univ) fun x ↦ ?_).trans ?_
    · refine (lintegral_mono fun y ↦ hpt_xy (x, y)).trans ?_
      dsimp only; rw [lintegral_add_right _ (hmeas_nsq.const_mul _), lintegral_const,
        lintegral_const_mul _ hmeas_nsq]
      refine (add_le_add_right (mul_le_mul_right hM₂ _) _).trans_eq ?_
      rw [← mul_assoc (ENNReal.ofReal 3), ← add_mul, add_right_comm,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 3; ring
    · rw [lintegral_mul_const' (μ₂ univ) _ (measure_ne_top μ₂ univ),
        lintegral_add_right _ (hmeas_nsq.const_mul _), lintegral_const,
        lintegral_const_mul _ hmeas_nsq]
      have houter : ENNReal.ofReal (3 * (4 * C₀ ^ 2 + M₂)) * μ₁ univ +
          ENNReal.ofReal 3 * ∫⁻ a : Eucl d, ENNReal.ofReal (‖a‖ ^ 2) ∂μ₁ ≤
            ENNReal.ofReal K * μ₁ univ := by
        refine (add_le_add_right (mul_le_mul_right hM₁ _) _).trans_eq ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← add_mul,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; dsimp [K]; ring
      exact (mul_le_mul_left houter _).trans_eq (mul_assoc _ _ _)
  let C_sq : ℝ := c₂.toReal * (μ₁ univ).toReal * (μ₂ univ).toReal * K
  have hcost : ∫⁻ q : Eucl d × Eucl d, edist (S q.1) (S q.2) ^ (2 : ℝ) ∂plan₀ ≤ ENNReal.ofReal C_sq
    := by
    dsimp [plan₀]; rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_map hmeas_S hdiag]
    simp only [diag, edist_self, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
      lintegral_zero, smul_eq_mul, mul_zero, zero_add]
    refine (mul_le_mul_right hprod_lint _).trans_eq ?_
    rw [← ENNReal.ofReal_toReal hc₂_top, ← ENNReal.ofReal_toReal (measure_ne_top μ₁ univ),
      ← ENNReal.ofReal_toReal (measure_ne_top μ₂ univ), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp [C_sq]; ring
  rw [TauCeti.WassersteinSpace.dist_def, hν₁, hν₂]
  have hpow := TauCeti.wassersteinEDist_rpow_le_lintegral (p := 2) hd_meas
    (by norm_num) (by norm_num) (hcoup.map hS_cont.measurable hS_cont.measurable)
  simp only [ENNReal.toReal_ofNat] at hpow
  rw [lintegral_map (hd_meas.pow_const _) (hS_cont.prodMap hS_cont).measurable] at hpow
  have hpow2 : (TauCeti.wassersteinEDist 2 ((c₁ • μ₀ + c • μ₁).map S)
      ((c₁ • μ₀ + c • μ₂).map S) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
      (ENNReal.ofReal C_sq) ^ (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow (hpow.trans hcost) (by norm_num)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num), ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← Real.sqrt_eq_rpow] at hpow2
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hpow2).trans_eq
    (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))

/-- `W₂` distance bound for pushforwards of `L¹`-close compactly supported densities. -/
theorem wasserstein_dist_map_le_of_l1 {d : ℕ} {f₁ f₂ : Eucl d → ℝ}
    (hf₁_int : Integrable f₁ volume) (hf₂_int : Integrable f₂ volume)
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₂_nn : ∀ x, 0 ≤ f₂ x)
    (hf₁_mass : ∫ x, f₁ x ∂volume = 1) (hf₂_mass : ∫ x, f₂ x ∂volume = 1)
    {R : ℝ} (hR : 0 < R)
    (hf₁_supp : ∀ x, x ∉ closedBall (0 : Eucl d) R → f₁ x = 0)
    (hf₂_supp : ∀ x, x ∉ closedBall (0 : Eucl d) R → f₂ x = 0)
    {S : Eucl d → Eucl d} (hS_cont : Continuous S)
    {C₀ : ℝ} (hS_disp : ∀ x, ‖S x - x‖ ≤ C₀)
    (ν₁ ν₂ : TauCeti.WassersteinSpace 2 (Eucl d))
    (hν₁ : ((ν₁ : ProbabilityMeasure (Eucl d)) : Measure (Eucl d)) = (wdReal volume f₁).map S)
    (hν₂ : ((ν₂ : ProbabilityMeasure (Eucl d)) : Measure (Eucl d)) = (wdReal volume f₂).map S) :
    dist ν₁ ν₂ ≤
      Real.sqrt (3 * (4 * C₀ ^ 2 + 2 * R ^ 2)) * Real.sqrt (∫ x, |f₁ x - f₂ x| ∂volume) := by
  let m : Eucl d → ℝ := fun x ↦ min (f₁ x) (f₂ x)
  let r₁ : Eucl d → ℝ := fun x ↦ f₁ x - m x; let r₂ : Eucl d → ℝ := fun x ↦ f₂ x - m x
  have hm_int : Integrable m volume := hf₁_int.inf hf₂_int
  have hr₁_int : Integrable r₁ volume := hf₁_int.sub hm_int
  have hr₂_int : Integrable r₂ volume := hf₂_int.sub hm_int
  have hm_nn : ∀ x, 0 ≤ m x := fun x ↦ le_min (hf₁_nn x) (hf₂_nn x)
  have hr₁_nn : ∀ x, 0 ≤ r₁ x := fun x ↦ sub_nonneg.mpr (min_le_left _ _)
  have hr₂_nn : ∀ x, 0 ≤ r₂ x := fun x ↦ sub_nonneg.mpr (min_le_right _ _)
  set α : ℝ := ∫ x, r₁ x ∂volume; have hα_nn : 0 ≤ α := integral_nonneg hr₁_nn
  have hα_eq : ∫ x, r₂ x ∂volume = α := by
    have h1 : ∫ x, (m x + r₁ x) ∂volume = 1 := by simpa [m, r₁] using hf₁_mass
    have h2 : ∫ x, (m x + r₂ x) ∂volume = 1 := by simpa [m, r₂] using hf₂_mass
    rw [integral_add hm_int hr₁_int] at h1; rw [integral_add hm_int hr₂_int] at h2; linarith
  have hα_le_l1 : α ≤ ∫ x, |f₁ x - f₂ x| ∂volume := by
    have hadd := integral_add hr₁_int hr₂_int
    have hsum : ∫ x, (r₁ x + r₂ x) ∂volume = ∫ x, |f₁ x - f₂ x| ∂volume := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [r₁, r₂, m]; rcases le_total (f₁ x) (f₂ x) with hle | hle
      · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    linarith
  let μ_m := wdReal volume m; let μ_r₁ := wdReal volume r₁; let μ_r₂ := wdReal volume r₂
  have hμ_r₁_univ : μ_r₁ univ = ENNReal.ofReal α := withDensity_ofReal_univ hr₁_int hr₁_nn
  have hμ_r₂_univ : μ_r₂ univ = ENNReal.ofReal α :=
    (withDensity_ofReal_univ hr₂_int hr₂_nn).trans (by rw [hα_eq])
  let m' : Eucl d → ℝ := hm_int.aemeasurable.mk m
  have hsplit : ∀ {fi ri : Eucl d → ℝ}, (∀ x, 0 ≤ ri x) → (∀ x, fi x = m x + ri x) →
      wdReal volume fi = (1 : ℝ≥0∞) • μ_m + (1 : ℝ≥0∞) • wdReal volume ri := by
    intro fi ri hri_nn hfi_eq; dsimp [μ_m, wdReal]; rw [one_smul, one_smul]
    have hsum : (volume.withDensity fun x ↦ ENNReal.ofReal (fi x)) =
        volume.withDensity ((fun x ↦ ENNReal.ofReal (m' x)) + fun x ↦ ENNReal.ofReal (ri x)) :=
      withDensity_congr_ae (hm_int.aemeasurable.ae_eq_mk.mono fun x hx ↦ by
        change ENNReal.ofReal (fi x) = ENNReal.ofReal (m' x) + ENNReal.ofReal (ri x)
        rw [← show m x = m' x from hx, ← ENNReal.ofReal_add (hm_nn x) (hri_nn x), ← hfi_eq x])
    have hm_eq : volume.withDensity (ENNReal.ofReal ∘ m') =
        volume.withDensity fun x ↦ ENNReal.ofReal (m x) :=
      withDensity_congr_ae (hm_int.aemeasurable.ae_eq_mk.mono fun x hx ↦ by
        change ENNReal.ofReal (m' x) = ENNReal.ofReal (m x); rw [hx])
    exact hsum.trans ((withDensity_add_left
      (ENNReal.measurable_ofReal.comp hm_int.aemeasurable.measurable_mk)
      (fun x ↦ ENNReal.ofReal (ri x))).trans (by rw [hm_eq]))
  have hr₁_supp : ∀ᵐ x ∂μ_r₁, x ∈ closedBall (0 : Eucl d) R := by
    rw [ae_iff, ← Set.compl_def]; exact withDensity_ofReal_compl_ball_eq_zero hr₁_int fun x hx ↦ by
      have hm0 : m x = 0 := le_antisymm ((min_le_left _ _).trans_eq (hf₁_supp x hx)) (hm_nn x)
      simp [r₁, hf₁_supp x hx, hm0]
  have hr₂_supp : ∀ᵐ x ∂μ_r₂, x ∈ closedBall (0 : Eucl d) R := by
    rw [ae_iff, ← Set.compl_def]; exact withDensity_ofReal_compl_ball_eq_zero hr₂_int fun x hx ↦ by
      have hm0 : m x = 0 := le_antisymm ((min_le_right _ _).trans_eq (hf₂_supp x hx)) (hm_nn x)
      simp [r₂, hf₂_supp x hx, hm0]
  by_cases hα0 : α = 0
  · rw [TauCeti.WassersteinSpace.dist_def, hν₁, hν₂,
      hsplit hr₁_nn (fun x ↦ (add_sub_cancel (m x) (f₁ x)).symm),
      hsplit hr₂_nn (fun x ↦ (add_sub_cancel (m x) (f₂ x)).symm)]
    have hr₁_zero : μ_r₁ = 0 := Measure.measure_univ_eq_zero.mp (by rw [hμ_r₁_univ, hα0,
      ENNReal.ofReal_zero])
    have hr₂_zero : μ_r₂ = 0 := Measure.measure_univ_eq_zero.mp (by rw [hμ_r₂_univ, hα0,
      ENNReal.ofReal_zero])
    change (TauCeti.wassersteinEDist 2 (((1 : ℝ≥0∞) • μ_m + (1 : ℝ≥0∞) • μ_r₁).map S)
      (((1 : ℝ≥0∞) • μ_m + (1 : ℝ≥0∞) • μ_r₂).map S)).toReal ≤ _
    rw [hr₁_zero, hr₂_zero, smul_zero, add_zero, TauCeti.wassersteinEDist_self,
      ENNReal.toReal_zero]; positivity
  · have hα_ne_zero : ENNReal.ofReal α ≠ 0 :=
      (ENNReal.ofReal_pos.2 (lt_of_le_of_ne hα_nn (Ne.symm hα0))).ne'
    have hfin₁ : IsFiniteMeasure μ_r₁ := ⟨by rw [hμ_r₁_univ]; exact ENNReal.ofReal_lt_top⟩
    have hfin₂ : IsFiniteMeasure μ_r₂ := ⟨by rw [hμ_r₂_univ]; exact ENNReal.ofReal_lt_top⟩
    have hbd := wasserstein_dist_map_le_of_diag_add_prod (μ₀ := μ_m) (μ₁ := μ_r₁) (μ₂ := μ_r₂)
      (c₁ := 1) (c₂ := (ENNReal.ofReal α)⁻¹) (c := 1) (ENNReal.inv_ne_top.mpr hα_ne_zero)
      (by rw [hμ_r₂_univ, ENNReal.inv_mul_cancel hα_ne_zero ENNReal.ofReal_ne_top])
      (by rw [hμ_r₁_univ, ENNReal.inv_mul_cancel hα_ne_zero ENNReal.ofReal_ne_top])
      hS_cont hS_disp (sq_nonneg R) (sq_nonneg R)
      (lintegral_norm_sq_le_of_ball hr₁_supp) (lintegral_norm_sq_le_of_ball hr₂_supp) ν₁ ν₂
      (by rw [hν₁, hsplit hr₁_nn (fun x ↦ (add_sub_cancel (m x) (f₁ x)).symm)])
      (by rw [hν₂, hsplit hr₂_nn (fun x ↦ (add_sub_cancel (m x) (f₂ x)).symm)])
    rw [show ((ENNReal.ofReal α)⁻¹).toReal * (μ_r₁ univ).toReal * (μ_r₂ univ).toReal = α by
      rw [ENNReal.toReal_inv, hμ_r₁_univ, hμ_r₂_univ, ENNReal.toReal_ofReal hα_nn,
        inv_mul_cancel₀ hα0, one_mul]] at hbd
    refine hbd.trans ?_
    rw [show α * (3 * (4 * C₀ ^ 2 + R ^ 2 + R ^ 2)) =
      (3 * (4 * C₀ ^ 2 + 2 * R ^ 2)) * α by ring, Real.sqrt_mul (by positivity)]
    gcongr

/-! ### 3. Cube-supported Knothe–Rosenblatt triangular diffeomorphism -/

/-- The open coordinate cube `Q_pi d M` is open in `Fin d → ℝ`. -/
theorem isOpen_Q_pi {d : ℕ} (M : ℝ) : IsOpen (Q_pi d M) :=
  isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo

private theorem snocR_mem_Q_pi {k : ℕ} {M : ℝ} {x' : FinR k} {y : ℝ}
    (hx' : x' ∈ Q_pi k M) (hy : y ∈ Ioo (-M) M) : snocR x' y ∈ Q_pi (k + 1) M :=
  fun i _ ↦ Fin.lastCases (by simpa [snocR] using hy)
    (fun j ↦ by simpa [snocR] using hx' j (mem_univ j)) i

private theorem init_mem_Q_pi {k : ℕ} {M : ℝ} {x : FinR (k + 1)} (hx : x ∈ Q_pi (k + 1) M) :
    Fin.init x ∈ Q_pi k M := fun j _ ↦ hx j.castSucc (mem_univ _)

private theorem last_mem_Ioo {k : ℕ} {M : ℝ} {x : FinR (k + 1)} (hx : x ∈ Q_pi (k + 1) M) :
    x (Fin.last k) ∈ Ioo (-M) M := hx (Fin.last k) (mem_univ _)

private theorem init_single_last (k : ℕ) :
    Fin.init (Pi.single (M := fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k) (1 : ℝ)) = 0 := by
  ext j; simp [Fin.init, Fin.castSucc_ne_last]

private theorem init_single_castSucc (k : ℕ) (m : Fin k) :
    Fin.init (Pi.single (M := fun _ : Fin (k + 1) ↦ ℝ) m.castSucc (1 : ℝ)) = Pi.single m 1 := by
  ext j; by_cases hjm : j = m
  · subst hjm; simp [Fin.init]
  · simp [Fin.init, hjm, Fin.castSucc_inj.ne.mpr hjm]

private theorem contDiff_snoc_prod {k : ℕ} :
    ContDiff ℝ CInf (fun q : FinR k × ℝ ↦ snocR q.1 q.2) :=
  contDiff_pi.2 fun i ↦ Fin.lastCases (by simpa using contDiff_snd)
    (fun j ↦ by simpa using (contDiff_pi.mp contDiff_fst) j) i

private noncomputable def initCLM (k : ℕ) : FinR (k + 1) →L[ℝ] FinR k :=
  ContinuousLinearMap.pi fun j : Fin k ↦ ContinuousLinearMap.proj j.castSucc

private noncomputable def lastCLM (k : ℕ) : FinR (k + 1) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (Fin.last k)

private noncomputable def snocCLM (k : ℕ) : FinR k × ℝ →L[ℝ] FinR (k + 1) where
  toFun q := snocR q.1 q.2
  map_add' _ _ := by ext i; refine Fin.lastCases (by simp) (fun _ ↦ by simp) i
  map_smul' _ _ := by ext i; refine Fin.lastCases (by simp) (fun _ ↦ by simp) i
  cont := contDiff_snoc_prod.continuous

/-- Smooth strictly positive probability density supported on `(-M, M)^d`. -/
@[ext]
structure CubeDensity (d : ℕ) (M : ℝ) where
  /-- Pointwise density function on `Fin d → ℝ`. -/
  ρ : FinR d → ℝ
  /-- Smoothness (`C^∞`) of the density `ρ`. -/
  ρ_smooth : ContDiff ℝ CInf ρ
  /-- Strict positivity of `ρ` on the open cube `(-M, M)^d`. -/
  ρ_pos : ∀ x ∈ Q_pi d M, 0 < ρ x
  /-- Global nonnegativity of `ρ`. -/
  ρ_nonneg : ∀ x, 0 ≤ ρ x
  /-- Vanishing of `ρ` outside the open cube `(-M, M)^d`. -/
  ρ_supp : ∀ x, x ∉ Q_pi d M → ρ x = 0
  /-- Lebesgue integrability of `ρ` on `Fin d → ℝ`. -/
  ρ_int : Integrable ρ volume
  /-- Unit total mass of `ρ` with respect to Lebesgue measure. -/
  ρ_mass : ∫ x : FinR d, ρ x ∂volume = 1

private theorem continuous_ρ_snoc {k : ℕ} {M : ℝ} (p : CubeDensity (k + 1) M) (x' : FinR k) :
    Continuous (fun y : ℝ ↦ p.ρ (snocR x' y)) :=
  p.ρ_smooth.continuous.comp
    (contDiff_snoc_prod.continuous.comp (continuous_const.prodMk continuous_id))

private noncomputable def cubeMarginal {k : ℕ} {M : ℝ} (p : CubeDensity (k + 1) M)
    (x' : FinR k) : ℝ := ∫ y in (-M)..M, p.ρ (snocR x' y)

private theorem contDiff_cubeMarginal {k : ℕ} {M : ℝ} (p : CubeDensity (k + 1) M) :
    ContDiff ℝ CInf (cubeMarginal p) :=
  (p.ρ_smooth.comp contDiff_snoc_prod).parametric_intervalIntegral

private theorem cubeMarginal_nonneg {k : ℕ} {M : ℝ} (hM : 0 < M) (p : CubeDensity (k + 1) M)
    (x' : FinR k) : 0 ≤ cubeMarginal p x' :=
  intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ p.ρ_nonneg _

private theorem cubeMarginal_pos {k : ℕ} {M : ℝ} (hM : 0 < M) (p : CubeDensity (k + 1) M)
    {x' : FinR k} (hx' : x' ∈ Q_pi k M) : 0 < cubeMarginal p x' :=
  intervalIntegral.integral_pos (by linarith) (continuous_ρ_snoc p x').continuousOn
    (fun _ _ ↦ p.ρ_nonneg _)
    ⟨0, ⟨by linarith, by linarith⟩, p.ρ_pos _ (snocR_mem_Q_pi hx' ⟨by linarith, by linarith⟩)⟩

private theorem cubeMarginal_supp {k : ℕ} {M : ℝ} (p : CubeDensity (k + 1) M)
    {x' : FinR k} (hx' : x' ∉ Q_pi k M) : cubeMarginal p x' = 0 := by
  simp only [cubeMarginal]
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun y _ ↦
    p.ρ_supp _ fun hm ↦ hx' (by simpa using init_mem_Q_pi hm), intervalIntegral.integral_zero]

private noncomputable def cubeMarginalDensity {k : ℕ} {M : ℝ} (hM : 0 < M)
    (p : CubeDensity (k + 1) M) : CubeDensity k M where
  ρ := cubeMarginal p
  ρ_smooth := contDiff_cubeMarginal p
  ρ_pos _ hx' := cubeMarginal_pos hM p hx'
  ρ_nonneg := cubeMarginal_nonneg hM p
  ρ_supp _ hx' := cubeMarginal_supp p hx'
  ρ_int := (contDiff_cubeMarginal p).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : FinR k) M) fun x' hx' ↦
      cubeMarginal_supp p fun hm ↦ hx' (by
        rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hM.le]
        intro i; exact abs_le.mpr ⟨(hm i (mem_univ i)).1.le, (hm i (mem_univ i)).2.le⟩))
  ρ_mass := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
    have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).symm
    have h1 : ∫ q : ℝ × FinR k, p.ρ (snocR q.2 q.1) ∂(volume.prod volume) = 1 := by
      rw [← p.ρ_mass, ← hmp.integral_comp']
      exact integral_congr_ae (Eventually.of_forall fun q ↦
        congrArg p.ρ (piFinSuccAbove_last_symm k q).symm)
    have hint : Integrable (fun q : ℝ × FinR k ↦ p.ρ (snocR q.2 q.1)) (volume.prod volume) :=
      ((hmp.integrable_comp_emb e.symm.measurableEmbedding).2 p.ρ_int).congr
        (Eventually.of_forall fun q ↦ congrArg p.ρ (piFinSuccAbove_last_symm k q))
    rw [MeasureTheory.integral_prod_symm _ hint] at h1; rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun x' : FinR k ↦ ?_)
    have hout : ∀ y ∉ Icc (-M) M, p.ρ (snocR x' y) = 0 := fun y hy ↦ p.ρ_supp _ fun hm ↦ by
      have hlast := last_mem_Ioo hm; simp only [snocR, Fin.snoc_last] at hlast
      exact hy ⟨hlast.1.le, hlast.2.le⟩
    rw [cubeMarginal, intervalIntegral.integral_of_le (by linarith),
      ← integral_Icc_eq_integral_Ioc, setIntegral_eq_integral_of_forall_compl_eq_zero hout]

private noncomputable def cubeCum {k : ℕ} {M : ℝ} (p : CubeDensity (k + 1) M)
    (x' : FinR k) (y : ℝ) : ℝ :=
  (y + M) * ∫ u in (0 : ℝ)..1, p.ρ (snocR x' (-M + u * (y + M)))

private theorem contDiff_cubeCum {k : ℕ} {M : ℝ} (p : CubeDensity (k + 1) M) :
    ContDiff ℝ CInf (uncurry (cubeCum p)) :=
  (contDiff_snd.add contDiff_const).mul (p.ρ_smooth.comp (contDiff_snoc_prod.comp
    ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_const.add (contDiff_snd.mul
      ((contDiff_snd.comp contDiff_fst).add contDiff_const)))))).parametric_intervalIntegral

private theorem cubeCum_eq_intervalIntegral {k : ℕ} {M : ℝ} (p : CubeDensity (k + 1) M)
    (x' : FinR k) (y : ℝ) : cubeCum p x' y = ∫ t in (-M)..y, p.ρ (snocR x' t) := by
  by_cases hc : y + M = 0
  · simp [cubeCum, show y = -M by linarith]
  · have h1 := intervalIntegral.integral_comp_mul_right
      (fun z ↦ p.ρ (snocR x' (-M + z))) hc (a := 0) (b := 1)
    have h2 := intervalIntegral.integral_comp_add_left
      (fun t ↦ p.ρ (snocR x' t)) (-M) (a := 0 * (y + M)) (b := 1 * (y + M))
    simp only [zero_mul, one_mul, add_zero, smul_eq_mul, show -M + (y + M) = y by ring] at h1 h2
    dsimp [cubeCum]; rw [h1, h2, mul_inv_cancel_left₀ hc]

private theorem hasDerivAt_cubeCum {k : ℕ} {M : ℝ} (p : CubeDensity (k + 1) M)
    (x' : FinR k) (y : ℝ) : HasDerivAt (cubeCum p x') (p.ρ (snocR x' y)) y := by
  rw [funext (cubeCum_eq_intervalIntegral p x')]
  exact intervalIntegral.integral_hasDerivAt_right
    ((continuous_ρ_snoc p x').intervalIntegrable (-M) y)
    ((continuous_ρ_snoc p x').stronglyMeasurableAtFilter volume (𝓝 y))
    (continuous_ρ_snoc p x').continuousAt

private noncomputable def cubeCondCDF {k : ℕ} {M : ℝ} (p : CubeDensity (k + 1) M)
    (x' : FinR k) (y : ℝ) : ℝ := cubeCum p x' y / cubeMarginal p x'

private theorem contDiffOn_cubeCondCDF {k : ℕ} {M : ℝ} (hM : 0 < M) (p : CubeDensity (k + 1) M) :
    ContDiffOn ℝ CInf (uncurry (cubeCondCDF p)) (Q_pi k M ×ˢ univ) :=
  (contDiff_cubeCum p).contDiffOn.div ((contDiff_cubeMarginal p).comp contDiff_fst).contDiffOn
    fun _ hq ↦ (cubeMarginal_pos hM p hq.1).ne'

private theorem hasDerivAt_cubeCondCDF {k : ℕ} {M : ℝ} (p : CubeDensity (k + 1) M)
    (x' : FinR k) (y : ℝ) :
    HasDerivAt (cubeCondCDF p x') (p.ρ (snocR x' y) / cubeMarginal p x') y :=
  (hasDerivAt_cubeCum p x' y).div_const _

private theorem strictMonoOn_cubeCondCDF {k : ℕ} {M : ℝ} (hM : 0 < M) (p : CubeDensity (k + 1) M)
    {x' : FinR k} (hx' : x' ∈ Q_pi k M) : StrictMonoOn (cubeCondCDF p x') (Ioo (-M) M) :=
  strictMonoOn_of_deriv_pos (convex_Ioo (-M) M)
    (((contDiff_cubeCum p).comp (contDiff_const.prodMk contDiff_id)).div_const
      (cubeMarginal p x')).continuous.continuousOn fun y hy ↦ by
      rw [interior_Ioo] at hy; rw [(hasDerivAt_cubeCondCDF p x' y).deriv]
      exact div_pos (p.ρ_pos _ (snocR_mem_Q_pi hx' hy)) (cubeMarginal_pos hM p hx')

private theorem cubeCondCDF_at_neg_M {k : ℕ} {M : ℝ} (p : CubeDensity (k + 1) M) (x' : FinR k) :
    cubeCondCDF p x' (-M) = 0 := by simp [cubeCondCDF, cubeCum_eq_intervalIntegral]

private theorem cubeCondCDF_at_pos_M {k : ℕ} {M : ℝ} (hM : 0 < M) (p : CubeDensity (k + 1) M)
    {x' : FinR k} (hx' : x' ∈ Q_pi k M) : cubeCondCDF p x' M = 1 := by
  simp only [cubeCondCDF, cubeCum_eq_intervalIntegral]
  exact div_self (cubeMarginal_pos hM p hx').ne'

private theorem cubeCondCDF_mem_Ioo {k : ℕ} {M : ℝ} (hM : 0 < M) (p : CubeDensity (k + 1) M)
    {x' : FinR k} (hx' : x' ∈ Q_pi k M) {y : ℝ} (hy : y ∈ Ioo (-M) M) :
    cubeCondCDF p x' y ∈ Ioo (0 : ℝ) 1 := by
  have hsm_icc : StrictMonoOn (cubeCondCDF p x') (Icc (-M) M) :=
    strictMonoOn_of_deriv_pos (convex_Icc (-M) M)
      (((contDiff_cubeCum p).comp (contDiff_const.prodMk contDiff_id)).div_const
        (cubeMarginal p x')).continuous.continuousOn
      fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hasDerivAt_cubeCondCDF p x' t).deriv]
        exact div_pos (p.ρ_pos _ (snocR_mem_Q_pi hx' ht)) (cubeMarginal_pos hM p hx')
  refine ⟨?_, ?_⟩
  · rw [← cubeCondCDF_at_neg_M p x']
    exact hsm_icc (left_mem_Icc.2 (by linarith)) ⟨hy.1.le, hy.2.le⟩ hy.1
  · rw [← cubeCondCDF_at_pos_M hM p hx']
    exact hsm_icc ⟨hy.1.le, hy.2.le⟩ (right_mem_Icc.2 (by linarith)) hy.2

private theorem exists_unique_cubeCondCDF_eq {k : ℕ} {M : ℝ} (hM : 0 < M)
    (q : CubeDensity (k + 1) M) {w' : FinR k} (hw' : w' ∈ Q_pi k M)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃! z : ℝ, z ∈ Ioo (-M) M ∧ cubeCondCDF q w' z = u := by
  have hcont : ContinuousOn (cubeCondCDF q w') (Icc (-M) M) :=
    (((contDiff_cubeCum q).comp (contDiff_const.prodMk contDiff_id)).div_const
      (cubeMarginal q w')).continuous.continuousOn
  have h0_le : cubeCondCDF q w' (-M) ≤ u := by rw [cubeCondCDF_at_neg_M]; exact hu.1.le
  have hu_le : u ≤ cubeCondCDF q w' M := by rw [cubeCondCDF_at_pos_M hM q hw']; exact hu.2.le
  obtain ⟨z, hz_icc, hz_eq⟩ := intermediate_value_Icc (a := -M) (b := M) (by linarith) hcont
    ⟨h0_le, hu_le⟩
  have hz_ioo : z ∈ Ioo (-M) M := ⟨lt_of_le_of_ne hz_icc.1 (fun h ↦ by
      rw [← h, cubeCondCDF_at_neg_M] at hz_eq; linarith [hu.1]),
    lt_of_le_of_ne hz_icc.2 (fun h ↦ by
      rw [h, cubeCondCDF_at_pos_M hM q hw'] at hz_eq; linarith [hu.2])⟩
  exact ⟨z, ⟨hz_ioo, hz_eq⟩, fun z' ⟨hz'_ioo, hz'_eq⟩ ↦
    (strictMonoOn_cubeCondCDF hM q hw').injOn hz'_ioo hz_ioo (hz'_eq.trans hz_eq.symm)⟩

private theorem exists_cubeCondCDF_inv {k : ℕ} {M : ℝ} (hM : 0 < M) (p q : CubeDensity (k + 1) M)
    {S' : FinR k → FinR k} (hS'_cd : ContDiffOn ℝ CInf S' (Q_pi k M))
    (hS'_maps : MapsTo S' (Q_pi k M) (Q_pi k M)) :
    ∃ T : FinR k × ℝ → ℝ, ContDiffOn ℝ CInf T (Q_pi k M ×ˢ Ioo (-M) M) ∧
      (∀ x' ∈ Q_pi k M, ∀ y ∈ Ioo (-M) M,
        T (x', y) ∈ Ioo (-M) M ∧ cubeCondCDF q (S' x') (T (x', y)) = cubeCondCDF p x' y) := by
  classical
  have hex : ∀ r : FinR k × ℝ, r ∈ Q_pi k M ×ˢ Ioo (-M) M →
      ∃! z : ℝ, z ∈ Ioo (-M) M ∧ cubeCondCDF q (S' r.1) z = cubeCondCDF p r.1 r.2 :=
    fun r hr ↦ exists_unique_cubeCondCDF_eq hM q (hS'_maps hr.1)
      (cubeCondCDF_mem_Ioo hM p hr.1 hr.2)
  let T : FinR k × ℝ → ℝ := fun r ↦ if hr : r ∈ Q_pi k M ×ˢ Ioo (-M) M then
    (hex r hr).choose else r.2
  have hT_spec : ∀ r ∈ Q_pi k M ×ˢ Ioo (-M) M,
      T r ∈ Ioo (-M) M ∧ cubeCondCDF q (S' r.1) (T r) = cubeCondCDF p r.1 r.2 := by
    intro r hr
    have hTeq : T r = (hex r hr).choose := dite_eq_left_of_eq_true (eq_true hr)
    rw [hTeq]; exact (hex r hr).choose_spec.1
  refine ⟨T, fun r₀ hr₀ ↦ ?_, fun x' hx' y hy ↦ hT_spec (x', y) ⟨hx', hy⟩⟩
  let G : (FinR k × ℝ) × ℝ → ℝ := fun w ↦ cubeCondCDF q (S' w.1.1) w.2 - cubeCondCDF p w.1.1 w.1.2
  let U₀ : Set (FinR k × ℝ) := Q_pi k M ×ˢ Ioo (-M) M
  have hU₀ : IsOpen U₀ := (isOpen_Q_pi M).prod isOpen_Ioo
  have hG_cd : ContDiffAt ℝ CInf G (r₀, T r₀) := by
    have h11 : ContDiffOn ℝ CInf (fun w : (FinR k × ℝ) × ℝ ↦ w.1.1) (U₀ ×ˢ univ) :=
      (contDiff_fst.comp contDiff_fst).contDiffOn
    have h12 : ContDiffOn ℝ CInf (fun w : (FinR k × ℝ) × ℝ ↦ w.1.2) (U₀ ×ˢ univ) :=
      (contDiff_snd.comp contDiff_fst).contDiffOn
    exact (((contDiffOn_cubeCondCDF hM q).comp
        ((hS'_cd.comp h11 fun w hw ↦ hw.1.1).prodMk contDiff_snd.contDiffOn)
        fun w hw ↦ ⟨hS'_maps hw.1.1, mem_univ _⟩).sub
        ((contDiffOn_cubeCondCDF hM p).comp (h11.prodMk h12)
        fun w hw ↦ ⟨hw.1.1, mem_univ _⟩)).contDiffAt
      ((hU₀.prod isOpen_univ).mem_nhds ⟨hr₀, mem_univ _⟩)
  let α_w : ℝ := q.ρ (snocR (S' r₀.1) (T r₀)) / cubeMarginal q (S' r₀.1)
  have hα_pos : 0 < α_w := div_pos
    (q.ρ_pos _ (snocR_mem_Q_pi (hS'_maps hr₀.1) (hT_spec r₀ hr₀).1))
    (cubeMarginal_pos hM q (hS'_maps hr₀.1))
  let e_z : ℝ ≃L[ℝ] ℝ :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (α_w • LinearMap.id) ((1 / α_w) • LinearMap.id)
        (LinearMap.ext fun t ↦ by simp [mul_inv_cancel_left₀ hα_pos.ne'])
        (LinearMap.ext fun t ↦ by simp [inv_mul_cancel_left₀ hα_pos.ne'])
      continuous_toFun := (α_w • ContinuousLinearMap.id ℝ ℝ).continuous
      continuous_invFun := ((1 / α_w) • ContinuousLinearMap.id ℝ ℝ).continuous }
  exact (contDiffAt_implicit_snd hU₀ hr₀ hG_cd (fun r hr ↦ sub_eq_zero.mpr (hT_spec r hr).2)
    (fun r hr z hz ↦ by
      have hsub : cubeCondCDF q (S' r.1) z = cubeCondCDF p r.1 r.2 := sub_eq_zero.mp hz
      by_cases hz_ioo : z ∈ Ioo (-M) M
      · exact (hex r hr).unique ⟨hz_ioo, hsub⟩ (hT_spec r hr)
      · exfalso
        have hmem := cubeCondCDF_mem_Ioo hM p hr.1 hr.2; rw [← hsub] at hmem
        simp only [mem_Ioo, not_and_or, not_lt] at hz_ioo
        rcases hz_ioo with hle | hge
        · have h0 : cubeCondCDF q (S' r.1) z = 0 := by
            simp only [cubeCondCDF, cubeCum_eq_intervalIntegral, div_eq_zero_iff]; left
            rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hle,
              integral_Ioc_eq_integral_Ioo, setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
                q.ρ_supp _ fun hm ↦ by
                  have ht' := last_mem_Ioo hm
                  simp only [snocR, Fin.snoc_last] at ht'; linarith [ht'.1, ht.2], neg_zero]
          linarith [hmem.1]
        · have h1 : cubeCondCDF q (S' r.1) z = 1 := by
            simp only [cubeCondCDF, cubeCum_eq_intervalIntegral]
            rw [← intervalIntegral.integral_add_adjacent_intervals
              ((continuous_ρ_snoc q (S' r.1)).intervalIntegrable (-M) M)
              ((continuous_ρ_snoc q (S' r.1)).intervalIntegrable M z),
              intervalIntegral.integral_of_le hge, integral_Ioc_eq_integral_Ioo,
              setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
                q.ρ_supp _ fun hm ↦ by
                  have ht' := last_mem_Ioo hm
                  simp only [snocR, Fin.snoc_last] at ht'; linarith [ht'.2, ht.1], add_zero]
            exact div_self (cubeMarginal_pos hM q (hS'_maps hr.1)).ne'
          linarith [hmem.2])
    e_z (by
      have hd := ((hasDerivAt_cubeCondCDF q (S' r₀.1) (T r₀)).sub_const
        (cubeCondCDF p r₀.1 r₀.2)).hasFDerivAt.fderiv
      refine ContinuousLinearMap.ext fun t ↦ ?_
      change α_w * t = fderiv ℝ (fun z ↦ G (r₀, z)) (T r₀) t
      have hG_eq : (fun z ↦ G (r₀, z)) =
          fun z ↦ cubeCondCDF q (S' r₀.1) z - cubeCondCDF p r₀.1 r₀.2 := rfl
      rw [hG_eq, hd]; simp [α_w, mul_comm])).contDiffWithinAt

/-- Inductive predicate characterizing triangular `C^∞` cube diffeomorphisms on `(-M, M)^d`. -/
def IsCubeTriangularDiff : (d : ℕ) → ℝ → (FinR d → FinR d) → Prop
  | 0, _, _ => True
  | k + 1, M, S => ∃ (S' : FinR k → FinR k) (T : FinR k × ℝ → ℝ),
        IsCubeTriangularDiff k M S' ∧ ContDiffOn ℝ CInf T (Q_pi k M ×ˢ Ioo (-M) M) ∧
        (∀ x ∈ Q_pi (k + 1) M, S x = snocR (S' (Fin.init x)) (T (Fin.init x, x (Fin.last k)))) ∧
        (∀ x' ∈ Q_pi k M, ∀ y ∈ Ioo (-M) M, 0 < deriv (fun t ↦ T (x', t)) y) ∧
        (∀ x' ∈ Q_pi k M, ∀ y ∈ Ioo (-M) M, T (x', y) ∈ Ioo (-M) M) ∧
        (∀ x' ∈ Q_pi k M, ∀ z ∈ Ioo (-M) M, ∃ y ∈ Ioo (-M) M, T (x', y) = z)

/-- A triangular cube diffeomorphism is `C^∞` on `Q_pi d M`. -/
theorem IsCubeTriangularDiff.contDiffOn {d : ℕ} {M : ℝ} {S : FinR d → FinR d}
    (h : IsCubeTriangularDiff d M S) : ContDiffOn ℝ CInf S (Q_pi d M) := by
  induction d with
  | zero =>
    rw [show S = fun _ ↦ 0 from funext fun x ↦ Subsingleton.elim _ _]; exact contDiffOn_const
  | succ k ih =>
    obtain ⟨S', T, hS', hT, hS_eq, _, _, _⟩ := h
    have hinit : ContDiff ℝ CInf (fun x : FinR (k + 1) ↦ Fin.init x) :=
      contDiff_pi.2 fun j ↦ (contDiff_pi.mp contDiff_id) j.castSucc
    have hlast : ContDiff ℝ CInf (fun x : FinR (k + 1) ↦ x (Fin.last k)) :=
      (contDiff_pi.mp contDiff_id) (Fin.last k)
    refine (contDiff_snoc_prod.comp_contDiffOn
      (((ih hS').comp hinit.contDiffOn fun _ hx ↦ init_mem_Q_pi hx).prodMk
        (hT.comp (hinit.contDiffOn.prodMk hlast.contDiffOn)
          fun _ hx ↦ ⟨init_mem_Q_pi hx, last_mem_Ioo hx⟩))).congr hS_eq

/-- Linear interpolation `(1 - s) x + s S(x)` of a triangular cube diffeomorphism
is bijective on `Q_pi d M`. -/
theorem IsCubeTriangularDiff.bijOn_combo {d : ℕ} {M : ℝ}
    {S : FinR d → FinR d} (h : IsCubeTriangularDiff d M S) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    BijOn (fun x : FinR d ↦ (1 - s) • x + s • S x) (Q_pi d M) (Q_pi d M) := by
  induction d with
  | zero =>
    refine ⟨fun x _ i _ ↦ Fin.elim0 i, fun x _ y _ _ ↦ Subsingleton.elim x y,
      fun w _ ↦ ⟨0, fun i _ ↦ Fin.elim0 i, Subsingleton.elim _ _⟩⟩
  | succ k ih =>
    obtain ⟨S', T, hS', hT, hS_eq, hderiv, hT_maps, hT_surj⟩ := h
    obtain ⟨h'_maps, h'_inj, h'_surj⟩ := ih hS'
    have hφ_sm : ∀ x' ∈ Q_pi k M,
        StrictMonoOn (fun y : ℝ ↦ (1 - s) * y + s * T (x', y)) (Ioo (-M) M) := fun x' hx' ↦ by
      have hcd : ContDiffOn ℝ CInf (fun y : ℝ ↦ (1 - s) * y + s * T (x', y)) (Ioo (-M) M) :=
        (contDiffOn_const.mul contDiffOn_id).add
          (contDiffOn_const.mul (hT.comp (contDiffOn_const.prodMk contDiffOn_id)
            fun _ hy ↦ ⟨hx', hy⟩))
      refine strictMonoOn_of_deriv_pos (convex_Ioo (-M) M) hcd.continuousOn fun y hy ↦ ?_
      rw [interior_Ioo] at hy
      have hTy : DifferentiableAt ℝ (fun t ↦ T (x', t)) y :=
        ((hT.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ h ↦ ⟨hx', h⟩).differentiableOn
          (by simp) y hy).differentiableAt (isOpen_Ioo.mem_nhds hy)
      have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - s) * t + s * T (x', t))
          ((1 - s) * 1 + s * deriv (fun t ↦ T (x', t)) y) y :=
        ((hasDerivAt_id y).const_mul (1 - s)).add (hTy.hasDerivAt.const_mul s)
      rw [hd1.deriv, mul_one]
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simp
      · have := hderiv x' hx' y hy; nlinarith [hs.2]
    refine ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ heq ↦ ?_, fun w hw ↦ ?_⟩
    · have hcomb : (1 - s) • x + s • S x =
          snocR ((1 - s) • Fin.init x + s • S' (Fin.init x))
            ((1 - s) * x (Fin.last k) + s * T (Fin.init x, x (Fin.last k))) := by
        ext i; refine Fin.lastCases (by simp [hS_eq x hx]) (fun j ↦ ?_) i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hS_eq x hx, snocR, Fin.snoc_castSucc]
        rfl
      change (1 - s) • x + s • S x ∈ Q_pi (k + 1) M; rw [hcomb]
      exact snocR_mem_Q_pi (h'_maps (init_mem_Q_pi hx))
        (convex_Ioo (-M) M (last_mem_Ioo hx)
          (hT_maps _ (init_mem_Q_pi hx) _ (last_mem_Ioo hx))
          (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s))
    · have hinit : Fin.init x₁ = Fin.init x₂ := h'_inj (init_mem_Q_pi hx₁) (init_mem_Q_pi hx₂) (by
        ext j; have := congr_fun heq j.castSucc
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hS_eq x₁ hx₁, hS_eq x₂ hx₂,
          Fin.snoc_castSucc] at this ⊢; exact this)
      have hlast : x₁ (Fin.last k) = x₂ (Fin.last k) :=
        (hφ_sm (Fin.init x₁) (init_mem_Q_pi hx₁)).injOn (last_mem_Ioo hx₁) (last_mem_Ioo hx₂) (by
          have := congr_fun heq (Fin.last k)
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hS_eq x₁ hx₁, hS_eq x₂ hx₂,
            Fin.snoc_last, hinit] at this ⊢; exact this)
      ext i; exact Fin.lastCases hlast (fun j ↦ congr_fun hinit j) i
    · obtain ⟨x', hx', hx'_eq⟩ := h'_surj (init_mem_Q_pi hw)
      let z := w (Fin.last k); have hz : z ∈ Ioo (-M) M := last_mem_Ioo hw
      obtain ⟨y_a, hy_a, hy_a_eq⟩ := hT_surj x' hx' z hz
      let y_lo := min y_a ((-M + z) / 2); let y_hi := max y_a ((z + M) / 2)
      have hy_lo : y_lo ∈ Ioo (-M) M :=
        ⟨lt_min hy_a.1 (by linarith [hz.1]), min_lt_of_left_lt hy_a.2⟩
      have hy_hi : y_hi ∈ Ioo (-M) M :=
        ⟨lt_max_of_lt_left hy_a.1, max_lt hy_a.2 (by linarith [hz.2])⟩
      have hT_sm : StrictMonoOn (fun y : ℝ ↦ T (x', y)) (Ioo (-M) M) :=
        strictMonoOn_of_deriv_pos (convex_Ioo (-M) M)
          ((hT.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ h ↦ ⟨hx', h⟩).continuousOn)
          fun y hy ↦ by rw [interior_Ioo] at hy; exact hderiv x' hx' y hy
      have hle_lo : (1 - s) * y_lo + s * T (x', y_lo) ≤ z := by
        have h1 : T (x', y_lo) ≤ z := hy_a_eq ▸ hT_sm.monotoneOn hy_lo hy_a (min_le_left _ _)
        have h2 : y_lo ≤ z := (min_le_right _ _).trans (by linarith [hz.1])
        nlinarith [hs.1, hs.2]
      have hge_hi : z ≤ (1 - s) * y_hi + s * T (x', y_hi) := by
        have h1 : z ≤ T (x', y_hi) := hy_a_eq ▸ hT_sm.monotoneOn hy_a hy_hi (le_max_left _ _)
        have h2 : z ≤ y_hi := (by linarith [hz.2] : z ≤ (z + M) / 2).trans (le_max_right _ _)
        nlinarith [hs.1, hs.2]
      have hcont_φ : ContinuousOn (fun y : ℝ ↦ (1 - s) * y + s * T (x', y)) (Icc y_lo y_hi) :=
        ((continuous_const.mul continuous_id).continuousOn.add (continuousOn_const.mul
          ((hT.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ h ↦ ⟨hx', h⟩).continuousOn.mono
            (Icc_subset_Ioo hy_lo.1 hy_hi.2))))
      obtain ⟨y, hy_icc, hy_eq⟩ := intermediate_value_Icc
        (le_trans (min_le_left _ _) (le_max_left _ _)) hcont_φ ⟨hle_lo, hge_hi⟩
      have hy_mem : y ∈ Ioo (-M) M :=
        ⟨lt_of_lt_of_le hy_lo.1 hy_icc.1, lt_of_le_of_lt hy_icc.2 hy_hi.2⟩
      refine ⟨snocR x' y, snocR_mem_Q_pi hx' hy_mem, ?_⟩
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [hS_eq (snocR x' y) (snocR_mem_Q_pi hx' hy_mem), hy_eq, z]
      · have := congr_fun hx'_eq j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hS_eq (snocR x' y) (snocR_mem_Q_pi hx' hy_mem),
          Fin.snoc_castSucc, Fin.init_snoc] at this ⊢; exact this

private theorem fderiv_snoc_step {k : ℕ} {U : Set (FinR (k + 1))} (hU : IsOpen U)
    {F : FinR (k + 1) → FinR (k + 1)} {Φ' : FinR k → FinR k} {Ψ : FinR k × ℝ → ℝ}
    {x : FinR (k + 1)} (hx : x ∈ U)
    (h_eq : ∀ z ∈ U, F z = snocR (Φ' (Fin.init z)) (Ψ (Fin.init z, z (Fin.last k))))
    (hΦ'_at : DifferentiableAt ℝ Φ' (initCLM k x))
    (hΨ_at : DifferentiableAt ℝ Ψ (initCLM k x, lastCLM k x)) (v : FinR (k + 1)) :
    fderiv ℝ F x v = snocR (fderiv ℝ Φ' (initCLM k x) (initCLM k v))
      (fderiv ℝ (fun z ↦ Ψ (z, lastCLM k x)) (initCLM k x) (initCLM k v) +
        deriv (fun t ↦ Ψ (initCLM k x, t)) (lastCLM k x) * lastCLM k v) := by
  have h_ev : F =ᶠ[𝓝 x] fun z ↦ snocR (Φ' (Fin.init z)) (Ψ (Fin.init z, z (Fin.last k))) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) h_eq
  rw [h_ev.fderiv_eq]
  have hcomp_eq : (fun z : FinR (k + 1) ↦ snocR (Φ' (Fin.init z)) (Ψ (Fin.init z, z (Fin.last k))))
      = (snocCLM k) ∘ fun z ↦ (Φ' (initCLM k z), Ψ (initCLM k z, lastCLM k z)) := rfl
  have hS_fd : HasFDerivAt (fun z : FinR (k + 1) ↦
      snocR (Φ' (Fin.init z)) (Ψ (Fin.init z, z (Fin.last k))))
      ((snocCLM k).comp (((fderiv ℝ Φ' (initCLM k x)).comp (initCLM k)).prod
        ((fderiv ℝ Ψ (initCLM k x, lastCLM k x)).comp ((initCLM k).prod (lastCLM k))))) x := by
    rw [hcomp_eq]; exact (snocCLM k).hasFDerivAt.comp x
      ((hΦ'_at.hasFDerivAt.comp (g := Φ') x (initCLM k).hasFDerivAt).prodMk
        (hΨ_at.hasFDerivAt.comp (g := Ψ) x
          ((initCLM k).hasFDerivAt.prodMk (lastCLM k).hasFDerivAt)))
  have hd1 : HasDerivAt (fun t ↦ Ψ (initCLM k x, t))
      (fderiv ℝ (fun t ↦ Ψ (initCLM k x, t)) (lastCLM k x) 1) (lastCLM k x) :=
    ((hΨ_at.hasFDerivAt.comp (lastCLM k x)
      ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).differentiableAt).hasFDerivAt.hasDerivAt
  rw [hS_fd.fderiv]; dsimp only [snocCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  congr 1; rw [fderiv_prod_apply hΨ_at (initCLM k v) (lastCLM k v)]; congr 1
  change fderiv ℝ (fun t ↦ Ψ (initCLM k x, t)) (lastCLM k x) (lastCLM k v) = _
  rw [show (fderiv ℝ (fun t ↦ Ψ (initCLM k x, t)) (lastCLM k x)) (lastCLM k v) =
      (fderiv ℝ (fun t ↦ Ψ (initCLM k x, t)) (lastCLM k x)) (lastCLM k v • (1 : ℝ)) from by simp,
    map_smul, hd1.deriv, smul_eq_mul, mul_comm]

/-- Derivative invertibility and positive triangular Jacobian determinant
for `IsCubeTriangularDiff`. -/
theorem IsCubeTriangularDiff.fderiv_equiv_and_det {d : ℕ} {M : ℝ} {S : FinR d → FinR d}
    (h : IsCubeTriangularDiff d M S) :
    (∀ x ∈ Q_pi d M, ∃ e : FinR d ≃L[ℝ] FinR d, (e : FinR d →L[ℝ] FinR d) = fderiv ℝ S x ∧
      (fderiv ℝ S x).det = ∏ i : Fin d, (fderiv ℝ S x (Pi.single i 1)) i ∧
      (∀ i : Fin d, 0 < (fderiv ℝ S x (Pi.single i 1)) i) ∧ 0 < (fderiv ℝ S x).det) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Q_pi d M, ∃ e : FinR d ≃L[ℝ] FinR d,
      (e : FinR d →L[ℝ] FinR d) = fderiv ℝ (fun z ↦ (1 - s) • z + s • S z) x) := by
  have hgen : ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : FinR d) (hx : x ∈ Q_pi d M),
      (∀ i j : Fin d, i < j → (fderiv ℝ (fun z ↦ (1 - s) • z + s • S z) x (Pi.single j 1)) i = 0) ∧
      (∀ i : Fin d, 0 < (fderiv ℝ (fun z ↦ (1 - s) • z + s • S z) x (Pi.single i 1)) i) ∧
      ∃ e : FinR d ≃L[ℝ] FinR d,
        (e : FinR d →L[ℝ] FinR d) = fderiv ℝ (fun z ↦ (1 - s) • z + s • S z) x := by
    intro s hs; induction d with
    | zero =>
      intro x _; exact ⟨fun i _ ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        ⟨ContinuousLinearEquiv.refl ℝ (FinR 0), by ext v i; exact Fin.elim0 i⟩⟩
    | succ k ih =>
      obtain ⟨S', T, hS', hT, hS_eq, hderiv, _, _⟩ := h
      intro x hx
      let Φ' : FinR k → FinR k := fun z' ↦ (1 - s) • z' + s • S' z'
      let Ψ : FinR k × ℝ → ℝ := fun q ↦ (1 - s) * q.2 + s * T q
      have h_eq : ∀ z ∈ Q_pi (k + 1) M, (1 - s) • z + s • S z =
          snocR (Φ' (Fin.init z)) (Ψ (Fin.init z, z (Fin.last k))) := fun z hz ↦ by
        ext i; refine Fin.lastCases (by simp [Φ', Ψ, hS_eq z hz]) (fun j ↦ ?_) i
        simp only [Φ', snocR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hS_eq z hz,
          Fin.snoc_castSucc]; rfl
      have hΦ'_at : DifferentiableAt ℝ Φ' (initCLM k x) :=
        ((contDiff_id.const_smul (1 - s)).contDiffAt.add
          ((hS'.contDiffOn.contDiffAt ((isOpen_Q_pi M).mem_nhds
            (init_mem_Q_pi hx))).const_smul s)).differentiableAt (by simp)
      have hΨ_at : DifferentiableAt ℝ Ψ (initCLM k x, lastCLM k x) :=
        ((contDiff_const.mul contDiff_snd).contDiffAt.add
          ((hT.contDiffAt (((isOpen_Q_pi M).prod isOpen_Ioo).mem_nhds
            ⟨init_mem_Q_pi hx, last_mem_Ioo hx⟩)).const_smul s)).differentiableAt (by simp)
      have hf_apply (v : FinR (k + 1)) :=
        fderiv_snoc_step (isOpen_Q_pi M) hx h_eq hΦ'_at hΨ_at v
      obtain ⟨htri', hdiag', e', he'_eq⟩ := ih hS' (Fin.init x) (init_mem_Q_pi hx)
      have he'_eq' : (e' : FinR k →L[ℝ] FinR k) = fderiv ℝ Φ' (initCLM k x) := he'_eq
      set a_last := deriv (fun t ↦ Ψ (initCLM k x, t)) (lastCLM k x)
      have ha_pos : 0 < a_last := by
        have hdT : HasDerivAt (fun t ↦ T (initCLM k x, t))
            (deriv (fun t ↦ T (initCLM k x, t)) (lastCLM k x)) (lastCLM k x) :=
          (((hT.contDiffAt (((isOpen_Q_pi M).prod isOpen_Ioo).mem_nhds
            ⟨init_mem_Q_pi hx, last_mem_Ioo hx⟩)).comp (lastCLM k x)
            (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
            (by simp)).hasFDerivAt.hasDerivAt
        have hdΨ : HasDerivAt (fun t ↦ Ψ (initCLM k x, t))
            ((1 - s) * 1 + s * deriv (fun t ↦ T (initCLM k x, t)) (lastCLM k x)) (lastCLM k x) :=
          ((hasDerivAt_id (lastCLM k x)).const_mul (1 - s)).add (hdT.const_mul s)
        dsimp [a_last]; rw [hdΨ.deriv, mul_one]
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · simp
        · have := hderiv (initCLM k x) (init_mem_Q_pi hx) (lastCLM k x) (last_mem_Ioo hx)
          nlinarith [hs.2]
      have hinit_last : initCLM k (Pi.single (Fin.last k) (1 : ℝ)) = 0 := init_single_last k
      refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, ?_⟩
      · rw [hf_apply]; refine Fin.lastCases (fun hm ↦ ?_) (fun m hm ↦ ?_) j hij
        · rw [hinit_last, map_zero, map_zero, zero_add]
          rcases Fin.exists_castSucc_eq.2 (ne_of_lt hm) with ⟨l, rfl⟩; simp
        · rcases Fin.exists_castSucc_eq.2 (ne_of_lt (lt_trans hm (Fin.castSucc_lt_last m))) with
            ⟨l, rfl⟩
          dsimp only [snocR]
          rw [Fin.snoc_castSucc, show initCLM k (Pi.single m.castSucc 1) = Pi.single m 1 from
            init_single_castSucc k m]
          exact htri' l m (Fin.castSucc_lt_castSucc_iff.mp hm)
      · rw [hf_apply]; refine Fin.lastCases ?_ (fun m ↦ ?_) i
        · rw [hinit_last, map_zero, map_zero, zero_add]; dsimp only [snocR]
          rw [Fin.snoc_last, show lastCLM k (Pi.single (Fin.last k) (1 : ℝ)) = 1 by simp [lastCLM],
            mul_one]; exact ha_pos
        · dsimp only [snocR]
          rw [Fin.snoc_castSucc, show initCLM k (Pi.single m.castSucc 1) = Pi.single m 1 from
            init_single_castSucc k m]
          exact hdiag' m
      · set g_x := fderiv ℝ (fun z ↦ Ψ (z, lastCLM k x)) (initCLM k x)
        have hinit_snoc (u : FinR k) (t : ℝ) : initCLM k (snocR u t) = u := by ext j; simp [initCLM]
        have hlast_snoc (u : FinR k) (t : ℝ) : lastCLM k (snocR u t) = t := by simp [lastCLM]
        let B : FinR (k + 1) →L[ℝ] FinR (k + 1) :=
          (snocCLM k).comp ((e'.symm.toContinuousLinearMap.comp (initCLM k)).prod
            ((1 / a_last) •
              (lastCLM k - g_x.comp (e'.symm.toContinuousLinearMap.comp (initCLM k)))))
        have hB_apply (w : FinR (k + 1)) : B w = snocR (e'.symm (initCLM k w))
            ((1 / a_last) * (lastCLM k w - g_x (e'.symm (initCLM k w)))) := by
          dsimp only [B, snocCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
          simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
            smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
        have hBA (v : FinR (k + 1)) : B (fderiv ℝ (fun z ↦ (1 - s) • z + s • S z) x v) = v := by
          rw [hB_apply, hf_apply, hinit_snoc, hlast_snoc, ← he'_eq']
          simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
          rw [show (1 / a_last) * (g_x (initCLM k v) + a_last * lastCLM k v - g_x (initCLM k v)) =
            lastCLM k v by field_simp [ha_pos.ne']; ring]
          ext i; exact Fin.lastCases (by simp [lastCLM]) (fun j ↦ by simp [initCLM]) i
        have hAB (w : FinR (k + 1)) : fderiv ℝ (fun z ↦ (1 - s) • z + s • S z) x (B w) = w := by
          rw [hB_apply, hf_apply, hinit_snoc, hlast_snoc, ← he'_eq']
          simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
          rw [show g_x (e'.symm (initCLM k w)) +
            a_last * ((1 / a_last) * (lastCLM k w - g_x (e'.symm (initCLM k w)))) =
              lastCLM k w by field_simp [ha_pos.ne']; ring]
          ext i; exact Fin.lastCases (by simp [lastCLM]) (fun j ↦ by simp [initCLM]) i
        exact ⟨{ toLinearEquiv := LinearEquiv.ofLinearMap
                    (fderiv ℝ (fun z ↦ (1 - s) • z + s • S z) x).toLinearMap
                    B.toLinearMap (LinearMap.ext hAB) (LinearMap.ext hBA)
                 continuous_toFun := (fderiv ℝ _ x).cont, continuous_invFun := B.cont }, rfl⟩
  refine ⟨fun x hx ↦ ?_, fun s hs x hx ↦ (hgen s hs x hx).2.2⟩
  obtain ⟨htri, hdiag, e, he_eq⟩ := hgen 1 (right_mem_Icc.2 zero_le_one) x hx
  have h1 : (fun z : FinR d ↦ (1 - (1 : ℝ)) • z + (1 : ℝ) • S z) = S := by ext z; simp
  rw [h1] at htri hdiag he_eq
  let M_mat : Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toMatrix' (fderiv ℝ S x : FinR d →ₗ[ℝ] (Fin d → ℝ))
  have hdet : (fderiv ℝ S x).det = ∏ i : Fin d, (fderiv ℝ S x (Pi.single i 1)) i := by
    change LinearMap.det (fderiv ℝ S x : FinR d →ₗ[ℝ] FinR d) = _
    rw [← LinearMap.det_toMatrix',
      Matrix.det_of_isLowerTriangular M_mat fun i j hij ↦ by dsimp [M_mat]; exact htri i j hij]
    exact Finset.prod_congr rfl fun i _ ↦ rfl
  exact ⟨e, he_eq, hdet, hdiag, hdet ▸ Finset.prod_pos fun i _ ↦ hdiag i⟩

/-- Existence of a smooth triangular Knothe–Rosenblatt transport diffeomorphism
between cube densities. -/
theorem exists_cube_knotheRosenblatt (d : ℕ) {M : ℝ} (hM : 0 < M)
    (p q : CubeDensity d M) :
    ∃ S : FinR d → FinR d, IsCubeTriangularDiff d M S ∧ (∀ x ∉ Q_pi d M, S x = x) ∧
      ∀ x ∈ Q_pi d M, q.ρ (S x) * ∏ i : Fin d, (fderiv ℝ S x (Pi.single i 1)) i = p.ρ x := by
  classical
  induction d with
  | zero =>
    refine ⟨id, trivial, fun _ hx ↦ absurd (fun i _ ↦ Fin.elim0 i) hx, fun x _ ↦ ?_⟩
    simp only [id_eq, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    have huniv : (volume : Measure (FinR 0)) univ = 1 := by
      change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) univ = 1; simp
    have heval (r : CubeDensity 0 M) : r.ρ x = 1 := by
      have h1 := r.ρ_mass; rw [MeasureTheory.integral_unique, smul_eq_mul] at h1
      simp only [measureReal_def, huniv, ENNReal.toReal_one, one_mul] at h1
      rw [Subsingleton.elim x _]; exact h1
    rw [heval q, heval p]
  | succ k ih =>
    obtain ⟨S', hS'_tri, _, hS'_jac⟩ := ih (cubeMarginalDensity hM p) (cubeMarginalDensity hM q)
    have hS'_maps : MapsTo S' (Q_pi k M) (Q_pi k M) := fun x' hx' ↦ by
      simpa using (hS'_tri.bijOn_combo (right_mem_Icc.2 zero_le_one)).mapsTo hx'
    obtain ⟨T, hT_cd, hT_spec⟩ := exists_cubeCondCDF_inv hM p q hS'_tri.contDiffOn hS'_maps
    let S : FinR (k + 1) → FinR (k + 1) := fun x ↦
      if hx : x ∈ Q_pi (k + 1) M then
        snocR (S' (Fin.init x)) (T (Fin.init x, x (Fin.last k))) else x
    have hS_on : ∀ x ∈ Q_pi (k + 1) M,
        S x = snocR (S' (Fin.init x)) (T (Fin.init x, x (Fin.last k))) :=
      fun x hx ↦ dite_eq_left_iff.mpr fun h ↦ absurd hx h
    have hderiv_y_id : ∀ x' ∈ Q_pi k M, ∀ y ∈ Ioo (-M) M,
        (q.ρ (snocR (S' x') (T (x', y))) / cubeMarginal q (S' x')) *
          deriv (fun t ↦ T (x', t)) y = p.ρ (snocR x' y) / cubeMarginal p x' := by
      intro x' hx' y hy
      have hT_y : DifferentiableAt ℝ (fun t ↦ T (x', t)) y :=
        ((hT_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ h ↦ ⟨hx', h⟩).differentiableOn
          (by simp) y hy).differentiableAt (isOpen_Ioo.mem_nhds hy)
      have hd1 := (hasDerivAt_cubeCondCDF q (S' x') (T (x', y))).comp y hT_y.hasDerivAt
      have hd2 : HasDerivAt (fun t ↦ cubeCondCDF q (S' x') (T (x', t)))
          (p.ρ (snocR x' y) / cubeMarginal p x') y :=
        (hasDerivAt_cubeCondCDF p x' y).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun t ht ↦ (hT_spec x' hx' t ht).2)
      exact hd1.unique hd2
    refine ⟨S, ⟨S', T, hS'_tri, hT_cd, hS_on, fun x' hx' y hy ↦ ?_,
      fun x' hx' y hy ↦ (hT_spec x' hx' y hy).1, fun x' hx' z hz ↦ ?_⟩,
      fun x hx ↦ dite_eq_right_iff.mpr fun h ↦ absurd h hx, fun x hx ↦ ?_⟩
    · have hid := hderiv_y_id x' hx' y hy
      have hq_pos : 0 < q.ρ (snocR (S' x') (T (x', y))) / cubeMarginal q (S' x') :=
        div_pos (q.ρ_pos _ (snocR_mem_Q_pi (hS'_maps hx') (hT_spec x' hx' y hy).1))
          (cubeMarginal_pos hM q (hS'_maps hx'))
      have hp_pos : 0 < p.ρ (snocR x' y) / cubeMarginal p x' :=
        div_pos (p.ρ_pos _ (snocR_mem_Q_pi hx' hy)) (cubeMarginal_pos hM p hx')
      nlinarith
    · obtain ⟨y, ⟨hy_ioo, hy_eq⟩, _⟩ := exists_unique_cubeCondCDF_eq hM p hx'
        (cubeCondCDF_mem_Ioo hM q (hS'_maps hx') hz)
      exact ⟨y, hy_ioo, (strictMonoOn_cubeCondCDF hM q (hS'_maps hx')).injOn
        (hT_spec x' hx' y hy_ioo).1 hz ((hT_spec x' hx' y hy_ioo).2.trans hy_eq)⟩
    · set x' := Fin.init x; set y := x (Fin.last k)
      have hx' : x' ∈ Q_pi k M := init_mem_Q_pi hx
      have hy : y ∈ Ioo (-M) M := last_mem_Ioo hx
      have hS'_at : DifferentiableAt ℝ S' (initCLM k x) :=
        (hS'_tri.contDiffOn.contDiffAt ((isOpen_Q_pi M).mem_nhds hx')).differentiableAt (by simp)
      have hT_at : DifferentiableAt ℝ T (initCLM k x, lastCLM k x) :=
        (hT_cd.contDiffAt (((isOpen_Q_pi M).prod isOpen_Ioo).mem_nhds ⟨hx', hy⟩)).differentiableAt
          (by simp)
      have hf_apply (v : FinR (k + 1)) :=
        fderiv_snoc_step (isOpen_Q_pi M) hx hS_on hS'_at hT_at v
      have hinit_last : initCLM k (Pi.single (Fin.last k) (1 : ℝ)) = 0 := init_single_last k
      have hprod_eq : (∏ i : Fin (k + 1), (fderiv ℝ S x (Pi.single i 1)) i) =
          (∏ j : Fin k, (fderiv ℝ S' x' (Pi.single j 1)) j) * deriv (fun t ↦ T (x', t)) y := by
        rw [Fin.prod_univ_castSucc]
        have hlast_e : (fderiv ℝ S x (Pi.single (Fin.last k) 1)) (Fin.last k) =
            deriv (fun t ↦ T (x', t)) y := by
          rw [hf_apply]; dsimp only [snocR]; rw [Fin.snoc_last, hinit_last,
            show lastCLM k (Pi.single (Fin.last k) (1 : ℝ)) = 1 by simp [lastCLM],
            map_zero, zero_add, mul_one]; rfl
        rw [hlast_e]; congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [hf_apply]; dsimp only [snocR]
        rw [Fin.snoc_castSucc, show initCLM k (Pi.single j.castSucc 1) = Pi.single j 1 from
          init_single_castSucc k j]; rfl
      rw [hprod_eq, ← mul_assoc, hS_on x hx]
      have h1 := hderiv_y_id x' hx' y hy
      rw [div_mul_eq_mul_div, div_eq_iff (cubeMarginal_pos hM q (hS'_maps hx')).ne'] at h1
      have h2 := hS'_jac x' hx'
      change cubeMarginal q (S' x') * ∏ j : Fin k, (fderiv ℝ S' x' (Pi.single j 1)) j =
        cubeMarginal p x' at h2
      have hnum (r : CubeDensity (k + 1) M) (z : FinR (k + 1)) (hz' : Fin.init z ∈ Q_pi k M) :
          r.ρ z = (r.ρ (snocR (Fin.init z) (z (Fin.last k))) / cubeMarginal r (Fin.init z)) *
            cubeMarginal r (Fin.init z) := by
        dsimp only [snocR]
        rw [Fin.snoc_init_self, div_mul_cancel₀ _ (cubeMarginal_pos hM r hz').ne']
      rw [hnum p x hx']
      linear_combination (∏ j : Fin k, (fderiv ℝ S' x' (Pi.single j 1)) j) * h1 +
        (p.ρ (snocR x' y) / cubeMarginal p x') * h2


end Papers.arxiv_2205_09241
