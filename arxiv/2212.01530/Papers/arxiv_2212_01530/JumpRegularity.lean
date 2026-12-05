module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Animesh Biswas, Mikil Foss, Petronela Radu,
   "Nonlocal Mean Curvature with Integrable Kernel", arXiv:2212.01530,
   https://arxiv.org/abs/2212.01530. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.HypersurfaceRigidity.NonlocalPerimeter
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2212_01530.Defs
public import Papers.arxiv_2212_01530.DomainGeometry
public import Papers.arxiv_2212_01530.JumpApprox
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2212_01530.FrontierLimit
import Papers.arxiv_2212_01530.SmoothKernelApprox
import Papers.arxiv_2212_01530.SmoothRegularity
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Jump-Kernel $C^1(\partial\Omega)$ Regularity and Convergence

Proves uniform $C^1(\partial\Omega)$ regularity and smooth-approximation convergence for the
constant-kernel ball-volume functional `ballVolumeCurvature`, the signed ball curvature
`signedBallCurvature`, and compactly supported radial jump kernels `jumpKernel r φ` on domains
satisfying `HasUniformC1GraphBoundary Ω r`.

## Main declarations

- `lemma_4_1_ballVolumeCurvature_c1_convergence`, `lemma_4_1_ballVolumeCurvature_isC1OnFrontier`
- `lemma_4_2_signedBallCurvature_c1_convergence`, `lemma_4_2_signedBallCurvature_isC1OnFrontier`,
  `lemma_4_2_signedBallCurvature_inner_tangentialGradient`
- `lemma_4_3_inner_gradient_eq_add`, `lemma_4_3_jump_mollifier_tendsto`
- `lemma_4_3_jump_c1_convergence`, `lemma_4_3_jump_c1_convergence_of_gt_one`

## Source correspondence

Formalizes Section 4 of `arXiv:2212.01530`: Lemma 4.1 (`lem:C1differentiability`, repaired to
`frontier Ω`), Lemma 4.3 (`lem:C1differentiability_2`), and Lemma 4.4 (`lem:Figalli 2.1 with jump`)
together with the directional derivative split and jump-mollifier boundary limit. All proofs rely
exclusively on standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_01530

open Filter HypersurfaceRigidity MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient NNReal Topology

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Shared measure, radial integrability, and polar-coordinate helpers -/

section Helpers

private lemma ae_ne_zero {d : ℕ} (hd : 1 ≤ d) : ∀ᵐ z : Euc d ∂volume, z ≠ 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Euc d) := inferInstance
  rw [ae_iff]; simp [measure_singleton]

private lemma ae_sub_ne_zero {d : ℕ} (hd : 1 ≤ d) (x : Euc d) :
    ∀ᵐ y : Euc d ∂volume, x - y ≠ 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Euc d) := inferInstance
  rw [ae_iff]
  have hset : {y : Euc d | ¬x - y ≠ 0} = {x} := by ext y; simp [sub_eq_zero, eq_comm]
  rw [hset, measure_singleton]

private lemma abs_inner_div_norm_le_one {n : ℕ} {e : Euc n} (he : ‖e‖ ≤ 1) (z : Euc n) :
    |inner ℝ z e / ‖z‖| ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [abs_div, abs_norm, div_le_one (norm_pos_iff.mpr hz)]
    exact (abs_real_inner_le_norm z e).trans (mul_le_of_le_one_right (norm_nonneg z) he)

private lemma integral_sub_left_eq_self {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : Euc n → F) (x : Euc n) : ∫ y, f (x - y) = ∫ z, f z := by
  calc ∫ y, f (x - y) = ∫ y, f (-(y - x)) := by simp_rw [neg_sub]
    _ = ∫ z, f (-z) := integral_sub_right_eq_self (fun z ↦ f (-z)) x
    _ = ∫ z, f z := integral_neg_eq_self f volume

private lemma projTan_sub {n : ℕ} (ν u v : Euc n) :
    projTan ν u - projTan ν v = projTan ν (u - v) := by
  simp only [projTan_def, inner_sub_left, sub_smul]; abel

private lemma projTan_smul {n : ℕ} (c : ℝ) (ν w : Euc n) :
    projTan ν (c • w) = c • projTan ν w := by
  simp only [projTan_def, real_inner_smul_left, smul_sub, smul_smul]

private lemma inner_projTan_of_orth {n : ℕ} {ν e : Euc n} (he : inner ℝ e ν = 0) (w : Euc n) :
    inner ℝ (projTan ν w) e = inner ℝ w e := by
  have hνe : inner ℝ ν e = 0 := by rw [real_inner_comm]; exact he
  rw [projTan_def, inner_sub_left, real_inner_smul_left, hνe, mul_zero, sub_zero]

private lemma tendsto_const_mul_rpow_zero {K p : ℝ} (hp : 0 < p) :
    Tendsto (fun γ : ℝ ↦ K * γ ^ p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 : Tendsto (fun γ : ℝ ↦ γ ^ p) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ p)) :=
    (Real.continuous_rpow_const hp.le).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [Real.zero_rpow hp.ne'] at h1
  simpa [mul_zero] using h1.const_mul K

private lemma bdd_on_Icc_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) : ∃ M ≥ 0, ∀ t ∈ Set.Icc a b, |f t| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcont).isBounded.subset_closedBall 0
  refine ⟨M, le_trans (abs_nonneg _)
    (by simpa [Metric.mem_closedBall, Real.dist_eq] using hM ⟨a, ⟨le_rfl, hab⟩, rfl⟩),
    fun t ht ↦ by simpa [Metric.mem_closedBall, Real.dist_eq] using hM ⟨t, ht, rfl⟩⟩

private lemma deriv_eq_derivWithin_Ici_of_pos {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    deriv f t = derivWithin f (Set.Ici 0) t :=
  (derivWithin_of_mem_nhds (Ici_mem_nhds ht)).symm

private lemma integrable_radial_of_bdd_support {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} {R M : ℝ}
    (hcont : ContinuousOn f (Set.Ioi 0))
    (hbdd : ∀ t ∈ Set.Ioo 0 R, |f t| ≤ M) (hzero : ∀ t ≥ R, f t = 0) :
    Integrable (fun z : Euc n ↦ f ‖z‖) volume := by
  have hS_meas : MeasurableSet ({(0 : Euc n)}ᶜ : Set (Euc n)) :=
    isClosed_singleton.measurableSet.compl
  have hmeas : AEStronglyMeasurable (fun z : Euc n ↦ f ‖z‖) volume :=
    ((aestronglyMeasurable_indicator_iff hS_meas).mpr
      ((hcont.comp continuous_norm.continuousOn fun z hz ↦
        norm_pos_iff.mpr hz).aestronglyMeasurable hS_meas)).congr (by
      filter_upwards [ae_ne_zero hn] with z hz
      simp [Set.indicator_of_mem (show z ∈ ({0}ᶜ : Set (Euc n)) from hz)])
  refine ((integrableOn_const (s := Metric.ball (0 : Euc n) R) (C := M)
    (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball).mono' hmeas ?_
  filter_upwards [ae_ne_zero hn] with z hz
  rw [Real.norm_eq_abs]
  by_cases hlt : ‖z‖ < R
  · rw [Set.indicator_of_mem (by rwa [Metric.mem_ball, dist_zero_right])]
    exact hbdd ‖z‖ ⟨norm_pos_iff.mpr hz, hlt⟩
  · push Not at hlt
    rw [Set.indicator_of_notMem (by
      simpa [Metric.mem_ball, dist_zero_right] using not_lt_of_ge hlt), hzero ‖z‖ hlt, abs_zero]

private lemma integrable_radial_continuous_compact {n : ℕ} {f : ℝ → ℝ} (R : ℝ)
    (hcont : Continuous f) (hzero : ∀ t ≥ R, f t = 0) :
    Integrable (fun z : Euc n ↦ f ‖z‖) volume :=
  (hcont.comp continuous_norm).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Euc n) (max R 0)) fun z hz ↦ by
        by_contra hnot; apply hz
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
        exact hzero ‖z‖ (le_trans (le_max_left R 0) hnot.le))

private lemma integrable_radial_vec_sub {n : ℕ} {Ω : Set (Euc n)} (hΩ : MeasurableSet Ω)
    (f : ℝ → ℝ) (hf : Integrable (fun z : Euc n ↦ f ‖z‖) volume) (x : Euc n) :
    Integrable (fun y : Euc n ↦ (signedIndicator Ω y * f ‖x - y‖) • (‖x - y‖⁻¹ • (x - y)))
      volume := by
  have hshift : Integrable (fun y : Euc n ↦ f ‖x - y‖) volume := by
    simpa [neg_sub] using (hf.comp_neg).comp_sub_right x
  have hmeas_u : Measurable (fun y : Euc n ↦ ‖x - y‖⁻¹ • (x - y)) :=
    ((continuous_const.sub continuous_id).norm.measurable.inv).smul
      (continuous_const.sub continuous_id).measurable
  refine hshift.mono
    (((measurable_signedIndicator hΩ).aestronglyMeasurable.mul
      hshift.aestronglyMeasurable).smul hmeas_u.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  by_cases hxy : x - y = 0
  · simp [hxy]
  · rw [norm_smul, norm_smul, norm_mul, norm_signedIndicator, one_mul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hxy)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxy), mul_one]

private lemma integrable_radial_dir_sub {n : ℕ} {Ω : Set (Euc n)} (hΩ : MeasurableSet Ω)
    (f : ℝ → ℝ) (hf : Integrable (fun z : Euc n ↦ f ‖z‖) volume) (x e : Euc n) :
    Integrable (fun y : Euc n ↦
      signedIndicator Ω y * f ‖x - y‖ * (inner ℝ (x - y) e / ‖x - y‖)) volume := by
  refine ((innerSL ℝ e).integrable_comp (integrable_radial_vec_sub hΩ f hf x)).congr
    (ae_of_all _ fun y ↦ ?_)
  simp [innerSL_apply_apply, real_inner_comm (x - y) e, div_eq_inv_mul,
    mul_assoc, mul_left_comm, mul_comm]

private lemma tendsto_annulus_volume_real_zero {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦
      volume.real (Metric.ball (0 : Euc n) (r + ε * r / 2) \
        Metric.ball (0 : Euc n) (r - ε * r / 2))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Euc n) := inferInstance
  have hdim : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
  set Svol : ℝ := volume.toSphere.real (Set.univ : Set (Metric.sphere (0 : Euc n) 1))
  have hcont : Continuous (fun ε : ℝ ↦
      (((r + ε * r / 2) ^ n - (r - ε * r / 2) ^ n) / (n : ℝ)) * Svol) := by fun_prop
  have hlim : Tendsto (fun ε : ℝ ↦
      (((r + ε * r / 2) ^ n - (r - ε * r / 2) ^ n) / (n : ℝ)) * Svol)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have ha_pos : 0 < r - ε * r / 2 := by nlinarith [hε.1, hε.2]
  have hb_pos : 0 < r + ε * r / 2 := by nlinarith [hε.1]
  have hsub : Metric.ball (0 : Euc n) (r - ε * r / 2) ⊆
      Metric.ball (0 : Euc n) (r + ε * r / 2) := Metric.ball_subset_ball (by nlinarith [hε.1])
  have hvol : ∀ R > 0, volume.real (Metric.ball (0 : Euc n) R) = (R ^ n / (n : ℝ)) * Svol :=
    fun R hR ↦ by
      rw [← TauCeti.integral_Ioo_pow_mul_toSphere_real_univ, hdim,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
        integral_pow, zero_pow (by omega), sub_zero, show n - 1 + 1 = n by omega,
        Nat.cast_sub hn, Nat.cast_one]
      ring
  have hsdiff : volume.real (Metric.ball (0 : Euc n) (r + ε * r / 2) \
        Metric.ball (0 : Euc n) (r - ε * r / 2)) =
      volume.real (Metric.ball (0 : Euc n) (r + ε * r / 2)) -
        volume.real (Metric.ball (0 : Euc n) (r - ε * r / 2)) := by
    simp only [Measure.real_def]
    rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
      ENNReal.toReal_sub_of_le (measure_mono hsub) measure_ball_lt_top.ne]
  rw [hsdiff, hvol _ hb_pos, hvol _ ha_pos]; ring

private lemma abs_integral_ball_le_of_rpow {n : ℕ} (hn : 1 ≤ n) {α C γ : ℝ} (hα : 0 < α)
    (hγ : 0 < γ) {f : Euc n → ℝ} (hf : IntegrableOn f (Metric.ball 0 γ) volume)
    (hbd : ∀ z ∈ Metric.ball (0 : Euc n) γ, z ≠ 0 → |f z| ≤ C / ‖z‖ ^ ((n : ℝ) - α)) :
    |∫ z in Metric.ball (0 : Euc n) γ, f z| ≤
      (C * volume.toSphere.real (Set.univ : Set (Metric.sphere (0 : Euc n) 1)) / α) * γ ^ α := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Euc n) := inferInstance
  have hdim : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
  have hpow : ∀ s : ℝ, 0 < s → s ^ (n - 1) * (C / s ^ ((n : ℝ) - α)) = C * s ^ (α - 1) := by
    intro s hs
    rw [div_eq_mul_inv, ← Real.rpow_neg hs.le, ← Real.rpow_natCast s (n - 1), Nat.cast_sub hn,
      Nat.cast_one]
    calc s ^ ((n : ℝ) - 1) * (C * s ^ (-((n : ℝ) - α)))
        = C * (s ^ ((n : ℝ) - 1) * s ^ (-((n : ℝ) - α))) := by ring
      _ = C * s ^ (α - 1) := by rw [← Real.rpow_add hs]; congr 2; ring
  have hint_Ioo : IntegrableOn (fun s : ℝ ↦ s ^ (n - 1) • (C / s ^ ((n : ℝ) - α)))
      (Set.Ioo 0 γ) volume := by
    have hrpow : IntegrableOn (fun s : ℝ ↦ C * s ^ (α - 1)) (Set.Ioo 0 γ) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hγ.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1))).const_mul C
    exact hrpow.congr_fun (fun s hs ↦ by rw [smul_eq_mul, hpow s hs.1]) measurableSet_Ioo
  have hdom : IntegrableOn (fun z : Euc n ↦ C / ‖z‖ ^ ((n : ℝ) - α)) (Metric.ball 0 γ) volume := by
    have hiff := TauCeti.integrableOn_fun_norm_sub_addHaar (E := Euc n) (c := 0) (r := γ)
      (f := fun s ↦ C / s ^ ((n : ℝ) - α)) (μ := volume)
    simp only [sub_zero, hdim] at hiff
    exact hiff.mpr hint_Ioo
  calc |∫ z in Metric.ball (0 : Euc n) γ, f z|
      ≤ ∫ z in Metric.ball (0 : Euc n) γ, ‖f z‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ z in Metric.ball (0 : Euc n) γ, C / ‖z‖ ^ ((n : ℝ) - α) := by
        refine integral_mono_ae hf.norm hdom ?_
        filter_upwards [(ae_restrict_iff' measurableSet_ball).mpr
          ((ae_ne_zero hn).mono fun z hz _ ↦ hz), ae_restrict_mem measurableSet_ball]
          with z hz hzb
        rw [Real.norm_eq_abs]; exact hbd z hzb hz
    _ = (C * volume.toSphere.real (Set.univ : Set (Metric.sphere (0 : Euc n) 1))) *
          ∫ s in Set.Ioo (0 : ℝ) γ, s ^ (α - 1) := by
        rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hdom, hdim, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hcn : ∀ θ : Metric.sphere (0 : Euc n) 1, ‖s • (θ : Euc n)‖ = s := fun θ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1, norm_eq_of_mem_sphere θ, mul_one]
        simp_rw [hcn, integral_const, smul_eq_mul]
        calc s ^ (n - 1) * (volume.toSphere.real Set.univ * (C / s ^ ((n : ℝ) - α)))
            = volume.toSphere.real Set.univ * (s ^ (n - 1) * (C / s ^ ((n : ℝ) - α))) := by ring
          _ = C * volume.toSphere.real Set.univ * s ^ (α - 1) := by rw [hpow s hs.1]; ring
    _ = (C * volume.toSphere.real Set.univ / α) * γ ^ α := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hγ.le, integral_rpow (Or.inl (by linarith)),
          sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]; ring

private lemma integrable_sphere_indicator_smul {n : ℕ} {Ω : Set (Euc n)} (hΩ : MeasurableSet Ω)
    (x : Euc n) (lam : ℝ) :
    Integrable (fun θ : Metric.sphere (0 : Euc n) 1 ↦
      Ω.indicator (fun _ ↦ (1 : ℝ)) (x + lam • (θ : Euc n)) • (θ : Euc n)) volume.toSphere := by
  have hcont : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 ↦ x + lam • (θ : Euc n)) :=
    continuous_const.add (continuous_subtype_val.const_smul lam)
  have hmeas : Measurable (fun θ : Metric.sphere (0 : Euc n) 1 ↦
      Ω.indicator (fun _ ↦ (1 : ℝ)) (x + lam • (θ : Euc n))) :=
    (measurable_const.indicator hΩ).comp hcont.measurable
  refine Integrable.of_bound
    (hmeas.smul continuous_subtype_val.measurable).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun θ ↦ ?_)
  rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_eq_abs]
  by_cases hmem : x + lam • (θ : Euc n) ∈ Ω <;> simp [hmem]

private lemma integral_sphere_self_eq_zero {n : ℕ} :
    ∫ θ : Metric.sphere (0 : Euc n) 1, (θ : Euc n) ∂volume.toSphere = 0 := by
  let negIso : Euc n ≃ₗᵢ[ℝ] Euc n := LinearIsometryEquiv.neg ℝ
  let negSphere : Metric.sphere (0 : Euc n) 1 ≃ᵐ Metric.sphere (0 : Euc n) 1 :=
    { toFun := Subtype.map negIso fun x hx ↦ by simpa using hx
      invFun := Subtype.map negIso fun x hx ↦ by simpa using hx
      left_inv := fun θ ↦ Subtype.ext (by simp [negIso])
      right_inv := fun θ ↦ Subtype.ext (by simp [negIso])
      measurable_toFun := (negIso.continuous.comp continuous_subtype_val).measurable.subtype_mk
      measurable_invFun := (negIso.continuous.comp continuous_subtype_val).measurable.subtype_mk }
  have hmp : MeasurePreserving negSphere volume.toSphere volume.toSphere :=
    ⟨negSphere.measurable, by
      have h := LinearIsometryEquiv.map_toSphere negIso (volume : Measure (Euc n))
      rwa [negIso.measurePreserving.map_eq] at h⟩
  have hneg : ∫ θ : Metric.sphere (0 : Euc n) 1, (θ : Euc n) ∂volume.toSphere =
      -(∫ θ : Metric.sphere (0 : Euc n) 1, (θ : Euc n) ∂volume.toSphere) := by
    conv_lhs =>
      rw [← hmp.integral_comp' (g := fun θ : Metric.sphere (0 : Euc n) 1 ↦ (θ : Euc n)),
        show (fun θ : Metric.sphere (0 : Euc n) 1 ↦ (negSphere θ : Euc n)) =
          fun θ : Metric.sphere (0 : Euc n) 1 ↦ -(θ : Euc n) from
          funext fun θ ↦ by simp [negSphere, negIso, Subtype.map], integral_neg]
  have h2 : (2 : ℝ) • ∫ θ : Metric.sphere (0 : Euc n) 1, (θ : Euc n) ∂volume.toSphere = 0 := by
    rw [two_smul]; conv_lhs => arg 2; rw [hneg]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma norm_sphereNormalVec_le {n : ℕ} {Ω : Set (Euc n)} (hΩ : MeasurableSet Ω)
    (x : Euc n) {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖sphereNormalVec Ω x lam‖ ≤ lam ^ (n - 1) *
      volume.toSphere.real (Set.univ : Set (Metric.sphere (0 : Euc n) 1)) := by
  rw [sphereNormalVec_def, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (pow_nonneg hlam _)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlam _)
  calc ‖∫ θ : Metric.sphere (0 : Euc n) 1,
          Ω.indicator (fun _ ↦ (1 : ℝ)) (x + lam • (θ : Euc n)) • (θ : Euc n) ∂volume.toSphere‖
      ≤ ∫ θ : Metric.sphere (0 : Euc n) 1,
          ‖Ω.indicator (fun _ ↦ (1 : ℝ)) (x + lam • (θ : Euc n)) • (θ : Euc n)‖
          ∂volume.toSphere := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Metric.sphere (0 : Euc n) 1, (1 : ℝ) ∂volume.toSphere := by
        refine integral_mono (integrable_sphere_indicator_smul hΩ x lam).norm
          (integrable_const (1 : ℝ)) fun θ ↦ ?_
        rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_eq_abs]
        by_cases hmem : x + lam • (θ : Euc n) ∈ Ω <;> simp [hmem]
    _ = volume.toSphere.real Set.univ := by simp

private lemma setIntegral_compl_le_annulus {n : ℕ} {f : Euc n → ℝ} {s A : Set (Euc n)} {M : ℝ}
    (hf : Integrable f volume) (hs : MeasurableSet s) (hA : MeasurableSet A) (hAfin : volume A ≠ ⊤)
    (hM : 0 ≤ M) (hbd : ∀ z ∈ s, |f z| ≤ A.indicator (fun _ ↦ M) z) :
    |∫ z in s, f z| ≤ M * volume.real A := by
  have hA_int := (integrableOn_const (C := M) (hs := hAfin)).integrable_indicator hA
  rw [← Real.norm_eq_abs]
  calc ‖∫ z in s, f z‖ ≤ ∫ z in s, ‖f z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z in s, A.indicator (fun _ ↦ M) z :=
        setIntegral_mono_on hf.integrableOn.norm hA_int.integrableOn hs fun z hz ↦ by
          rw [Real.norm_eq_abs]; exact hbd z hz
    _ ≤ ∫ z : Euc n, A.indicator (fun _ ↦ M) z :=
        setIntegral_le_integral hA_int (ae_of_all _ fun z ↦ Set.indicator_nonneg (fun _ _ ↦ hM) z)
    _ = M * volume.real A := by rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_comm]

private lemma exists_tendstoUniformlyOn_of_uniform_cauchy {α β : Type*} [MetricSpace β]
    [CompleteSpace β] {s : Set α} {T : ℝ → α → β}
    (hcauchy : ∀ δ > 0, ∃ η > 0, ∀ ε₁ ∈ Set.Ioo (0 : ℝ) η, ∀ ε₂ ∈ Set.Ioo (0 : ℝ) η,
      ∀ x ∈ s, dist (T ε₁ x) (T ε₂ x) ≤ δ) :
    ∃ g : α → β, TendstoUniformlyOn T g (𝓝[>] (0 : ℝ)) s := by
  classical
  have hlim_pt : ∀ x ∈ s, ∃ l, Tendsto (fun ε ↦ T ε x) (𝓝[>] (0 : ℝ)) (𝓝 l) := by
    intro x hx
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
    have hcf : Cauchy (Filter.map (fun ε ↦ T ε x) (𝓝[>] (0 : ℝ))) := by
      rw [Metric.cauchy_iff]
      refine ⟨Filter.map_neBot, fun δ hδ ↦ ?_⟩
      obtain ⟨η, hη, hdist⟩ := hcauchy (δ / 2) (by linarith)
      refine ⟨(fun ε ↦ T ε x) '' Set.Ioo (0 : ℝ) η,
        Filter.image_mem_map (Ioo_mem_nhdsGT hη), ?_⟩
      rintro _ ⟨ε₁, hε₁, rfl⟩ _ ⟨ε₂, hε₂, rfl⟩
      exact lt_of_le_of_lt (hdist ε₁ hε₁ ε₂ hε₂ x hx) (by linarith)
    exact CompleteSpace.complete hcf
  by_cases hs : s.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hs
    let g : α → β := fun x ↦ if hx : x ∈ s then (hlim_pt x hx).choose else (hlim_pt x₀ hx₀).choose
    refine ⟨g, Metric.tendstoUniformlyOn_iff.mpr fun δ hδ ↦ ?_⟩
    obtain ⟨η, hη, hdist⟩ := hcauchy (δ / 2) (by linarith)
    filter_upwards [Ioo_mem_nhdsGT hη] with ε₁ hε₁ x hx
    have hgx : Tendsto (fun ε₂ ↦ T ε₂ x) (𝓝[>] (0 : ℝ)) (𝓝 (g x)) := by
      simpa only [g, hx, ↓reduceDIte] using (hlim_pt x hx).choose_spec
    have hle : dist (T ε₁ x) (g x) ≤ δ / 2 :=
      le_of_tendsto ((continuous_const.dist continuous_id).continuousAt.tendsto.comp hgx)
        (by filter_upwards [Ioo_mem_nhdsGT hη] with ε₂ hε₂; exact hdist ε₁ hε₁ ε₂ hε₂ x hx)
    rw [dist_comm]; linarith
  · refine ⟨T 0, Metric.tendstoUniformlyOn_iff.mpr fun _ _ ↦
      Eventually.of_forall fun _ x hx ↦ absurd ⟨x, hx⟩ hs⟩

end Helpers

/-! ### 2. Jump-mollifier polar representation and uniform convergence -/

section JumpMollifier

private lemma jumpStepApprox_deriv_eq_zero {r : ℝ} {Tau : ℝ → ℝ} {g_eps : ℝ → ℝ → ℝ}
    (hstep : IsJumpStepApprox r Tau g_eps) {ε : ℝ} (hε : 0 < ε) {t : ℝ}
    (ht : ε * r / 2 ≤ |t - r|) : deriv (g_eps ε) t = 0 := by
  rw [isJumpStepApprox_def] at hstep
  obtain ⟨_, _, _, hTau_supp, _, hg⟩ := hstep
  rw [(hg ε hε).2.2 t]
  have habs : r / 2 ≤ |(t - r) / ε| := by rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]; linarith
  rw [hTau_supp _ habs, mul_zero]

private lemma jumpStepApprox_deriv_nonpos {r : ℝ} {Tau : ℝ → ℝ} {g_eps : ℝ → ℝ → ℝ}
    (hstep : IsJumpStepApprox r Tau g_eps) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    deriv (g_eps ε) t ≤ 0 := by
  rw [isJumpStepApprox_def] at hstep
  obtain ⟨_, _, hTau_le, _, _, hg⟩ := hstep
  rw [(hg ε hε).2.2 t]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hε.le) (hTau_le _)

private lemma jumpStepApprox_integral_Ioi_deriv {r : ℝ} {Tau : ℝ → ℝ} {g_eps : ℝ → ℝ → ℝ}
    (hstep : IsJumpStepApprox r Tau g_eps) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IntegrableOn (deriv (g_eps ε)) (Set.Ioi 0) volume ∧
      ∫ lam in Set.Ioi (0 : ℝ), deriv (g_eps ε) lam = -1 := by
  have hstep' := isJumpStepApprox_def r Tau g_eps ▸ hstep
  obtain ⟨hr, _, _, _, hTau_int, hg⟩ := hstep'
  obtain ⟨hgd, _, hgderiv⟩ := hg ε hε
  have hsupp_sub : Function.support (deriv (g_eps ε)) ⊆ Set.Icc (r / 2) (3 * r / 2) := by
    intro t ht
    by_contra hnot
    apply ht
    refine jumpStepApprox_deriv_eq_zero hstep hε ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · rw [abs_of_neg (by linarith)]; nlinarith
    · rw [abs_of_pos (by linarith)]; nlinarith
  have hint_all : Integrable (deriv (g_eps ε)) volume :=
    (hgd.continuous_deriv (by simp)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_sub)
  refine ⟨hint_all.integrableOn, ?_⟩
  have hIoi_eq :
      ∫ lam in Set.Ioi (0 : ℝ), deriv (g_eps ε) lam = ∫ lam : ℝ, deriv (g_eps ε) lam := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
    rw [Set.mem_Ioi, not_lt] at ht
    by_contra hne
    linarith [(hsupp_sub hne).1]
  rw [hIoi_eq]
  have hfun : deriv (g_eps ε) = fun t : ℝ ↦ ε⁻¹ * Tau (ε⁻¹ * (t - r)) := by
    ext t; rw [hgderiv t, div_eq_inv_mul]
  rw [hfun, integral_const_mul, integral_sub_right_eq_self (fun s ↦ Tau (ε⁻¹ * s)) r,
    Measure.integral_comp_mul_left (g := Tau) (a := ε⁻¹), inv_inv, abs_of_pos hε,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul, hTau_int]

private lemma jump_mollifier_integrable_and_polar {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    {Tau : ℝ → ℝ} {g_eps : ℝ → ℝ → ℝ} (hstep : IsJumpStepApprox r Tau g_eps)
    {Ω : Set (Euc n)} (hΩ : MeasurableSet Ω)
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Set.Ioi 0))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (x : Euc n) :
    Integrable (fun y : Euc n ↦
      (signedIndicator Ω y * (ψ ‖x - y‖ * deriv (g_eps ε) ‖x - y‖)) •
        (‖x - y‖⁻¹ • (x - y))) volume ∧
    ∫ y : Euc n, (signedIndicator Ω y * (ψ ‖x - y‖ * deriv (g_eps ε) ‖x - y‖)) •
        (‖x - y‖⁻¹ • (x - y)) =
      ∫ lam in Set.Ioi (0 : ℝ),
        (ψ lam * deriv (g_eps ε) lam) • ((-2 : ℝ) • sphereNormalVec Ω x lam) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Euc n) := inferInstance
  have hdim : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
  have hgd := ((isJumpStepApprox_def r Tau g_eps ▸ hstep).2.2.2.2.2 ε hε).1
  set w : ℝ → ℝ := fun t ↦ ψ t * deriv (g_eps ε) t
  have hw_cont : ContinuousOn w (Set.Ioi 0) :=
    hψ.mul (hgd.continuous_deriv (by simp)).continuousOn
  obtain ⟨Mw, hMw, hw_bdd⟩ := bdd_on_Icc_of_continuousOn (a := r / 2) (b := 3 * r / 2)
    (by linarith) (hw_cont.mono fun t (ht : t ∈ Set.Icc _ _) ↦ lt_of_lt_of_le (half_pos hr) ht.1)
  have hw_int : Integrable (fun z : Euc n ↦ w ‖z‖) volume := by
    refine integrable_radial_of_bdd_support hn (R := 3 * r / 2) (M := Mw) hw_cont
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · by_cases hlt : t ≤ r / 2
      · have h0 := jumpStepApprox_deriv_eq_zero hstep hε
          (by rw [abs_of_nonpos (by linarith)]; nlinarith)
        simp [w, h0, hMw]
      · push Not at hlt; exact hw_bdd t ⟨hlt.le, ht.2.le⟩
    · have h0 := jumpStepApprox_deriv_eq_zero hstep hε
        (by rw [abs_of_nonneg (by linarith)]; nlinarith)
      simp [w, h0]
  have hshift_int := integrable_radial_vec_sub hΩ w hw_int x
  refine ⟨hshift_int, ?_⟩
  have hchg_int : Integrable (fun z : Euc n ↦
      (signedIndicator Ω (x + z) * w ‖-z‖) • (‖-z‖⁻¹ • (-z))) volume := by
    refine (hshift_int.comp_add_left x).congr (ae_of_all _ fun z ↦ ?_)
    dsimp only [Function.comp_apply, w]; simp [sub_add_cancel_left]
  have hchg : ∫ y : Euc n, (signedIndicator Ω y * w ‖x - y‖) • (‖x - y‖⁻¹ • (x - y)) =
      ∫ z : Euc n, (signedIndicator Ω (x + z) * w ‖-z‖) • (‖-z‖⁻¹ • (-z)) := by
    rw [← integral_add_left_eq_self
      (fun y ↦ (signedIndicator Ω y * w ‖x - y‖) • (‖x - y‖⁻¹ • (x - y))) x]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only; simp [sub_add_cancel_left]
  rw [hchg, TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hchg_int, hdim]
  refine setIntegral_congr_fun measurableSet_Ioi fun lam (hlam : 0 < lam) ↦ ?_
  have hinner :
      (fun θ : Metric.sphere (0 : Euc n) 1 ↦
        (signedIndicator Ω (x + lam • (θ : Euc n)) * w ‖-(lam • (θ : Euc n))‖) •
          (‖-(lam • (θ : Euc n))‖⁻¹ • (-(lam • (θ : Euc n))))) =
      fun θ : Metric.sphere (0 : Euc n) 1 ↦
        (-w lam) • (signedIndicator Ω (x + lam • (θ : Euc n)) • (θ : Euc n)) := by
    funext θ
    have hnorm : ‖-(lam • (θ : Euc n))‖ = lam := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hlam, norm_eq_of_mem_sphere θ, mul_one]
    rw [hnorm, smul_neg, smul_neg, smul_smul, smul_smul, smul_smul, ← neg_smul]
    congr 1
    field_simp [hlam.ne']
  rw [hinner, integral_smul]
  have hsplit :
      (fun θ : Metric.sphere (0 : Euc n) 1 ↦
        signedIndicator Ω (x + lam • (θ : Euc n)) • (θ : Euc n)) =
      fun θ : Metric.sphere (0 : Euc n) 1 ↦
        (θ : Euc n) - (2 : ℝ) •
          (Ω.indicator (fun _ ↦ (1 : ℝ)) (x + lam • (θ : Euc n)) • (θ : Euc n)) := by
    funext θ
    rw [signedIndicator_eq_one_sub_two_indicator, sub_smul, one_smul, smul_smul]
  have hint_id : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 ↦ (θ : Euc n)) volume.toSphere :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_ind : Integrable (fun θ : Metric.sphere (0 : Euc n) 1 ↦
      (2 : ℝ) • (Ω.indicator (fun _ ↦ (1 : ℝ)) (x + lam • (θ : Euc n)) • (θ : Euc n)))
      volume.toSphere :=
    (integrable_sphere_indicator_smul hΩ x lam).smul (2 : ℝ)
  rw [hsplit, integral_sub hint_id hint_ind, integral_sphere_self_eq_zero,
    zero_sub, integral_smul, sphereNormalVec_def]
  rw [smul_neg, smul_neg, smul_smul, smul_smul, smul_smul, smul_smul, ← neg_smul]
  congr 1; dsimp only [w]; ring

private lemma tendstoUniformlyOn_jump_mollifier_vec {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    {Tau : ℝ → ℝ} {g_eps : ℝ → ℝ → ℝ} (hstep : IsJumpStepApprox r Tau g_eps)
    {Ω : Set (Euc n)} (hΩ : HasUniformC1GraphBoundary Ω r)
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Set.Ioi 0)) :
    TendstoUniformlyOn
      (fun ε x ↦ ∫ y : Euc n, (signedIndicator Ω y * (ψ ‖x - y‖ * deriv (g_eps ε) ‖x - y‖)) •
        (‖x - y‖⁻¹ • (x - y)))
      (fun x ↦ (2 * ψ r) • sphereNormalVec Ω x r)
      (𝓝[>] (0 : ℝ)) (frontier Ω) := by
  have hΩ_meas : MeasurableSet Ω := ((hasUniformC1GraphBoundary_def Ω r).mp hΩ).1.measurableSet
  obtain ⟨δ, Clip, hδ, hClip, hlip⟩ := exists_lipschitz_sphereNormalVec_of_uniformC1Graph hn hr hΩ
  set Bvec : ℝ := (r + δ / 2) ^ (n - 1) *
    volume.toSphere.real (Set.univ : Set (Metric.sphere (0 : Euc n) 1))
  have hBvec_nn : 0 ≤ Bvec := mul_nonneg (pow_nonneg (by linarith) _) ENNReal.toReal_nonneg
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  set M_psi : ℝ := 2 * Bvec + 1
  obtain ⟨ρ, hρ, hψ_cont⟩ :=
    Metric.continuousAt_iff.mp (hψ.continuousAt (Ioi_mem_nhds hr)) (η / (4 * M_psi)) (by positivity)
  set D_lip : ℝ := 4 * (2 * (|ψ r| + 1) * (Clip + 1) * r)
  set ε₀ : ℝ := min 1 (min (δ / r) (min (ρ / r) (η / D_lip)))
  have hε₀ : 0 < ε₀ := lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity)
    (div_pos hη (by positivity))))
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε x hx
  have hε_pos : 0 < ε := hε.1
  have hε1 : ε ≤ 1 := (lt_of_lt_of_le hε.2 (min_le_left _ _)).le
  have hε_δ : ε * r / 2 ≤ δ / 2 := by
    have h1 : ε < δ / r := lt_of_lt_of_le hε.2 (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith [(lt_div_iff₀ hr).mp h1]
  have hε_ρ : ε * r / 2 < ρ := by
    have h1 : ε < ρ / r := lt_of_lt_of_le hε.2
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    linarith [(lt_div_iff₀ hr).mp h1]
  have hε_lip : 2 * |ψ r| * (Clip * (ε * r / 2)) ≤ η / 4 := by
    have hD : 0 < D_lip := by positivity
    have h2 := (lt_div_iff₀ hD).mp (lt_of_lt_of_le hε.2
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
    have h3 : 2 * |ψ r| * (Clip * (ε * r / 2)) ≤ 2 * (|ψ r| + 1) * ((Clip + 1) * (ε * r)) := by
      have : ε * r / 2 ≤ ε * r := by nlinarith
      gcongr <;> linarith
    dsimp only [D_lip] at h2; linarith
  rw [dist_comm, dist_eq_norm,
    (jump_mollifier_integrable_and_polar hn hr hstep hΩ_meas hψ hε_pos hε1 x).2]
  obtain ⟨hderiv_int, hderiv_eq⟩ := jumpStepApprox_integral_Ioi_deriv hstep hε_pos hε1
  have hlim_eq : (2 * ψ r) • sphereNormalVec Ω x r =
      ∫ lam in Set.Ioi (0 : ℝ),
        deriv (g_eps ε) lam • ((ψ r) • ((-2 : ℝ) • sphereNormalVec Ω x r)) := by
    rw [integral_smul_const, hderiv_eq]; simp only [smul_smul]; congr 1; ring
  have hF1_int : IntegrableOn (fun lam : ℝ ↦
      (ψ lam * deriv (g_eps ε) lam) • ((-2 : ℝ) • sphereNormalVec Ω x lam)) (Set.Ioi 0) volume := by
    have hgd := ((isJumpStepApprox_def r Tau g_eps ▸ hstep).2.2.2.2.2 ε hε_pos).1
    have hvec_cont : ContinuousOn (fun lam : ℝ ↦ sphereNormalVec Ω x lam)
        (Set.Icc (r / 2) (r + δ / 2)) :=
      Metric.continuousOn_iff.mpr fun t ht γ hγ ↦
        ⟨γ / (Clip + 1), by positivity, fun s hs hdist ↦ by
          rw [dist_eq_norm]; rw [Real.dist_eq] at hdist
          calc ‖sphereNormalVec Ω x s - sphereNormalVec Ω x t‖
              ≤ Clip * |s - t| := hlip x hx t ht s hs
            _ ≤ (Clip + 1) * |s - t| := by gcongr; linarith
            _ < (Clip + 1) * (γ / (Clip + 1)) := by gcongr
            _ = γ := by field_simp [(by linarith : (0 : ℝ) < Clip + 1).ne']⟩
    have hcont_Icc : ContinuousOn (fun lam : ℝ ↦
        (ψ lam * deriv (g_eps ε) lam) • ((-2 : ℝ) • sphereNormalVec Ω x lam))
        (Set.Icc (r / 2) (r + δ / 2)) :=
      ((hψ.mono fun t (ht : t ∈ Set.Icc _ _) ↦ lt_of_lt_of_le (half_pos hr) ht.1).mul
        (hgd.continuous_deriv (by simp)).continuousOn).smul
        ((continuous_const_smul (-2 : ℝ)).continuousOn.comp hvec_cont (Set.mapsTo_univ _ _))
    refine ((hcont_Icc.integrableOn_Icc.integrable_indicator measurableSet_Icc).congr
      (ae_of_all _ fun lam ↦ ?_)).integrableOn
    by_cases hmem : lam ∈ Set.Icc (r / 2) (r + δ / 2)
    · simp [hmem]
    · simp only [Set.indicator_of_notMem hmem]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
      have h0 : deriv (g_eps ε) lam = 0 := jumpStepApprox_deriv_eq_zero hstep hε_pos (by
        rcases hmem with hlt | hgt
        · rw [abs_of_neg (by linarith)]; nlinarith
        · rw [abs_of_pos (by linarith)]; linarith)
      simp [h0]
  have hF2_int : IntegrableOn (fun lam : ℝ ↦
      deriv (g_eps ε) lam • ((ψ r) • ((-2 : ℝ) • sphereNormalVec Ω x r))) (Set.Ioi 0) volume :=
    hderiv_int.smul_const _
  rw [hlim_eq, ← integral_sub hF1_int hF2_int]
  have hrew : (fun lam : ℝ ↦
      (ψ lam * deriv (g_eps ε) lam) • ((-2 : ℝ) • sphereNormalVec Ω x lam) -
        deriv (g_eps ε) lam • ((ψ r) • ((-2 : ℝ) • sphereNormalVec Ω x r))) =
      fun lam ↦ deriv (g_eps ε) lam •
        (ψ lam • ((-2 : ℝ) • sphereNormalVec Ω x lam) -
          ψ r • ((-2 : ℝ) • sphereNormalVec Ω x r)) := by
    ext lam; rw [smul_sub, mul_comm, mul_smul]
  have hsub_int : IntegrableOn (fun lam : ℝ ↦ deriv (g_eps ε) lam •
      (ψ lam • ((-2 : ℝ) • sphereNormalVec Ω x lam) -
        ψ r • ((-2 : ℝ) • sphereNormalVec Ω x r))) (Set.Ioi 0) volume := by
    rw [← hrew]; exact hF1_int.sub hF2_int
  rw [hrew]
  calc ‖∫ lam in Set.Ioi (0 : ℝ), deriv (g_eps ε) lam •
          (ψ lam • ((-2 : ℝ) • sphereNormalVec Ω x lam) -
            ψ r • ((-2 : ℝ) • sphereNormalVec Ω x r))‖
      ≤ ∫ lam in Set.Ioi (0 : ℝ), ‖deriv (g_eps ε) lam •
          (ψ lam • ((-2 : ℝ) • sphereNormalVec Ω x lam) -
            ψ r • ((-2 : ℝ) • sphereNormalVec Ω x r))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ lam in Set.Ioi (0 : ℝ), (η / 2) * (-deriv (g_eps ε) lam) := by
        refine setIntegral_mono_on hsub_int.norm
          (hderiv_int.neg.const_mul (η / 2)) measurableSet_Ioi fun lam _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonpos (jumpStepApprox_deriv_nonpos hstep hε_pos lam), mul_comm]
        by_cases hsupp : |lam - r| < ε * r / 2
        · refine mul_le_mul_of_nonneg_right ?_
            (neg_nonneg.mpr (jumpStepApprox_deriv_nonpos hstep hε_pos lam))
          have hlam_Icc : lam ∈ Set.Icc (r / 2) (r + δ / 2) := by
            have := abs_lt.mp hsupp; exact ⟨by nlinarith, by linarith⟩
          have hr_Icc : r ∈ Set.Icc (r / 2) (r + δ / 2) := ⟨by linarith, by linarith⟩
          rw [show ψ lam • ((-2 : ℝ) • sphereNormalVec Ω x lam) -
                ψ r • ((-2 : ℝ) • sphereNormalVec Ω x r) =
              (-2 : ℝ) • ((ψ lam - ψ r) • sphereNormalVec Ω x lam +
                ψ r • (sphereNormalVec Ω x lam - sphereNormalVec Ω x r)) by
              simp only [sub_smul, smul_sub, smul_add, smul_smul]; module,
            norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos two_pos]
          have h1 : ‖(ψ lam - ψ r) • sphereNormalVec Ω x lam‖ ≤ η / 8 := by
            rw [norm_smul, Real.norm_eq_abs]
            have hpsi_lt : |ψ lam - ψ r| < η / (4 * M_psi) := by
              simpa [Real.dist_eq] using hψ_cont (by rw [Real.dist_eq]; exact hsupp.trans hε_ρ)
            have hvec_le : ‖sphereNormalVec Ω x lam‖ ≤ Bvec :=
              (norm_sphereNormalVec_le hΩ_meas x (by linarith [hlam_Icc.1])).trans
                (mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (by linarith [hlam_Icc.1]) hlam_Icc.2 _) ENNReal.toReal_nonneg)
            calc |ψ lam - ψ r| * ‖sphereNormalVec Ω x lam‖
                ≤ (η / (4 * M_psi)) * Bvec :=
                  mul_le_mul hpsi_lt.le hvec_le (norm_nonneg _) (by positivity)
              _ ≤ η / 8 := by
                  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
                  dsimp only [M_psi]; nlinarith
          have h2 : ‖ψ r • (sphereNormalVec Ω x lam - sphereNormalVec Ω x r)‖ ≤ η / 8 := by
            rw [norm_smul, Real.norm_eq_abs]
            calc |ψ r| * ‖sphereNormalVec Ω x lam - sphereNormalVec Ω x r‖
                ≤ |ψ r| * (Clip * |lam - r|) := by gcongr; exact hlip x hx r hr_Icc lam hlam_Icc
              _ ≤ |ψ r| * (Clip * (ε * r / 2)) := by gcongr
              _ ≤ η / 8 := by linarith
          linarith [norm_add_le ((ψ lam - ψ r) • sphereNormalVec Ω x lam)
            (ψ r • (sphereNormalVec Ω x lam - sphereNormalVec Ω x r))]
        · push Not at hsupp
          rw [jumpStepApprox_deriv_eq_zero hstep hε_pos hsupp]; simp
    _ = (η / 2) * (-(∫ lam in Set.Ioi (0 : ℝ), deriv (g_eps ε) lam)) := by
        rw [integral_const_mul, integral_neg]
    _ = η / 2 := by rw [hderiv_eq]; ring
    _ < η := half_lt_self hη

end JumpMollifier

/-! ### 3. Ball-volume and signed-ball curvature regularity on `frontier Ω` -/

section ConstantKernel

private lemma jumpStepApprox_integrable_and_deriv {n : ℕ} {r : ℝ} {Tau : ℝ → ℝ}
    {g_eps : ℝ → ℝ → ℝ} (hstep : IsJumpStepApprox r Tau g_eps) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 2) :
    ContDiffOn ℝ 1 (g_eps ε) (Set.Ici 0) ∧
      Integrable (fun z : Euc n ↦ g_eps ε ‖z‖) volume ∧
      Integrable (fun z : Euc n ↦ deriv (g_eps ε) ‖z‖) volume := by
  have hstep' := isJumpStepApprox_def r Tau g_eps ▸ hstep
  obtain ⟨hr, _, _, _, _, hg⟩ := hstep'
  obtain ⟨hgd, _, _⟩ := hg ε hε
  refine ⟨(hgd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffOn,
    integrable_radial_continuous_compact (r + ε * r / 2) hgd.continuous
      fun t ht ↦ hstep.eq_zero_of_ge hε hε2 ht,
    integrable_radial_continuous_compact (r + ε * r / 2) (hgd.continuous_deriv (by simp))
      fun t ht ↦ jumpStepApprox_deriv_eq_zero hstep hε
        (by rw [abs_of_nonneg (by nlinarith)]; linarith)⟩

private lemma tendsto_L1_jumpStepApprox {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    {Tau : ℝ → ℝ} {g_eps : ℝ → ℝ → ℝ} (hstep : IsJumpStepApprox r Tau g_eps) :
    Tendsto (fun ε : ℝ ↦ ∫ z : Euc n,
      |g_eps ε ‖z‖ - (Metric.ball (0 : Euc n) r).indicator (fun _ ↦ (1 : ℝ)) z|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
    (tendsto_annulus_volume_real_zero hn hr)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hε2 : ε ≤ 2 := by linarith [hε.2]
  have hg_int := (jumpStepApprox_integrable_and_deriv (n := n) hstep hε.1 hε2).2.1
  have hind_int : Integrable ((Metric.ball (0 : Euc n) r).indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  set A : Set (Euc n) :=
    Metric.ball (0 : Euc n) (r + ε * r / 2) \ Metric.ball (0 : Euc n) (r - ε * r / 2)
  have hle := setIntegral_compl_le_annulus (A := A) (hg_int.sub hind_int).abs MeasurableSet.univ
    (measurableSet_ball.diff measurableSet_ball)
    ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne zero_le_one fun z _ ↦ ?_
  · rw [setIntegral_univ, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _), one_mul] at hle
    exact hle
  · rw [abs_abs]; dsimp only [Pi.sub_apply]
    by_cases hlo : ‖z‖ < r - ε * r / 2
    · rw [hstep.eq_one_of_le hε.1 hε2 hlo.le,
        Set.indicator_of_mem (by rw [Metric.mem_ball, dist_zero_right]; nlinarith [hε.1]),
        sub_self, abs_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
    · push Not at hlo
      by_cases hhi : r + ε * r / 2 ≤ ‖z‖
      · have hnot : z ∉ Metric.ball (0 : Euc n) r := by
          rw [Metric.mem_ball, dist_zero_right, not_lt]; nlinarith [hε.1]
        rw [hstep.eq_zero_of_ge hε.1 hε2 hhi, Set.indicator_of_notMem hnot, sub_self, abs_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
      · push Not at hhi
        rw [Set.indicator_of_mem (s := A) (⟨by rwa [Metric.mem_ball, dist_zero_right],
          by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact hlo⟩ : z ∈ A)]
        have hIcc := hstep.mem_Icc hε.1 hε2 ‖z‖
        by_cases hmem : z ∈ Metric.ball (0 : Euc n) r
        · rw [Set.indicator_of_mem hmem, abs_le]; constructor <;> linarith [hIcc.1, hIcc.2]
        · rw [Set.indicator_of_notMem hmem, sub_zero, abs_of_nonneg hIcc.1]; exact hIcc.2

/-- Uniform $C^1(\partial\Omega)$ convergence and regularity for the signed ball curvature: the
smooth step approximations converge uniformly in $C^1(\partial\Omega)$ to `signedBallCurvature r Ω`,
whose tangential gradient field on `frontier Ω` is
`x ↦ projTan (outwardNormal Ω x) ((2 : ℝ) • sphereNormalVec Ω x r)`. -/
theorem lemma_4_2_signedBallCurvature_c1_convergence {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    {Tau : ℝ → ℝ} {g_eps : ℝ → ℝ → ℝ} (hstep : IsJumpStepApprox r Tau g_eps)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : HasUniformC1GraphBoundary Ω r) :
    TendstoC1OnFrontier Ω (fun ε ↦ nonlocalCurvature (fun z ↦ g_eps ε ‖z‖) Ω)
      (signedBallCurvature r Ω) ∧
    IsC1OnFrontier Ω (signedBallCurvature r Ω)
      (fun x ↦ projTan (outwardNormal Ω x) ((2 : ℝ) • sphereNormalVec Ω x r)) := by
  have hΩ_c1 : IsC1BoundedOpen n Ω := hΩ.isC1BoundedOpen hr
  have hΩ_meas : MeasurableSet Ω := ((hasUniformC1GraphBoundary_def Ω r).mp hΩ).1.measurableSet
  have hcd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContDiff ℝ 1 (nonlocalCurvature (fun z ↦ g_eps ε ‖z‖) Ω) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    obtain ⟨h1, h2, h3⟩ :=
      jumpStepApprox_integrable_and_deriv (n := n) hstep hε.1 (by linarith [hε.2])
    exact contDiff_nonlocalCurvature_smooth hn h1 h2 h3 hΩ_meas
  have hC0 : TendstoUniformlyOn (fun ε ↦ nonlocalCurvature (fun z ↦ g_eps ε ‖z‖) Ω)
      (signedBallCurvature r Ω) (𝓝[>] (0 : ℝ)) (frontier Ω) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      (tendsto_L1_jumpStepApprox hn hr hstep).eventually (gt_mem_nhds hδ)] with ε hε hlt x _
    rw [dist_comm, Real.dist_eq, signedBallCurvature_def, nonlocalCurvature_def,
      nonlocalCurvature_def]
    have hg_int :=
      (jumpStepApprox_integrable_and_deriv (n := n) hstep hε.1 (by linarith [hε.2])).2.1
    have hind_int : Integrable ((Metric.ball (0 : Euc n) r).indicator (fun _ ↦ (1 : ℝ))) volume :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
    rw [← integral_sub (integrable_kernel_mul_signedIndicator hg_int hΩ_meas x)
      (integrable_kernel_mul_signedIndicator hind_int hΩ_meas x)]
    have hrew : ∫ y : Euc n, (g_eps ε ‖x - y‖ * signedIndicator Ω y -
        (Metric.ball (0 : Euc n) r).indicator (fun _ ↦ (1 : ℝ)) (x - y) * signedIndicator Ω y) =
      ∫ z : Euc n, (g_eps ε ‖z‖ - (Metric.ball (0 : Euc n) r).indicator (fun _ ↦ (1 : ℝ)) z) *
        signedIndicator Ω (x - z) := by
      rw [← integral_sub_left_eq_self _ x]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [sub_sub_cancel]; ring)
    rw [hrew, ← Real.norm_eq_abs]
    calc ‖∫ z : Euc n, (g_eps ε ‖z‖ - (Metric.ball (0 : Euc n) r).indicator (fun _ ↦ (1 : ℝ)) z) *
            signedIndicator Ω (x - z)‖
        ≤ ∫ z : Euc n, ‖(g_eps ε ‖z‖ - (Metric.ball (0 : Euc n) r).indicator (fun _ ↦ (1 : ℝ)) z) *
            signedIndicator Ω (x - z)‖ := norm_integral_le_integral_norm _
      _ = ∫ z : Euc n, |g_eps ε ‖z‖ - (Metric.ball (0 : Euc n) r).indicator (fun _ ↦ (1 : ℝ)) z| :=
          integral_congr_ae (ae_of_all _ fun z ↦ by
            dsimp only; rw [norm_mul, norm_signedIndicator, mul_one, Real.norm_eq_abs])
      _ < δ := hlt
  have hgrad_unif : TendstoUniformlyOn
      (fun ε ↦ tangentialGradient Ω (nonlocalCurvature (fun z ↦ g_eps ε ‖z‖) Ω))
      (fun x ↦ projTan (outwardNormal Ω x) ((2 : ℝ) • sphereNormalVec Ω x r))
      (𝓝[>] (0 : ℝ)) (frontier Ω) := by
    have hvec := tendstoUniformlyOn_jump_mollifier_vec hn hr hstep hΩ
      (ψ := fun _ ↦ (1 : ℝ)) continuousOn_const
    rw [Metric.tendstoUniformlyOn_iff] at hvec ⊢
    intro δ hδ
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hvec δ hδ] with ε hε hbd x hx
    obtain ⟨h1, h2, h3⟩ :=
      jumpStepApprox_integrable_and_deriv (n := n) hstep hε.1 (by linarith [hε.2])
    have hg_eq := (hasGradientAt_nonlocalCurvature_smooth hn h1 h2 h3 hΩ_meas x).gradient
    rw [dist_eq_norm, tangentialGradient_def, projTan_sub]
    refine (norm_projTan_le (norm_outwardNormal hΩ_c1 hx) _).trans_lt ?_
    have h := hbd x hx; rw [dist_eq_norm] at h; simpa [hg_eq, one_mul] using h
  exact ⟨tendstoC1OnFrontier_of_uniform_tangentialGradient hΩ_c1 hcd hC0 hgrad_unif,
    isC1OnFrontier_of_uniform_tangentialGradient hΩ_c1 hcd hC0 hgrad_unif⟩

/-- Tangential $C^1(\partial\Omega)$ regularity of the signed ball curvature
`signedBallCurvature r Ω`, with tangential gradient
`x ↦ projTan (outwardNormal Ω x) ((2 : ℝ) • sphereNormalVec Ω x r)`. -/
theorem lemma_4_2_signedBallCurvature_isC1OnFrontier {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : HasUniformC1GraphBoundary Ω r) :
    IsC1OnFrontier Ω (signedBallCurvature r Ω)
      (fun x ↦ projTan (outwardNormal Ω x) ((2 : ℝ) • sphereNormalVec Ω x r)) := by
  obtain ⟨Tau, g_eps, hstep⟩ := exists_jumpStepApprox hr
  exact (lemma_4_2_signedBallCurvature_c1_convergence hn hr hstep hΩ).2

/-- Directional-derivative identification for the signed ball curvature: for any tangent vector
`e ⊥ outwardNormal Ω x`, the inner product of the tangential gradient of `signedBallCurvature r Ω`
with `e` equals `-signedSphereNormalIntegral Ω x e r`. -/
theorem lemma_4_2_signedBallCurvature_inner_tangentialGradient {n : ℕ} {r : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    {x e : EuclideanSpace ℝ (Fin n)} (he : inner ℝ e (outwardNormal Ω x) = 0) :
    inner ℝ (projTan (outwardNormal Ω x) ((2 : ℝ) • sphereNormalVec Ω x r)) e =
      -signedSphereNormalIntegral Ω x e r := by
  rw [inner_projTan_of_orth he, real_inner_smul_left, inner_sphereNormalVec_eq hΩ x e r,
    signedSphereNormalIntegral_eq_neg_two_mul hΩ x e r]
  ring

/-- Uniform $C^1(\partial\Omega)$ convergence and regularity for the ball-volume functional: the
smooth step approximations `x ↦ ∫ y in Ω, g_eps ε ‖x - y‖` converge uniformly in
$C^1(\partial\Omega)$ to `ballVolumeCurvature r Ω`, with tangential gradient
`x ↦ projTan (outwardNormal Ω x) (-sphereNormalVec Ω x r)`. -/
theorem lemma_4_1_ballVolumeCurvature_c1_convergence {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    {Tau : ℝ → ℝ} {g_eps : ℝ → ℝ → ℝ} (hstep : IsJumpStepApprox r Tau g_eps)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : HasUniformC1GraphBoundary Ω r) :
    TendstoC1OnFrontier Ω (fun ε x ↦ ∫ y in Ω, g_eps ε ‖x - y‖) (ballVolumeCurvature r Ω) ∧
    IsC1OnFrontier Ω (ballVolumeCurvature r Ω)
      (fun x ↦ projTan (outwardNormal Ω x) (-sphereNormalVec Ω x r)) := by
  have hΩ_c1 : IsC1BoundedOpen n Ω := hΩ.isC1BoundedOpen hr
  have hΩ_meas : MeasurableSet Ω := ((hasUniformC1GraphBoundary_def Ω r).mp hΩ).1.measurableSet
  have h42 := lemma_4_2_signedBallCurvature_c1_convergence hn hr hstep hΩ
  obtain ⟨g42, hg42, hcd42, hC0_42, htg42⟩ := tendstoC1OnFrontier_def Ω _ _ ▸ h42.1
  have hg42_eq : ∀ x ∈ frontier Ω,
      g42 x = projTan (outwardNormal Ω x) ((2 : ℝ) • sphereNormalVec Ω x r) := fun x hx ↦
    hg42.unique hΩ_c1 h42.2 hx
  have hrel : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (fun x : Euc n ↦ ∫ y in Ω, g_eps ε ‖x - y‖) = fun x ↦ (1 / 2 : ℝ) *
        ((∫ z : Euc n, g_eps ε ‖z‖) - nonlocalCurvature (fun z ↦ g_eps ε ‖z‖) Ω x) := fun ε hε ↦ by
    ext x
    have hg_int :=
      (jumpStepApprox_integrable_and_deriv (n := n) hstep hε.1 (by linarith [hε.2])).2.1
    linarith [nonlocalCurvature_eq_integral_sub_two_mul hg_int hΩ_meas x]
  have hcd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContDiff ℝ 1 (fun x : Euc n ↦ ∫ y in Ω, g_eps ε ‖x - y‖) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hcd42] with ε hε hcdε
    rw [hrel ε hε]; exact contDiff_const.mul (contDiff_const.sub hcdε)
  have hC0 : TendstoUniformlyOn (fun ε x ↦ ∫ y in Ω, g_eps ε ‖x - y‖) (ballVolumeCurvature r Ω)
      (𝓝[>] (0 : ℝ)) (frontier Ω) := by
    have hconst_lim : Tendsto (fun ε : ℝ ↦ ∫ z : Euc n, g_eps ε ‖z‖) (𝓝[>] (0 : ℝ))
        (𝓝 (volume.real (Metric.ball (0 : Euc n) r))) := by
      refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
        (tendsto_L1_jumpStepApprox hn hr hstep).eventually (gt_mem_nhds hδ)] with ε hε hlt
      have hg_int :=
        (jumpStepApprox_integrable_and_deriv (n := n) hstep hε.1 (by linarith [hε.2])).2.1
      have hind_int : Integrable ((Metric.ball (0 : Euc n) r).indicator (fun _ ↦ (1 : ℝ))) volume :=
        (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
      rw [Real.dist_eq, show volume.real (Metric.ball (0 : Euc n) r) =
          ∫ z : Euc n, (Metric.ball (0 : Euc n) r).indicator (fun _ ↦ (1 : ℝ)) z by
        rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one],
        ← integral_sub hg_int hind_int, ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans_lt (by simpa [Real.norm_eq_abs] using hlt)
    rw [Metric.tendstoUniformlyOn_iff] at hC0_42 ⊢
    intro δ hδ
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      (Metric.tendsto_nhds.mp hconst_lim) δ hδ, hC0_42 δ hδ] with ε hε hc_lt h42_lt x hx
    rw [dist_comm, Real.dist_eq, congr_fun (hrel ε hε) x,
      show ballVolumeCurvature r Ω x = (1 / 2 : ℝ) *
        (volume.real (Metric.ball (0 : Euc n) r) - signedBallCurvature r Ω x) by
        linarith [signedBallCurvature_eq_volume_sub_two_mul (r := r) hΩ_meas x]]
    have h1 : |(∫ z : Euc n, g_eps ε ‖z‖) - volume.real (Metric.ball (0 : Euc n) r)| < δ := by
      simpa [Real.dist_eq] using hc_lt
    have h2 : |nonlocalCurvature (fun z ↦ g_eps ε ‖z‖) Ω x - signedBallCurvature r Ω x| < δ := by
      have := h42_lt x hx; rwa [dist_comm, Real.dist_eq] at this
    rw [show (1 / 2 : ℝ) * ((∫ z : Euc n, g_eps ε ‖z‖) -
          nonlocalCurvature (fun z ↦ g_eps ε ‖z‖) Ω x) -
        (1 / 2 : ℝ) * (volume.real (Metric.ball (0 : Euc n) r) - signedBallCurvature r Ω x) =
        (1 / 2 : ℝ) * (((∫ z : Euc n, g_eps ε ‖z‖) - volume.real (Metric.ball (0 : Euc n) r)) -
          (nonlocalCurvature (fun z ↦ g_eps ε ‖z‖) Ω x - signedBallCurvature r Ω x)) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)).trans_lt (by linarith)
  have htg : TendstoUniformlyOn
      (fun ε ↦ tangentialGradient Ω (fun x : Euc n ↦ ∫ y in Ω, g_eps ε ‖x - y‖))
      (fun x ↦ projTan (outwardNormal Ω x) (-sphereNormalVec Ω x r))
      (𝓝[>] (0 : ℝ)) (frontier Ω) := by
    rw [Metric.tendstoUniformlyOn_iff] at htg42 ⊢
    intro δ hδ
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hcd42, htg42 (2 * δ) (by linarith)]
      with ε hε hcdε h42_lt x hx
    have hgrad_rel : gradient (fun x : Euc n ↦ ∫ y in Ω, g_eps ε ‖x - y‖) x =
        (-(1 / 2 : ℝ)) • gradient (nonlocalCurvature (fun z ↦ g_eps ε ‖z‖) Ω) x := by
      have h1 := ((hasFDerivAt_const (𝕜 := ℝ) (∫ z : Euc n, g_eps ε ‖z‖) x).fun_sub
        (hasGradientAt_iff_hasFDerivAt.mp
          (hcdε.differentiable one_ne_zero x).hasGradientAt)).const_mul (1 / 2 : ℝ)
      have heq : (1 / 2 : ℝ) • ((0 : Euc n →L[ℝ] ℝ) - InnerProductSpace.toDual ℝ (Euc n)
            (gradient (nonlocalCurvature (fun z ↦ g_eps ε ‖z‖) Ω) x)) =
          InnerProductSpace.toDual ℝ (Euc n)
            ((-(1 / 2 : ℝ)) • gradient (nonlocalCurvature (fun z ↦ g_eps ε ‖z‖) Ω) x) := by
        ext v; simp
      rw [hrel ε hε]; exact (hasGradientAt_iff_hasFDerivAt.mpr (heq ▸ h1)).gradient
    have htg_eq : tangentialGradient Ω (fun y : Euc n ↦ ∫ z in Ω, g_eps ε ‖y - z‖) x =
        (-(1 / 2 : ℝ)) • tangentialGradient Ω (nonlocalCurvature (fun z ↦ g_eps ε ‖z‖) Ω) x := by
      rw [tangentialGradient_def, tangentialGradient_def, hgrad_rel, projTan_smul]
    have hlim_eq :
        projTan (outwardNormal Ω x) (-sphereNormalVec Ω x r) = (-(1 / 2 : ℝ)) • g42 x := by
      rw [hg42_eq x hx, ← projTan_smul, smul_smul]; congr 1; norm_num
    rw [htg_eq, hlim_eq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hdist := h42_lt x hx; rw [dist_eq_norm] at hdist; linarith
  exact ⟨tendstoC1OnFrontier_of_uniform_tangentialGradient hΩ_c1 hcd hC0 htg,
    isC1OnFrontier_of_uniform_tangentialGradient hΩ_c1 hcd hC0 htg⟩

/-- Tangential $C^1(\partial\Omega)$ regularity of `ballVolumeCurvature r Ω`, with tangential
gradient `x ↦ projTan (outwardNormal Ω x) (-sphereNormalVec Ω x r)`. -/
theorem lemma_4_1_ballVolumeCurvature_isC1OnFrontier {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : HasUniformC1GraphBoundary Ω r) :
    IsC1OnFrontier Ω (ballVolumeCurvature r Ω)
      (fun x ↦ projTan (outwardNormal Ω x) (-sphereNormalVec Ω x r)) := by
  obtain ⟨Tau, g_eps, hstep⟩ := exists_jumpStepApprox hr
  exact (lemma_4_1_ballVolumeCurvature_c1_convergence hn hr hstep hΩ).2

end ConstantKernel

/-! ### 4. Compactly supported jump-kernel $C^1(\partial\Omega)$ convergence -/

section JumpKernel

private lemma deriv_jumpProd_of_pos {n : ℕ} {r α : ℝ} {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ}
    {Tau : ℝ → ℝ} {g_eps : ℝ → ℝ → ℝ}
    (hφ_approx : IsJumpSmoothProfileApprox n r α φ φ_eps)
    (hstep : IsJumpStepApprox r Tau g_eps) {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    deriv (fun s ↦ φ_eps ε s * g_eps ε s) t =
      deriv (φ_eps ε) t * g_eps ε t + φ_eps ε t * deriv (g_eps ε) t := by
  have happrox' := isJumpSmoothProfileApprox_def n r α φ φ_eps ▸ hφ_approx
  have hstep' := isJumpStepApprox_def r Tau g_eps ▸ hstep
  have hd1 : DifferentiableAt ℝ (φ_eps ε) t :=
    (((happrox'.2.2.1 ε hε).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).differentiableOn
      one_ne_zero t ht.le).differentiableAt (Ici_mem_nhds ht)
  have hd2 : DifferentiableAt ℝ (g_eps ε) t :=
    ((hstep'.2.2.2.2.2 ε hε).1.differentiable (by simp)).differentiableAt
  exact deriv_fun_mul hd1 hd2

private lemma jump_mollifier_mul_eq_phi {n : ℕ} {r α : ℝ} {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ}
    {Tau : ℝ → ℝ} {g_eps : ℝ → ℝ → ℝ}
    (hφ_approx : IsJumpSmoothProfileApprox n r α φ φ_eps)
    (hstep : IsJumpStepApprox r Tau g_eps) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hε_r2 : ε < r / 2)
    (t : ℝ) : φ_eps ε t * deriv (g_eps ε) t = φ t * deriv (g_eps ε) t := by
  have happrox' := isJumpSmoothProfileApprox_def n r α φ φ_eps ▸ hφ_approx
  by_cases hlt : |t - r| < ε * r / 2
  · rw [happrox'.2.2.2.2.2.2.2 ε hε t (by have := abs_lt.mp hlt; nlinarith)]
  · push Not at hlt; rw [jumpStepApprox_deriv_eq_zero hstep hε hlt, mul_zero, mul_zero]

private lemma jumpProd_smooth_and_integrable {n : ℕ} (hn : 1 ≤ n) {r α : ℝ}
    {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ} {Tau : ℝ → ℝ} {g_eps : ℝ → ℝ → ℝ}
    (hφ_approx : IsJumpSmoothProfileApprox n r α φ φ_eps)
    (hstep : IsJumpStepApprox r Tau g_eps) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    ContDiffOn ℝ 1 (fun t ↦ φ_eps ε t * g_eps ε t) (Set.Ici 0) ∧
      Integrable (fun z : Euc n ↦ φ_eps ε ‖z‖ * g_eps ε ‖z‖) volume ∧
      Integrable (fun z : Euc n ↦ deriv (fun t ↦ φ_eps ε t * g_eps ε t) ‖z‖) volume ∧
      Integrable (fun z : Euc n ↦ deriv (φ_eps ε) ‖z‖ * g_eps ε ‖z‖) volume ∧
      Integrable (fun z : Euc n ↦ φ_eps ε ‖z‖ * deriv (g_eps ε) ‖z‖) volume := by
  have happrox' := isJumpSmoothProfileApprox_def n r α φ φ_eps ▸ hφ_approx
  obtain ⟨hr, _, hφe_cd, _, _, _, _, _⟩ := happrox'
  have hgd := ((isJumpStepApprox_def r Tau g_eps ▸ hstep).2.2.2.2.2 ε hε).1
  have hφe_cd1 : ContDiffOn ℝ 1 (φ_eps ε) (Set.Ici 0) :=
    (hφe_cd ε hε).of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  have hgd1 : ContDiffOn ℝ 1 (g_eps ε) (Set.Ici 0) :=
    (hgd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffOn
  set R : ℝ := r + ε * r / 2
  have hR : 0 < R := by positivity
  have hφe_dw_cont : ContinuousOn (derivWithin (φ_eps ε) (Set.Ici 0)) (Set.Ici 0) :=
    hφe_cd1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  have hg_zero : ∀ t ≥ R, g_eps ε t = 0 := fun t ht ↦ hstep.eq_zero_of_ge hε hε2 ht
  have hg'_zero : ∀ t ≥ R, deriv (g_eps ε) t = 0 := fun t ht ↦ by
    dsimp only [R] at ht
    exact jumpStepApprox_deriv_eq_zero hstep hε (by rw [abs_of_nonneg (by nlinarith)]; linarith)
  have hprod_int : Integrable (fun z : Euc n ↦ φ_eps ε ‖z‖ * g_eps ε ‖z‖) volume := by
    obtain ⟨M, _, hbd⟩ := bdd_on_Icc_of_continuousOn hR.le
      ((hφe_cd1.continuousOn.mul hgd.continuous.continuousOn).mono Set.Icc_subset_Ici_self)
    exact integrable_radial_of_bdd_support hn (R := R) (M := M)
      ((hφe_cd1.continuousOn.mul hgd.continuous.continuousOn).mono Set.Ioi_subset_Ici_self)
      (fun t ht ↦ hbd t ⟨ht.1.le, ht.2.le⟩) (fun t ht ↦ by simp [hg_zero t ht])
  have hterm1_int : Integrable (fun z : Euc n ↦ deriv (φ_eps ε) ‖z‖ * g_eps ε ‖z‖) volume := by
    obtain ⟨M, _, hbd⟩ := bdd_on_Icc_of_continuousOn hR.le
      ((hφe_dw_cont.mul hgd.continuous.continuousOn).mono Set.Icc_subset_Ici_self)
    have hcont_ioi : ContinuousOn (fun t ↦ deriv (φ_eps ε) t * g_eps ε t) (Set.Ioi 0) :=
      ((hφe_dw_cont.mono Set.Ioi_subset_Ici_self).congr fun t ht ↦
        deriv_eq_derivWithin_Ici_of_pos ht).mul hgd.continuous.continuousOn
    exact integrable_radial_of_bdd_support hn (R := R) (M := M) hcont_ioi
      (fun t ht ↦ by rw [deriv_eq_derivWithin_Ici_of_pos ht.1]; exact hbd t ⟨ht.1.le, ht.2.le⟩)
      (fun t ht ↦ by simp [hg_zero t ht])
  have hterm2_int : Integrable (fun z : Euc n ↦ φ_eps ε ‖z‖ * deriv (g_eps ε) ‖z‖) volume := by
    obtain ⟨M, _, hbd⟩ := bdd_on_Icc_of_continuousOn hR.le
      ((hφe_cd1.continuousOn.mul (hgd.continuous_deriv (by simp)).continuousOn).mono
        Set.Icc_subset_Ici_self)
    exact integrable_radial_of_bdd_support hn (R := R) (M := M)
      ((hφe_cd1.continuousOn.mul (hgd.continuous_deriv (by simp)).continuousOn).mono
        Set.Ioi_subset_Ici_self)
      (fun t ht ↦ hbd t ⟨ht.1.le, ht.2.le⟩) (fun t ht ↦ by simp [hg'_zero t ht])
  have hprod_deriv_int :
      Integrable (fun z : Euc n ↦ deriv (fun t ↦ φ_eps ε t * g_eps ε t) ‖z‖) volume := by
    refine (hterm1_int.add hterm2_int).congr ?_
    filter_upwards [ae_ne_zero hn] with z hz
    exact (deriv_jumpProd_of_pos hφ_approx hstep hε (norm_pos_iff.mpr hz)).symm
  exact ⟨hφe_cd1.mul hgd1, hprod_int, hprod_deriv_int, hterm1_int, hterm2_int⟩

/-- Directional derivative split for the smooth approximation
`Λ_ε(t) = φ_eps ε t * g_eps ε t` of a compactly supported jump kernel (`0 < ε ≤ 2`), separating
the bulk radial derivative term from the jump-mollifier term. -/
theorem lemma_4_3_inner_gradient_eq_add {n : ℕ} (hn : 1 ≤ n) {r α : ℝ}
    {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ} {Tau : ℝ → ℝ} {g_eps : ℝ → ℝ → ℝ}
    (hφ_approx : IsJumpSmoothProfileApprox n r α φ φ_eps)
    (hstep : IsJumpStepApprox r Tau g_eps)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) (x e : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (gradient (nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖ * g_eps ε ‖z‖) Ω) x) e =
      (∫ y, signedIndicator Ω y * (deriv (φ_eps ε) ‖x - y‖ * g_eps ε ‖x - y‖) *
        (inner ℝ (x - y) e / ‖x - y‖)) +
      (∫ y, signedIndicator Ω y * (φ_eps ε ‖x - y‖ * deriv (g_eps ε) ‖x - y‖) *
        (inner ℝ (x - y) e / ‖x - y‖)) := by
  obtain ⟨hprod_cd, hprod_int, hprod_deriv_int, hterm1_int, hterm2_int⟩ :=
    jumpProd_smooth_and_integrable hn hφ_approx hstep hε hε2
  rw [inner_gradient_nonlocalCurvature_smooth hn hprod_cd hprod_int hprod_deriv_int hΩ x e,
    ← integral_add
      (integrable_radial_dir_sub hΩ (fun t ↦ deriv (φ_eps ε) t * g_eps ε t) hterm1_int x e)
      (integrable_radial_dir_sub hΩ (fun t ↦ φ_eps ε t * deriv (g_eps ε) t) hterm2_int x e)]
  refine integral_congr_ae ?_
  filter_upwards [ae_sub_ne_zero hn x] with y hy
  rw [deriv_jumpProd_of_pos hφ_approx hstep hε (norm_pos_iff.mpr hy)]; ring

/-- Jump-mollifier boundary limit: at every `x ∈ frontier Ω` and for every direction `e`, the
jump-mollifier integral converges to `-φ r * signedSphereNormalIntegral Ω x e r` as `ε → 0⁺`. -/
theorem lemma_4_3_jump_mollifier_tendsto {n : ℕ} (hn : 1 ≤ n) {r α : ℝ}
    {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ} {Tau : ℝ → ℝ} {g_eps : ℝ → ℝ → ℝ}
    (hφ : IsCompactJumpDecreasingKernel n r α φ)
    (hφ_approx : IsJumpSmoothProfileApprox n r α φ φ_eps)
    (hstep : IsJumpStepApprox r Tau g_eps)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : HasUniformC1GraphBoundary Ω r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω)
    (e : EuclideanSpace ℝ (Fin n)) :
    Tendsto
      (fun ε ↦ ∫ y, signedIndicator Ω y * (φ_eps ε ‖x - y‖ * deriv (g_eps ε) ‖x - y‖) *
        (inner ℝ (x - y) e / ‖x - y‖))
      (𝓝[>] (0 : ℝ))
      (𝓝 (-φ r * signedSphereNormalIntegral Ω x e r)) := by
  have hφ' := isCompactJumpDecreasingKernel_def n r α φ ▸ hφ
  have hr : 0 < r := hφ'.1
  have hφ_cont : ContinuousOn φ (Set.Ioi 0) := hφ'.2.2.1.continuousOn
  have hΩ_meas : MeasurableSet Ω := ((hasUniformC1GraphBoundary_def Ω r).mp hΩ).1.measurableSet
  have hinner_lim : Tendsto (fun ε ↦ inner ℝ
      (∫ y : Euc n, (signedIndicator Ω y * (φ ‖x - y‖ * deriv (g_eps ε) ‖x - y‖)) •
        (‖x - y‖⁻¹ • (x - y))) e)
      (𝓝[>] (0 : ℝ)) (𝓝 (-φ r * signedSphereNormalIntegral Ω x e r)) := by
    rw [show -φ r * signedSphereNormalIntegral Ω x e r =
        inner ℝ ((2 * φ r) • sphereNormalVec Ω x r) e by
      rw [real_inner_smul_left, inner_sphereNormalVec_eq hΩ_meas x e r,
        signedSphereNormalIntegral_eq_neg_two_mul hΩ_meas x e r]; ring]
    exact (continuous_id.inner continuous_const).continuousAt.tendsto.comp
      ((tendstoUniformlyOn_jump_mollifier_vec hn hr hstep hΩ hφ_cont).tendsto_at hx)
  refine hinner_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (half_pos hr))] with ε hε
  have hε1 : ε ≤ 1 := (lt_of_lt_of_le hε.2 (min_le_left _ _)).le
  have hε_r2 : ε < r / 2 := lt_of_lt_of_le hε.2 (min_le_right _ _)
  rw [real_inner_comm]
  change innerSL ℝ e _ = _
  rw [← (innerSL ℝ e).integral_comp_comm
    (jump_mollifier_integrable_and_polar hn hr hstep hΩ_meas hφ_cont hε.1 hε1 x).1]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [← jump_mollifier_mul_eq_phi hφ_approx hstep hε.1 hε1 hε_r2]
  simp [innerSL_apply_apply, real_inner_comm (x - y) e, div_eq_inv_mul,
    mul_assoc, mul_left_comm, mul_comm]

private lemma tendstoUniformlyOn_jump_nonlocalCurvature {n : ℕ} (hn : 1 ≤ n) {r α : ℝ}
    {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ} {Tau : ℝ → ℝ} {g_eps : ℝ → ℝ → ℝ}
    (hφ : IsCompactJumpDecreasingKernel n r α φ)
    (hφ_approx : IsJumpSmoothProfileApprox n r α φ φ_eps)
    (hstep : IsJumpStepApprox r Tau g_eps)
    {Ω : Set (Euc n)} (hΩ : MeasurableSet Ω) :
    TendstoUniformlyOn
      (fun ε ↦ nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖ * g_eps ε ‖z‖) Ω)
      (nonlocalCurvature (jumpKernel r φ) Ω) (𝓝[>] (0 : ℝ)) (frontier Ω) := by
  have hφ' := isCompactJumpDecreasingKernel_def n r α φ ▸ hφ
  have happrox' := isJumpSmoothProfileApprox_def n r α φ φ_eps ▸ hφ_approx
  obtain ⟨hr, hα, hφ_cd, hφ_nn, _, _, C₁, _, hφ_bd⟩ := hφ'
  obtain ⟨_, _, _, hφe_nn, _, ⟨C₂, _, hφe_bd⟩, _, hφe_tail⟩ := happrox'
  set C : ℝ := max C₁ C₂
  obtain ⟨Mφ, hMφ, hφ_Icc⟩ := bdd_on_Icc_of_continuousOn (a := r / 2) (b := 3 * r / 2)
    (by linarith)
    (hφ_cd.continuousOn.mono fun t (ht : t ∈ Set.Icc _ _) ↦ lt_of_lt_of_le (half_pos hr) ht.1)
  set M₀ : ℝ :=
    2 * C * volume.toSphere.real (Set.univ : Set (Metric.sphere (0 : Euc n) 1)) / α
  have hlim1 : Tendsto (fun ε : ℝ ↦ M₀ * (2 * ε) ^ α) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_const_mul_rpow_zero (K := M₀ * (2 : ℝ) ^ α) hα).congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [Real.mul_rpow two_pos.le hε.le, mul_assoc])
  have hlim_sum : Tendsto (fun ε : ℝ ↦ M₀ * (2 * ε) ^ α + Mφ *
      volume.real (Metric.ball (0 : Euc n) (r + ε * r / 2) \
        Metric.ball (0 : Euc n) (r - ε * r / 2))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hlim1.add ((tendsto_annulus_volume_real_zero hn hr).const_mul Mφ)
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ ↦ ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
    (by positivity : 0 < r / 4)), hlim_sum.eventually (gt_mem_nhds hδ)] with ε hε hlt x _
  have hε_half : ε < 1 / 2 := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hε_r4 : ε < r / 4 := lt_of_lt_of_le hε.2 (min_le_right _ _)
  have hε1 : ε < 1 := by linarith
  have hε2 : ε ≤ 2 := by linarith
  have hprod_int := (jumpProd_smooth_and_integrable hn hφ_approx hstep hε.1 hε2).2.1
  have hjump_int := hφ.integrable hn
  rw [dist_comm, Real.dist_eq, nonlocalCurvature_def, nonlocalCurvature_def,
    ← integral_sub (integrable_kernel_mul_signedIndicator hprod_int hΩ x)
      (integrable_kernel_mul_signedIndicator hjump_int hΩ x)]
  set F : Euc n → ℝ := fun z ↦
    (φ_eps ε ‖z‖ * g_eps ε ‖z‖ - jumpKernel r φ z) * signedIndicator Ω (x - z)
  have hrew :
      ∫ y : Euc n, (φ_eps ε ‖x - y‖ * g_eps ε ‖x - y‖ * signedIndicator Ω y -
        jumpKernel r φ (x - y) * signedIndicator Ω y) = ∫ z : Euc n, F z := by
    rw [← integral_sub_left_eq_self F x]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [F, sub_sub_cancel]; ring)
  have hF_int : Integrable F volume :=
    (hprod_int.sub hjump_int).mono
      ((hprod_int.sub hjump_int).aestronglyMeasurable.mul
        ((measurable_signedIndicator hΩ).comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by rw [norm_mul, norm_signedIndicator, mul_one]; exact le_rfl)
  rw [hrew, ← integral_add_compl (s := Metric.ball (0 : Euc n) (2 * ε)) measurableSet_ball hF_int]
  have hball_bd : |∫ z in Metric.ball (0 : Euc n) (2 * ε), F z| ≤ M₀ * (2 * ε) ^ α := by
    refine abs_integral_ball_le_of_rpow hn hα (by linarith [hε.1]) hF_int.integrableOn
      fun z hzb hz0 ↦ ?_
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hz_lt : ‖z‖ < 2 * ε := by simpa [Metric.mem_ball, dist_zero_right] using hzb
    have hz_lt_r : ‖z‖ < r := by nlinarith
    simp only [F, abs_mul, abs_signedIndicator, mul_one,
      hstep.eq_one_of_le hε.1 hε2 (by nlinarith : ‖z‖ ≤ r - ε * r / 2), jumpKernel_of_lt hz_lt_r]
    have h1 : |φ_eps ε ‖z‖| ≤ C / ‖z‖ ^ ((n : ℝ) - α) := by
      rw [abs_of_nonneg (hφe_nn ε hε.1 ‖z‖ hz_pos.le)]
      exact (hφe_bd ε ⟨hε.1, hε1⟩ ‖z‖ ⟨hz_pos, by linarith⟩).1.trans
        (div_le_div_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hz_pos.le _))
    have h2 : |φ ‖z‖| ≤ C / ‖z‖ ^ ((n : ℝ) - α) := by
      rw [abs_of_nonneg (hφ_nn ‖z‖ hz_pos)]
      exact (hφ_bd ‖z‖ ⟨hz_pos, hz_lt_r⟩).1.trans
        (div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hz_pos.le _))
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  set A : Set (Euc n) :=
    Metric.ball (0 : Euc n) (r + ε * r / 2) \ Metric.ball (0 : Euc n) (r - ε * r / 2)
  have hcompl_bd : |∫ z in (Metric.ball (0 : Euc n) (2 * ε))ᶜ, F z| ≤ Mφ * volume.real A := by
    refine setIntegral_compl_le_annulus hF_int measurableSet_ball.compl
      (measurableSet_ball.diff measurableSet_ball)
      ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne hMφ fun z hz ↦ ?_
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hz
    simp only [F, abs_mul, abs_signedIndicator, mul_one,
      hφe_tail ε hε.1 ‖z‖ (by linarith [hε.1])]
    by_cases hlo : ‖z‖ < r - ε * r / 2
    · rw [hstep.eq_one_of_le hε.1 hε2 hlo.le, mul_one, jumpKernel_of_lt (by nlinarith [hε.1]),
        sub_self, abs_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ hMφ) z
    · push Not at hlo
      by_cases hhi : r + ε * r / 2 ≤ ‖z‖
      · rw [hstep.eq_zero_of_ge hε.1 hε2 hhi, mul_zero, jumpKernel_of_ge (by nlinarith [hε.1]),
          sub_self, abs_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ hMφ) z
      · push Not at hhi
        rw [Set.indicator_of_mem (⟨by rwa [Metric.mem_ball, dist_zero_right],
          by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact hlo⟩ : z ∈ A)]
        have hIcc := hstep.mem_Icc hε.1 hε2 ‖z‖
        have hφ_le : |φ ‖z‖| ≤ Mφ := hφ_Icc ‖z‖ ⟨by nlinarith, by nlinarith⟩
        by_cases hlt_r : ‖z‖ < r
        · rw [jumpKernel_of_lt hlt_r,
            show φ ‖z‖ * g_eps ε ‖z‖ - φ ‖z‖ = φ ‖z‖ * (g_eps ε ‖z‖ - 1) by ring, abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _)
            (abs_le.mpr ⟨by linarith [hIcc.1], by linarith [hIcc.2]⟩)).trans hφ_le
        · push Not at hlt_r
          rw [jumpKernel_of_ge hlt_r, sub_zero, abs_mul, abs_of_nonneg hIcc.1]
          exact (mul_le_of_le_one_right (abs_nonneg _) hIcc.2).trans hφ_le
  exact ((abs_add_le _ _).trans (add_le_add hball_bd hcompl_bd)).trans_lt hlt

private theorem tendstoC1OnFrontier_jump_of_smallBall {n : ℕ} (hn : 1 ≤ n) {r α : ℝ}
    {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ} {Tau : ℝ → ℝ} {g_eps : ℝ → ℝ → ℝ}
    (hφ : IsCompactJumpDecreasingKernel n r α φ)
    (hφ_approx : IsJumpSmoothProfileApprox n r α φ φ_eps)
    (hstep : IsJumpStepApprox r Tau g_eps)
    {Ω : Set (Euc n)} (hΩ_graph : HasUniformC1GraphBoundary Ω r)
    (hsmall : ∀ δ > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) (r / 2),
      ∀ ε₁ ∈ Set.Ioo (0 : ℝ) (min 1 (γ / 2)), ∀ ε₂ ∈ Set.Ioo (0 : ℝ) (min 1 (γ / 2)),
        ∀ x ∈ frontier Ω, ∀ e : Euc n, ‖e‖ ≤ 1 → inner ℝ e (outwardNormal Ω x) = 0 →
          |∫ z in Metric.ball (0 : Euc n) γ, signedIndicator Ω (x - z) *
            (deriv (φ_eps ε₁) ‖z‖ - deriv (φ_eps ε₂) ‖z‖) * (inner ℝ z e / ‖z‖)| ≤ δ) :
    TendstoC1OnFrontier Ω
      (fun ε ↦ nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖ * g_eps ε ‖z‖) Ω)
      (nonlocalCurvature (jumpKernel r φ) Ω) := by
  have hφ' := isCompactJumpDecreasingKernel_def n r α φ ▸ hφ
  have happrox' := isJumpSmoothProfileApprox_def n r α φ φ_eps ▸ hφ_approx
  have hr : 0 < r := hφ'.1
  have hφ_cd : ContDiffOn ℝ ∞ φ (Set.Ioi 0) := hφ'.2.2.1
  have hΩ_c1 : IsC1BoundedOpen n Ω := hΩ_graph.isC1BoundedOpen hr
  have hΩ_meas : MeasurableSet Ω :=
    ((hasUniformC1GraphBoundary_def Ω r).mp hΩ_graph).1.measurableSet
  set u_eps : ℝ → Euc n → ℝ := fun ε ↦ nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖ * g_eps ε ‖z‖) Ω
  have hcd_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContDiff ℝ 1 (u_eps ε) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    obtain ⟨h1, h2, h3, _, _⟩ :=
      jumpProd_smooth_and_integrable hn hφ_approx hstep hε.1 (by linarith [hε.2])
    exact contDiff_nonlocalCurvature_smooth hn h1 h2 h3 hΩ_meas
  have hC0 := tendstoUniformlyOn_jump_nonlocalCurvature hn hφ hφ_approx hstep hΩ_meas
  set B_vec : ℝ → Euc n → Euc n := fun ε x ↦
    ∫ y : Euc n, (signedIndicator Ω y * (deriv (φ_eps ε) ‖x - y‖ * g_eps ε ‖x - y‖)) •
      (‖x - y‖⁻¹ • (x - y))
  set J_vec : ℝ → Euc n → Euc n := fun ε x ↦
    ∫ y : Euc n, (signedIndicator Ω y * (φ_eps ε ‖x - y‖ * deriv (g_eps ε) ‖x - y‖)) •
      (‖x - y‖⁻¹ • (x - y))
  set T_B : ℝ → Euc n → Euc n := fun ε x ↦ projTan (outwardNormal Ω x) (B_vec ε x)
  set T_J : ℝ → Euc n → Euc n := fun ε x ↦ projTan (outwardNormal Ω x) (J_vec ε x)
  have h_inner_B : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ x e : Euc n,
      inner ℝ (B_vec ε x) e =
        ∫ y : Euc n, signedIndicator Ω y * (deriv (φ_eps ε) ‖x - y‖ * g_eps ε ‖x - y‖) *
          (inner ℝ (x - y) e / ‖x - y‖) := fun ε hε x e ↦ by
    have ht1 :=
      (jumpProd_smooth_and_integrable hn hφ_approx hstep hε.1 (by linarith [hε.2])).2.2.2.1
    rw [real_inner_comm]
    change innerSL ℝ e (B_vec ε x) = _
    rw [← (innerSL ℝ e).integral_comp_comm
      (integrable_radial_vec_sub hΩ_meas (fun t ↦ deriv (φ_eps ε) t * g_eps ε t) ht1 x)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [innerSL_apply_apply, real_inner_comm (x - y) e, div_eq_inv_mul,
      mul_assoc, mul_left_comm, mul_comm]
  have htg_split : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ x : Euc n,
      tangentialGradient Ω (u_eps ε) x = T_B ε x + T_J ε x := fun ε hε x ↦ by
    obtain ⟨h1, h2, h3, ht1, ht2⟩ :=
      jumpProd_smooth_and_integrable hn hφ_approx hstep hε.1 (by linarith [hε.2])
    have hgrad_eq : gradient (u_eps ε) x = B_vec ε x + J_vec ε x := by
      rw [(hasGradientAt_nonlocalCurvature_smooth hn h1 h2 h3 hΩ_meas x).gradient]
      dsimp only [B_vec, J_vec]
      rw [← integral_add
        (integrable_radial_vec_sub hΩ_meas (fun t ↦ deriv (φ_eps ε) t * g_eps ε t) ht1 x)
        (integrable_radial_vec_sub hΩ_meas (fun t ↦ φ_eps ε t * deriv (g_eps ε) t) ht2 x)]
      refine integral_congr_ae ?_
      filter_upwards [ae_sub_ne_zero hn x] with y hy
      rw [deriv_jumpProd_of_pos hφ_approx hstep hε.1 (norm_pos_iff.mpr hy), mul_add, add_smul]
    rw [tangentialGradient_def, hgrad_eq]
    simp only [T_B, T_J, projTan_def, inner_add_left, add_smul]; abel
  have hTJ_lim : TendstoUniformlyOn T_J
      (fun x ↦ projTan (outwardNormal Ω x) ((2 * φ r) • sphereNormalVec Ω x r))
      (𝓝[>] (0 : ℝ)) (frontier Ω) := by
    have hvec := tendstoUniformlyOn_jump_mollifier_vec hn hr hstep hΩ_graph hφ_cd.continuousOn
    rw [Metric.tendstoUniformlyOn_iff] at hvec ⊢
    intro δ hδ
    filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (half_pos hr)), hvec δ hδ]
      with ε hε hbd x hx
    have hε1 : ε ≤ 1 := (lt_of_lt_of_le hε.2 (min_le_left _ _)).le
    have hε_r2 : ε < r / 2 := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hJ_eq : J_vec ε x = ∫ y : Euc n,
        (signedIndicator Ω y * (φ ‖x - y‖ * deriv (g_eps ε) ‖x - y‖)) •
          (‖x - y‖⁻¹ • (x - y)) :=
      integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only; rw [jump_mollifier_mul_eq_phi hφ_approx hstep hε.1 hε1 hε_r2])
    rw [dist_eq_norm, projTan_sub]
    refine (norm_projTan_le (norm_outwardNormal hΩ_c1 hx) _).trans_lt ?_
    have h := hbd x hx; rw [dist_eq_norm] at h; rwa [hJ_eq]
  have hφ'_cont : ContinuousOn (deriv φ) (Set.Ioi 0) :=
    ((hφ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuousOn_derivWithin
      isOpen_Ioi.uniqueDiffOn le_rfl).congr fun t ht ↦ (derivWithin_of_isOpen isOpen_Ioi ht).symm
  obtain ⟨Mφ', hMφ', hφ'_Icc⟩ := bdd_on_Icc_of_continuousOn (a := r / 2) (b := 3 * r / 2)
    (by linarith) (hφ'_cont.mono fun t (ht : t ∈ Set.Icc _ _) ↦ lt_of_lt_of_le (half_pos hr) ht.1)
  have hTB_cauchy : ∀ δ > 0, ∃ η > 0, ∀ ε₁ ∈ Set.Ioo (0 : ℝ) η, ∀ ε₂ ∈ Set.Ioo (0 : ℝ) η,
      ∀ x ∈ frontier Ω, dist (T_B ε₁ x) (T_B ε₂ x) ≤ δ := by
    intro δ hδ
    obtain ⟨γ, hγ, hsm⟩ := hsmall (δ / 2) (by linarith)
    have hvol_lim : Tendsto (fun η : ℝ ↦ Mφ' * volume.real (Metric.ball (0 : Euc n) (r + η * r / 2)
        \ Metric.ball (0 : Euc n) (r - η * r / 2))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [mul_zero] using (tendsto_annulus_volume_real_zero hn hr).const_mul Mφ'
    obtain ⟨η, hη_ioo, hη_lt⟩ := (Filter.Eventually.and
      (Ioo_mem_nhdsGT (lt_min zero_lt_one (half_pos hγ.1)))
      (hvol_lim.eventually (gt_mem_nhds (by linarith : 0 < δ / 2)))).exists
    refine ⟨η, hη_ioo.1, fun ε₁ hε₁ ε₂ hε₂ x hx ↦ ?_⟩
    have hη1 : η < 1 := lt_of_lt_of_le hη_ioo.2 (min_le_left _ _)
    have hη_γ2 : η < γ / 2 := lt_of_lt_of_le hη_ioo.2 (min_le_right _ _)
    have hε₁_01 : ε₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε₁.1, lt_trans hε₁.2 hη1⟩
    have hε₂_01 : ε₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε₂.1, lt_trans hε₂.2 hη1⟩
    have hdir_bd : ∀ e : Euc n, ‖e‖ ≤ 1 → inner ℝ e (outwardNormal Ω x) = 0 →
        |inner ℝ (T_B ε₁ x - T_B ε₂ x) e| ≤ δ := by
      intro e he_norm he_orth
      rw [inner_sub_left, inner_projTan_of_orth he_orth, inner_projTan_of_orth he_orth,
        h_inner_B ε₁ hε₁_01 x e, h_inner_B ε₂ hε₂_01 x e]
      have hint_e : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Integrable (fun y : Euc n ↦
          signedIndicator Ω y * (deriv (φ_eps ε) ‖x - y‖ * g_eps ε ‖x - y‖) *
            (inner ℝ (x - y) e / ‖x - y‖)) volume := fun ε hε ↦
        integrable_radial_dir_sub hΩ_meas (fun t ↦ deriv (φ_eps ε) t * g_eps ε t)
          (jumpProd_smooth_and_integrable hn hφ_approx hstep hε.1 (by linarith [hε.2])).2.2.2.1 x e
      rw [← integral_sub (hint_e ε₁ hε₁_01) (hint_e ε₂ hε₂_01)]
      set D : Euc n → ℝ := fun z ↦ signedIndicator Ω (x - z) *
        (deriv (φ_eps ε₁) ‖z‖ * g_eps ε₁ ‖z‖ - deriv (φ_eps ε₂) ‖z‖ * g_eps ε₂ ‖z‖) *
          (inner ℝ z e / ‖z‖)
      have hcomb :
          ∫ y : Euc n, (signedIndicator Ω y * (deriv (φ_eps ε₁) ‖x - y‖ * g_eps ε₁ ‖x - y‖) *
              (inner ℝ (x - y) e / ‖x - y‖) -
            signedIndicator Ω y * (deriv (φ_eps ε₂) ‖x - y‖ * g_eps ε₂ ‖x - y‖) *
              (inner ℝ (x - y) e / ‖x - y‖)) = ∫ z : Euc n, D z := by
        rw [← integral_sub_left_eq_self D x]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [D, sub_sub_cancel]; ring)
      have hD_int : Integrable D volume :=
        (((hint_e ε₁ hε₁_01).sub (hint_e ε₂ hε₂_01)).comp_neg.comp_sub_right x).congr
          (ae_of_all _ fun z ↦ by dsimp only [D, Pi.sub_apply]; rw [neg_sub, sub_sub_cancel]; ring)
      rw [hcomb, ← integral_add_compl (s := Metric.ball (0 : Euc n) γ) measurableSet_ball hD_int]
      have hball_le : |∫ z in Metric.ball (0 : Euc n) γ, D z| ≤ δ / 2 := by
        have hball_eq : ∫ z in Metric.ball (0 : Euc n) γ, D z =
            ∫ z in Metric.ball (0 : Euc n) γ, signedIndicator Ω (x - z) *
              (deriv (φ_eps ε₁) ‖z‖ - deriv (φ_eps ε₂) ‖z‖) * (inner ℝ z e / ‖z‖) :=
          setIntegral_congr_fun measurableSet_ball fun z hz ↦ by
            have hlt : ‖z‖ < γ := by simpa [Metric.mem_ball, dist_zero_right] using hz
            simp only [D,
              hstep.eq_one_of_le hε₁.1 (by linarith [hε₁_01.2]) (t := ‖z‖)
                (by nlinarith [hγ.2, hε₁_01.2]),
              hstep.eq_one_of_le hε₂.1 (by linarith [hε₂_01.2]) (t := ‖z‖)
                (by nlinarith [hγ.2, hε₂_01.2]),
              mul_one]
        rw [hball_eq]
        exact hsm ε₁ ⟨hε₁.1, lt_trans hε₁.2 hη_ioo.2⟩ ε₂ ⟨hε₂.1, lt_trans hε₂.2 hη_ioo.2⟩
          x hx e he_norm he_orth
      set A : Set (Euc n) :=
        Metric.ball (0 : Euc n) (r + η * r / 2) \ Metric.ball (0 : Euc n) (r - η * r / 2)
      have hcompl_le : |∫ z in (Metric.ball (0 : Euc n) γ)ᶜ, D z| ≤ δ / 2 := by
        refine (setIntegral_compl_le_annulus hD_int measurableSet_ball.compl
          (measurableSet_ball.diff measurableSet_ball)
          ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne hMφ'
          fun z hz ↦ ?_).trans hη_lt.le
        rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hz
        have hder : ∀ ε' ∈ Set.Ioo (0 : ℝ) η, deriv (φ_eps ε') ‖z‖ = deriv φ ‖z‖ :=
          fun ε' hε' ↦ (by
            filter_upwards [Ioi_mem_nhds (by linarith [hε'.2, hη_γ2] : ε' < ‖z‖)] with s hs
            exact happrox'.2.2.2.2.2.2.2 ε' hε'.1 s hs : φ_eps ε' =ᶠ[𝓝 ‖z‖] φ).deriv_eq
        simp only [D, hder ε₁ hε₁, hder ε₂ hε₂]
        rw [show signedIndicator Ω (x - z) *
            (deriv φ ‖z‖ * g_eps ε₁ ‖z‖ - deriv φ ‖z‖ * g_eps ε₂ ‖z‖) * (inner ℝ z e / ‖z‖) =
            signedIndicator Ω (x - z) * deriv φ ‖z‖ *
              (g_eps ε₁ ‖z‖ - g_eps ε₂ ‖z‖) * (inner ℝ z e / ‖z‖) by ring]
        by_cases hlo : ‖z‖ < r - η * r / 2
        · rw [hstep.eq_one_of_le hε₁.1 (by linarith [hε₁_01.2]) (by nlinarith [hε₁.2]),
            hstep.eq_one_of_le hε₂.1 (by linarith [hε₂_01.2]) (by nlinarith [hε₂.2]),
            sub_self, mul_zero, zero_mul, abs_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ hMφ') z
        · push Not at hlo
          by_cases hhi : r + η * r / 2 ≤ ‖z‖
          · rw [hstep.eq_zero_of_ge hε₁.1 (by linarith [hε₁_01.2]) (by nlinarith [hε₁.2]),
              hstep.eq_zero_of_ge hε₂.1 (by linarith [hε₂_01.2]) (by nlinarith [hε₂.2]),
              sub_self, mul_zero, zero_mul, abs_zero]
            exact Set.indicator_nonneg (fun _ _ ↦ hMφ') z
          · push Not at hhi
            rw [Set.indicator_of_mem (⟨by rwa [Metric.mem_ball, dist_zero_right],
              by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact hlo⟩ : z ∈ A),
              abs_mul, abs_mul, abs_mul, abs_signedIndicator, one_mul]
            have hIcc1 := hstep.mem_Icc hε₁.1 (by linarith [hε₁_01.2]) ‖z‖
            have hIcc2 := hstep.mem_Icc hε₂.1 (by linarith [hε₂_01.2]) ‖z‖
            have hg_diff : |g_eps ε₁ ‖z‖ - g_eps ε₂ ‖z‖| ≤ 1 :=
              abs_le.mpr ⟨by linarith [hIcc1.1, hIcc2.2], by linarith [hIcc1.2, hIcc2.1]⟩
            exact ((mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              (abs_inner_div_norm_le_one he_norm z)).trans
                (mul_le_of_le_one_right (abs_nonneg _) hg_diff)).trans
              (hφ'_Icc ‖z‖ ⟨by nlinarith, by nlinarith⟩)
      exact (abs_add_le _ _).trans (by linarith)
    rw [dist_eq_norm]
    set v := T_B ε₁ x - T_B ε₂ x
    by_cases hv : v = 0
    · rw [hv, norm_zero]; exact hδ.le
    · have hv_orth : inner ℝ v (outwardNormal Ω x) = 0 := by
        simp only [v, T_B, inner_sub_left,
          inner_projTan_self (norm_outwardNormal hΩ_c1 hx), sub_self]
      have hbd := hdir_bd (‖v‖⁻¹ • v)
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)])
        (by simp [real_inner_smul_left, hv_orth])
      have hve : inner ℝ v (‖v‖⁻¹ • v) = ‖v‖ := by
        simp only [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [norm_ne_zero_iff.mpr hv]
      rwa [hve, abs_norm] at hbd
  obtain ⟨gB, hTB_lim⟩ := exists_tendstoUniformlyOn_of_uniform_cauchy hTB_cauchy
  refine tendstoC1OnFrontier_of_uniform_tangentialGradient
    (g := fun x ↦ gB x + projTan (outwardNormal Ω x) ((2 * φ r) • sphereNormalVec Ω x r))
    hΩ_c1 hcd_ev hC0 (Metric.tendstoUniformlyOn_iff.mpr fun δ hδ ↦ ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    Metric.tendstoUniformlyOn_iff.mp (hTB_lim.add hTJ_lim) δ hδ] with ε hε hbd x hx
  rw [htg_split ε hε x]; exact hbd x hx

private lemma integrableOn_deriv_jumpProfile_ball {n : ℕ} (hn : 1 ≤ n) {r α : ℝ}
    {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ} (hφ_approx : IsJumpSmoothProfileApprox n r α φ φ_eps)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) :
    IntegrableOn (fun z : Euc n ↦ deriv (φ_eps ε) ‖z‖) (Metric.ball 0 γ) volume := by
  have happrox' := isJumpSmoothProfileApprox_def n r α φ φ_eps ▸ hφ_approx
  have hdw_cont : ContinuousOn (derivWithin (φ_eps ε) (Set.Ici 0)) (Set.Ici 0) :=
    ((happrox'.2.2.1 ε hε).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuousOn_derivWithin
      (uniqueDiffOn_Ici 0) le_rfl
  obtain ⟨M, _, hbd⟩ := bdd_on_Icc_of_continuousOn hγ.le (hdw_cont.mono Set.Icc_subset_Ici_self)
  have hcont_ioi : ContinuousOn (deriv (φ_eps ε)) (Set.Ioi 0) :=
    (hdw_cont.mono Set.Ioi_subset_Ici_self).congr fun t ht ↦ deriv_eq_derivWithin_Ici_of_pos ht
  have hS_meas : MeasurableSet ({(0 : Euc n)}ᶜ : Set (Euc n)) :=
    isClosed_singleton.measurableSet.compl
  have hmeas : AEStronglyMeasurable (fun z : Euc n ↦ deriv (φ_eps ε) ‖z‖)
      (volume.restrict (Metric.ball 0 γ)) :=
    ((aestronglyMeasurable_indicator_iff hS_meas).mpr
      ((hcont_ioi.comp continuous_norm.continuousOn fun z hz ↦
        norm_pos_iff.mpr hz).aestronglyMeasurable hS_meas)).restrict.congr (by
      filter_upwards [(ae_restrict_iff' measurableSet_ball).mpr
        ((ae_ne_zero hn).mono fun z hz _ ↦ hz)] with z hz
      simp [Set.indicator_of_mem (show z ∈ ({0}ᶜ : Set (Euc n)) from hz)])
  refine (integrableOn_const (C := M) (hs := measure_ball_lt_top.ne)).mono' hmeas ?_
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mpr
    ((ae_ne_zero hn).mono fun z hz _ ↦ hz), ae_restrict_mem measurableSet_ball] with z hz hzb
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [Real.norm_eq_abs, deriv_eq_derivWithin_Ici_of_pos hpos]
  exact hbd ‖z‖ ⟨hpos.le, (by simpa [Metric.mem_ball, dist_zero_right] using hzb : ‖z‖ < γ).le⟩

/-- Compactly supported jump-kernel $C^1(\partial\Omega)$ convergence ($C^{1,\beta}$ regime): for
a compactly supported jump kernel with $\beta > 0$ and $\alpha + \beta > 1$ on a bounded
$C^{1,\beta}$ open set satisfying `HasUniformC1GraphBoundary Ω r`, the smooth approximations
`nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖ * g_eps ε ‖z‖) Ω` converge uniformly in
$C^1(\partial\Omega)$ to `nonlocalCurvature (jumpKernel r φ) Ω`. -/
theorem lemma_4_3_jump_c1_convergence {n : ℕ} (hn : 1 ≤ n) {r α β : ℝ}
    (hβ : 0 < β) (hαβ : 1 < α + β) {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ}
    {Tau : ℝ → ℝ} {g_eps : ℝ → ℝ → ℝ}
    (hφ : IsCompactJumpDecreasingKernel n r α φ)
    (hφ_approx : IsJumpSmoothProfileApprox n r α φ φ_eps)
    (hstep : IsJumpStepApprox r Tau g_eps)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_graph : HasUniformC1GraphBoundary Ω r)
    (hΩ_hold : IsC1HolderBoundedOpen n β Ω) :
    TendstoC1OnFrontier Ω
      (fun ε ↦ nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖ * g_eps ε ‖z‖) Ω)
      (nonlocalCurvature (jumpKernel r φ) Ω) := by
  have happrox' := isJumpSmoothProfileApprox_def n r α φ φ_eps ▸ hφ_approx
  have hr : 0 < r := happrox'.1
  obtain ⟨C, hC, hbd⟩ := happrox'.2.2.2.2.2.1
  obtain ⟨γ₀, hγ₀, K, _, hbound⟩ := uniform_smallBall_tangential_radial_bound hn (α := α)
    (C := 2 * C) hβ hαβ (by linarith) hΩ_hold
  refine tendstoC1OnFrontier_jump_of_smallBall hn hφ hφ_approx hstep hΩ_graph fun δ hδ ↦ ?_
  obtain ⟨γ, hγ_ioo, hγ_lt⟩ := (Filter.Eventually.and
    (Ioo_mem_nhdsGT (lt_min hγ₀ (half_pos hr)))
    ((tendsto_const_mul_rpow_zero (K := K) (by linarith : 0 < α + β - 1)).eventually
      (gt_mem_nhds hδ))).exists
  have hγ_r2 : γ ∈ Set.Ioo (0 : ℝ) (r / 2) := ⟨hγ_ioo.1, lt_of_lt_of_le hγ_ioo.2 (min_le_right _ _)⟩
  refine ⟨γ, hγ_r2, fun ε₁ hε₁ ε₂ hε₂ x hx e he_norm he_orth ↦ ?_⟩
  refine (hbound γ ⟨hγ_ioo.1, lt_of_lt_of_le hγ_ioo.2 (min_le_left _ _)⟩
    (fun t ↦ deriv (φ_eps ε₁) t - deriv (φ_eps ε₂) t)
    ((integrableOn_deriv_jumpProfile_ball hn hφ_approx hε₁.1 hγ_ioo.1).sub
      (integrableOn_deriv_jumpProfile_ball hn hφ_approx hε₂.1 hγ_ioo.1))
    (fun t ht ↦ (abs_sub _ _).trans
      ((add_le_add
        (hbd ε₁ ⟨hε₁.1, lt_of_lt_of_le hε₁.2 (min_le_left _ _)⟩ t
          ⟨ht.1, by linarith [ht.2, hγ_r2.2]⟩).2
        (hbd ε₂ ⟨hε₂.1, lt_of_lt_of_le hε₂.2 (min_le_left _ _)⟩ t
          ⟨ht.1, by linarith [ht.2, hγ_r2.2]⟩).2).trans_eq (by ring)))
    x hx e he_norm he_orth).trans hγ_lt.le

/-- Compactly supported jump-kernel $C^1(\partial\Omega)$ convergence ($\alpha > 1$ regime): for a
compactly supported jump kernel with $\alpha > 1$ on any domain satisfying
`HasUniformC1GraphBoundary Ω r`, the smooth approximations
`nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖ * g_eps ε ‖z‖) Ω` converge uniformly in
$C^1(\partial\Omega)$ to `nonlocalCurvature (jumpKernel r φ) Ω`. -/
theorem lemma_4_3_jump_c1_convergence_of_gt_one {n : ℕ} (hn : 1 ≤ n) {r α : ℝ}
    (hα : 1 < α) {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ}
    {Tau : ℝ → ℝ} {g_eps : ℝ → ℝ → ℝ}
    (hφ : IsCompactJumpDecreasingKernel n r α φ)
    (hφ_approx : IsJumpSmoothProfileApprox n r α φ φ_eps)
    (hstep : IsJumpStepApprox r Tau g_eps)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_graph : HasUniformC1GraphBoundary Ω r) :
    TendstoC1OnFrontier Ω
      (fun ε ↦ nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖ * g_eps ε ‖z‖) Ω)
      (nonlocalCurvature (jumpKernel r φ) Ω) := by
  have happrox' := isJumpSmoothProfileApprox_def n r α φ φ_eps ▸ hφ_approx
  have hr : 0 < r := happrox'.1
  obtain ⟨C, hC, hbd⟩ := happrox'.2.2.2.2.2.1
  obtain ⟨K, _, hbound⟩ := uniform_smallBall_tangential_radial_bound_of_gt_one hn (C := 2 * C)
    hα (by linarith) (hΩ_graph.isC1BoundedOpen hr)
  refine tendstoC1OnFrontier_jump_of_smallBall hn hφ hφ_approx hstep hΩ_graph fun δ hδ ↦ ?_
  obtain ⟨γ, hγ_r2, hγ_lt⟩ := (Filter.Eventually.and
    (Ioo_mem_nhdsGT (half_pos hr))
    ((tendsto_const_mul_rpow_zero (K := K) (by linarith : 0 < α - 1)).eventually
      (gt_mem_nhds hδ))).exists
  refine ⟨γ, hγ_r2, fun ε₁ hε₁ ε₂ hε₂ x _ e he_norm _ ↦ ?_⟩
  refine (hbound γ hγ_r2.1 (fun t ↦ deriv (φ_eps ε₁) t - deriv (φ_eps ε₂) t)
    ((integrableOn_deriv_jumpProfile_ball hn hφ_approx hε₁.1 hγ_r2.1).sub
      (integrableOn_deriv_jumpProfile_ball hn hφ_approx hε₂.1 hγ_r2.1))
    (fun t ht ↦ (abs_sub _ _).trans
      ((add_le_add
        (hbd ε₁ ⟨hε₁.1, lt_of_lt_of_le hε₁.2 (min_le_left _ _)⟩ t
          ⟨ht.1, by linarith [ht.2, hγ_r2.2]⟩).2
        (hbd ε₂ ⟨hε₂.1, lt_of_lt_of_le hε₂.2 (min_le_left _ _)⟩ t
          ⟨ht.1, by linarith [ht.2, hγ_r2.2]⟩).2).trans_eq (by ring)))
    x e he_norm).trans hγ_lt.le

end JumpKernel

end Papers.arxiv_2212_01530
