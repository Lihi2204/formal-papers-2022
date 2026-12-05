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
public import Papers.arxiv_2212_01530.SmoothKernelApprox
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2212_01530.FrontierLimit
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Smooth-Kernel $C^1(\partial\Omega)$ Regularity and Convergence

Proves uniform small-ball tangential radial cancellation estimates on bounded $C^{1,\beta}$ and
$C^1$ domains, establishes $C^1(\partial\Omega)$ regularity and convergence of smooth kernel
approximations for both globally supported and compactly supported smooth decreasing radial kernels,
and derives tangential directional derivative limit corollaries along `frontier Ω`.

## Main declarations

- `uniform_smallBall_tangential_radial_bound`, `uniform_smallBall_tangential_radial_bound_of_gt_one`
- `IsSmoothKernelApprox.inner_gradient_nonlocalCurvature`,
  `IsCompactSmoothKernelApprox.inner_gradient_nonlocalCurvature`
- `lemma_2_1_global_c1_convergence`, `lemma_2_1_global_c1_convergence_of_gt_one`
- `section_3_compact_smooth_c1_convergence`, `section_3_compact_smooth_c1_convergence_of_gt_one`
- `tendsto_tangentialDeriv_of_tendstoC1OnFrontier`, `tendsto_tangentialDeriv_zero_of_const`

## Source correspondence

Formalizes Lemma 2.1 (`lem:Figalli 2.1`) in Section 2 (with its Appendix proof), the tangential
derivative limit formula immediately following Lemma 2.1, and the compactly supported smooth-kernel
analogue in Section 3 of `arXiv:2212.01530`.

## Formalization notes

In `arXiv:2212.01530`, Theorems 1.1–1.2 state $\beta = \min\{\alpha - 1, 0\} \ge 0$ (which is
inconsistent for $\alpha < 1$ and leaves $\beta = 0$ at $\alpha = 1$), whereas Lemma 2.1 states
$\beta > 0$ with $\alpha + \beta > 1$; we formalize both the $C^{1,\beta}$ regime
($\beta > 0, \alpha + \beta > 1$) and the $C^1$ regime ($\alpha > 1$). Lemma 2.1 also writes
$\phi_\varepsilon \in C^\infty_c([0, \infty))$ alongside $\phi_\varepsilon(t) = \phi(t)$ for
$t > \varepsilon$; we use the repaired condition $\phi_\varepsilon \in C^\infty([0, \infty))$ from
`IsSmoothKernelApprox`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_01530

open Filter HypersurfaceRigidity MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient NNReal Topology

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Shared analysis helpers, polar ball integrals, and $C^{1,\beta}$ cones -/

section LocalGeometry

private lemma isC1BoundedOpen_measurableSet {n : ℕ} {Ω : Set (Euc n)}
    (hΩ : IsC1BoundedOpen n Ω) : MeasurableSet Ω :=
  (isC1BoundedOpen_def n Ω ▸ hΩ).1.measurableSet

private lemma ae_ne_zero {d : ℕ} (hd : 1 ≤ d) : ∀ᵐ z : Euc d ∂volume, z ≠ 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Euc d) := inferInstance
  rw [ae_iff]; simp [measure_singleton]

private lemma abs_inner_div_norm_le_one {n : ℕ} {e : Euc n} (he : ‖e‖ ≤ 1) (z : Euc n) :
    |inner ℝ z e / ‖z‖| ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [abs_div, abs_norm, div_le_one (norm_pos_iff.mpr hz)]
    exact (abs_real_inner_le_norm z e).trans (mul_le_of_le_one_right (norm_nonneg z) he)

private lemma integral_sub_left_eq_self {n : ℕ} (f : Euc n → ℝ) (x : Euc n) :
    ∫ y, f (x - y) = ∫ z, f z := by
  calc ∫ y, f (x - y) = ∫ y, f (-(y - x)) := by simp_rw [neg_sub]
    _ = ∫ z, f (-z) := integral_sub_right_eq_self (fun z ↦ f (-z)) x
    _ = ∫ z, f z := integral_neg_eq_self f volume

private lemma norm_integral_ball_le_of_lintegral {n : ℕ} {γ B : ℝ} {f : Euc n → ℝ}
    (hB : 0 ≤ B) (hf : AEStronglyMeasurable f (volume.restrict (Metric.ball 0 γ)))
    (hle : ∫⁻ z in Metric.ball (0 : Euc n) γ, ‖f z‖ₑ ≤ ENNReal.ofReal B) :
    |∫ z in Metric.ball (0 : Euc n) γ, f z| ≤ B := by
  have h1 := norm_integral_le_integral_norm (f := f) (μ := volume.restrict (Metric.ball 0 γ))
  rw [Real.norm_eq_abs, integral_norm_eq_lintegral_eNorm hf] at h1
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal hB] at h2
  exact h1.trans h2

private lemma tendsto_const_mul_rpow_zero {K p : ℝ} (hp : 0 < p) :
    Tendsto (fun γ : ℝ ↦ K * γ ^ p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 : Tendsto (fun γ : ℝ ↦ γ ^ p) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ p)) :=
    (Real.continuous_rpow_const hp.le).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [Real.zero_rpow hp.ne'] at h1
  simpa [mul_zero] using h1.const_mul K

private lemma bdd_on_Icc_of_continuousOn {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hcont : ContinuousOn f (Set.Icc 0 R)) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) R, |f t| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcont).isBounded.subset_closedBall 0
  refine ⟨M, le_trans (abs_nonneg _)
    (by simpa [Metric.mem_closedBall, Real.dist_eq] using hM ⟨0, ⟨le_rfl, hR⟩, rfl⟩),
    fun t ht ↦ ?_⟩
  have hm := hM ⟨t, ht, rfl⟩
  simpa [Metric.mem_closedBall, Real.dist_eq] using hm

private lemma lintegral_ball_const_mul_rpow_eq {d : ℕ} (hd : 1 ≤ d) {c q γ : ℝ}
    (hc : 0 ≤ c) (hq : -1 < q) (hγ : 0 < γ) :
    ∫⁻ y in Metric.ball (0 : Euc d) γ, ENNReal.ofReal (c * ‖y‖ ^ (q - ((d : ℝ) - 1))) =
      ENNReal.ofReal (c * (Measure.toSphere (volume : Measure (Euc d)) Set.univ).toReal *
        (γ ^ (q + 1) / (q + 1))) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Euc d) := inferInstance
  simp_rw [ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_ball]
  have hmeas : Measurable ((Metric.ball (0 : Euc d) γ).indicator
      (fun y ↦ ENNReal.ofReal (‖y‖ ^ (q - ((d : ℝ) - 1))))) :=
    (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.pow_const _)).indicator
      measurableSet_ball
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas]
  have hdim : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
  simp_rw [hdim]
  have hrad : ∀ u : Metric.sphere (0 : Euc d) 1,
      (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (d - 1)) *
        (Metric.ball (0 : Euc d) γ).indicator
          (fun y ↦ ENNReal.ofReal (‖y‖ ^ (q - ((d : ℝ) - 1)))) (t • (u : Euc d))) =
      ENNReal.ofReal (γ ^ (q + 1) / (q + 1)) := fun u ↦ by
    have hu : ‖(u : Euc d)‖ = 1 := norm_eq_of_mem_sphere u
    have hcongr :
        (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (d - 1)) *
          (Metric.ball (0 : Euc d) γ).indicator
            (fun y ↦ ENNReal.ofReal (‖y‖ ^ (q - ((d : ℝ) - 1)))) (t • (u : Euc d))) =
        ∫⁻ t in Set.Ioo (0 : ℝ) γ, ENNReal.ofReal (t ^ q) := by
      have hsub : Set.Ioo (0 : ℝ) γ = Set.Iio γ ∩ Set.Ioi 0 := by ext t; simp [and_comm]
      rw [hsub, ← Measure.restrict_restrict measurableSet_Iio,
        ← lintegral_indicator measurableSet_Iio]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have htpos : 0 < t := ht
      have hnorm : ‖t • (u : Euc d)‖ = t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos, hu, mul_one]
      by_cases hlt : t < γ
      · have hmem : t • (u : Euc d) ∈ Metric.ball 0 γ := by
          rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hlt
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (show t ∈ Set.Iio γ from hlt), hnorm,
          ← ENNReal.ofReal_mul (pow_nonneg htpos.le _)]
        congr 1
        rw [← Real.rpow_natCast t (d - 1), Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add htpos]
        congr 1; ring
      · have hnot : t • (u : Euc d) ∉ Metric.ball 0 γ := by
          rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hlt
        simp [Set.indicator_of_notMem hnot,
          Set.indicator_of_notMem (show t ∉ Set.Iio γ from hlt)]
    rw [hcongr, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hint : IntegrableOn (fun t : ℝ ↦ t ^ q) (Set.Ioc 0 γ) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hγ.le).mp
        (intervalIntegral.intervalIntegrable_rpow' hq)
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 γ)] fun t : ℝ ↦ t ^ q :=
      (ae_restrict_iff' measurableSet_Ioc).mpr
        (ae_of_all _ fun t ht ↦ Real.rpow_nonneg ht.1.le q)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ← intervalIntegral.integral_of_le hγ.le, integral_rpow (Or.inl hq),
      Real.zero_rpow (by linarith), sub_zero]
  simp_rw [hrad, lintegral_const]
  have hfin : Measure.toSphere (volume : Measure (Euc d)) Set.univ ≠ ⊤ := (measure_lt_top _ _).ne
  conv_lhs =>
    rw [mul_comm (ENNReal.ofReal (γ ^ (q + 1) / (q + 1))), ← ENNReal.ofReal_toReal hfin,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul hc, ← mul_assoc]

private lemma exists_linearIsometryEquiv_map_unit_eq_single {m : ℕ}
    {ν : Euc (m + 1)} (hν : ‖ν‖ = 1) :
    ∃ U : Euc (m + 1) ≃ₗᵢ[ℝ] Euc (m + 1),
      U ν = EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) := by
  set e₀ : Euc (m + 1) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  by_cases h : ν = e₀
  · exact ⟨LinearIsometryEquiv.refl ℝ _, by simp [h]⟩
  · set d := ν - e₀
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    set a := ‖d‖⁻¹ • d
    have ha : ‖a‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), inv_mul_cancel₀ hd_pos.ne']
    refine ⟨reflectLinearEquiv a ha, ?_⟩
    rw [reflectLinearEquiv_apply, reflectLinear_def]
    have hdsq : ‖d‖ ^ 2 = 2 * (1 - inner ℝ ν e₀) := by
      dsimp only [d]; rw [norm_sub_sq_real, hν, he₀]; ring
    have hcoeff : (2 * inner ℝ ν a) * ‖d‖⁻¹ = 1 := by
      have hinner_d : inner ℝ ν d = 1 - inner ℝ ν e₀ := by
        dsimp only [d]; rw [inner_sub_right, real_inner_self_eq_norm_sq, hν, one_pow]
      dsimp only [a]; rw [real_inner_smul_right, hinner_d]
      have hne : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 hd_pos.ne'
      calc 2 * (‖d‖⁻¹ * (1 - inner ℝ ν e₀)) * ‖d‖⁻¹ = 2 * (1 - inner ℝ ν e₀) / ‖d‖ ^ 2 := by ring
        _ = ‖d‖ ^ 2 / ‖d‖ ^ 2 := by rw [← hdsq]
        _ = 1 := div_self hne
    have hsmul : (2 * inner ℝ ν a) • a = d := by dsimp only [a]; rw [smul_smul, hcoeff, one_smul]
    rw [hsmul]; simp [d]

/-- Local $C^{1,\beta}$ Taylor cone on a single defining-function chart around `x₀ ∈ frontier Ω`. -/
private lemma exists_local_c1Holder_cone {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω U : Set (Euc n)} {x₀ : Euc n} {φ : Euc n → ℝ} {M : ℝ}
    (hU : IsOpen U) (hx₀U : x₀ ∈ U) (hφcd : ContDiffOn ℝ 1 φ U)
    (hφlt : ∀ y ∈ U, y ∈ Ω ↔ φ y < 0) (hφeq : ∀ y ∈ U, y ∈ frontier Ω ↔ φ y = 0)
    (hφne : gradient φ x₀ ≠ 0) (hM : 0 ≤ M)
    (hHolder : ∀ y ∈ U, ∀ z ∈ U, ‖gradient φ y - gradient φ z‖ ≤ M * ‖y - z‖ ^ β) :
    ∃ δ > 0, ∃ A₀ ≥ 0, ∀ x ∈ frontier Ω ∩ Metric.ball x₀ δ, ∀ z : Euc n, ‖z‖ < δ →
      (A₀ * ‖z‖ ^ (1 + β) < inner ℝ z (outwardNormal Ω x) → x - z ∈ Ω) ∧
      (inner ℝ z (outwardNormal Ω x) < -(A₀ * ‖z‖ ^ (1 + β)) → x - z ∉ Ω) := by
  set c := ‖gradient φ x₀‖
  have hc : 0 < c := norm_pos_iff.mpr hφne
  obtain ⟨ρ, hρ, hballU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
  have hgrad_cont : ContinuousOn (gradient φ) U :=
    (InnerProductSpace.toDual ℝ (Euc n)).symm.continuous.comp_continuousOn
      ((hφcd.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun y hy ↦
        (fderivWithin_of_isOpen hU hy).symm)
  obtain ⟨ρ', hρ', hgrad_close⟩ := Metric.continuousAt_iff.mp
    ((hgrad_cont x₀ hx₀U).continuousAt (hU.mem_nhds hx₀U)) (c / 2) (by linarith)
  set δ := min (ρ / 2) ρ'
  refine ⟨δ, lt_min (by linarith) hρ', 2 * M / c, by positivity, fun x ⟨hxfr, hxb⟩ z hz ↦ ?_⟩
  have hx_sub_U : ∀ t ∈ Set.Icc (0 : ℝ) 1, x - t • z ∈ U := fun t ht ↦ by
    refine hballU ?_
    rw [Metric.mem_ball, dist_eq_norm] at hxb ⊢
    have hrew : x - t • z - x₀ = (x - x₀) - t • z := by abel
    rw [hrew]
    calc ‖(x - x₀) - t • z‖ ≤ ‖x - x₀‖ + ‖t • z‖ := norm_sub_le _ _
      _ = ‖x - x₀‖ + |t| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖x - x₀‖ + 1 * ‖z‖ := by rw [abs_of_nonneg ht.1]; gcongr; exact ht.2
      _ < δ + δ := by linarith
      _ ≤ ρ := by linarith [min_le_left (ρ / 2) ρ']
  have hxU : x ∈ U := by simpa using hx_sub_U 0 ⟨le_rfl, zero_le_one⟩
  have hxzU : x - z ∈ U := by simpa using hx_sub_U 1 ⟨zero_le_one, le_rfl⟩
  have hgrad_lb : c / 2 ≤ ‖gradient φ x‖ := by
    have hcl := hgrad_close (lt_of_lt_of_le (Metric.mem_ball.mp hxb) (min_le_right _ _))
    rw [dist_eq_norm, norm_sub_rev] at hcl
    linarith [norm_sub_norm_le (gradient φ x₀) (gradient φ x)]
  have hgrad_ne : gradient φ x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hgrad_eq : gradient φ x = ‖gradient φ x‖ • outwardNormal Ω x := by
    rw [outwardNormal_eq_of_defining_fn hxfr hU hxU hφcd hφlt hφeq hgrad_ne,
      smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hgrad_ne), one_smul]
  set g : ℝ → ℝ := fun t ↦ φ (x - t • z) + t * inner ℝ (gradient φ x) z
  set g' : ℝ → ℝ := fun t ↦ inner ℝ (gradient φ x - gradient φ (x - t • z)) z
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hUt := hx_sub_U t ht
    have hfd := hasGradientAt_iff_hasFDerivAt.mp
      ((hφcd.differentiableOn one_ne_zero _ hUt).differentiableAt
        (hU.mem_nhds hUt)).hasGradientAt
    have hline : HasDerivAt (fun s : ℝ ↦ x - s • z) (-z) t := by
      simpa using ((hasDerivAt_id t).smul_const z).const_sub x
    have hcomp_d : HasDerivAt (fun s : ℝ ↦ φ (x - s • z))
        (inner ℝ (gradient φ (x - t • z)) (-z)) t := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hfd.comp_hasDerivAt t hline
    have hlin2 : HasDerivAt (fun s : ℝ ↦ s * inner ℝ (gradient φ x) z)
        (inner ℝ (gradient φ x) z) t := by
      simpa using (hasDerivAt_id t).mul_const (inner ℝ (gradient φ x) z)
    have hsum := hcomp_d.fun_add hlin2
    have hval : inner ℝ (gradient φ (x - t • z)) (-z) + inner ℝ (gradient φ x) z = g' t := by
      simp only [g', inner_neg_right, inner_sub_left]; ring
    rwa [hval] at hsum
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hderiv s ⟨hs.1.le, hs.2.le⟩)
  have hg0 : g 0 = 0 := by
    simp only [g, zero_smul, sub_zero, zero_mul, add_zero]; exact (hφeq x hxU).mp hxfr
  have hg1 : g 1 = φ (x - z) + ‖gradient φ x‖ * inner ℝ z (outwardNormal Ω x) := by
    dsimp only [g]; rw [one_smul, one_mul]
    conv_lhs => rw [hgrad_eq]
    rw [real_inner_smul_left, real_inner_comm]
  rw [hg0, hg1, sub_zero, sub_zero, div_one] at hslope
  have herr : |φ (x - z) + ‖gradient φ x‖ * inner ℝ z (outwardNormal Ω x)| ≤
      M * ‖z‖ ^ (1 + β) := by
    rw [← hslope]
    have hH := hHolder x hxU (x - t • z) (hx_sub_U t ⟨ht.1.le, ht.2.le⟩)
    have hsub_eq : x - (x - t • z) = t • z := by abel
    rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at hH
    have h2 : ‖gradient φ x - gradient φ (x - t • z)‖ ≤ M * ‖z‖ ^ β :=
      hH.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (mul_nonneg ht.1.le (norm_nonneg z))
          (mul_le_of_le_one_left (norm_nonneg z) ht.2.le) hβ.le) hM)
    calc |g' t| ≤ ‖gradient φ x - gradient φ (x - t • z)‖ * ‖z‖ := abs_real_inner_le_norm _ _
      _ ≤ (M * ‖z‖ ^ β) * ‖z‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg z)
      _ = M * ‖z‖ ^ (1 + β) := by
          by_cases hz0 : z = 0
          · subst hz0; simp [Real.zero_rpow (by linarith : (1 : ℝ) + β ≠ 0)]
          · rw [mul_assoc, add_comm (1 : ℝ) β, Real.rpow_add_one (norm_ne_zero_iff.mpr hz0)]
  have hprod_eq : (c / 2) * ((2 * M / c) * ‖z‖ ^ (1 + β)) = M * ‖z‖ ^ (1 + β) := by
    field_simp [hc.ne']
  have hnn : 0 ≤ (2 * M / c) * ‖z‖ ^ (1 + β) := by positivity
  have hcmp : ∀ s : ℝ, (2 * M / c) * ‖z‖ ^ (1 + β) < s → M * ‖z‖ ^ (1 + β) < ‖gradient φ x‖ * s :=
    fun s hs ↦ by
      have hspos : 0 < s := lt_of_le_of_lt hnn hs
      calc M * ‖z‖ ^ (1 + β) = (c / 2) * ((2 * M / c) * ‖z‖ ^ (1 + β)) := hprod_eq.symm
        _ < (c / 2) * s := by gcongr
        _ ≤ ‖gradient φ x‖ * s := by gcongr
  refine ⟨fun hgt ↦ (hφlt (x - z) hxzU).mpr ?_, fun hlt hmem ↦ ?_⟩
  · linarith [hcmp _ hgt, le_abs_self (φ (x - z) + ‖gradient φ x‖ * inner ℝ z (outwardNormal Ω x))]
  · have hlt1 := hcmp (-inner ℝ z (outwardNormal Ω x)) (by linarith)
    linarith [neg_abs_le (φ (x - z) + ‖gradient φ x‖ * inner ℝ z (outwardNormal Ω x)),
      (hφlt (x - z) hxzU).mp hmem]

/-- Uniform $C^{1,\beta}$ cone bounds over the compact boundary `frontier Ω`. -/
private lemma exists_uniform_c1Holder_cone {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {Ω : Set (Euc n)} (hΩ : IsC1HolderBoundedOpen n β Ω) :
    ∃ r₀ > 0, ∃ A ≥ 0, ∀ x ∈ frontier Ω, ∀ z : Euc n, ‖z‖ < r₀ →
      (A * ‖z‖ ^ (1 + β) < inner ℝ z (outwardNormal Ω x) → x - z ∈ Ω) ∧
      (inner ℝ z (outwardNormal Ω x) < -(A * ‖z‖ ^ (1 + β)) → x - z ∉ Ω) := by
  classical
  obtain ⟨_, hbdd, _, hch⟩ := (isC1HolderBoundedOpen_iff n β Ω).mp hΩ
  have hcomp : IsCompact (frontier Ω) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hloc : ∀ x₀ ∈ frontier Ω, ∃ δ > 0, ∃ A₀ ≥ 0,
      ∀ x ∈ frontier Ω ∩ Metric.ball x₀ δ, ∀ z : Euc n, ‖z‖ < δ →
        (A₀ * ‖z‖ ^ (1 + β) < inner ℝ z (outwardNormal Ω x) → x - z ∈ Ω) ∧
        (inner ℝ z (outwardNormal Ω x) < -(A₀ * ‖z‖ ^ (1 + β)) → x - z ∉ Ω) := by
    intro x₀ hx₀
    obtain ⟨U, hU, hx₀U, φ, hφcd, hφlt, hφeq, hφne, M, hM, hHolder⟩ := hch x₀ hx₀
    exact exists_local_c1Holder_cone hβ hU hx₀U hφcd hφlt hφeq hφne hM hHolder
  by_cases hne : (frontier Ω).Nonempty
  · choose δ hδ A₀ hA₀ hprop using hloc
    let δ' : Euc n → ℝ := fun x₀ ↦ if hx : x₀ ∈ frontier Ω then δ x₀ hx else 1
    let A' : Euc n → ℝ := fun x₀ ↦ if hx : x₀ ∈ frontier Ω then A₀ x₀ hx else 0
    obtain ⟨s, hs_sub, hs_cov⟩ := hcomp.elim_nhds_subcover (fun x₀ ↦ Metric.ball x₀ (δ' x₀))
      (fun x₀ hx₀ ↦ Metric.ball_mem_nhds x₀ (by simp only [δ', hx₀, ↓reduceDIte]; exact hδ x₀ hx₀))
    have hs_ne : s.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      obtain ⟨x₀, hx₀s, _⟩ := Set.mem_iUnion₂.mp (hs_cov hx)
      exact ⟨x₀, hx₀s⟩
    refine ⟨s.inf' hs_ne δ', ?_, s.sup' hs_ne A', ?_, fun x hx z hz ↦ ?_⟩
    · change 0 < s.inf' hs_ne δ'; rw [Finset.lt_inf'_iff]
      intro x₀ hx₀s; have hx₀ := hs_sub x₀ hx₀s
      simp only [δ', hx₀, ↓reduceDIte]; exact hδ x₀ hx₀
    · obtain ⟨x₀, hx₀s⟩ := hs_ne; have hx₀ := hs_sub x₀ hx₀s
      refine le_trans ?_ (Finset.le_sup' A' hx₀s)
      simp only [A', hx₀, ↓reduceDIte]; exact hA₀ x₀ hx₀
    · obtain ⟨x₀, hx₀s, hxb⟩ := Set.mem_iUnion₂.mp (hs_cov hx)
      have hx₀ := hs_sub x₀ hx₀s
      have hδle : s.inf' hs_ne δ' ≤ δ x₀ hx₀ := by
        simpa only [δ', hx₀, ↓reduceDIte] using Finset.inf'_le δ' hx₀s
      have hAle : A₀ x₀ hx₀ ≤ s.sup' hs_ne A' := by
        simpa only [A', hx₀, ↓reduceDIte] using Finset.le_sup' A' hx₀s
      have hxb' : x ∈ Metric.ball x₀ (δ x₀ hx₀) := by simpa only [δ', hx₀, ↓reduceDIte] using hxb
      have hp := hprop x₀ hx₀ x ⟨hx, hxb'⟩ z (lt_of_lt_of_le hz hδle)
      have hpow_nn : 0 ≤ ‖z‖ ^ (1 + β) := Real.rpow_nonneg (norm_nonneg z) _
      exact ⟨fun hgt ↦ hp.1 (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hAle hpow_nn) hgt),
        fun hlt ↦ hp.2 (lt_of_lt_of_le hlt (neg_le_neg (mul_le_mul_of_nonneg_right hAle hpow_nn)))⟩
  · exact ⟨1, zero_lt_one, 0, le_rfl, fun x hx ↦ absurd ⟨x, hx⟩ hne⟩

end LocalGeometry

/-! ### 2. Uniform small-ball tangential radial cancellation estimates -/

section SmallBallEstimates

private lemma integrableOn_tangential_radial_integrand {n : ℕ} {γ : ℝ} {Ω : Set (Euc n)}
    (hΩ : MeasurableSet Ω) {ψ : ℝ → ℝ}
    (hψ_int : IntegrableOn (fun z : Euc n ↦ ψ ‖z‖) (Metric.ball 0 γ) volume)
    (x e : Euc n) (he : ‖e‖ ≤ 1) :
    IntegrableOn (fun z : Euc n ↦ signedIndicator Ω (x - z) * ψ ‖z‖ * (inner ℝ z e / ‖z‖))
      (Metric.ball 0 γ) volume := by
  have hmeas_sig : Measurable (fun z : Euc n ↦ signedIndicator Ω (x - z)) :=
    (measurable_signedIndicator hΩ).comp (measurable_const.sub measurable_id)
  have hmeas_dir : Measurable (fun z : Euc n ↦ inner ℝ z e / ‖z‖) :=
    (continuous_id.inner continuous_const).measurable.div continuous_norm.measurable
  refine Integrable.mono hψ_int
    ((hmeas_sig.aestronglyMeasurable.mul hψ_int.aestronglyMeasurable).mul
      hmeas_dir.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  rw [norm_mul, norm_mul, norm_signedIndicator, one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_inner_div_norm_le_one he z)

/-- Fubini/Tonelli bound for `2 * C / ‖z‖ ^ ((m + 1) + 1 - α)` over the thin tangential slab
`{z ∈ B(0, γ) \ {0} | |⟪z, ν⟫| ≤ A' * ‖z‖ ^ (1 + β)}` in `ℝ^{m+1}` (`1 ≤ m`). -/
private lemma lintegral_thinSlab_le {m : ℕ} (hm : 1 ≤ m) {α β C A' γ : ℝ}
    (hβ : 0 < β) (hαβ : 1 < α + β) (hC : 0 ≤ C) (hA' : 0 < A') (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ (2 * A')⁻¹ ^ β⁻¹) {ν : Euc (m + 1)} (hν : ‖ν‖ = 1) :
    let p : ℝ := ((m + 1 : ℕ) : ℝ) + 1 - α
    let Bp : ℝ := max 1 ((2 : ℝ) ^ (-p))
    let D : ℝ := A' * (2 : ℝ) ^ (1 + β)
    let Svol : ℝ := (Measure.toSphere (volume : Measure (Euc m)) Set.univ).toReal
    let E : Set (Euc (m + 1)) :=
      {z ∈ Metric.ball (0 : Euc (m + 1)) γ | z ≠ 0 ∧ |inner ℝ z ν| ≤ A' * ‖z‖ ^ (1 + β)}
    ∫⁻ z, E.indicator (fun w ↦ ENNReal.ofReal (2 * C / ‖w‖ ^ p)) z ≤
      ENNReal.ofReal ((4 * C * Bp * D * Svol / (α + β - 1)) * γ ^ (α + β - 1)) := by
  intro p Bp D Svol E
  have hD_pos : 0 < D := mul_pos hA' (Real.rpow_pos_of_pos two_pos _)
  have hBp_pos : 0 < Bp := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨U, hUν⟩ := exists_linearIsometryEquiv_map_unit_eq_single hν
  set e₀ : Euc (m + 1) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have hUsymm_e₀ : U.symm e₀ = ν := by rw [← hUν, LinearIsometryEquiv.symm_apply_apply]
  let Φ : Euc (m + 1) ≃ᵐ ℝ × Euc m :=
    ((U.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)))
  have hΦ_mp : MeasurePreserving Φ volume volume :=
    ((MeasurePreserving.id volume).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm).comp
      ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).comp
        ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).comp
          U.measurePreserving))
  let u₀ : Euc m → Euc (m + 1) := fun y ↦ U.symm (WithLp.toLp 2 (Fin.cons 0 (WithLp.ofLp y)))
  have hΦ_symm : ∀ (t : ℝ) (y : Euc m), Φ.symm (t, y) = u₀ y + t • ν := fun t y ↦ by
    change U.symm (WithLp.toLp 2 (Fin.insertNth (0 : Fin (m + 1)) t (WithLp.ofLp y))) =
      u₀ y + t • ν
    rw [← hUsymm_e₀, ← map_smul, ← map_add]
    congr 1; ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e₀]
  have hu₀_orth : ∀ y : Euc m, inner ℝ (u₀ y) ν = 0 := fun y ↦ by
    rw [← hUsymm_e₀, LinearIsometryEquiv.inner_map_map]
    dsimp only [e₀]; rw [EuclideanSpace.inner_single_right]; simp
  have hu₀_norm : ∀ y : Euc m, ‖u₀ y‖ = ‖y‖ := fun y ↦ by
    have hsq : ‖u₀ y‖ ^ 2 = ‖y‖ ^ 2 := by
      dsimp only [u₀]
      rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_succ]; simp
    nlinarith [norm_nonneg (u₀ y), norm_nonneg y]
  have hΦ_inner_ν : ∀ (t : ℝ) (y : Euc m), inner ℝ (Φ.symm (t, y)) ν = t := fun t y ↦ by
    rw [hΦ_symm, inner_add_left, hu₀_orth, zero_add, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
  have hΦ_norm_sq : ∀ (t : ℝ) (y : Euc m), ‖Φ.symm (t, y)‖ ^ 2 = ‖y‖ ^ 2 + t ^ 2 := fun t y ↦ by
    rw [hΦ_symm, norm_add_sq_real, real_inner_smul_right, hu₀_orth, mul_zero,
      norm_smul, Real.norm_eq_abs, hν, mul_one, sq_abs, hu₀_norm]; ring
  set Sprod : Set (ℝ × Euc m) := {w | w.2 ∈ Metric.ball (0 : Euc m) γ ∧ |w.1| ≤ D * ‖w.2‖ ^ (1 + β)}
  have hSprod_meas : MeasurableSet Sprod :=
    (measurableSet_ball.preimage measurable_snd).inter
      (measurableSet_le (continuous_abs.measurable.comp measurable_fst)
        (measurable_const.mul ((continuous_norm.measurable.comp measurable_snd).pow_const _)))
  have hdom_prod : ∀ w : ℝ × Euc m,
      E.indicator (fun z ↦ ENNReal.ofReal (2 * C / ‖z‖ ^ p)) (Φ.symm w) ≤
        Sprod.indicator (fun w ↦ ENNReal.ofReal (2 * C * Bp / ‖w.2‖ ^ p)) w := by
    rintro ⟨t, y⟩
    by_cases hmem : Φ.symm (t, y) ∈ E
    · have ⟨hball, hne, hslab⟩ := hmem
      have hz_lt : ‖Φ.symm (t, y)‖ < γ := by simpa [Metric.mem_ball, dist_zero_right] using hball
      have hz_pos : 0 < ‖Φ.symm (t, y)‖ := norm_pos_iff.mpr hne
      rw [hΦ_inner_ν] at hslab
      have hsmall : A' * ‖Φ.symm (t, y)‖ ^ β ≤ 1 / 2 := by
        have hpow := Real.rpow_le_rpow hz_pos.le (hz_lt.le.trans hγ_le) hβ.le
        rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (2 * A')⁻¹),
          inv_mul_cancel₀ hβ.ne', Real.rpow_one] at hpow
        calc A' * ‖Φ.symm (t, y)‖ ^ β ≤ A' * (2 * A')⁻¹ := by gcongr
          _ = 1 / 2 := by field_simp [hA'.ne']
      have ht_le_half : |t| ≤ (1 / 2) * ‖Φ.symm (t, y)‖ := by
        calc |t| ≤ A' * ‖Φ.symm (t, y)‖ ^ (1 + β) := hslab
          _ = (A' * ‖Φ.symm (t, y)‖ ^ β) * ‖Φ.symm (t, y)‖ := by
              rw [add_comm (1 : ℝ) β, Real.rpow_add_one hz_pos.ne']; ring
          _ ≤ (1 / 2) * ‖Φ.symm (t, y)‖ := by gcongr
      have hsq := hΦ_norm_sq t y
      have hy_le_z : ‖y‖ ≤ ‖Φ.symm (t, y)‖ := by
        nlinarith [sq_nonneg t, norm_nonneg y, norm_nonneg (Φ.symm (t, y))]
      have hz_le_2y : ‖Φ.symm (t, y)‖ ≤ 2 * ‖y‖ := by
        have ht2 : t ^ 2 ≤ (1 / 4) * ‖Φ.symm (t, y)‖ ^ 2 := by
          have h1 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm; nlinarith [abs_nonneg t]
        nlinarith [norm_nonneg y, norm_nonneg (Φ.symm (t, y))]
      have hy_pos : 0 < ‖y‖ := by linarith
      have ht_bd : |t| ≤ D * ‖y‖ ^ (1 + β) := by
        calc |t| ≤ A' * ‖Φ.symm (t, y)‖ ^ (1 + β) := hslab
          _ ≤ A' * (2 * ‖y‖) ^ (1 + β) := mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hz_pos.le hz_le_2y (by linarith)) hA'.le
          _ = D * ‖y‖ ^ (1 + β) := by rw [Real.mul_rpow two_pos.le hy_pos.le]; dsimp only [D]; ring
      have hw_mem : (t, y) ∈ Sprod :=
        ⟨by simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt hy_le_z hz_lt, ht_bd⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hw_mem]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow_comp : 1 / ‖Φ.symm (t, y)‖ ^ p ≤ Bp / ‖y‖ ^ p := by
        by_cases hp : 0 ≤ p
        · exact (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hy_pos p)
            (Real.rpow_le_rpow hy_pos.le hy_le_z hp)).trans
            (div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hy_pos.le p))
        · push Not at hp
          calc 1 / ‖Φ.symm (t, y)‖ ^ p = ‖Φ.symm (t, y)‖ ^ (-p) := by
                rw [one_div, ← Real.rpow_neg hz_pos.le]
            _ ≤ (2 * ‖y‖) ^ (-p) := Real.rpow_le_rpow hz_pos.le hz_le_2y (by linarith)
            _ = (2 : ℝ) ^ (-p) / ‖y‖ ^ p := by
                rw [Real.mul_rpow two_pos.le hy_pos.le, Real.rpow_neg hy_pos.le, div_eq_mul_inv]
            _ ≤ Bp / ‖y‖ ^ p :=
                div_le_div_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hy_pos.le p)
      calc 2 * C / ‖Φ.symm (t, y)‖ ^ p = (2 * C) * (1 / ‖Φ.symm (t, y)‖ ^ p) := by ring
        _ ≤ (2 * C) * (Bp / ‖y‖ ^ p) := by gcongr
        _ = 2 * C * Bp / ‖y‖ ^ p := by ring
    · rw [Set.indicator_of_notMem hmem]; exact bot_le
  rw [← hΦ_mp.symm.lintegral_comp_emb Φ.symm.measurableEmbedding]
  calc ∫⁻ w : ℝ × Euc m, E.indicator (fun z ↦ ENNReal.ofReal (2 * C / ‖z‖ ^ p)) (Φ.symm w)
      ≤ ∫⁻ w : ℝ × Euc m, Sprod.indicator (fun w ↦ ENNReal.ofReal (2 * C * Bp / ‖w.2‖ ^ p)) w :=
        lintegral_mono hdom_prod
    _ = ∫⁻ y : Euc m, ∫⁻ t : ℝ,
          Sprod.indicator (fun w ↦ ENNReal.ofReal (2 * C * Bp / ‖w.2‖ ^ p)) (t, y) := by
        have hmeas_ind : Measurable (Sprod.indicator
            (fun w : ℝ × Euc m ↦ ENNReal.ofReal (2 * C * Bp / ‖w.2‖ ^ p))) :=
          (ENNReal.measurable_ofReal.comp (measurable_const.div
            ((continuous_norm.measurable.comp measurable_snd).pow_const _))).indicator hSprod_meas
        exact lintegral_prod_symm _ hmeas_ind.aemeasurable
    _ = ∫⁻ y in Metric.ball (0 : Euc m) γ,
          ENNReal.ofReal (4 * C * Bp * D * ‖y‖ ^ ((α + β - 2) - ((m : ℝ) - 1))) := by
        rw [← lintegral_indicator measurableSet_ball]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_ne_zero hm] with y hy0
        by_cases hyb : y ∈ Metric.ball (0 : Euc m) γ
        · rw [Set.indicator_of_mem hyb]
          set a := D * ‖y‖ ^ (1 + β)
          have hslice : (fun t : ℝ ↦
              Sprod.indicator (fun w ↦ ENNReal.ofReal (2 * C * Bp / ‖w.2‖ ^ p)) (t, y)) =
              (Set.Icc (-a) a).indicator (fun _ ↦ ENNReal.ofReal (2 * C * Bp / ‖y‖ ^ p)) := by
            ext t
            have hiff : (t, y) ∈ Sprod ↔ t ∈ Set.Icc (-a) a := by
              simp only [Sprod, Set.mem_ofPred_eq, hyb, true_and, Set.mem_Icc, abs_le, a]
            by_cases ht : t ∈ Set.Icc (-a) a
            · rw [Set.indicator_of_mem (hiff.mpr ht), Set.indicator_of_mem ht]
            · rw [Set.indicator_of_notMem (mt hiff.mp ht), Set.indicator_of_notMem ht]
          rw [hslice, lintegral_indicator measurableSet_Icc, setLIntegral_const,
            Real.volume_Icc, sub_neg_eq_add, ← two_mul,
            ← ENNReal.ofReal_mul (div_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg y) _))]
          congr 1
          have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
          calc 2 * C * Bp / ‖y‖ ^ p * (2 * (D * ‖y‖ ^ (1 + β)))
              = 4 * C * Bp * D * (‖y‖ ^ (1 + β) / ‖y‖ ^ p) := by ring
            _ = 4 * C * Bp * D * ‖y‖ ^ ((α + β - 2) - ((m : ℝ) - 1)) := by
                rw [← Real.rpow_sub hy_pos]; congr 2; dsimp only [p]; push_cast; ring
        · rw [Set.indicator_of_notMem hyb]
          have hzero : ∀ t : ℝ,
              Sprod.indicator (fun w ↦ ENNReal.ofReal (2 * C * Bp / ‖w.2‖ ^ p)) (t, y) = 0 :=
            fun t ↦ Set.indicator_of_notMem (fun (h : (t, y) ∈ Sprod) ↦ hyb h.1) _
          simp [hzero]
    _ = ENNReal.ofReal ((4 * C * Bp * D * Svol / (α + β - 1)) * γ ^ (α + β - 1)) := by
        rw [lintegral_ball_const_mul_rpow_eq hm (by positivity) (by linarith) hγ_pos]
        congr 1; have hadd : (α + β - 2) + 1 = α + β - 1 := by ring
        rw [hadd]; dsimp only [Svol]; ring

/-- Uniform small-ball tangential radial cancellation bound on a bounded $C^{1,\beta}$ open set
(`n ≥ 1`, `β > 0`, `α + β > 1`). The constant `K` and threshold `γ₀` depend only on `Ω`, `α`, `β`,
and `C`, uniformly over all radii `γ ∈ (0, γ₀)`, radial profiles `ψ`, boundary points
`x ∈ frontier Ω`, and tangent vectors `e ⊥ outwardNormal Ω x` with `‖e‖ ≤ 1`. -/
theorem uniform_smallBall_tangential_radial_bound {n : ℕ} (hn : 1 ≤ n) {α β C : ℝ}
    (hβ : 0 < β) (hαβ : 1 < α + β) (hC : 0 ≤ C)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1HolderBoundedOpen n β Ω) :
    ∃ γ₀ > 0, ∃ K ≥ 0, ∀ γ ∈ Set.Ioo (0 : ℝ) γ₀, ∀ ψ : ℝ → ℝ,
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦ ψ ‖z‖) (Metric.ball 0 γ) volume →
      (∀ t ∈ Set.Ioo (0 : ℝ) γ, |ψ t| ≤ C / t ^ ((n : ℝ) + 1 - α)) →
      ∀ x ∈ frontier Ω, ∀ e : EuclideanSpace ℝ (Fin n),
        ‖e‖ ≤ 1 → inner ℝ e (outwardNormal Ω x) = 0 →
        |∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) γ,
          signedIndicator Ω (x - z) * ψ ‖z‖ * (inner ℝ z e / ‖z‖)| ≤
          K * γ ^ (α + β - 1) := by
  have hΩ_c1 : IsC1BoundedOpen n Ω := IsC1HolderBoundedOpen.isC1BoundedOpen hΩ
  have hΩ_meas : MeasurableSet Ω := isC1BoundedOpen_measurableSet hΩ_c1
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · refine ⟨1, zero_lt_one, 0, le_rfl, fun γ _ ψ _ _ x hx e _ he_orth ↦ ?_⟩
    have hν : ‖outwardNormal Ω x‖ = 1 := norm_outwardNormal hΩ_c1 hx
    have he0 : e = 0 := by
      ext i; rw [Subsingleton.elim i 0]
      have hν0 : outwardNormal Ω x 0 ≠ 0 := fun h0 ↦ by
        have : outwardNormal Ω x = 0 := by ext j; rw [Subsingleton.elim j 0]; exact h0
        simp [this] at hν
      have hinner : inner ℝ e (outwardNormal Ω x) = e 0 * outwardNormal Ω x 0 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [hinner] at he_orth
      exact (mul_eq_zero.mp he_orth).resolve_right hν0
    simp [he0]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    obtain ⟨r₀, hr₀, A, _, hcone⟩ := exists_uniform_c1Holder_cone hβ hΩ
    set A' : ℝ := max A 1
    have hA'_pos : 0 < A' := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
    have hA_le : A ≤ A' := le_max_left A 1
    set γ₀ : ℝ := min r₀ ((2 * A')⁻¹ ^ β⁻¹)
    set p : ℝ := ((m + 1 : ℕ) : ℝ) + 1 - α
    set Bp : ℝ := max 1 ((2 : ℝ) ^ (-p))
    set D : ℝ := A' * (2 : ℝ) ^ (1 + β)
    set Svol : ℝ := (Measure.toSphere (volume : Measure (Euc m)) Set.univ).toReal
    set K : ℝ := 2 * C * Bp * D * Svol / (α + β - 1)
    have hK_nn : 0 ≤ K := by
      have : 0 < α + β - 1 := by linarith
      have : 0 < Bp := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have : 0 < D := mul_pos hA'_pos (Real.rpow_pos_of_pos two_pos _)
      have : 0 ≤ Svol := ENNReal.toReal_nonneg
      positivity
    refine ⟨γ₀, lt_min hr₀ (Real.rpow_pos_of_pos (by positivity) _), K, hK_nn,
      fun γ hγ ψ hψ_int hψ_bd x hx e he_norm he_orth ↦ ?_⟩
    set ν := outwardNormal Ω x
    have hν : ‖ν‖ = 1 := norm_outwardNormal hΩ_c1 hx
    let S : Euc (m + 1) ≃ₗᵢ[ℝ] Euc (m + 1) :=
      (reflectLinearEquiv ν hν).trans (LinearIsometryEquiv.neg ℝ)
    have hS_apply : ∀ z, S z = (2 * inner ℝ z ν) • ν - z := fun z ↦ by simp [S, reflectLinear_def]
    have hS_norm : ∀ z, ‖S z‖ = ‖z‖ := fun z ↦ S.norm_map z
    have hS_inner_ν : ∀ z, inner ℝ (S z) ν = inner ℝ z ν := fun z ↦ by
      rw [hS_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow,
        mul_one]; ring
    have hS_inner_e : ∀ z, inner ℝ (S z) e = -inner ℝ z e := fun z ↦ by
      have hνe : inner ℝ ν e = 0 := by rw [real_inner_comm]; exact he_orth
      rw [hS_apply, inner_sub_left, real_inner_smul_left, hνe, mul_zero, zero_sub]
    set F : Euc (m + 1) → ℝ := fun z ↦ signedIndicator Ω (x - z) * ψ ‖z‖ * (inner ℝ z e / ‖z‖)
    have hF_int : IntegrableOn F (Metric.ball 0 γ) volume :=
      integrableOn_tangential_radial_integrand hΩ_meas hψ_int x e he_norm
    have hFS_eq : ∀ z, F (S z) = -signedIndicator Ω (x - S z) * ψ ‖z‖ * (inner ℝ z e / ‖z‖) :=
      fun z ↦ by simp only [F, hS_norm, hS_inner_e, neg_div]; ring
    have hS_pre : S ⁻¹' Metric.ball (0 : Euc (m + 1)) γ = Metric.ball 0 γ := by ext z; simp
    have hFS_int : IntegrableOn (fun z ↦ F (S z)) (Metric.ball 0 γ) volume := by
      rw [← hS_pre]
      exact (S.measurePreserving.integrableOn_comp_preimage S.toHomeomorph.measurableEmbedding).mpr
        hF_int
    have hchg : ∫ z in Metric.ball 0 γ, F z = ∫ z in Metric.ball 0 γ, F (S z) := by
      have hS_ball : S '' Metric.ball (0 : Euc (m + 1)) γ = Metric.ball 0 γ := by simp
      conv_lhs => rw [← hS_ball]
      exact S.measurePreserving.setIntegral_image_emb S.toHomeomorph.measurableEmbedding F _
    have htwo : 2 * ∫ z in Metric.ball 0 γ, F z = ∫ z in Metric.ball 0 γ, (F z + F (S z)) := by
      rw [integral_add hF_int hFS_int, ← hchg]; ring
    set E : Set (Euc (m + 1)) :=
      {z ∈ Metric.ball (0 : Euc (m + 1)) γ | z ≠ 0 ∧ |inner ℝ z ν| ≤ A' * ‖z‖ ^ (1 + β)}
    have hlint_le_E :
        ∫⁻ z in Metric.ball (0 : Euc (m + 1)) γ, ‖F z + F (S z)‖ₑ ≤
          ∫⁻ z, E.indicator (fun w ↦ ENNReal.ofReal (2 * C / ‖w‖ ^ p)) z := by
      rw [← lintegral_indicator measurableSet_ball]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_ne_zero (by omega : 1 ≤ m + 1)] with z hz0
      by_cases hzb : z ∈ Metric.ball (0 : Euc (m + 1)) γ
      · rw [Set.indicator_of_mem hzb]
        have hz_lt : ‖z‖ < γ := by simpa [Metric.mem_ball, dist_zero_right] using hzb
        have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        by_cases hslab : |inner ℝ z ν| ≤ A' * ‖z‖ ^ (1 + β)
        · rw [Set.indicator_of_mem (show z ∈ E from ⟨hzb, hz0, hslab⟩), Real.eNorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          have hfac : F z + F (S z) =
              (signedIndicator Ω (x - z) - signedIndicator Ω (x - S z)) *
                ψ ‖z‖ * (inner ℝ z e / ‖z‖) := by rw [hFS_eq]; simp only [F]; ring
          rw [hfac, abs_mul, abs_mul]
          have hsig : |signedIndicator Ω (x - z) - signedIndicator Ω (x - S z)| ≤ 2 := by
            calc _ ≤ |signedIndicator Ω (x - z)| + |signedIndicator Ω (x - S z)| := abs_sub _ _
              _ = 2 := by rw [abs_signedIndicator, abs_signedIndicator]; norm_num
          calc _ ≤ |signedIndicator Ω (x - z) - signedIndicator Ω (x - S z)| * |ψ ‖z‖| :=
                mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                  (abs_inner_div_norm_le_one he_norm z)
            _ ≤ 2 * (C / ‖z‖ ^ p) :=
                mul_le_mul hsig (hψ_bd ‖z‖ ⟨hz_pos, hz_lt⟩) (abs_nonneg _) (by norm_num)
            _ = 2 * C / ‖z‖ ^ p := by ring
        · push Not at hslab
          rw [Set.indicator_of_notMem (fun (h : z ∈ E) ↦ not_lt_of_ge h.2.2 hslab)]
          have hz_r0 : ‖z‖ < r₀ := lt_of_lt_of_le (lt_trans hz_lt hγ.2) (min_le_left _ _)
          have hSz_r0 : ‖S z‖ < r₀ := by rwa [hS_norm]
          have hsig_eq : signedIndicator Ω (x - z) = signedIndicator Ω (x - S z) := by
            rcases lt_abs.mp hslab with hgt | hlt
            · have hgt' : A * ‖z‖ ^ (1 + β) < inner ℝ z ν :=
                lt_of_le_of_lt (mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg hz_pos.le _)) hgt
              simp [(hcone x hx z hz_r0).1 hgt',
                (hcone x hx (S z) hSz_r0).1 (by rwa [hS_norm, hS_inner_ν])]
            · have hlt' : inner ℝ z ν < -(A * ‖z‖ ^ (1 + β)) :=
                lt_of_lt_of_le (by linarith)
                  (neg_le_neg (mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg hz_pos.le _)))
              simp [(hcone x hx z hz_r0).2 hlt',
                (hcone x hx (S z) hSz_r0).2 (by rwa [hS_norm, hS_inner_ν])]
          have hzero : F z + F (S z) = 0 := by rw [hFS_eq, ← hsig_eq]; simp only [F]; ring
          simp [hzero]
      · rw [Set.indicator_of_notMem hzb]; exact bot_le
    have hE_le := lintegral_thinSlab_le hm (α := α) hβ hαβ hC hA'_pos hγ.1
      (hγ.2.le.trans (min_le_right _ _)) hν
    dsimp only at hE_le
    have h2K : (4 * C * Bp * D * Svol / (α + β - 1)) * γ ^ (α + β - 1) =
        2 * K * γ ^ (α + β - 1) := by dsimp only [K]; ring
    rw [h2K] at hE_le
    have hnorm_two := norm_integral_ball_le_of_lintegral (f := fun z ↦ F z + F (S z))
      (mul_nonneg (mul_nonneg two_pos.le hK_nn) (Real.rpow_nonneg hγ.1.le _))
      (hF_int.aestronglyMeasurable.add hFS_int.aestronglyMeasurable) (hlint_le_E.trans hE_le)
    rw [← htwo, abs_mul, abs_of_pos two_pos] at hnorm_two
    linarith

/-- Uniform small-ball radial bound in the integrable-gradient regime `α > 1` on any bounded $C^1$
open set (`n ≥ 1`), with decay `K * γ ^ (α - 1)`. -/
theorem uniform_smallBall_tangential_radial_bound_of_gt_one {n : ℕ} (hn : 1 ≤ n) {α C : ℝ}
    (hα : 1 < α) (hC : 0 ≤ C)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1BoundedOpen n Ω) :
    ∃ K ≥ 0, ∀ γ > 0, ∀ ψ : ℝ → ℝ,
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦ ψ ‖z‖) (Metric.ball 0 γ) volume →
      (∀ t ∈ Set.Ioo (0 : ℝ) γ, |ψ t| ≤ C / t ^ ((n : ℝ) + 1 - α)) →
      ∀ x e : EuclideanSpace ℝ (Fin n), ‖e‖ ≤ 1 →
        |∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) γ,
          signedIndicator Ω (x - z) * ψ ‖z‖ * (inner ℝ z e / ‖z‖)| ≤
          K * γ ^ (α - 1) := by
  set Svol : ℝ := (Measure.toSphere (volume : Measure (Euc n)) Set.univ).toReal
  set K : ℝ := C * Svol / (α - 1)
  have hK_nn : 0 ≤ K := by
    have : 0 < α - 1 := by linarith
    have : 0 ≤ Svol := ENNReal.toReal_nonneg
    positivity
  refine ⟨K, hK_nn, fun γ hγ ψ hψ_int hψ_bd x e he_norm ↦ ?_⟩
  set F : Euc n → ℝ := fun z ↦ signedIndicator Ω (x - z) * ψ ‖z‖ * (inner ℝ z e / ‖z‖)
  have hF_int := integrableOn_tangential_radial_integrand (isC1BoundedOpen_measurableSet hΩ)
    hψ_int x e he_norm
  refine norm_integral_ball_le_of_lintegral (mul_nonneg hK_nn (Real.rpow_nonneg hγ.le _))
    hF_int.aestronglyMeasurable ?_
  calc ∫⁻ z in Metric.ball (0 : Euc n) γ, ‖F z‖ₑ
      ≤ ∫⁻ z in Metric.ball (0 : Euc n) γ,
          ENNReal.ofReal (C * ‖z‖ ^ ((α - 2) - ((n : ℝ) - 1))) := by
        refine lintegral_mono_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_ball).mpr ((ae_ne_zero hn).mono fun z hz _ ↦
          hz), ae_restrict_mem measurableSet_ball] with z hz0 hzb
        have hz_lt : ‖z‖ < γ := by simpa [Metric.mem_ball, dist_zero_right] using hzb
        have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        rw [Real.eNorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        have hFabs : |F z| ≤ |ψ ‖z‖| := by
          simp only [F, abs_mul, abs_signedIndicator, one_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (abs_inner_div_norm_le_one he_norm z)
        calc |F z| ≤ C / ‖z‖ ^ ((n : ℝ) + 1 - α) := hFabs.trans (hψ_bd ‖z‖ ⟨hz_pos, hz_lt⟩)
          _ = C * ‖z‖ ^ ((α - 2) - ((n : ℝ) - 1)) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg hz_pos.le]; congr 2; ring
    _ = ENNReal.ofReal (K * γ ^ (α - 1)) := by
        rw [lintegral_ball_const_mul_rpow_eq hn hC (by linarith) hγ]
        congr 1; have hadd : (α - 2) + 1 = α - 1 := by ring
        rw [hadd]; dsimp only [K, Svol]; ring

end SmallBallEstimates

/-! ### 3. Smooth kernel integrability and unified $C^1(\partial\Omega)$ convergence -/

section UnifiedConvergence

private lemma continuousOn_deriv_Ioi_of_contDiffOn_Ici {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Set.Ici 0)) : ContinuousOn (deriv ψ) (Set.Ioi 0) :=
  ((hψ.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono
    Set.Ioi_subset_Ici_self).congr fun _u hu ↦
      (derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioi.mem_nhds hu)
        Set.Ioi_subset_Ici_self)).symm

private lemma deriv_eq_derivWithin_Ici_of_pos {ψ : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    deriv ψ t = derivWithin ψ (Set.Ici 0) t :=
  (derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht)
    Set.Ioi_subset_Ici_self)).symm

private lemma global_approx_pointwise_bounds {n : ℕ} {α α₁ : ℝ} {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ}
    (hφ : IsGlobalDecreasingKernel n α α₁ φ) (happrox : IsSmoothKernelApprox n α α₁ φ φ_eps) :
    ∃ C C₂ : ℝ, 0 ≤ C ∧ 0 ≤ C₂ ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0,
        |φ_eps ε t| ≤ C / t ^ ((n : ℝ) - α) ∧ |φ t| ≤ C / t ^ ((n : ℝ) - α)) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0,
        |deriv (φ_eps ε) t| ≤ C₂ / t ^ ((n : ℝ) + 1 - α)) := by
  rw [isGlobalDecreasingKernel_def] at hφ; rw [isSmoothKernelApprox_def] at happrox
  obtain ⟨_, _, _, hφnn, _, C₁, hC₁, hφbd⟩ := hφ
  obtain ⟨_, hnn, ⟨C₂, hC₂, hbd⟩, _, _⟩ := happrox
  refine ⟨max C₁ C₂, C₂, le_trans hC₁.le (le_max_left _ _), hC₂.le, fun ε hε t ht ↦ ⟨?_, ?_⟩,
    fun ε hε t ht ↦ ?_⟩
  · have h1 := hbd ε hε t ht
    have h2_nn : 0 ≤ max (t ^ ((n : ℝ) - α + 1)) (t ^ ((n : ℝ) + α₁ + 1)) * |deriv (φ_eps ε) t| :=
      mul_nonneg (le_trans (Real.rpow_nonneg ht.le _) (le_max_left _ _)) (abs_nonneg _)
    rw [abs_of_nonneg (hnn ε hε.1 t ht.le).1, le_div_iff₀ (Real.rpow_pos_of_pos ht _), mul_comm]
    exact ((mul_le_mul_of_nonneg_right (le_max_left _ _) (hnn ε hε.1 t ht.le).1).trans
      (by linarith)).trans (le_max_right C₁ C₂)
  · rw [abs_of_nonneg (hφnn t ht)]
    exact ((hφbd t ht).1.trans (min_le_left _ _)).trans
      (div_le_div_of_nonneg_right (le_max_left C₁ C₂) (Real.rpow_nonneg ht.le _))
  · have h1 := hbd ε hε t ht
    have h1_nn : 0 ≤ max (t ^ ((n : ℝ) - α)) (t ^ ((n : ℝ) + α₁)) * φ_eps ε t :=
      mul_nonneg (le_trans (Real.rpow_nonneg ht.le _) (le_max_left _ _)) (hnn ε hε.1 t ht.le).1
    rw [le_div_iff₀ (Real.rpow_pos_of_pos ht _), mul_comm,
      show (n : ℝ) + 1 - α = (n : ℝ) - α + 1 by ring]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)).trans (by linarith)

private lemma compact_approx_pointwise_bounds {n : ℕ} {r α : ℝ} {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ}
    (hφ : IsCompactSmoothDecreasingKernel n r α φ)
    (happrox : IsCompactSmoothKernelApprox n r α φ φ_eps) :
    ∃ C C₂ : ℝ, 0 ≤ C ∧ 0 ≤ C₂ ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0,
        |φ_eps ε t| ≤ C / t ^ ((n : ℝ) - α) ∧ |φ t| ≤ C / t ^ ((n : ℝ) - α)) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0,
        |deriv (φ_eps ε) t| ≤ C₂ / t ^ ((n : ℝ) + 1 - α)) := by
  rw [isCompactSmoothDecreasingKernel_def] at hφ; rw [isCompactSmoothKernelApprox_def] at happrox
  obtain ⟨_, _, _, hφnn, _, _, C₁, hC₁, hφbd⟩ := hφ
  obtain ⟨_, hnn, _, ⟨C₂, hC₂, hbd⟩, _, _⟩ := happrox
  refine ⟨max C₁ C₂, C₂, le_trans hC₁.le (le_max_left _ _), hC₂.le, fun ε hε t ht ↦ ⟨?_, ?_⟩,
    fun ε hε t ht ↦ ?_⟩
  · have h1 := hbd ε hε t ht
    have h2_nn : 0 ≤ t ^ ((n : ℝ) - α + 1) * |deriv (φ_eps ε) t| :=
      mul_nonneg (Real.rpow_nonneg ht.le _) (abs_nonneg _)
    rw [abs_of_nonneg (hnn ε hε.1 t ht.le).1, le_div_iff₀ (Real.rpow_pos_of_pos ht _), mul_comm]
    exact (by linarith : t ^ ((n : ℝ) - α) * φ_eps ε t ≤ C₂).trans (le_max_right C₁ C₂)
  · rw [abs_of_nonneg (hφnn t ht)]
    exact (hφbd t ht).1.trans
      (div_le_div_of_nonneg_right (le_max_left C₁ C₂) (Real.rpow_nonneg ht.le _))
  · have h1 := hbd ε hε t ht
    have h1_nn : 0 ≤ t ^ ((n : ℝ) - α) * φ_eps ε t :=
      mul_nonneg (Real.rpow_nonneg ht.le _) (hnn ε hε.1 t ht.le).1
    rw [le_div_iff₀ (Real.rpow_pos_of_pos ht _), mul_comm,
      show (n : ℝ) + 1 - α = (n : ℝ) - α + 1 by ring]
    linarith

private lemma isSmoothKernelApprox_integrable_and_deriv {n : ℕ} (hn : 1 ≤ n)
    {α α₁ : ℝ} (hα : 0 < α) (hα₁ : 0 < α₁) {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ}
    (happrox : IsSmoothKernelApprox n α α₁ φ φ_eps) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun z : Euc n ↦ φ_eps ε ‖z‖) volume ∧
      Integrable (fun z : Euc n ↦ deriv (φ_eps ε) ‖z‖) volume := by
  rw [isSmoothKernelApprox_def] at happrox
  obtain ⟨hcd, hnn, ⟨C, hC, hbd⟩, _, _⟩ := happrox
  have hcd1 : ContDiffOn ℝ 1 (φ_eps ε) (Set.Ici 0) :=
    (hcd ε hε.1).of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  constructor
  · refine integrable_radial_of_bounds hn hα hα₁ (hcd1.continuousOn.mono Set.Ioi_subset_Ici_self)
      (C := C) fun t ht ↦ ?_
    have h1 := hbd ε hε t ht
    have h2_nn : 0 ≤ max (t ^ ((n : ℝ) - α + 1)) (t ^ ((n : ℝ) + α₁ + 1)) * |deriv (φ_eps ε) t| :=
      mul_nonneg (le_trans (Real.rpow_nonneg ht.le _) (le_max_left _ _)) (abs_nonneg _)
    have hterm1 : max (t ^ ((n : ℝ) - α)) (t ^ ((n : ℝ) + α₁)) * φ_eps ε t ≤ C := by linarith
    rw [abs_of_nonneg (hnn ε hε.1 t ht.le).1]
    exact le_min
      (by rw [le_div_iff₀ (Real.rpow_pos_of_pos ht _), mul_comm]
          exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (hnn ε hε.1 t ht.le).1).trans hterm1)
      (by rw [le_div_iff₀ (Real.rpow_pos_of_pos ht _), mul_comm]
          exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (hnn ε hε.1 t ht.le).1).trans hterm1)
  · obtain ⟨M, hM_nn, hM⟩ := bdd_on_Icc_of_continuousOn zero_le_one
      ((hcd1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono fun t ht ↦ ht.1)
    refine integrable_radial_of_bounds hn zero_lt_one (by linarith : 0 < α₁ + 1)
      (continuousOn_deriv_Ioi_of_contDiffOn_Ici hcd1) (C := max M C) fun t ht ↦ ?_
    by_cases ht1 : t ≤ 1
    · have hdt : |deriv (φ_eps ε) t| ≤ M := by
        rw [deriv_eq_derivWithin_Ici_of_pos ht]; exact hM t ⟨ht.le, ht1⟩
      exact le_min
        (by rw [le_div_iff₀ (Real.rpow_pos_of_pos ht _)]
            exact (mul_le_mul hdt (Real.rpow_le_one ht.le ht1 hn1)
              (Real.rpow_nonneg ht.le _) hM_nn).trans (by rw [mul_one]; exact le_max_left _ _))
        (by rw [le_div_iff₀ (Real.rpow_pos_of_pos ht _)]
            exact (mul_le_mul hdt (Real.rpow_le_one ht.le ht1 (by positivity))
              (Real.rpow_nonneg ht.le _) hM_nn).trans (by rw [mul_one]; exact le_max_left _ _))
    · push Not at ht1
      have h1 := hbd ε hε t ht
      have h1_nn : 0 ≤ max (t ^ ((n : ℝ) - α)) (t ^ ((n : ℝ) + α₁)) * φ_eps ε t :=
        mul_nonneg (le_trans (Real.rpow_nonneg ht.le _) (le_max_left _ _)) (hnn ε hε.1 t ht.le).1
      have hd_tail : |deriv (φ_eps ε) t| ≤ C / t ^ ((n : ℝ) + (α₁ + 1)) := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos ht _), mul_comm,
          show (n : ℝ) + (α₁ + 1) = (n : ℝ) + α₁ + 1 by ring]
        exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)).trans (by linarith)
      exact le_min
        (hd_tail.trans ((div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos ht _)
          (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith))).trans
            (div_le_div_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _))))
        (hd_tail.trans (div_le_div_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _)))

private lemma integrable_radial_of_bdd_compact {n : ℕ} (hn : 1 ≤ n) {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) {f : ℝ → ℝ} (hcont : ContinuousOn f (Set.Ioi 0))
    (hbdd : ∀ t ∈ Set.Ioo (0 : ℝ) R, |f t| ≤ M) (hzero : ∀ t ≥ R, f t = 0) :
    Integrable (fun z : Euc n ↦ f ‖z‖) volume := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set K : ℝ := M * max (R ^ ((n : ℝ) - 1)) (R ^ ((n : ℝ) + 1))
  have hK_nn : 0 ≤ K := mul_nonneg hM (le_trans (Real.rpow_nonneg hR.le _) (le_max_left _ _))
  refine integrable_radial_of_bounds hn zero_lt_one zero_lt_one hcont (C := K) fun t ht ↦ ?_
  by_cases htR : t < R
  · exact le_min
      (by rw [le_div_iff₀ (Real.rpow_pos_of_pos ht _)]
          exact (mul_le_mul (hbdd t ⟨ht, htR⟩) (Real.rpow_le_rpow ht.le htR.le hn1)
            (Real.rpow_nonneg ht.le _) hM).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hM))
      (by rw [le_div_iff₀ (Real.rpow_pos_of_pos ht _)]
          exact (mul_le_mul (hbdd t ⟨ht, htR⟩) (Real.rpow_le_rpow ht.le htR.le (by positivity))
            (Real.rpow_nonneg ht.le _) hM).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hM))
  · push Not at htR; rw [hzero t htR, abs_zero]
    exact le_min (div_nonneg hK_nn (Real.rpow_nonneg ht.le _))
      (div_nonneg hK_nn (Real.rpow_nonneg ht.le _))

private lemma isCompactSmoothKernelApprox_integrable_and_deriv {n : ℕ} (hn : 1 ≤ n)
    {r α : ℝ} (hr : 0 < r) {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ}
    (happrox : IsCompactSmoothKernelApprox n r α φ φ_eps) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun z : Euc n ↦ φ_eps ε ‖z‖) volume ∧
      Integrable (fun z : Euc n ↦ deriv (φ_eps ε) ‖z‖) volume := by
  rw [isCompactSmoothKernelApprox_def] at happrox
  obtain ⟨hcd, _, hsupp, _, _, _⟩ := happrox
  have hcd1 : ContDiffOn ℝ 1 (φ_eps ε) (Set.Ici 0) :=
    (hcd ε hε).of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  have hR : 0 < r + 1 := by linarith
  constructor
  · obtain ⟨M, hM_nn, hM⟩ := bdd_on_Icc_of_continuousOn hR.le
      (hcd1.continuousOn.mono fun t (ht : t ∈ Set.Icc 0 (r + 1)) ↦ ht.1)
    exact integrable_radial_of_bdd_compact hn hR hM_nn
      (hcd1.continuousOn.mono Set.Ioi_subset_Ici_self)
      (fun t ht ↦ hM t ⟨ht.1.le, ht.2.le⟩) (fun t ht ↦ hsupp ε hε t (by linarith))
  · obtain ⟨M, hM_nn, hM⟩ := bdd_on_Icc_of_continuousOn hR.le
      ((hcd1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono fun t ht ↦ ht.1)
    refine integrable_radial_of_bdd_compact hn hR hM_nn
      (continuousOn_deriv_Ioi_of_contDiffOn_Ici hcd1)
      (fun t ht ↦ by rw [deriv_eq_derivWithin_Ici_of_pos ht.1]; exact hM t ⟨ht.1.le, ht.2.le⟩)
      (fun t ht ↦ ?_)
    have heq : φ_eps ε =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (by linarith : r < t)] with s hs; exact hsupp ε hε s hs.le
    rw [heq.deriv_eq, deriv_const]

/-- Explicit integral formula for directional derivatives of the smooth-kernel nonlocal curvature
associated with a globally supported smooth kernel approximation (`ε ∈ (0, 1)`). -/
theorem IsSmoothKernelApprox.inner_gradient_nonlocalCurvature {n : ℕ} (hn : 1 ≤ n)
    {α α₁ : ℝ} {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ}
    (hφ : IsGlobalDecreasingKernel n α α₁ φ) (happrox : IsSmoothKernelApprox n α α₁ φ φ_eps)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (x e : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (gradient (nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖) Ω) x) e =
      ∫ y, signedIndicator Ω y * deriv (φ_eps ε) ‖x - y‖ * (inner ℝ (x - y) e / ‖x - y‖) := by
  have hφ' := isGlobalDecreasingKernel_def n α α₁ φ ▸ hφ
  have ⟨h1, h2⟩ := isSmoothKernelApprox_integrable_and_deriv hn hφ'.1 hφ'.2.1 happrox hε
  exact inner_gradient_nonlocalCurvature_smooth hn
    (((isSmoothKernelApprox_def _ _ _ _ _ ▸ happrox).1 ε hε.1).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))) h1 h2 hΩ x e

/-- Explicit integral formula for directional derivatives of the smooth-kernel nonlocal curvature
associated with a compactly supported smooth kernel approximation (`ε > 0`). -/
theorem IsCompactSmoothKernelApprox.inner_gradient_nonlocalCurvature {n : ℕ} (hn : 1 ≤ n)
    {r α : ℝ} {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ}
    (hφ : IsCompactSmoothDecreasingKernel n r α φ)
    (happrox : IsCompactSmoothKernelApprox n r α φ φ_eps)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    {ε : ℝ} (hε : 0 < ε) (x e : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (gradient (nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖) Ω) x) e =
      ∫ y, signedIndicator Ω y * deriv (φ_eps ε) ‖x - y‖ * (inner ℝ (x - y) e / ‖x - y‖) := by
  have hφ' := isCompactSmoothDecreasingKernel_def n r α φ ▸ hφ
  have ⟨h1, h2⟩ := isCompactSmoothKernelApprox_integrable_and_deriv hn hφ'.1 happrox hε
  exact inner_gradient_nonlocalCurvature_smooth hn
    (((isCompactSmoothKernelApprox_def _ _ _ _ _ ▸ happrox).1 ε hε).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))) h1 h2 hΩ x e

private lemma tendstoUniformlyOn_nonlocalCurvature_of_tail {n : ℕ} (hn : 1 ≤ n) {α C : ℝ}
    (hα : 0 < α) (hC : 0 ≤ C) {Ω : Set (Euc n)} (hΩ : MeasurableSet Ω)
    {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ} (hφ_int : Integrable (fun z : Euc n ↦ φ ‖z‖) volume)
    (hφe_int : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Integrable (fun z : Euc n ↦ φ_eps ε ‖z‖) volume)
    (heq_tail : ∀ ε > 0, ∀ t > ε, φ_eps ε t = φ t)
    (hval_bd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0,
      |φ_eps ε t| ≤ C / t ^ ((n : ℝ) - α) ∧ |φ t| ≤ C / t ^ ((n : ℝ) - α)) :
    TendstoUniformlyOn (fun ε ↦ nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖) Ω)
      (nonlocalCurvature (fun z ↦ φ ‖z‖) Ω) (𝓝[>] (0 : ℝ)) (frontier Ω) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  set Svol : ℝ := (Measure.toSphere (volume : Measure (Euc n)) Set.univ).toReal
  set M₀ : ℝ := 2 * C * Svol / α
  have hM₀_nn : 0 ≤ M₀ := by have : 0 ≤ Svol := ENNReal.toReal_nonneg; positivity
  have hlim : Tendsto (fun ε : ℝ ↦ M₀ * (2 * ε) ^ α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := tendsto_const_mul_rpow_zero (K := M₀ * (2 : ℝ) ^ α) hα
    refine h.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [Real.mul_rpow two_pos.le hε.le, mul_assoc])
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hlim.eventually (gt_mem_nhds hδ)] with ε hε hlt x _
  rw [dist_comm, Real.dist_eq]
  have hsub_eq : nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖) Ω x -
      nonlocalCurvature (fun z ↦ φ ‖z‖) Ω x =
      ∫ z in Metric.ball (0 : Euc n) (2 * ε),
        (φ_eps ε ‖z‖ - φ ‖z‖) * signedIndicator Ω (x - z) := by
    have hdiff : nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖) Ω x -
        nonlocalCurvature (fun z ↦ φ ‖z‖) Ω x =
        ∫ y, (φ_eps ε ‖x - y‖ - φ ‖x - y‖) * signedIndicator Ω (x - (x - y)) := by
      rw [nonlocalCurvature_def, nonlocalCurvature_def,
        ← integral_sub (integrable_kernel_mul_signedIndicator (hφe_int ε hε) hΩ x)
          (integrable_kernel_mul_signedIndicator hφ_int hΩ x)]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [sub_sub_cancel]; ring)
    rw [hdiff, integral_sub_left_eq_self
      (fun z ↦ (φ_eps ε ‖z‖ - φ ‖z‖) * signedIndicator Ω (x - z)) x]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_).symm
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hz
    rw [heq_tail ε hε.1 ‖z‖ (by linarith [hε.1]), sub_self, zero_mul]
  rw [hsub_eq]
  have hint_diff : IntegrableOn
      (fun z : Euc n ↦ (φ_eps ε ‖z‖ - φ ‖z‖) * signedIndicator Ω (x - z))
      (Metric.ball 0 (2 * ε)) volume := by
    have h1 : Integrable (fun z ↦ φ_eps ε ‖z‖ - φ ‖z‖) volume := (hφe_int ε hε).sub hφ_int
    refine Integrable.mono h1.integrableOn (h1.integrableOn.aestronglyMeasurable.mul
      ((measurable_signedIndicator hΩ).comp (measurable_const.sub measurable_id)
        |>.aestronglyMeasurable)) (ae_of_all _ fun z ↦ by rw [norm_mul, norm_signedIndicator,
          mul_one])
  refine lt_of_le_of_lt (norm_integral_ball_le_of_lintegral
    (mul_nonneg hM₀_nn (Real.rpow_nonneg (by linarith [hε.1]) _))
    hint_diff.aestronglyMeasurable ?_) hlt
  calc ∫⁻ z in Metric.ball (0 : Euc n) (2 * ε),
        ‖(φ_eps ε ‖z‖ - φ ‖z‖) * signedIndicator Ω (x - z)‖ₑ
      ≤ ∫⁻ z in Metric.ball (0 : Euc n) (2 * ε),
          ENNReal.ofReal ((2 * C) * ‖z‖ ^ ((α - 1) - ((n : ℝ) - 1))) := by
        refine lintegral_mono_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_ball).mpr
          ((ae_ne_zero hn).mono fun z hz _ ↦ hz)] with z hz0
        have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        rw [Real.eNorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_mul, abs_signedIndicator, mul_one]
        have hbd_z := hval_bd ε hε ‖z‖ hz_pos
        calc |φ_eps ε ‖z‖ - φ ‖z‖| ≤ |φ_eps ε ‖z‖| + |φ ‖z‖| := abs_sub _ _
          _ ≤ C / ‖z‖ ^ ((n : ℝ) - α) + C / ‖z‖ ^ ((n : ℝ) - α) := add_le_add hbd_z.1 hbd_z.2
          _ = 2 * C * ‖z‖ ^ ((α - 1) - ((n : ℝ) - 1)) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg hz_pos.le]; ring_nf
    _ = ENNReal.ofReal (M₀ * (2 * ε) ^ α) := by
        rw [lintegral_ball_const_mul_rpow_eq hn (by positivity) (by linarith) (by linarith [hε.1])]
        congr 1; simp only [M₀, Svol, sub_add_cancel]; ring

private lemma exists_tendstoUniformlyOn_of_uniform_cauchy {α β : Type*} [MetricSpace β]
    [CompleteSpace β] {s : Set α} {T : ℝ → α → β}
    (hcauchy : ∀ δ > 0, ∃ η > 0, ∀ ε₁ ∈ Set.Ioo (0 : ℝ) η, ∀ ε₂ ∈ Set.Ioo (0 : ℝ) η,
      ∀ x ∈ s, dist (T ε₁ x) (T ε₂ x) ≤ δ) :
    ∃ g : α → β, TendstoUniformlyOn T g (𝓝[>] (0 : ℝ)) s := by
  classical
  have hlim_pt : ∀ x ∈ s, ∃ l, Tendsto (fun ε ↦ T ε x) (𝓝[>] (0 : ℝ)) (𝓝 l) := by
    intro x hx
    have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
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

/-- Unified $C^1(\partial\Omega)$ convergence engine for smooth radial kernel approximations. -/
private theorem tendstoC1OnFrontier_of_smooth_approx {n : ℕ} (hn : 1 ≤ n) {α C : ℝ}
    (hα : 0 < α) (hC : 0 ≤ C) {Ω : Set (Euc n)} (hΩ : IsC1BoundedOpen n Ω)
    {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ} (hφ_int : Integrable (fun z : Euc n ↦ φ ‖z‖) volume)
    (hcd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ContDiffOn ℝ 1 (φ_eps ε) (Set.Ici 0))
    (hφe_int : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Integrable (fun z : Euc n ↦ φ_eps ε ‖z‖) volume)
    (hφe'_int : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Integrable (fun z : Euc n ↦ deriv (φ_eps ε) ‖z‖) volume)
    (heq_tail : ∀ ε > 0, ∀ t > ε, φ_eps ε t = φ t)
    (hval_bd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0,
      |φ_eps ε t| ≤ C / t ^ ((n : ℝ) - α) ∧ |φ t| ≤ C / t ^ ((n : ℝ) - α))
    (hsmall : ∀ δ > 0, ∃ γ > 0, ∀ ε₁ ∈ Set.Ioo (0 : ℝ) (min 1 (γ / 2)),
      ∀ ε₂ ∈ Set.Ioo (0 : ℝ) (min 1 (γ / 2)), ∀ x ∈ frontier Ω,
        ∀ e : Euc n, ‖e‖ ≤ 1 → inner ℝ e (outwardNormal Ω x) = 0 →
          |∫ z in Metric.ball (0 : Euc n) γ, signedIndicator Ω (x - z) *
            (deriv (φ_eps ε₁) ‖z‖ - deriv (φ_eps ε₂) ‖z‖) * (inner ℝ z e / ‖z‖)| ≤ δ) :
    TendstoC1OnFrontier Ω (fun ε ↦ nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖) Ω)
      (nonlocalCurvature (fun z ↦ φ ‖z‖) Ω) := by
  have hΩ_meas := isC1BoundedOpen_measurableSet hΩ
  set u_eps : ℝ → Euc n → ℝ := fun ε ↦ nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖) Ω
  have hcd_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContDiff ℝ 1 (u_eps ε) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact contDiff_nonlocalCurvature_smooth hn (hcd ε hε) (hφe_int ε hε) (hφe'_int ε hε) hΩ_meas
  have hC0 := tendstoUniformlyOn_nonlocalCurvature_of_tail hn hα hC hΩ_meas hφ_int hφe_int
    heq_tail hval_bd
  set T : ℝ → Euc n → Euc n := fun ε ↦ tangentialGradient Ω (u_eps ε)
  have hcauchy : ∀ δ > 0, ∃ η > 0, ∀ ε₁ ∈ Set.Ioo (0 : ℝ) η, ∀ ε₂ ∈ Set.Ioo (0 : ℝ) η,
      ∀ x ∈ frontier Ω, dist (T ε₁ x) (T ε₂ x) ≤ δ := by
    intro δ hδ
    obtain ⟨γ, hγ, hsm⟩ := hsmall δ hδ
    refine ⟨min 1 (γ / 2), lt_min zero_lt_one (by linarith), fun ε₁ hε₁ ε₂ hε₂ x hx ↦ ?_⟩
    have hε₁_01 : ε₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε₁.1, lt_of_lt_of_le hε₁.2 (min_le_left _ _)⟩
    have hε₂_01 : ε₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε₂.1, lt_of_lt_of_le hε₂.2 (min_le_left _ _)⟩
    have hdir_bd : ∀ e : Euc n, ‖e‖ ≤ 1 → inner ℝ e (outwardNormal Ω x) = 0 →
        |inner ℝ (T ε₁ x - T ε₂ x) e| ≤ δ := by
      intro e he_norm he_orth
      have hνe : inner ℝ (outwardNormal Ω x) e = 0 := by rw [real_inner_comm]; exact he_orth
      have hT_inner : ∀ w, inner ℝ (tangentialGradient Ω w x) e = inner ℝ (gradient w x) e :=
        fun w ↦ by
          rw [tangentialGradient_def, projTan_def, inner_sub_left, real_inner_smul_left, hνe,
            mul_zero, sub_zero]
      rw [inner_sub_left, hT_inner, hT_inner,
        inner_gradient_nonlocalCurvature_smooth hn (hcd ε₁ hε₁_01) (hφe_int ε₁ hε₁_01)
          (hφe'_int ε₁ hε₁_01) hΩ_meas x e,
        inner_gradient_nonlocalCurvature_smooth hn (hcd ε₂ hε₂_01) (hφe_int ε₂ hε₂_01)
          (hφe'_int ε₂ hε₂_01) hΩ_meas x e]
      have hint_e : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Integrable
          (fun y : Euc n ↦ signedIndicator Ω y * deriv (φ_eps ε) ‖x - y‖ *
            (inner ℝ (x - y) e / ‖x - y‖)) volume := fun ε hε ↦ by
        have hshift : Integrable (fun y ↦ deriv (φ_eps ε) ‖x - y‖) volume := by
          simpa [neg_sub] using ((hφe'_int ε hε).comp_neg).comp_sub_right x
        have hmeas_dir : Measurable (fun y : Euc n ↦ inner ℝ (x - y) e / ‖x - y‖) :=
          ((continuous_const.sub continuous_id).inner continuous_const).measurable.div
            (continuous_const.sub continuous_id).norm.measurable
        refine hshift.mono (((measurable_signedIndicator hΩ_meas).aestronglyMeasurable.mul
          hshift.aestronglyMeasurable).mul hmeas_dir.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
        rw [norm_mul, norm_mul, norm_signedIndicator, one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_inner_div_norm_le_one he_norm (x - y))
      rw [← integral_sub (hint_e ε₁ hε₁_01) (hint_e ε₂ hε₂_01)]
      have hcomb :
          ∫ y, (signedIndicator Ω y * deriv (φ_eps ε₁) ‖x - y‖ * (inner ℝ (x - y) e / ‖x - y‖) -
              signedIndicator Ω y * deriv (φ_eps ε₂) ‖x - y‖ * (inner ℝ (x - y) e / ‖x - y‖)) =
          ∫ z, signedIndicator Ω (x - z) *
            (deriv (φ_eps ε₁) ‖z‖ - deriv (φ_eps ε₂) ‖z‖) * (inner ℝ z e / ‖z‖) := by
        calc _ = ∫ y, signedIndicator Ω (x - (x - y)) *
                (deriv (φ_eps ε₁) ‖x - y‖ - deriv (φ_eps ε₂) ‖x - y‖) *
                (inner ℝ (x - y) e / ‖x - y‖) :=
              integral_congr_ae (ae_of_all _ fun y ↦ by simp only [sub_sub_cancel]; ring)
          _ = _ := integral_sub_left_eq_self (fun z ↦ signedIndicator Ω (x - z) *
                (deriv (φ_eps ε₁) ‖z‖ - deriv (φ_eps ε₂) ‖z‖) * (inner ℝ z e / ‖z‖)) x
      rw [hcomb]
      have houter_zero : ∀ z ∉ Metric.ball (0 : Euc n) γ, signedIndicator Ω (x - z) *
          (deriv (φ_eps ε₁) ‖z‖ - deriv (φ_eps ε₂) ‖z‖) * (inner ℝ z e / ‖z‖) = 0 := by
        intro z hz
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hz
        have hgt : max ε₁ ε₂ < ‖z‖ := max_lt
          (by linarith [lt_of_lt_of_le hε₁.2 (min_le_right _ _)])
          (by linarith [lt_of_lt_of_le hε₂.2 (min_le_right _ _)])
        have hEq : φ_eps ε₁ =ᶠ[𝓝 ‖z‖] φ_eps ε₂ := by
          filter_upwards [Ioi_mem_nhds hgt] with s hs
          rw [heq_tail ε₁ hε₁.1 s (lt_of_le_of_lt (le_max_left _ _) hs),
            heq_tail ε₂ hε₂.1 s (lt_of_le_of_lt (le_max_right _ _) hs)]
        rw [hEq.deriv_eq, sub_self, mul_zero, zero_mul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero houter_zero]
      exact hsm ε₁ hε₁ ε₂ hε₂ x hx e he_norm he_orth
    rw [dist_eq_norm]
    set v := T ε₁ x - T ε₂ x
    by_cases hv : v = 0
    · rw [hv, norm_zero]; exact hδ.le
    · have hv_orth : inner ℝ v (outwardNormal Ω x) = 0 := by
        simp only [v, T, tangentialGradient_def, inner_sub_left,
          inner_projTan_self (norm_outwardNormal hΩ hx), sub_self]
      set e := ‖v‖⁻¹ • v
      have he_norm : ‖e‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      have hinner_ve : inner ℝ v e = ‖v‖ := by
        simp only [e, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [norm_ne_zero_iff.mpr hv]
      have hbd := hdir_bd e he_norm (by simp [e, real_inner_smul_left, hv_orth])
      rwa [hinner_ve, abs_norm] at hbd
  obtain ⟨g, hCg⟩ := exists_tendstoUniformlyOn_of_uniform_cauchy hcauchy
  exact tendstoC1OnFrontier_of_uniform_tangentialGradient hΩ hcd_ev hC0 hCg

private lemma tendstoC1OnFrontier_of_c1Holder_bounds {n : ℕ} (hn : 1 ≤ n) {α β C C₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : 1 < α + β) (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂)
    {Ω : Set (Euc n)} (hΩ : IsC1HolderBoundedOpen n β Ω) {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ}
    (hφ_int : Integrable (fun z : Euc n ↦ φ ‖z‖) volume)
    (hcd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ContDiffOn ℝ 1 (φ_eps ε) (Set.Ici 0))
    (hφe_int : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Integrable (fun z : Euc n ↦ φ_eps ε ‖z‖) volume)
    (hφe'_int : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Integrable (fun z : Euc n ↦ deriv (φ_eps ε) ‖z‖) volume)
    (heq_tail : ∀ ε > 0, ∀ t > ε, φ_eps ε t = φ t)
    (hval_bd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0,
      |φ_eps ε t| ≤ C / t ^ ((n : ℝ) - α) ∧ |φ t| ≤ C / t ^ ((n : ℝ) - α))
    (hderiv_bd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0,
      |deriv (φ_eps ε) t| ≤ C₂ / t ^ ((n : ℝ) + 1 - α)) :
    TendstoC1OnFrontier Ω (fun ε ↦ nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖) Ω)
      (nonlocalCurvature (fun z ↦ φ ‖z‖) Ω) := by
  obtain ⟨γ₀, hγ₀, K, _, hbound⟩ := uniform_smallBall_tangential_radial_bound hn (α := α)
    (C := 2 * C₂) hβ hαβ (by linarith) hΩ
  refine tendstoC1OnFrontier_of_smooth_approx hn hα hC (IsC1HolderBoundedOpen.isC1BoundedOpen hΩ)
    hφ_int hcd hφe_int hφe'_int heq_tail hval_bd fun δ hδ ↦ ?_
  obtain ⟨γ, hγ_ioo, hγ_lt⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hγ₀)
    ((tendsto_const_mul_rpow_zero (K := K) (by linarith : 0 < α + β - 1)).eventually
      (gt_mem_nhds hδ))).exists
  refine ⟨γ, hγ_ioo.1, fun ε₁ hε₁ ε₂ hε₂ x hx e he_norm he_orth ↦ ?_⟩
  have hε₁' : ε₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε₁.1, lt_of_lt_of_le hε₁.2 (min_le_left _ _)⟩
  have hε₂' : ε₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε₂.1, lt_of_lt_of_le hε₂.2 (min_le_left _ _)⟩
  refine (hbound γ hγ_ioo (fun t ↦ deriv (φ_eps ε₁) t - deriv (φ_eps ε₂) t)
    ((hφe'_int ε₁ hε₁').sub (hφe'_int ε₂ hε₂')).integrableOn (fun t ht ↦ ?_)
    x hx e he_norm he_orth).trans hγ_lt.le
  calc |deriv (φ_eps ε₁) t - deriv (φ_eps ε₂) t|
      ≤ |deriv (φ_eps ε₁) t| + |deriv (φ_eps ε₂) t| := abs_sub _ _
    _ ≤ C₂ / t ^ ((n : ℝ) + 1 - α) + C₂ / t ^ ((n : ℝ) + 1 - α) :=
        add_le_add (hderiv_bd ε₁ hε₁' t ht.1) (hderiv_bd ε₂ hε₂' t ht.1)
    _ = 2 * C₂ / t ^ ((n : ℝ) + 1 - α) := by ring

private lemma tendstoC1OnFrontier_of_gt_one_bounds {n : ℕ} (hn : 1 ≤ n) {α C C₂ : ℝ}
    (hα : 1 < α) (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂) {Ω : Set (Euc n)} (hΩ : IsC1BoundedOpen n Ω)
    {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ} (hφ_int : Integrable (fun z : Euc n ↦ φ ‖z‖) volume)
    (hcd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ContDiffOn ℝ 1 (φ_eps ε) (Set.Ici 0))
    (hφe_int : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Integrable (fun z : Euc n ↦ φ_eps ε ‖z‖) volume)
    (hφe'_int : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Integrable (fun z : Euc n ↦ deriv (φ_eps ε) ‖z‖) volume)
    (heq_tail : ∀ ε > 0, ∀ t > ε, φ_eps ε t = φ t)
    (hval_bd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0,
      |φ_eps ε t| ≤ C / t ^ ((n : ℝ) - α) ∧ |φ t| ≤ C / t ^ ((n : ℝ) - α))
    (hderiv_bd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0,
      |deriv (φ_eps ε) t| ≤ C₂ / t ^ ((n : ℝ) + 1 - α)) :
    TendstoC1OnFrontier Ω (fun ε ↦ nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖) Ω)
      (nonlocalCurvature (fun z ↦ φ ‖z‖) Ω) := by
  obtain ⟨K, _, hbound⟩ :=
    uniform_smallBall_tangential_radial_bound_of_gt_one hn (C := 2 * C₂) hα (by linarith) hΩ
  refine tendstoC1OnFrontier_of_smooth_approx hn (by linarith) hC hΩ
    hφ_int hcd hφe_int hφe'_int heq_tail hval_bd fun δ hδ ↦ ?_
  obtain ⟨γ, hγ_pos, hγ_lt⟩ := (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ), 0 < γ)
    ((tendsto_const_mul_rpow_zero (K := K) (by linarith : 0 < α - 1)).eventually
      (gt_mem_nhds hδ))).exists
  refine ⟨γ, hγ_pos, fun ε₁ hε₁ ε₂ hε₂ x _ e he_norm _ ↦ ?_⟩
  have hε₁' : ε₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε₁.1, lt_of_lt_of_le hε₁.2 (min_le_left _ _)⟩
  have hε₂' : ε₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε₂.1, lt_of_lt_of_le hε₂.2 (min_le_left _ _)⟩
  refine (hbound γ hγ_pos (fun t ↦ deriv (φ_eps ε₁) t - deriv (φ_eps ε₂) t)
    ((hφe'_int ε₁ hε₁').sub (hφe'_int ε₂ hε₂')).integrableOn (fun t ht ↦ ?_)
    x e he_norm).trans hγ_lt.le
  calc |deriv (φ_eps ε₁) t - deriv (φ_eps ε₂) t|
      ≤ |deriv (φ_eps ε₁) t| + |deriv (φ_eps ε₂) t| := abs_sub _ _
    _ ≤ C₂ / t ^ ((n : ℝ) + 1 - α) + C₂ / t ^ ((n : ℝ) + 1 - α) :=
        add_le_add (hderiv_bd ε₁ hε₁' t ht.1) (hderiv_bd ε₂ hε₂' t ht.1)
    _ = 2 * C₂ / t ^ ((n : ℝ) + 1 - α) := by ring

end UnifiedConvergence

/-! ### 4. Main $C^1(\partial\Omega)$ convergence theorems and directional derivative limits -/

section MainTheorems

/-- Uniform $C^1(\partial\Omega)$ convergence of smooth-kernel approximations to the nonlocal mean
curvature for a globally supported decreasing radial kernel on a bounded $C^{1,\beta}$ open set
when $\beta > 0$ and $\alpha + \beta > 1$. -/
theorem lemma_2_1_global_c1_convergence {n : ℕ} (hn : 1 ≤ n) {α α₁ β : ℝ}
    (hβ : 0 < β) (hαβ : 1 < α + β) {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ}
    (hφ : IsGlobalDecreasingKernel n α α₁ φ) (happrox : IsSmoothKernelApprox n α α₁ φ φ_eps)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1HolderBoundedOpen n β Ω) :
    TendstoC1OnFrontier Ω (fun ε ↦ nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖) Ω)
      (nonlocalCurvature (fun z ↦ φ ‖z‖) Ω) := by
  have hφ' := isGlobalDecreasingKernel_def n α α₁ φ ▸ hφ
  have happrox' := isSmoothKernelApprox_def n α α₁ φ φ_eps ▸ happrox
  obtain ⟨C, C₂, hC, hC₂, hval, hder⟩ := global_approx_pointwise_bounds hφ happrox
  exact tendstoC1OnFrontier_of_c1Holder_bounds hn hφ'.1 hβ hαβ hC hC₂ hΩ (hφ.integrable hn)
    (fun ε hε ↦ (happrox'.1 ε hε.1).of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
    (fun ε hε ↦ (isSmoothKernelApprox_integrable_and_deriv hn hφ'.1 hφ'.2.1 happrox hε).1)
    (fun ε hε ↦ (isSmoothKernelApprox_integrable_and_deriv hn hφ'.1 hφ'.2.1 happrox hε).2)
    happrox'.2.2.2.2 hval hder

/-- Uniform $C^1(\partial\Omega)$ convergence of smooth-kernel approximations to the nonlocal mean
curvature for a globally supported decreasing radial kernel with $\alpha > 1$ on any bounded $C^1$
open set. -/
theorem lemma_2_1_global_c1_convergence_of_gt_one {n : ℕ} (hn : 1 ≤ n) {α α₁ : ℝ}
    (hα : 1 < α) {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ}
    (hφ : IsGlobalDecreasingKernel n α α₁ φ) (happrox : IsSmoothKernelApprox n α α₁ φ φ_eps)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1BoundedOpen n Ω) :
    TendstoC1OnFrontier Ω (fun ε ↦ nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖) Ω)
      (nonlocalCurvature (fun z ↦ φ ‖z‖) Ω) := by
  have hφ' := isGlobalDecreasingKernel_def n α α₁ φ ▸ hφ
  have happrox' := isSmoothKernelApprox_def n α α₁ φ φ_eps ▸ happrox
  obtain ⟨C, C₂, hC, hC₂, hval, hder⟩ := global_approx_pointwise_bounds hφ happrox
  exact tendstoC1OnFrontier_of_gt_one_bounds hn hα hC hC₂ hΩ (hφ.integrable hn)
    (fun ε hε ↦ (happrox'.1 ε hε.1).of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
    (fun ε hε ↦ (isSmoothKernelApprox_integrable_and_deriv hn hφ'.1 hφ'.2.1 happrox hε).1)
    (fun ε hε ↦ (isSmoothKernelApprox_integrable_and_deriv hn hφ'.1 hφ'.2.1 happrox hε).2)
    happrox'.2.2.2.2 hval hder

/-- Uniform $C^1(\partial\Omega)$ convergence of smooth-kernel approximations to the nonlocal mean
curvature for a compactly supported smooth decreasing radial kernel on a bounded $C^{1,\beta}$ open
set when $\beta > 0$ and $\alpha + \beta > 1$. -/
theorem section_3_compact_smooth_c1_convergence {n : ℕ} (hn : 1 ≤ n) {r α β : ℝ}
    (hβ : 0 < β) (hαβ : 1 < α + β) {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ}
    (hφ : IsCompactSmoothDecreasingKernel n r α φ)
    (happrox : IsCompactSmoothKernelApprox n r α φ φ_eps)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1HolderBoundedOpen n β Ω) :
    TendstoC1OnFrontier Ω (fun ε ↦ nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖) Ω)
      (nonlocalCurvature (fun z ↦ φ ‖z‖) Ω) := by
  have hφ' := isCompactSmoothDecreasingKernel_def n r α φ ▸ hφ
  have happrox' := isCompactSmoothKernelApprox_def n r α φ φ_eps ▸ happrox
  obtain ⟨C, C₂, hC, hC₂, hval, hder⟩ := compact_approx_pointwise_bounds hφ happrox
  exact tendstoC1OnFrontier_of_c1Holder_bounds hn hφ'.2.1 hβ hαβ hC hC₂ hΩ (hφ.integrable hn)
    (fun ε hε ↦ (happrox'.1 ε hε.1).of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
    (fun ε hε ↦ (isCompactSmoothKernelApprox_integrable_and_deriv hn hφ'.1 happrox hε.1).1)
    (fun ε hε ↦ (isCompactSmoothKernelApprox_integrable_and_deriv hn hφ'.1 happrox hε.1).2)
    happrox'.2.2.2.2.2 hval hder

/-- Uniform $C^1(\partial\Omega)$ convergence of smooth-kernel approximations to the nonlocal mean
curvature for a compactly supported smooth decreasing radial kernel with $\alpha > 1$ on any
bounded $C^1$ open set. -/
theorem section_3_compact_smooth_c1_convergence_of_gt_one {n : ℕ} (hn : 1 ≤ n) {r α : ℝ}
    (hα : 1 < α) {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ}
    (hφ : IsCompactSmoothDecreasingKernel n r α φ)
    (happrox : IsCompactSmoothKernelApprox n r α φ φ_eps)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1BoundedOpen n Ω) :
    TendstoC1OnFrontier Ω (fun ε ↦ nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖) Ω)
      (nonlocalCurvature (fun z ↦ φ ‖z‖) Ω) := by
  have hφ' := isCompactSmoothDecreasingKernel_def n r α φ ▸ hφ
  have happrox' := isCompactSmoothKernelApprox_def n r α φ φ_eps ▸ happrox
  obtain ⟨C, C₂, hC, hC₂, hval, hder⟩ := compact_approx_pointwise_bounds hφ happrox
  exact tendstoC1OnFrontier_of_gt_one_bounds hn hα hC hC₂ hΩ (hφ.integrable hn)
    (fun ε hε ↦ (happrox'.1 ε hε.1).of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
    (fun ε hε ↦ (isCompactSmoothKernelApprox_integrable_and_deriv hn hφ'.1 happrox hε.1).1)
    (fun ε hε ↦ (isCompactSmoothKernelApprox_integrable_and_deriv hn hφ'.1 happrox hε.1).2)
    happrox'.2.2.2.2.2 hval hder

/-- Under uniform $C^1(\partial\Omega)$ convergence `TendstoC1OnFrontier Ω u_eps u`, directional
derivatives of `u_eps` along any tangent vector `e ⊥ outwardNormal Ω x` converge to
`inner ℝ (g x) e`, where `g` is the unique tangential gradient field of `u` on `frontier Ω`. -/
theorem tendsto_tangentialDeriv_of_tendstoC1OnFrontier {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1BoundedOpen n Ω)
    {u_eps : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hconv : TendstoC1OnFrontier Ω u_eps u) (hg : IsC1OnFrontier Ω u g)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω)
    {e : EuclideanSpace ℝ (Fin n)} (he : inner ℝ e (outwardNormal Ω x) = 0) :
    Tendsto (fun ε ↦ inner ℝ (gradient (u_eps ε) x) e) (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ (g x) e)) := by
  rw [tendstoC1OnFrontier_def] at hconv
  obtain ⟨g', hg', _, _, hg'_unif⟩ := hconv
  have hgx : g' x = g x := hg'.unique hΩ hg hx
  have htan : Tendsto (fun ε ↦ tangentialGradient Ω (u_eps ε) x) (𝓝[>] (0 : ℝ)) (𝓝 (g x)) := by
    rw [← hgx]; exact hg'_unif.tendsto_at hx
  have hlim : Tendsto (fun ε ↦ inner ℝ (tangentialGradient Ω (u_eps ε) x) e) (𝓝[>] (0 : ℝ))
      (𝓝 (inner ℝ (g x) e)) :=
    (continuous_id.inner continuous_const).continuousAt.tendsto.comp htan
  have hνe : inner ℝ (outwardNormal Ω x) e = 0 := by rw [real_inner_comm]; exact he
  refine hlim.congr fun ε ↦ ?_
  rw [tangentialGradient_def, projTan_def, inner_sub_left, real_inner_smul_left, hνe, mul_zero,
    sub_zero]

/-- If `u_eps` converges to `u` in $C^1(\partial\Omega)$ and `u` is constant on `frontier Ω`, then
the directional derivatives of `u_eps` along every tangent vector `e ⊥ outwardNormal Ω x` vanish in
the limit as `ε → 0⁺`. -/
theorem tendsto_tangentialDeriv_zero_of_const {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1BoundedOpen n Ω)
    {u_eps : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : TendstoC1OnFrontier Ω u_eps u) {c : ℝ} (hconst : ∀ y ∈ frontier Ω, u y = c)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω)
    {e : EuclideanSpace ℝ (Fin n)} (he : inner ℝ e (outwardNormal Ω x) = 0) :
    Tendsto (fun ε ↦ inner ℝ (gradient (u_eps ε) x) e) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hconv' := hconv
  rw [tendstoC1OnFrontier_def] at hconv'
  obtain ⟨g, hg, _, _, _⟩ := hconv'
  have hlim := tendsto_tangentialDeriv_of_tendstoC1OnFrontier hΩ hconv hg hx he
  rwa [hg.inner_eq_zero_of_const hΩ hconst hx e] at hlim

end MainTheorems

end Papers.arxiv_2212_01530
