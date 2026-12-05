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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2212_01530.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Smooth Kernel Approximations and $C^1(\mathbb{R}^n)$ Differentiability

Constructs smooth approximations `φ_eps` of singular radial integrable kernels (both global and
compactly supported) and proves global $C^1(\mathbb{R}^n)$ differentiability together with the
gradient and directional derivative formulas for nonlocal mean curvature with smooth radial kernels.

## Main declarations

- `IsSmoothKernelApprox`, `isSmoothKernelApprox_def`, `exists_smoothKernelApprox`
- `IsCompactSmoothKernelApprox`, `isCompactSmoothKernelApprox_def`,
  `exists_compactSmoothKernelApprox`
- `hasGradientAt_nonlocalCurvature_smooth`, `contDiff_nonlocalCurvature_smooth`,
  `inner_gradient_nonlocalCurvature_smooth`

## Source correspondence

Corresponds to the smooth kernel approximation step of Lemma 2.1 (`lem:Figalli 2.1`) in Section 2
and its compactly supported analogue in Section 3 of `arXiv:2212.01530`.

## Formalization notes

In `arXiv:2212.01530`, Lemma 2.1 states $\phi_\varepsilon \in C^\infty_c([0, \infty))$ together
with $\phi_\varepsilon(t) = \phi(t)$ for $t > \varepsilon$, which is incompatible with a strictly
decreasing nonnegative global kernel $\phi$; we state the repaired regularity
$\phi_\varepsilon \in C^\infty([0, \infty))$. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_01530

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient NNReal Topology

/-! ### 1. Smooth kernel approximations and existence -/

section SmoothApprox

/-- A family `φ_eps ε ∈ C^∞([0, ∞))` smoothly approximating a globally supported radial kernel
profile `φ` (repaired from $C^\infty_c([0, \infty))$ in Lemma 2.1 of `arXiv:2212.01530`). -/
def IsSmoothKernelApprox (n : ℕ) (α α₁ : ℝ) (φ : ℝ → ℝ) (φ_eps : ℝ → ℝ → ℝ) : Prop :=
  (∀ ε > 0, ContDiffOn ℝ ∞ (φ_eps ε) (Set.Ici 0)) ∧
  (∀ ε > 0, ∀ t ≥ 0, 0 ≤ φ_eps ε t ∧ deriv (φ_eps ε) t ≤ 0) ∧
  (∃ C > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0,
    max (t ^ ((n : ℝ) - α)) (t ^ ((n : ℝ) + α₁)) * φ_eps ε t +
      max (t ^ ((n : ℝ) - α + 1)) (t ^ ((n : ℝ) + α₁ + 1)) * |deriv (φ_eps ε) t| ≤ C) ∧
  (∀ t > 0, Tendsto (fun ε ↦ |deriv (φ_eps ε) t|) (𝓝[>] 0) (𝓝 |deriv φ t|)) ∧
  (∀ ε > 0, ∀ t > ε, φ_eps ε t = φ t)

theorem isSmoothKernelApprox_def (n : ℕ) (α α₁ : ℝ) (φ : ℝ → ℝ) (φ_eps : ℝ → ℝ → ℝ) :
    IsSmoothKernelApprox n α α₁ φ φ_eps =
      ((∀ ε > 0, ContDiffOn ℝ ∞ (φ_eps ε) (Set.Ici 0)) ∧
        (∀ ε > 0, ∀ t ≥ 0, 0 ≤ φ_eps ε t ∧ deriv (φ_eps ε) t ≤ 0) ∧
        (∃ C > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0,
          max (t ^ ((n : ℝ) - α)) (t ^ ((n : ℝ) + α₁)) * φ_eps ε t +
            max (t ^ ((n : ℝ) - α + 1)) (t ^ ((n : ℝ) + α₁ + 1)) * |deriv (φ_eps ε) t| ≤ C) ∧
        (∀ t > 0, Tendsto (fun ε ↦ |deriv (φ_eps ε) t|) (𝓝[>] 0) (𝓝 |deriv φ t|)) ∧
        (∀ ε > 0, ∀ t > ε, φ_eps ε t = φ t)) := by
  rw [IsSmoothKernelApprox]

/-- A family `φ_eps ε ∈ C^∞([0, ∞))` smoothly approximating a compactly supported radial kernel
profile `φ` supported in `[0, r]` (Section 3 of `arXiv:2212.01530`). -/
def IsCompactSmoothKernelApprox (n : ℕ) (r α : ℝ) (φ : ℝ → ℝ) (φ_eps : ℝ → ℝ → ℝ) : Prop :=
  (∀ ε > 0, ContDiffOn ℝ ∞ (φ_eps ε) (Set.Ici 0)) ∧
  (∀ ε > 0, ∀ t ≥ 0, 0 ≤ φ_eps ε t ∧ deriv (φ_eps ε) t ≤ 0) ∧
  (∀ ε > 0, ∀ t ≥ r, φ_eps ε t = 0) ∧
  (∃ C > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0,
    t ^ ((n : ℝ) - α) * φ_eps ε t + t ^ ((n : ℝ) - α + 1) * |deriv (φ_eps ε) t| ≤ C) ∧
  (∀ t > 0, Tendsto (fun ε ↦ |deriv (φ_eps ε) t|) (𝓝[>] 0) (𝓝 |deriv φ t|)) ∧
  (∀ ε > 0, ∀ t > ε, φ_eps ε t = φ t)

theorem isCompactSmoothKernelApprox_def (n : ℕ) (r α : ℝ) (φ : ℝ → ℝ) (φ_eps : ℝ → ℝ → ℝ) :
    IsCompactSmoothKernelApprox n r α φ φ_eps =
      ((∀ ε > 0, ContDiffOn ℝ ∞ (φ_eps ε) (Set.Ici 0)) ∧
        (∀ ε > 0, ∀ t ≥ 0, 0 ≤ φ_eps ε t ∧ deriv (φ_eps ε) t ≤ 0) ∧
        (∀ ε > 0, ∀ t ≥ r, φ_eps ε t = 0) ∧
        (∃ C > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0,
          t ^ ((n : ℝ) - α) * φ_eps ε t + t ^ ((n : ℝ) - α + 1) * |deriv (φ_eps ε) t| ≤ C) ∧
        (∀ t > 0, Tendsto (fun ε ↦ |deriv (φ_eps ε) t|) (𝓝[>] 0) (𝓝 |deriv φ t|)) ∧
        (∀ ε > 0, ∀ t > ε, φ_eps ε t = φ t)) := by
  rw [IsCompactSmoothKernelApprox]

private def smoothRadiusConst : ℝ :=
  ∫ u in (0 : ℝ)..(1 / 2 : ℝ), (1 - Real.smoothTransition (2 * u))

private def smoothRadius (s : ℝ) : ℝ :=
  smoothRadiusConst + ∫ u in (0 : ℝ)..s, Real.smoothTransition (2 * u)

private lemma continuous_smoothTransition_two :
    Continuous (fun u : ℝ ↦ Real.smoothTransition (2 * u)) :=
  Real.smoothTransition.continuous.comp (continuous_const.mul continuous_id)

private lemma smoothRadiusConst_pos : 0 < smoothRadiusConst := by
  refine intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (continuous_const.sub continuous_smoothTransition_two).continuousOn ?_ ?_
  · intro u _
    exact sub_nonneg.mpr (Real.smoothTransition.le_one _)
  · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
    simp [Real.smoothTransition.zero]

private lemma hasDerivAt_smoothRadius (s : ℝ) :
    HasDerivAt smoothRadius (Real.smoothTransition (2 * s)) s := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ Real.smoothTransition (2 * u)) volume 0 s :=
    continuous_smoothTransition_two.intervalIntegrable 0 s
  have h1 := intervalIntegral.integral_hasDerivAt_right hint
    continuous_smoothTransition_two.stronglyMeasurable.stronglyMeasurableAtFilter
    continuous_smoothTransition_two.continuousAt
  exact h1.const_add smoothRadiusConst

private lemma contDiff_smoothRadius : ContDiff ℝ ∞ smoothRadius := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_smoothRadius s).differentiableAt, ?_⟩
  have hderiv : deriv smoothRadius = fun s ↦ Real.smoothTransition (2 * s) :=
    funext fun s ↦ (hasDerivAt_smoothRadius s).deriv
  rw [hderiv]
  exact Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

private lemma smoothRadius_eq_self {s : ℝ} (hs : 1 / 2 ≤ s) : smoothRadius s = s := by
  have hcont := continuous_smoothTransition_two
  have hsplit : (∫ u in (0 : ℝ)..s, Real.smoothTransition (2 * u)) =
      (∫ u in (0 : ℝ)..(1 / 2 : ℝ), Real.smoothTransition (2 * u)) +
        ∫ u in (1 / 2 : ℝ)..s, Real.smoothTransition (2 * u) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) s)).symm
  have hfirst : smoothRadiusConst + ∫ u in (0 : ℝ)..(1 / 2 : ℝ), Real.smoothTransition (2 * u) =
      1 / 2 := by
    have hadd := intervalIntegral.integral_add
      (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (μ := volume)
      (f := fun u : ℝ ↦ 1 - Real.smoothTransition (2 * u))
      (g := fun u : ℝ ↦ Real.smoothTransition (2 * u))
      ((continuous_const.sub hcont).intervalIntegrable 0 (1 / 2))
      (hcont.intervalIntegrable 0 (1 / 2))
    rw [smoothRadiusConst, ← hadd]
    simp [sub_add_cancel]
  have hsecond : ∫ u in (1 / 2 : ℝ)..s, Real.smoothTransition (2 * u) = s - 1 / 2 := by
    have hcongr : ∫ u in (1 / 2 : ℝ)..s, Real.smoothTransition (2 * u) =
        ∫ _u in (1 / 2 : ℝ)..s, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hs] at hu
      exact Real.smoothTransition.one_of_one_le (by linarith [hu.1])
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [smoothRadius, hsplit, ← add_assoc, hfirst, hsecond]
  ring

private lemma le_smoothRadius (s : ℝ) : s ≤ smoothRadius s := by
  by_cases hs : 1 / 2 ≤ s
  · rw [smoothRadius_eq_self hs]
  · push Not at hs
    have hcont := continuous_smoothTransition_two
    have hsub : smoothRadius s - s =
        ∫ u in s..(1 / 2 : ℝ), (1 - Real.smoothTransition (2 * u)) := by
      have h1 : smoothRadiusConst =
          (∫ u in (0 : ℝ)..s, (1 - Real.smoothTransition (2 * u))) +
            ∫ u in s..(1 / 2 : ℝ), (1 - Real.smoothTransition (2 * u)) :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((continuous_const.sub hcont).intervalIntegrable 0 s)
          ((continuous_const.sub hcont).intervalIntegrable s (1 / 2))).symm
      have h2 : (∫ u in (0 : ℝ)..s, (1 - Real.smoothTransition (2 * u))) +
          (∫ u in (0 : ℝ)..s, Real.smoothTransition (2 * u)) = s := by
        have hadd := intervalIntegral.integral_add
          (a := (0 : ℝ)) (b := s) (μ := volume)
          (f := fun u : ℝ ↦ 1 - Real.smoothTransition (2 * u))
          (g := fun u : ℝ ↦ Real.smoothTransition (2 * u))
          ((continuous_const.sub hcont).intervalIntegrable 0 s)
          (hcont.intervalIntegrable 0 s)
        rw [← hadd]
        simp [sub_add_cancel]
      rw [smoothRadius, h1]
      linarith
    have hnn : 0 ≤ ∫ u in s..(1 / 2 : ℝ), (1 - Real.smoothTransition (2 * u)) :=
      intervalIntegral.integral_nonneg hs.le fun u _ ↦
        sub_nonneg.mpr (Real.smoothTransition.le_one _)
    linarith

private lemma smoothRadius_pos {s : ℝ} (hs : 0 ≤ s) : 0 < smoothRadius s := by
  have hnn : 0 ≤ ∫ u in (0 : ℝ)..s, Real.smoothTransition (2 * u) :=
    intervalIntegral.integral_nonneg hs fun u _ ↦ Real.smoothTransition.nonneg _
  rw [smoothRadius]
  linarith [smoothRadiusConst_pos]

private lemma sub_nonneg_of_rpow_bound {n : ℕ} {α C δ c₀ : ℝ} (hδ : 0 < δ) (hc₀ : 0 < c₀)
    (hbound : ∀ t ∈ Set.Ioo (0 : ℝ) δ, c₀ ≤ C / t ^ ((n : ℝ) - α)) :
    0 ≤ (n : ℝ) - α := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < α - (n : ℝ) := by linarith
  have hlim : Tendsto (fun t : ℝ ↦ C * t ^ (α - (n : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t ^ (α - (n : ℝ))) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (α - (n : ℝ)))) :=
      (Real.continuous_rpow_const hpos.le).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [Real.zero_rpow hpos.ne'] at h1
    simpa [mul_zero] using h1.const_mul C
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, C * t ^ (α - (n : ℝ)) < c₀ :=
    hlim.eventually (gt_mem_nhds hc₀)
  have hev2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo (0 : ℝ) δ :=
    Ioo_mem_nhdsGT hδ
  obtain ⟨t, ht1, ht2⟩ := (hev.and hev2).exists
  have hbd := hbound t ht2
  have hrew : C / t ^ ((n : ℝ) - α) = C * t ^ (α - (n : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg ht2.1.le, neg_sub]
  linarith

private lemma deriv_smoothApprox_eq {φ : ℝ → ℝ} (hφcd : ContDiffOn ℝ ∞ φ (Set.Ioi 0))
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ φ (ε * smoothRadius (s / ε)))
      (deriv φ (ε * smoothRadius (t / ε)) * Real.smoothTransition (2 * (t / ε))) t := by
  have hu : 0 < ε * smoothRadius (t / ε) :=
    mul_pos hε (smoothRadius_pos (div_nonneg ht hε.le))
  have hφd : HasDerivAt φ (deriv φ (ε * smoothRadius (t / ε))) (ε * smoothRadius (t / ε)) :=
    ((hφcd.differentiableOn (by simp) _ hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / ε) ε⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const ε⁻¹
  have hrad : HasDerivAt (fun s : ℝ ↦ ε * smoothRadius (s / ε))
      (Real.smoothTransition (2 * (t / ε))) t := by
    have h1 := ((hasDerivAt_smoothRadius (t / ε)).comp t hdiv).const_mul ε
    have hcoeff : ε * (Real.smoothTransition (2 * (t / ε)) * ε⁻¹) =
        Real.smoothTransition (2 * (t / ε)) := by
      field_simp [hε.ne']
    rwa [hcoeff] at h1
  exact hφd.comp t hrad

/-- Existence of a smooth approximating family `φ_eps` for any global decreasing radial kernel
`IsGlobalDecreasingKernel n α α₁ φ`. -/
theorem exists_smoothKernelApprox {n : ℕ} {α α₁ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsGlobalDecreasingKernel n α α₁ φ) :
    ∃ φ_eps, IsSmoothKernelApprox n α α₁ φ φ_eps := by
  have hanti := hφ.strictAntiOn
  rw [isGlobalDecreasingKernel_def] at hφ
  obtain ⟨hα, hα₁, hcd, hnn, hneg, C, hC, hbd⟩ := hφ
  have hcd_inf : ContDiffOn ℝ ∞ φ (Set.Ioi 0) := hcd
  have hna : 0 ≤ (n : ℝ) - α := by
    have hφ1 : 0 < φ 1 :=
      lt_of_le_of_lt (hnn 2 (by norm_num))
        (hanti zero_lt_one (by norm_num : (0 : ℝ) < 2) (by norm_num : (1 : ℝ) < 2))
    refine sub_nonneg_of_rpow_bound (C := C) zero_lt_one hφ1 fun t ht ↦ ?_
    have hle : φ 1 ≤ φ t := (hanti ht.1 zero_lt_one ht.2).le
    exact hle.trans ((hbd t ht.1).1.trans (min_le_left _ _))
  refine ⟨fun ε t ↦ φ (ε * smoothRadius (t / ε)), ?_⟩
  rw [isSmoothKernelApprox_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ε hε
    have hinner : ContDiffOn ℝ ∞ (fun t : ℝ ↦ ε * smoothRadius (t / ε)) (Set.Ici 0) :=
      (contDiff_const.mul (contDiff_smoothRadius.comp (contDiff_id.div_const ε))).contDiffOn
    exact hcd_inf.comp hinner fun t ht ↦ mul_pos hε (smoothRadius_pos (div_nonneg ht hε.le))
  · intro ε hε t ht
    have hu : 0 < ε * smoothRadius (t / ε) := mul_pos hε (smoothRadius_pos (div_nonneg ht hε.le))
    refine ⟨hnn _ hu, ?_⟩
    rw [(deriv_smoothApprox_eq hcd_inf hε ht).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (hneg _ hu).le (Real.smoothTransition.nonneg _)
  · refine ⟨2 * C, by linarith, fun ε hε t ht ↦ ?_⟩
    have hu_ge : t ≤ ε * smoothRadius (t / ε) := by
      have h1 := le_smoothRadius (t / ε)
      have h2 := mul_le_mul_of_nonneg_left h1 hε.1.le
      rwa [mul_div_cancel₀ _ hε.1.ne'] at h2
    set u := ε * smoothRadius (t / ε)
    have hu_pos : 0 < u := lt_of_lt_of_le ht hu_ge
    have hbd_u := hbd u hu_pos
    have hterm1 : max (t ^ ((n : ℝ) - α)) (t ^ ((n : ℝ) + α₁)) * φ u ≤ C := by
      have h1 : t ^ ((n : ℝ) - α) * φ u ≤ C := by
        calc t ^ ((n : ℝ) - α) * φ u
            ≤ u ^ ((n : ℝ) - α) * φ u :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.le hu_ge hna) (hnn u hu_pos)
          _ ≤ u ^ ((n : ℝ) - α) * (C / u ^ ((n : ℝ) - α)) :=
              mul_le_mul_of_nonneg_left (hbd_u.1.trans (min_le_left _ _))
                (Real.rpow_nonneg hu_pos.le _)
          _ = C := mul_div_cancel₀ C (Real.rpow_pos_of_pos hu_pos _).ne'
      have h2 : t ^ ((n : ℝ) + α₁) * φ u ≤ C := by
        calc t ^ ((n : ℝ) + α₁) * φ u
            ≤ u ^ ((n : ℝ) + α₁) * φ u :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow ht.le hu_ge (by positivity)) (hnn u hu_pos)
          _ ≤ u ^ ((n : ℝ) + α₁) * (C / u ^ ((n : ℝ) + α₁)) :=
              mul_le_mul_of_nonneg_left (hbd_u.1.trans (min_le_right _ _))
                (Real.rpow_nonneg hu_pos.le _)
          _ = C := mul_div_cancel₀ C (Real.rpow_pos_of_pos hu_pos _).ne'
      rw [max_mul_of_nonneg _ _ (hnn u hu_pos)]
      exact max_le h1 h2
    have hd_le : |deriv (fun s ↦ φ (ε * smoothRadius (s / ε))) t| ≤ |deriv φ u| := by
      rw [(deriv_smoothApprox_eq hcd_inf hε.1 ht.le).deriv, abs_mul,
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)
    have hterm2 : max (t ^ ((n : ℝ) - α + 1)) (t ^ ((n : ℝ) + α₁ + 1)) *
        |deriv (fun s ↦ φ (ε * smoothRadius (s / ε))) t| ≤ C := by
      have h1 : t ^ ((n : ℝ) - α + 1) * |deriv φ u| ≤ C := by
        have hexp : (n : ℝ) - α + 1 = (n : ℝ) + 1 - α := by ring
        calc t ^ ((n : ℝ) - α + 1) * |deriv φ u|
            ≤ u ^ ((n : ℝ) - α + 1) * |deriv φ u| :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow ht.le hu_ge (by linarith)) (abs_nonneg _)
          _ ≤ u ^ ((n : ℝ) + 1 - α) * (C / u ^ ((n : ℝ) + 1 - α)) := by
              rw [hexp]
              exact mul_le_mul_of_nonneg_left (hbd_u.2.trans (min_le_left _ _))
                (Real.rpow_nonneg hu_pos.le _)
          _ = C := mul_div_cancel₀ C (Real.rpow_pos_of_pos hu_pos _).ne'
      have h2 : t ^ ((n : ℝ) + α₁ + 1) * |deriv φ u| ≤ C := by
        have hexp : (n : ℝ) + α₁ + 1 = (n : ℝ) + 1 + α₁ := by ring
        calc t ^ ((n : ℝ) + α₁ + 1) * |deriv φ u|
            ≤ u ^ ((n : ℝ) + α₁ + 1) * |deriv φ u| :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow ht.le hu_ge (by positivity)) (abs_nonneg _)
          _ ≤ u ^ ((n : ℝ) + 1 + α₁) * (C / u ^ ((n : ℝ) + 1 + α₁)) := by
              rw [hexp]
              exact mul_le_mul_of_nonneg_left (hbd_u.2.trans (min_le_right _ _))
                (Real.rpow_nonneg hu_pos.le _)
          _ = C := mul_div_cancel₀ C (Real.rpow_pos_of_pos hu_pos _).ne'
      calc max (t ^ ((n : ℝ) - α + 1)) (t ^ ((n : ℝ) + α₁ + 1)) *
            |deriv (fun s ↦ φ (ε * smoothRadius (s / ε))) t|
          ≤ max (t ^ ((n : ℝ) - α + 1)) (t ^ ((n : ℝ) + α₁ + 1)) * |deriv φ u| :=
            mul_le_mul_of_nonneg_left hd_le
              (le_trans (Real.rpow_nonneg ht.le _) (le_max_left _ _))
        _ ≤ C := by
            rw [max_mul_of_nonneg _ _ (abs_nonneg _)]
            exact max_le h1 h2
    linarith
  · intro t ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
    have heq : (fun s ↦ φ (ε * smoothRadius (s / ε))) =ᶠ[𝓝 t] φ := by
      filter_upwards [Ioi_mem_nhds hε.2] with s hs
      have hdiv : 1 / 2 ≤ s / ε := by
        rw [le_div_iff₀ hε.1]
        have hs' : ε < s := hs
        linarith [hε.1]
      rw [smoothRadius_eq_self hdiv, mul_div_cancel₀ _ hε.1.ne']
    rw [heq.deriv_eq]
  · intro ε hε t ht
    have hdiv : 1 / 2 ≤ t / ε := by rw [le_div_iff₀ hε]; linarith
    rw [smoothRadius_eq_self hdiv, mul_div_cancel₀ _ hε.ne']

/-- Existence of a smooth approximating family `φ_eps` for any compactly supported smooth
decreasing radial kernel `IsCompactSmoothDecreasingKernel n r α φ`. -/
theorem exists_compactSmoothKernelApprox {n : ℕ} {r α : ℝ} {φ : ℝ → ℝ}
    (hφ : IsCompactSmoothDecreasingKernel n r α φ) :
    ∃ φ_eps, IsCompactSmoothKernelApprox n r α φ φ_eps := by
  have hanti := hφ.strictAntiOn
  rw [isCompactSmoothDecreasingKernel_def] at hφ
  obtain ⟨hr, hα, hcd, hnn, hneg, hsupp, C, hC, hbd⟩ := hφ
  have hcd_inf : ContDiffOn ℝ ∞ φ (Set.Ioi 0) := hcd
  have hna : 0 ≤ (n : ℝ) - α := by
    have hφhalf : 0 < φ (r / 2) := by
      have h1 : φ r < φ (r / 2) :=
        hanti ⟨by linarith, by linarith⟩ ⟨hr, le_rfl⟩ (by linarith)
      rwa [hsupp r le_rfl] at h1
    refine sub_nonneg_of_rpow_bound (C := C) (by linarith : (0 : ℝ) < r / 2) hφhalf fun t ht ↦ ?_
    have hle : φ (r / 2) ≤ φ t :=
      (hanti ⟨ht.1, by linarith [ht.2]⟩ ⟨by linarith, by linarith⟩ ht.2).le
    exact hle.trans (hbd t ht.1).1
  have hderiv_nonpos : ∀ u > 0, deriv φ u ≤ 0 := by
    intro u hu
    rcases lt_trichotomy u r with hur | hur | hur
    · exact (hneg u ⟨hu, hur⟩).le
    · subst hur
      have hcont_d : ContinuousOn (deriv φ) (Set.Ioi 0) := by
        have h1 := (hcd_inf.of_le
          (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuousOn_derivWithin
          (uniqueDiffOn_Ioi 0) le_rfl
        exact h1.congr fun y hy ↦ (derivWithin_of_isOpen isOpen_Ioi hy).symm
      have hlim : Tendsto (deriv φ) (𝓝[>] u) (𝓝 (deriv φ u)) :=
        (hcont_d u hu).mono_left (nhdsWithin_mono u (Set.Ioi_subset_Ioi hu.le))
      have hzero : ∀ᶠ y in 𝓝[>] u, deriv φ y = 0 := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        have heq : φ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hy] with z hz
          exact hsupp z (le_of_lt hz)
        rw [heq.deriv_eq, deriv_const]
      exact (tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
        (hzero.mono fun y hy ↦ hy.symm))).le
    · have heq : φ =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hur] with z hz
        exact hsupp z hz.le
      rw [heq.deriv_eq, deriv_const]
  refine ⟨fun ε t ↦ φ (ε * smoothRadius (t / ε)), ?_⟩
  rw [isCompactSmoothKernelApprox_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ε hε
    have hinner : ContDiffOn ℝ ∞ (fun t : ℝ ↦ ε * smoothRadius (t / ε)) (Set.Ici 0) :=
      (contDiff_const.mul (contDiff_smoothRadius.comp (contDiff_id.div_const ε))).contDiffOn
    exact hcd_inf.comp hinner fun t ht ↦ mul_pos hε (smoothRadius_pos (div_nonneg ht hε.le))
  · intro ε hε t ht
    have hu : 0 < ε * smoothRadius (t / ε) := mul_pos hε (smoothRadius_pos (div_nonneg ht hε.le))
    refine ⟨hnn _ hu, ?_⟩
    rw [(deriv_smoothApprox_eq hcd_inf hε ht).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (hderiv_nonpos _ hu) (Real.smoothTransition.nonneg _)
  · intro ε hε t ht
    have hu_ge : t ≤ ε * smoothRadius (t / ε) := by
      have h1 := mul_le_mul_of_nonneg_left (le_smoothRadius (t / ε)) hε.le
      rwa [mul_div_cancel₀ _ hε.ne'] at h1
    exact hsupp _ (ht.trans hu_ge)
  · refine ⟨2 * C, by linarith, fun ε hε t ht ↦ ?_⟩
    have hu_ge : t ≤ ε * smoothRadius (t / ε) := by
      have h1 := mul_le_mul_of_nonneg_left (le_smoothRadius (t / ε)) hε.1.le
      rwa [mul_div_cancel₀ _ hε.1.ne'] at h1
    set u := ε * smoothRadius (t / ε)
    have hu_pos : 0 < u := lt_of_lt_of_le ht hu_ge
    have hbd_u := hbd u hu_pos
    have hterm1 : t ^ ((n : ℝ) - α) * φ u ≤ C := by
      calc t ^ ((n : ℝ) - α) * φ u
          ≤ u ^ ((n : ℝ) - α) * φ u :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.le hu_ge hna) (hnn u hu_pos)
        _ ≤ u ^ ((n : ℝ) - α) * (C / u ^ ((n : ℝ) - α)) :=
            mul_le_mul_of_nonneg_left hbd_u.1 (Real.rpow_nonneg hu_pos.le _)
        _ = C := mul_div_cancel₀ C (Real.rpow_pos_of_pos hu_pos _).ne'
    have hd_le : |deriv (fun s ↦ φ (ε * smoothRadius (s / ε))) t| ≤ |deriv φ u| := by
      rw [(deriv_smoothApprox_eq hcd_inf hε.1 ht.le).deriv, abs_mul,
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)
    have hterm2 : t ^ ((n : ℝ) - α + 1) *
        |deriv (fun s ↦ φ (ε * smoothRadius (s / ε))) t| ≤ C := by
      have hexp : (n : ℝ) - α + 1 = (n : ℝ) + 1 - α := by ring
      calc t ^ ((n : ℝ) - α + 1) * |deriv (fun s ↦ φ (ε * smoothRadius (s / ε))) t|
          ≤ u ^ ((n : ℝ) - α + 1) * |deriv φ u| :=
            mul_le_mul (Real.rpow_le_rpow ht.le hu_ge (by linarith)) hd_le
              (abs_nonneg _) (Real.rpow_nonneg hu_pos.le _)
        _ ≤ u ^ ((n : ℝ) + 1 - α) * (C / u ^ ((n : ℝ) + 1 - α)) := by
            rw [hexp]
            exact mul_le_mul_of_nonneg_left hbd_u.2 (Real.rpow_nonneg hu_pos.le _)
        _ = C := mul_div_cancel₀ C (Real.rpow_pos_of_pos hu_pos _).ne'
    linarith
  · intro t ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
    have heq : (fun s ↦ φ (ε * smoothRadius (s / ε))) =ᶠ[𝓝 t] φ := by
      filter_upwards [Ioi_mem_nhds hε.2] with s hs
      have hdiv : 1 / 2 ≤ s / ε := by
        rw [le_div_iff₀ hε.1]
        have hs' : ε < s := hs
        linarith [hε.1]
      rw [smoothRadius_eq_self hdiv, mul_div_cancel₀ _ hε.1.ne']
    rw [heq.deriv_eq]
  · intro ε hε t ht
    have hdiv : 1 / 2 ≤ t / ε := by rw [le_div_iff₀ hε]; linarith
    rw [smoothRadius_eq_self hdiv, mul_div_cancel₀ _ hε.ne']

end SmoothApprox

/-! ### 2. $C^1(\mathbb{R}^n)$ differentiability of smooth-kernel nonlocal curvature -/

section SmoothGradient

variable {n : ℕ}

private lemma continuousOn_deriv_Ioi_of_contDiffOn_Ici {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Set.Ici 0)) : ContinuousOn (deriv ψ) (Set.Ioi 0) :=
  ((hψ.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono
    Set.Ioi_subset_Ici_self).congr fun _u hu ↦
      (derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioi.mem_nhds hu)
        Set.Ioi_subset_Ici_self)).symm

private lemma integrable_radial_grad_field (hn : 1 ≤ n) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Set.Ici 0))
    (hψ'_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ deriv ψ ‖z‖) volume) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ (deriv ψ ‖z‖ * ‖z‖⁻¹) • z) volume := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  set G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ (deriv ψ ‖z‖ * ‖z‖⁻¹) • z
  have hne0 : ∀ᵐ z : EuclideanSpace ℝ (Fin n) ∂volume, z ≠ 0 := by
    rw [ae_iff]; simp [measure_singleton]
  have hdw_ioi : ContinuousOn (deriv ψ) (Set.Ioi 0) :=
    continuousOn_deriv_Ioi_of_contDiffOn_Ici hψ
  have hG_cont : ContinuousOn G ({0}ᶜ) :=
    ((hdw_ioi.comp continuous_norm.continuousOn fun z hz ↦ norm_pos_iff.mpr hz).mul
      (continuous_norm.continuousOn.inv₀ fun z hz ↦ norm_ne_zero_iff.mpr hz)).smul
      continuousOn_id
  have hmeas0 : MeasurableSet (({0} : Set (EuclideanSpace ℝ (Fin n)))ᶜ) :=
    (measurableSet_singleton 0).compl
  have hae : G =ᵐ[volume] (({0} : Set (EuclideanSpace ℝ (Fin n)))ᶜ).indicator G := by
    filter_upwards [hne0] with z hz
    simp [Set.indicator_of_mem (Set.mem_compl_singleton_iff.mpr hz)]
  have hG_meas : AEStronglyMeasurable G volume :=
    ((aestronglyMeasurable_indicator_iff hmeas0).mpr
      (hG_cont.aestronglyMeasurable hmeas0)).congr hae.symm
  refine hψ'_int.mono hG_meas (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z = 0
  · simp [G, hz]
  · simp only [G, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_norm]
    have hne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]

private lemma integrable_signedIndicator_smul_sub
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hG : Integrable G volume)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (u : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ signedIndicator Ω y • G (u - y)) volume := by
  have h1 : Integrable (fun y ↦ G (u - y)) volume := by
    simpa [neg_sub] using (hG.comp_neg).comp_sub_right u
  refine h1.mono ((measurable_signedIndicator hΩ).aestronglyMeasurable.smul
    h1.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  rw [norm_smul, norm_signedIndicator, one_mul]

private lemma continuous_signedIndicator_conv {G : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n)} (hG : Integrable G volume)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∫ y, signedIndicator Ω y • G (x - y)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨g, hg_supp, hg_err, hg_cont, hg_int⟩ :=
    hG.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 3 by linarith)
  have hloc : LocallyIntegrable (signedIndicator Ω) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    refine (integrableOn_const (C := (1 : ℝ)) (hs := hK.measure_lt_top.ne)).mono'
      (measurable_signedIndicator hΩ).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [norm_signedIndicator]
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hHg_cont : Continuous (fun x ↦ ∫ y, signedIndicator Ω y • g (x - y)) := by
    have hconv : Continuous (convolution g (signedIndicator Ω) L volume) :=
      hg_supp.continuous_convolution_left L hg_cont hloc
    have heq : convolution g (signedIndicator Ω) L volume =
        fun x ↦ ∫ y, signedIndicator Ω y • g (x - y) := by
      ext x
      rw [convolution_eq_swap]
      rfl
    rwa [heq] at hconv
  have happrox : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖(∫ y, signedIndicator Ω y • G (x - y)) - (∫ y, signedIndicator Ω y • g (x - y))‖ ≤
        ε / 3 := fun x ↦ by
    have hGshift := integrable_signedIndicator_smul_sub hG hΩ x
    have hgshift := integrable_signedIndicator_smul_sub hg_int hΩ x
    rw [← integral_sub hGshift hgshift]
    calc ‖∫ y, (signedIndicator Ω y • G (x - y) - signedIndicator Ω y • g (x - y))‖
        ≤ ∫ y, ‖signedIndicator Ω y • G (x - y) - signedIndicator Ω y • g (x - y)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ y, ‖G (x - y) - g (x - y)‖ := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          rw [← smul_sub, norm_smul, norm_signedIndicator, one_mul]
      _ = ∫ z, ‖G z - g z‖ := by
          calc ∫ y, ‖G (x - y) - g (x - y)‖
              = ∫ y, ‖G (-(y - x)) - g (-(y - x))‖ := by simp_rw [neg_sub]
            _ = ∫ z, ‖G (-z) - g (-z)‖ :=
                integral_sub_right_eq_self (fun z ↦ ‖G (-z) - g (-z)‖) x
            _ = ∫ z, ‖G z - g z‖ := integral_neg_eq_self (fun z ↦ ‖G z - g z‖) volume
      _ ≤ ε / 3 := hg_err
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp hHg_cont.continuousAt (ε / 3) (by linarith)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have h1 := happrox x
  have h2 := happrox x₀
  have h3 := hball hx
  rw [dist_eq_norm] at h3 ⊢
  calc ‖(∫ y, signedIndicator Ω y • G (x - y)) - (∫ y, signedIndicator Ω y • G (x₀ - y))‖
      ≤ ‖(∫ y, signedIndicator Ω y • G (x - y)) - (∫ y, signedIndicator Ω y • g (x - y))‖ +
        ‖(∫ y, signedIndicator Ω y • g (x - y)) - (∫ y, signedIndicator Ω y • g (x₀ - y))‖ +
        ‖(∫ y, signedIndicator Ω y • g (x₀ - y)) - (∫ y, signedIndicator Ω y • G (x₀ - y))‖ := by
        have htr := norm_add_le
          ((∫ y, signedIndicator Ω y • G (x - y)) - (∫ y, signedIndicator Ω y • g (x - y)))
          (((∫ y, signedIndicator Ω y • g (x - y)) - (∫ y, signedIndicator Ω y • g (x₀ - y))) +
           ((∫ y, signedIndicator Ω y • g (x₀ - y)) - (∫ y, signedIndicator Ω y • G (x₀ - y))))
        have htr2 := norm_add_le
          ((∫ y, signedIndicator Ω y • g (x - y)) - (∫ y, signedIndicator Ω y • g (x₀ - y)))
          ((∫ y, signedIndicator Ω y • g (x₀ - y)) - (∫ y, signedIndicator Ω y • G (x₀ - y)))
        have hsum :
            ((∫ y, signedIndicator Ω y • G (x - y)) - (∫ y, signedIndicator Ω y • g (x - y))) +
            (((∫ y, signedIndicator Ω y • g (x - y)) - (∫ y, signedIndicator Ω y • g (x₀ - y))) +
             ((∫ y, signedIndicator Ω y • g (x₀ - y)) - (∫ y, signedIndicator Ω y • G (x₀ - y)))) =
            (∫ y, signedIndicator Ω y • G (x - y)) - (∫ y, signedIndicator Ω y • G (x₀ - y)) := by
          abel
        rw [hsum] at htr
        linarith
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [norm_sub_rev (∫ y, signedIndicator Ω y • g (x₀ - y))]
        linarith
    _ = ε := by ring

private lemma radial_sub_eq_intervalIntegral {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Set.Ici 0))
    (x h y : EuclideanSpace ℝ (Fin n)) :
    ψ ‖x + h - y‖ - ψ ‖x - y‖ =
      ∫ t in (0 : ℝ)..1,
        inner ℝ ((deriv ψ ‖x + t • h - y‖ * ‖x + t • h - y‖⁻¹) • (x + t • h - y)) h := by
  set γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • h - y
  set f : ℝ → ℝ := fun t ↦ ψ ‖γ t‖
  set f' : ℝ → ℝ := fun t ↦
    inner ℝ ((deriv ψ ‖γ t‖ * ‖γ t‖⁻¹) • γ t) h
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    hψ.continuousOn.comp (continuous_norm.comp
      ((continuous_const.add (continuous_id.smul continuous_const)).sub
        continuous_const)).continuousOn fun t _ ↦ norm_nonneg _
  have hderiv_ne : ∀ t : ℝ, γ t ≠ 0 → HasDerivAt f (f' t) t := by
    intro t ht
    have hγd : HasDerivAt γ h t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ x + s • h - y) ((1 : ℝ) • h) t :=
        (((hasDerivAt_id t).smul_const h).const_add x).sub_const y
      simpa [γ] using h1
    have hnd : HasDerivAt (fun s ↦ ‖γ s‖) (‖γ t‖⁻¹ * inner ℝ (γ t) h) t := by
      have h1 := (TauCeti.hasFDerivAt_norm_of_ne ht).comp_hasDerivAt t hγd
      simpa only [Function.comp_def, smul_apply, innerSL_apply_apply,
        smul_eq_mul] using h1
    have hpos : 0 < ‖γ t‖ := norm_pos_iff.mpr ht
    have hψd : HasDerivAt ψ (deriv ψ ‖γ t‖) ‖γ t‖ :=
      ((hψ.differentiableOn one_ne_zero _ hpos.le).differentiableAt
        (Filter.mem_of_superset (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hpos))
          Set.Ioi_subset_Ici_self)).hasDerivAt
    have hcomp := hψd.comp t hnd
    have hval : deriv ψ ‖γ t‖ * (‖γ t‖⁻¹ * inner ℝ (γ t) h) = f' t := by
      simp only [f', real_inner_smul_left]; ring
    rwa [hval] at hcomp
  have hf'_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      (∀ t ∈ Set.Ioo a b, γ t ≠ 0) →
      IntervalIntegrable f' volume a b := by
    intro a b ha hab hb hne
    have hdw_cont : ContinuousOn (derivWithin ψ (Set.Ici 0)) (Set.Icc 0 (‖x - y‖ + ‖h‖)) :=
      (hψ.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono
        fun u hu ↦ hu.1
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hdw_cont).isBounded.subset_closedBall 0
    have hcont_ioo : ContinuousOn f' (Set.Ioo a b) := by
      have hdw_ioi : ContinuousOn (deriv ψ) (Set.Ioi 0) :=
        continuousOn_deriv_Ioi_of_contDiffOn_Ici hψ
      have hγc : Continuous γ :=
        (continuous_const.add (continuous_id.smul continuous_const)).sub continuous_const
      have hd1 : ContinuousOn (fun t ↦ deriv ψ ‖γ t‖) (Set.Ioo a b) :=
        hdw_ioi.comp (continuous_norm.comp hγc).continuousOn fun t ht ↦ norm_pos_iff.mpr (hne t ht)
      have hd2 : ContinuousOn (fun t ↦ ‖γ t‖⁻¹) (Set.Ioo a b) :=
        (continuous_norm.comp hγc).continuousOn.inv₀ fun t ht ↦
          norm_ne_zero_iff.mpr (hne t ht)
      exact ((hd1.mul hd2).smul hγc.continuousOn).inner continuousOn_const
    have hmeas : AEStronglyMeasurable f' (volume.restrict (Set.Ioc a b)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact hcont_ioo.aestronglyMeasurable measurableSet_Ioo
    have hbd : ∀ t ∈ Set.Ioo a b, ‖f' t‖ ≤ M * ‖h‖ := by
      intro t ht
      have hne_t : γ t ≠ 0 := hne t ht
      have ht0 : 0 ≤ t := ha.trans ht.1.le
      have ht1 : t ≤ 1 := ht.2.le.trans hb
      have hnorm_le : ‖γ t‖ ≤ ‖x - y‖ + ‖h‖ := by
        have hrew : γ t = (x - y) + t • h := by simp only [γ]; abel
        rw [hrew]
        calc ‖(x - y) + t • h‖ ≤ ‖x - y‖ + ‖t • h‖ := norm_add_le _ _
          _ = ‖x - y‖ + |t| * ‖h‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖x - y‖ + 1 * ‖h‖ := by
              rw [abs_of_nonneg ht0]; gcongr
          _ = ‖x - y‖ + ‖h‖ := by ring
      have hdw_eq : deriv ψ ‖γ t‖ = derivWithin ψ (Set.Ici 0) ‖γ t‖ :=
        (derivWithin_of_mem_nhds (Filter.mem_of_superset
          (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (norm_pos_iff.mpr hne_t)))
          Set.Ioi_subset_Ici_self)).symm
      have hM_t : |deriv ψ ‖γ t‖| ≤ M := by
        rw [hdw_eq]
        have hmem := hM ⟨‖γ t‖, ⟨norm_nonneg _, hnorm_le⟩, rfl⟩
        simpa [Metric.mem_closedBall, Real.dist_eq] using hmem
      have hinner_le :
          |inner ℝ ((deriv ψ ‖γ t‖ * ‖γ t‖⁻¹) • γ t) h| ≤ |deriv ψ ‖γ t‖| * ‖h‖ := by
        rw [real_inner_smul_left, abs_mul, abs_mul, abs_inv, abs_norm]
        have hcs : |inner ℝ (γ t) h| ≤ ‖γ t‖ * ‖h‖ := abs_real_inner_le_norm _ _
        calc |deriv ψ ‖γ t‖| * ‖γ t‖⁻¹ * |inner ℝ (γ t) h|
            ≤ |deriv ψ ‖γ t‖| * ‖γ t‖⁻¹ * (‖γ t‖ * ‖h‖) := by gcongr
          _ = |deriv ψ ‖γ t‖| * ‖h‖ := by
              have hne' : ‖γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hne_t
              field_simp [hne']
      exact (hinner_le.trans (mul_le_mul_of_nonneg_right hM_t (norm_nonneg h)))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine (integrableOn_const (C := M * ‖h‖) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
    have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)), t ∈ Set.Ioo a b := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hne_b : ∀ᵐ t : ℝ ∂volume, t ≠ b := by rw [ae_iff]; simp [measure_singleton]
      filter_upwards [hne_b] with t htb hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩
    filter_upwards [hae] with t ht
    exact hbd t ht
  by_cases hh : h = 0
  · subst hh
    simp [f']
  · by_cases hex : ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1, γ t₀ = 0
    · obtain ⟨t₀, ht₀, hγt₀⟩ := hex
      have huniq : ∀ t : ℝ, γ t = 0 → t = t₀ := fun t ht ↦ by
        have hdiff : (t - t₀) • h = 0 := by
          have : γ t - γ t₀ = (t - t₀) • h := by simp only [γ]; module
          rw [ht, hγt₀, sub_self] at this
          exact this.symm
        rcases smul_eq_zero.mp hdiff with h0 | h0
        · exact sub_eq_zero.mp h0
        · exact absurd h0 hh
      have hne1 : ∀ t ∈ Set.Ioo (0 : ℝ) t₀, γ t ≠ 0 := fun t ht h0 ↦
        (ne_of_lt ht.2) (huniq t h0)
      have hne2 : ∀ t ∈ Set.Ioo t₀ (1 : ℝ), γ t ≠ 0 := fun t ht h0 ↦
        (ne_of_gt ht.1) (huniq t h0)
      have hint1 := hf'_int 0 t₀ le_rfl ht₀.1.le ht₀.2.le hne1
      have hint2 := hf'_int t₀ 1 ht₀.1.le ht₀.2.le le_rfl hne2
      have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₀.1.le
        (hf_cont.mono (Set.Icc_subset_Icc_right ht₀.2.le))
        (fun t ht ↦ hderiv_ne t (hne1 t ht)) hint1
      have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₀.2.le
        (hf_cont.mono (Set.Icc_subset_Icc_left ht₀.1.le))
        (fun t ht ↦ hderiv_ne t (hne2 t ht)) hint2
      have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have h1 : f 1 = ψ ‖x + h - y‖ := by simp [f, γ]
      have h0 : f 0 = ψ ‖x - y‖ := by simp [f, γ]
      linarith
    · push Not at hex
      have hint := hf'_int 0 1 le_rfl zero_le_one le_rfl hex
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hf_cont
        (fun t ht ↦ hderiv_ne t (hex t ht)) hint
      simpa [f, γ] using hftc.symm

/-- For a $C^1([0, \infty))$ radial profile `ψ` with integrable `z ↦ ψ ‖z‖` and
`z ↦ deriv ψ ‖z‖` on `ℝⁿ` (`n ≥ 1`), the nonlocal curvature `nonlocalCurvature (fun z ↦ ψ ‖z‖) Ω`
has gradient `∫ y, (signedIndicator Ω y * deriv ψ ‖x - y‖) • (‖x - y‖⁻¹ • (x - y))` at every
`x ∈ ℝⁿ`. -/
theorem hasGradientAt_nonlocalCurvature_smooth {n : ℕ} (hn : 1 ≤ n) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Set.Ici 0))
    (hψ_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ψ ‖z‖) volume)
    (hψ'_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ deriv ψ ‖z‖) volume)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (nonlocalCurvature (fun z ↦ ψ ‖z‖) Ω)
      (∫ y, (signedIndicator Ω y * deriv ψ ‖x - y‖) •
        (‖x - y‖⁻¹ • (x - y))) x := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  set G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ (deriv ψ ‖z‖ * ‖z‖⁻¹) • z
  have hG_int : Integrable G volume := integrable_radial_grad_field hn hψ hψ'_int
  set V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ ∫ y, signedIndicator Ω y • G (u - y)
  have hV_eq : ∀ u, V u =
      ∫ y, (signedIndicator Ω y * deriv ψ ‖u - y‖) • (‖u - y‖⁻¹ • (u - y)) := fun u ↦ by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [G, smul_smul]; ring_nf
  have hV_cont : Continuous V := continuous_signedIndicator_conv hG_int hΩ
  have hG_shift_int : ∀ u : EuclideanSpace ℝ (Fin n),
      Integrable (fun y ↦ signedIndicator Ω y • G (u - y)) volume :=
    integrable_signedIndicator_smul_sub hG_int hΩ
  have hdiff_eq : ∀ h : EuclideanSpace ℝ (Fin n),
      nonlocalCurvature (fun z ↦ ψ ‖z‖) Ω (x + h) -
        nonlocalCurvature (fun z ↦ ψ ‖z‖) Ω x =
      ∫ t in (0 : ℝ)..1, inner ℝ (V (x + t • h)) h := by
    intro h
    rw [nonlocalCurvature_def, nonlocalCurvature_def,
      ← integral_sub (integrable_kernel_mul_signedIndicator hψ_int hΩ (x + h))
        (integrable_kernel_mul_signedIndicator hψ_int hΩ x)]
    have hsub :
        (fun y ↦ ψ ‖x + h - y‖ * signedIndicator Ω y - ψ ‖x - y‖ * signedIndicator Ω y) =
        fun y ↦ ∫ t in (0 : ℝ)..1,
          signedIndicator Ω y * inner ℝ (G (x + t • h - y)) h := by
      ext y
      rw [← sub_mul, radial_sub_eq_intervalIntegral hψ x h y, mul_comm,
        ← intervalIntegral.integral_const_mul]
    rw [hsub]
    have hprod_int :
        Integrable (Function.uncurry fun (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) ↦
          signedIndicator Ω y * inner ℝ (G (x + t • h - y)) h)
        ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod volume) := by
      rw [integrable_prod_iff]
      · refine ⟨ae_of_all _ fun t ↦ ?_, ?_⟩
        · have h1 := (innerSL ℝ h).integrable_comp (hG_shift_int (x + t • h))
          refine h1.congr (ae_of_all _ fun y ↦ ?_)
          simp [real_inner_comm]
        · have hconst : ∀ t : ℝ,
              ∫ y, ‖signedIndicator Ω y * inner ℝ (G (x + t • h - y)) h‖ ≤
                ‖h‖ * ∫ z, ‖G z‖ := fun t ↦ by
            calc ∫ y, ‖signedIndicator Ω y * inner ℝ (G (x + t • h - y)) h‖
                ≤ ∫ y, ‖h‖ * ‖G (x + t • h - y)‖ := by
                  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                    (((hG_int.norm.comp_neg).comp_sub_right (x + t • h)).const_mul ‖h‖ |>.congr
                      (ae_of_all _ fun y ↦ by simp [neg_sub]))
                    (ae_of_all _ fun y ↦ ?_)
                  dsimp only
                  rw [norm_mul, norm_signedIndicator, one_mul, Real.norm_eq_abs, mul_comm]
                  exact abs_real_inner_le_norm _ _
              _ = ‖h‖ * ∫ y, ‖G (x + t • h - y)‖ := integral_const_mul _ _
              _ = ‖h‖ * ∫ z, ‖G z‖ := by
                  congr 1
                  calc ∫ y, ‖G (x + t • h - y)‖
                      = ∫ y, ‖G (-(y - (x + t • h)))‖ := by simp_rw [neg_sub]
                    _ = ∫ z, ‖G (-z)‖ :=
                        integral_sub_right_eq_self (fun z ↦ ‖G (-z)‖) (x + t • h)
                    _ = ∫ z, ‖G z‖ := integral_neg_eq_self (fun z ↦ ‖G z‖) volume
          have hmeas_int : AEStronglyMeasurable
              (fun t : ℝ ↦ ∫ y, ‖signedIndicator Ω y * inner ℝ (G (x + t • h - y)) h‖)
              (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
            have hnorm_eq :
                (fun t : ℝ ↦ ∫ y, ‖signedIndicator Ω y * inner ℝ (G (x + t • h - y)) h‖) =
                fun _ ↦ ∫ z, |inner ℝ (G z) h| := by
              ext t
              calc ∫ y, ‖signedIndicator Ω y * inner ℝ (G (x + t • h - y)) h‖
                  = ∫ y, |inner ℝ (G (x + t • h - y)) h| := by
                    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
                    dsimp only
                    rw [norm_mul, norm_signedIndicator, one_mul, Real.norm_eq_abs]
                _ = ∫ y, |inner ℝ (G (-(y - (x + t • h)))) h| := by simp_rw [neg_sub]
                _ = ∫ z, |inner ℝ (G (-z)) h| :=
                    integral_sub_right_eq_self (fun z ↦ |inner ℝ (G (-z)) h|) (x + t • h)
                _ = ∫ z, |inner ℝ (G z) h| :=
                    integral_neg_eq_self (fun z ↦ |inner ℝ (G z) h|) volume
            rw [hnorm_eq]
            exact aestronglyMeasurable_const
          refine (integrableOn_const (C := ‖h‖ * ∫ z, ‖G z‖)
            (hs := measure_Ioc_lt_top.ne)).mono' hmeas_int ?_
          exact ae_of_all _ fun t ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
            exact hconst t
      · have hne_diag : ∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin n)
            ∂((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod volume),
            x + p.1 • h - p.2 ≠ 0 := by
          rw [Measure.ae_prod_iff_ae_ae]
          · refine ae_of_all _ fun t ↦ ?_
            have : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, y ≠ x + t • h := by
              rw [ae_iff]; simp [measure_singleton]
            filter_upwards [this] with y hy
            exact sub_ne_zero.mpr hy.symm
          · exact (isClosed_eq ((continuous_const.add
              (continuous_fst.smul continuous_const)).sub continuous_snd)
              continuous_const).measurableSet.compl
        have hdw_ioi : ContinuousOn (deriv ψ) (Set.Ioi 0) :=
          continuousOn_deriv_Ioi_of_contDiffOn_Ici hψ
        set S : Set (ℝ × EuclideanSpace ℝ (Fin n)) := {p | x + p.1 • h - p.2 ≠ 0}
        have hS_meas : MeasurableSet S :=
          (isClosed_eq ((continuous_const.add
            (continuous_fst.smul continuous_const)).sub continuous_snd)
            continuous_const).measurableSet.compl
        have hG_prod_cont : ContinuousOn
            (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ inner ℝ (G (x + p.1 • h - p.2)) h) S := by
          have hmap : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ x + p.1 • h - p.2) :=
            (continuous_const.add (continuous_fst.smul continuous_const)).sub continuous_snd
          have h1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
              deriv ψ ‖x + p.1 • h - p.2‖) S :=
            hdw_ioi.comp (continuous_norm.comp hmap).continuousOn fun p hp ↦ norm_pos_iff.mpr hp
          have h2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
              ‖x + p.1 • h - p.2‖⁻¹) S :=
            (continuous_norm.comp hmap).continuousOn.inv₀ fun p hp ↦ norm_ne_zero_iff.mpr hp
          exact ((h1.mul h2).smul hmap.continuousOn).inner continuousOn_const
        have hG_prod_meas : AEStronglyMeasurable
            (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ inner ℝ (G (x + p.1 • h - p.2)) h)
            ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod volume) := by
          have hae : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ inner ℝ (G (x + p.1 • h - p.2)) h)
              =ᵐ[(volume.restrict (Set.uIoc (0 : ℝ) 1)).prod volume]
              S.indicator (fun p ↦ inner ℝ (G (x + p.1 • h - p.2)) h) := by
            filter_upwards [hne_diag] with p hp
            have hpS : p ∈ S := hp
            simp [Set.indicator_of_mem hpS]
          exact ((aestronglyMeasurable_indicator_iff hS_meas).mpr
            (hG_prod_cont.aestronglyMeasurable hS_meas)).congr hae.symm
        exact ((measurable_signedIndicator hΩ).comp measurable_snd).aestronglyMeasurable.mul
          hG_prod_meas
    rw [← MeasureTheory.intervalIntegral_integral_swap hprod_int]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hcomm := (innerSL ℝ h).integral_comp_comm (hG_shift_int (x + t • h))
    simpa [V, real_inner_comm, real_inner_smul_right] using hcomm
  rw [← hV_eq x, hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hV_cont.continuousAt ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [hdiff_eq h, InnerProductSpace.toDual_apply_apply]
  have hconst_int : inner ℝ (V x) h = ∫ _t in (0 : ℝ)..1, inner ℝ (V x) h := by
    simp
  have hsub_int := intervalIntegral.integral_sub
    (a := (0 : ℝ)) (b := 1) (μ := volume)
    (f := fun t : ℝ ↦ inner ℝ (V (x + t • h)) h)
    (g := fun _t : ℝ ↦ inner ℝ (V x) h)
    (((hV_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
      continuous_const).intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1)
  rw [hconst_int, ← hsub_int]
  calc ‖∫ t in (0 : ℝ)..1, (inner ℝ (V (x + t • h)) h - inner ℝ (V x) h)‖
      ≤ ∫ t in (0 : ℝ)..1, ‖inner ℝ (V (x + t • h)) h - inner ℝ (V x) h‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _t in (0 : ℝ)..1, ε * ‖h‖ := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_
          (continuous_const.intervalIntegrable 0 1) fun t ht ↦ ?_
        · exact (((hV_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
            continuous_const).sub continuous_const).norm.intervalIntegrable 0 1
        · rw [← inner_sub_left, Real.norm_eq_abs]
          have hdist : dist (x + t • h) x < δ := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg ht.1]
            calc t * ‖h‖ ≤ 1 * ‖h‖ := by gcongr; exact ht.2
              _ = ‖h‖ := one_mul _
              _ < δ := hh
          have hle := (hball hdist).le
          rw [dist_eq_norm] at hle
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg h))
    _ = ε * ‖h‖ := by simp

/-- The nonlocal curvature of a measurable set with respect to a $C^1([0, \infty))$ radial profile
`ψ` having integrable `z ↦ ψ ‖z‖` and `z ↦ deriv ψ ‖z‖` is globally $C^1(\mathbb{R}^n)$. -/
theorem contDiff_nonlocalCurvature_smooth {n : ℕ} (hn : 1 ≤ n) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Set.Ici 0))
    (hψ_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ψ ‖z‖) volume)
    (hψ'_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ deriv ψ ‖z‖) volume)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω) :
    ContDiff ℝ 1 (nonlocalCurvature (fun z ↦ ψ ‖z‖) Ω) := by
  set G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ (deriv ψ ‖z‖ * ‖z‖⁻¹) • z
  have hG_int : Integrable G volume := integrable_radial_grad_field hn hψ hψ'_int
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦
    (hasGradientAt_nonlocalCurvature_smooth hn hψ hψ_int hψ'_int hΩ x).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ (nonlocalCurvature (fun z ↦ ψ ‖z‖) Ω) =
      fun x ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (∫ y, signedIndicator Ω y • G (x - y)) := by
    ext x v
    have hg := hasGradientAt_nonlocalCurvature_smooth hn hψ hψ_int hψ'_int hΩ x
    rw [hasGradientAt_iff_hasFDerivAt] at hg
    rw [hg.fderiv]
    congr 2
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [G, smul_smul]; ring_nf
  rw [hfderiv]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp
    (continuous_signedIndicator_conv hG_int hΩ)

/-- Directional derivative integral formula for the smooth-kernel nonlocal curvature. -/
theorem inner_gradient_nonlocalCurvature_smooth {n : ℕ} (hn : 1 ≤ n) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Set.Ici 0))
    (hψ_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ψ ‖z‖) volume)
    (hψ'_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ deriv ψ ‖z‖) volume)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (x e : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (gradient (nonlocalCurvature (fun z ↦ ψ ‖z‖) Ω) x) e =
      ∫ y, signedIndicator Ω y * deriv ψ ‖x - y‖ * (inner ℝ (x - y) e / ‖x - y‖) := by
  have hg := hasGradientAt_nonlocalCurvature_smooth hn hψ hψ_int hψ'_int hΩ x
  rw [hg.gradient]
  have hint : Integrable
      (fun y ↦ (signedIndicator Ω y * deriv ψ ‖x - y‖) • (‖x - y‖⁻¹ • (x - y))) volume := by
    have hG_int := integrable_radial_grad_field hn hψ hψ'_int
    have h2 := integrable_signedIndicator_smul_sub hG_int hΩ x
    refine h2.congr (ae_of_all _ fun y ↦ ?_)
    simp only [smul_smul]; ring_nf
  have hcomm := (innerSL ℝ e).integral_comp_comm hint
  have hrew : ∀ y, inner ℝ ((signedIndicator Ω y * deriv ψ ‖x - y‖) • (‖x - y‖⁻¹ • (x - y))) e =
      signedIndicator Ω y * deriv ψ ‖x - y‖ * (inner ℝ (x - y) e / ‖x - y‖) := fun y ↦ by
    rw [real_inner_smul_left, real_inner_smul_left, div_eq_inv_mul]
  calc inner ℝ (∫ y, (signedIndicator Ω y * deriv ψ ‖x - y‖) • (‖x - y‖⁻¹ • (x - y))) e
      = innerSL ℝ e (∫ y, (signedIndicator Ω y * deriv ψ ‖x - y‖) • (‖x - y‖⁻¹ • (x - y))) := by
        simp [real_inner_comm]
    _ = ∫ y, innerSL ℝ e ((signedIndicator Ω y * deriv ψ ‖x - y‖) • (‖x - y‖⁻¹ • (x - y))) :=
        hcomm.symm
    _ = ∫ y, signedIndicator Ω y * deriv ψ ‖x - y‖ * (inner ℝ (x - y) e / ‖x - y‖) := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only [innerSL_apply_apply]
        rw [real_inner_comm]
        exact hrew y

end SmoothGradient

end Papers.arxiv_2212_01530
