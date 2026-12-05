module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Mukherjee, "Log-convexity and the
   overpartition function", arXiv:2201.07836, https://arxiv.org/abs/2201.07836, DOI:
   https://doi.org/10.1007/s11139-022-00578-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07836.CircleMethodSetup

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Complex.Sqrt

/-!
# Fubini--Cauchy Contour Homotopy and Saddle-Point Model Integral

This module proves under standard Lean axioms the holomorphic homotopy theorem for interval
integrals, performs the exact $w$-plane contour deformation ($z = t w^2$) for the major-arc model
integral, and evaluates the full vertical-line integral of `wKernel μ` in closed form via shifted
Gaussian contour deformation and integration by parts, supporting Gargi Mukherjee, *Log-convexity
and the overpartition function* (`arXiv:2201.07836`).

## Main declarations

* `Papers.arxiv_2201_07836.wKernel`, `Papers.arxiv_2201_07836.wKernel_def`: saddle-point
  integrand $w^2 \exp\bigl(\frac{\mu}{2}(w^2 + w^{-2})\bigr)$.
* `Papers.arxiv_2201_07836.wLine_phase_re`: explicit real part along $w = 1 + i u$.
* `Papers.arxiv_2201_07836.major_arc_model_eq_w_deformed`: exact deformation of the major-arc
  model integral to the vertical segment $\Re w = 1$ plus horizontal end-segments.
* `Papers.arxiv_2201_07836.integral_wKernel_vertical_eq`: closed-form evaluation of
  $\int_{-\infty}^{\infty} \mathrm{wKernel}(\mu, 1 + i u)\,du$.

## Source correspondence

* `main.tex`: saddle-point evaluation supporting Section 2,
  Lemma 2.3.

## Formalization Notes

See `README.md#formalization-notes` for why Lemma 2.3's relative error bound is proved directly
via the circle method rather than the $N = 3$ Rademacher--Zuckerman truncation.
-/

@[expose] public section

open MeasureTheory Filter Topology Complex Set
open scoped BigOperators Real

namespace Papers.arxiv_2201_07836

/-! ### Section 4: Fubini--Cauchy Contour Homotopy and Saddle-Point Model Integral -/

private lemma intervalIntegral_holomorphic_homotopy {U : Set ℂ} {f f' : ℂ → ℂ}
    {γ₀ γ₁ γ₀' γ₁' : ℝ → ℂ} {A B : ℝ} (hAB : A ≤ B)
    (hf_cont : ContinuousOn f U) (hf'_cont : ContinuousOn f' U)
    (hf_deriv : ∀ z ∈ U, HasDerivAt f (f' z) z)
    (hγ₀_deriv : ∀ u ∈ Icc A B, HasDerivAt γ₀ (γ₀' u) u)
    (hγ₁_deriv : ∀ u ∈ Icc A B, HasDerivAt γ₁ (γ₁' u) u)
    (hγ₀'_cont : ContinuousOn γ₀' (Icc A B)) (hγ₁'_cont : ContinuousOn γ₁' (Icc A B))
    (hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc A B,
      (1 - (s : ℂ)) * γ₀ u + (s : ℂ) * γ₁ u ∈ U) :
    (∫ u in A..B, f (γ₁ u) * γ₁' u) - (∫ u in A..B, f (γ₀ u) * γ₀' u) =
      (∫ s in (0 : ℝ)..1, f ((1 - (s : ℂ)) * γ₀ B + (s : ℂ) * γ₁ B) * (γ₁ B - γ₀ B)) -
      (∫ s in (0 : ℝ)..1, f ((1 - (s : ℂ)) * γ₀ A + (s : ℂ) * γ₁ A) * (γ₁ A - γ₀ A)) := by
  have hγ₀_cont : ContinuousOn γ₀ (Icc A B) := fun u hu ↦
    (hγ₀_deriv u hu).continuousAt.continuousWithinAt
  have hγ₁_cont : ContinuousOn γ₁ (Icc A B) := fun u hu ↦
    (hγ₁_deriv u hu).continuousAt.continuousWithinAt
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc A B
  let W : ℝ × ℝ → ℂ := fun p ↦ (1 - (p.1 : ℂ)) * γ₀ p.2 + (p.1 : ℂ) * γ₁ p.2
  let Wu : ℝ × ℝ → ℂ := fun p ↦ (1 - (p.1 : ℂ)) * γ₀' p.2 + (p.1 : ℂ) * γ₁' p.2
  let g : ℝ × ℝ → ℂ := fun p ↦
    f' (W p) * (γ₁ p.2 - γ₀ p.2) * Wu p + f (W p) * (γ₁' p.2 - γ₀' p.2)
  have hW_maps : MapsTo W K U := fun ⟨s, u⟩ ⟨hs, hu⟩ ↦ hmaps s hs u hu
  have hW_cont : ContinuousOn W K :=
    ((continuous_const.sub (Complex.continuous_ofReal.comp continuous_fst)).continuousOn.mul
      (hγ₀_cont.comp continuous_snd.continuousOn fun p (hp : p ∈ K) ↦ hp.2)).add
    ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
      (hγ₁_cont.comp continuous_snd.continuousOn fun p (hp : p ∈ K) ↦ hp.2))
  have hWu_cont : ContinuousOn Wu K :=
    ((continuous_const.sub (Complex.continuous_ofReal.comp continuous_fst)).continuousOn.mul
      (hγ₀'_cont.comp continuous_snd.continuousOn fun p (hp : p ∈ K) ↦ hp.2)).add
    ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
      (hγ₁'_cont.comp continuous_snd.continuousOn fun p (hp : p ∈ K) ↦ hp.2))
  have hg_cont : ContinuousOn g K :=
    (((hf'_cont.comp hW_cont hW_maps).mul
      ((hγ₁_cont.sub hγ₀_cont).comp continuous_snd.continuousOn
        fun p (hp : p ∈ K) ↦ hp.2)).mul hWu_cont).add
    ((hf_cont.comp hW_cont hW_maps).mul
      ((hγ₁'_cont.sub hγ₀'_cont).comp continuous_snd.continuousOn fun p (hp : p ∈ K) ↦ hp.2))
  have hint_γ₁ : IntervalIntegrable (fun u ↦ f (γ₁ u) * γ₁' u) volume A B := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hAB]
    exact ((hf_cont.comp hγ₁_cont fun u hu ↦ by
      simpa [W] using hmaps 1 ⟨zero_le_one, le_rfl⟩ u hu).mul hγ₁'_cont).integrableOn_compact
      isCompact_Icc
  have hint_γ₀ : IntervalIntegrable (fun u ↦ f (γ₀ u) * γ₀' u) volume A B := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hAB]
    exact ((hf_cont.comp hγ₀_cont fun u hu ↦ by
      simpa [W] using hmaps 0 ⟨le_rfl, zero_le_one⟩ u hu).mul hγ₀'_cont).integrableOn_compact
      isCompact_Icc
  have hftc_s : ∀ u ∈ Icc A B, f (γ₁ u) * γ₁' u - f (γ₀ u) * γ₀' u = ∫ s in (0 : ℝ)..1, g (s, u) :=
    fun u hu ↦ by
      have hder : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ f (W (s, u)) * Wu (s, u)) (g (s, u)) s := fun s hs ↦ by
        rw [uIcc_of_le zero_le_one] at hs
        have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 s := (hasDerivAt_id s).ofReal_comp
        have hWs : HasDerivAt (fun s : ℝ ↦ W (s, u)) (γ₁ u - γ₀ u) s :=
          (((h1.const_sub 1).mul_const (γ₀ u)).add (h1.mul_const (γ₁ u))).congr_deriv (by ring)
        have hWus : HasDerivAt (fun s : ℝ ↦ Wu (s, u)) (γ₁' u - γ₀' u) s :=
          (((h1.const_sub 1).mul_const (γ₀' u)).add (h1.mul_const (γ₁' u))).congr_deriv (by ring)
        have hfWs : HasDerivAt (fun s : ℝ ↦ f (W (s, u))) (f' (W (s, u)) * (γ₁ u - γ₀ u)) s :=
          (hf_deriv (W (s, u)) (hmaps s hs u hu)).comp s hWs
        exact (hfWs.mul hWus).congr_deriv (by ring)
      have hint_s : IntervalIntegrable (fun s ↦ g (s, u)) volume 0 1 :=
        (hg_cont.comp (Continuous.continuousOn (by fun_prop))
          fun s hs ↦ ⟨by rwa [uIcc_of_le zero_le_one] at hs, hu⟩).intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_s]; simp [W, Wu]
  have hftc_u : ∀ s ∈ Icc (0 : ℝ) 1, ∫ u in A..B, g (s, u) =
      f (W (s, B)) * (γ₁ B - γ₀ B) - f (W (s, A)) * (γ₁ A - γ₀ A) := fun s hs ↦ by
    have hder : ∀ u ∈ uIcc A B,
        HasDerivAt (fun u : ℝ ↦ f (W (s, u)) * (γ₁ u - γ₀ u)) (g (s, u)) u := fun u hu ↦ by
      rw [uIcc_of_le hAB] at hu
      have hWu : HasDerivAt (fun u : ℝ ↦ W (s, u)) (Wu (s, u)) u :=
        (hγ₀_deriv u hu).const_mul (1 - (s : ℂ)) |>.add ((hγ₁_deriv u hu).const_mul (s : ℂ))
      have hfW : HasDerivAt (fun u : ℝ ↦ f (W (s, u))) (f' (W (s, u)) * Wu (s, u)) u :=
        (hf_deriv (W (s, u)) (hmaps s hs u hu)).comp u hWu
      have hsub_d : HasDerivAt (fun u : ℝ ↦ γ₁ u - γ₀ u) (γ₁' u - γ₀' u) u :=
        (hγ₁_deriv u hu).sub (hγ₀_deriv u hu)
      exact (hfW.mul hsub_d).congr_deriv (by dsimp only [g]; ring)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((hg_cont.comp (Continuous.continuousOn (by fun_prop))
        fun u hu ↦ ⟨hs, by rwa [uIcc_of_le hAB] at hu⟩).intervalIntegrable)
  have hg_int : Integrable g ((volume.restrict (Ioc (0 : ℝ) 1)).prod
      (volume.restrict (Ioc A B))) := by
    rw [Measure.prod_restrict]
    exact (hg_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hswap : ∫ u in A..B, ∫ s in (0 : ℝ)..1, g (s, u) =
      ∫ s in (0 : ℝ)..1, ∫ u in A..B, g (s, u) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hAB]
    exact (MeasureTheory.integral_integral_swap hg_int).symm
  have hint_bd : ∀ u ∈ Icc A B,
      IntervalIntegrable (fun s : ℝ ↦ f (W (s, u)) * (γ₁ u - γ₀ u)) volume 0 1 := fun u hu ↦ by
    have hcW : ContinuousOn (fun s : ℝ ↦ W (s, u)) (uIcc 0 1) :=
      hW_cont.comp (Continuous.continuousOn (by fun_prop))
        fun s hs ↦ ⟨by rwa [uIcc_of_le zero_le_one] at hs, hu⟩
    have hmW : MapsTo (fun s : ℝ ↦ W (s, u)) (uIcc 0 1) U :=
      fun s hs ↦ hmaps s (by rwa [uIcc_of_le zero_le_one] at hs) u hu
    exact ((hf_cont.comp hcW hmW).mul continuousOn_const).intervalIntegrable
  rw [← intervalIntegral.integral_sub hint_γ₁ hint_γ₀,
    intervalIntegral.integral_congr fun u hu ↦ hftc_s u (by rwa [uIcc_of_le hAB] at hu),
    hswap,
    intervalIntegral.integral_congr fun s hs ↦ hftc_u s (by rwa [uIcc_of_le zero_le_one] at hs),
    intervalIntegral.integral_sub (hint_bd B ⟨hAB, le_rfl⟩) (hint_bd A ⟨le_rfl, hAB⟩)]

/-- Symmetrized saddle-point kernel $w^2 \exp\bigl(\frac{\mu}{2}(w^2 + w^{-2})\bigr)$ used to
extract the $n$-th overpartition coefficient after substituting $z = \frac{\mu}{2n} w^2$. -/
noncomputable def wKernel (μ : ℝ) (w : ℂ) : ℂ :=
  w ^ 2 * Complex.exp (((μ / 2 : ℝ) : ℂ) * (w ^ 2 + (w ^ 2)⁻¹))

/-- Definitional equation for `wKernel`. -/
theorem wKernel_def (μ : ℝ) (w : ℂ) :
    wKernel μ w = w ^ 2 * Complex.exp (((μ / 2 : ℝ) : ℂ) * (w ^ 2 + (w ^ 2)⁻¹)) := rfl

private noncomputable def wKernelDeriv (μ : ℝ) (w : ℂ) : ℂ :=
  (2 * w + w ^ 2 * (((μ / 2 : ℝ) : ℂ) * (2 * w - 2 * w / (w ^ 2) ^ 2))) *
    Complex.exp (((μ / 2 : ℝ) : ℂ) * (w ^ 2 + (w ^ 2)⁻¹))

private lemma hasDerivAt_wKernel (μ : ℝ) {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (wKernel μ) (wKernelDeriv μ w) w := by
  have hpow : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * w) w :=
    (hasDerivAt_pow 2 w).congr_deriv (by norm_num)
  have hinv : HasDerivAt (fun z : ℂ ↦ (z ^ 2)⁻¹) (-(2 * w) / (w ^ 2) ^ 2) w :=
    hpow.inv (pow_ne_zero 2 hw)
  have hsum : HasDerivAt (fun z : ℂ ↦ z ^ 2 + (z ^ 2)⁻¹) (2 * w - 2 * w / (w ^ 2) ^ 2) w :=
    (hpow.add hinv).congr_deriv (by ring)
  have hexp : HasDerivAt (fun z : ℂ ↦ Complex.exp (((μ / 2 : ℝ) : ℂ) * (z ^ 2 + (z ^ 2)⁻¹)))
      (Complex.exp (((μ / 2 : ℝ) : ℂ) * (w ^ 2 + (w ^ 2)⁻¹)) *
        (((μ / 2 : ℝ) : ℂ) * (2 * w - 2 * w / (w ^ 2) ^ 2))) w :=
    ((hsum.const_mul ((μ / 2 : ℝ) : ℂ)).cexp).congr_deriv (by ring)
  exact (hpow.mul hexp).congr_deriv (by unfold wKernelDeriv; ring)

private lemma hasDerivAt_sqrt_one_add_sq (v : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2)) (v / Real.sqrt (1 + v ^ 2)) v := by
  have hv1 : 0 < 1 + v ^ 2 := by positivity
  have hs_ne : Real.sqrt (1 + v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hv1).ne'
  have hp : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * v) v :=
    ((hasDerivAt_pow 2 v).const_add 1).congr_deriv (by norm_num)
  exact (hp.sqrt hv1.ne').congr_deriv (by field_simp [hs_ne])

private lemma cpow_one_half_sq (z : ℂ) : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
  simp [show ((1 : ℂ) / 2) = (2 : ℂ)⁻¹ by norm_num, Complex.cpow_ofNat_inv_pow]

private lemma sq_cpow_one_half_of_re_pos {u : ℂ} (hu : 0 < u.re) :
    (u ^ 2) ^ ((1 : ℂ) / 2) = u := by
  have hsq : ((u ^ 2) ^ ((1 : ℂ) / 2)) ^ 2 = u ^ 2 := cpow_one_half_sq (u ^ 2)
  have hmul : ((u ^ 2) ^ ((1 : ℂ) / 2) - u) * ((u ^ 2) ^ ((1 : ℂ) / 2) + u) = 0 := by
    linear_combination hsq
  have hre_nn : 0 ≤ ((u ^ 2) ^ ((1 : ℂ) / 2)).re := by
    rw [show (u ^ 2) ^ ((1 : ℂ) / 2) = Complex.sqrt (u ^ 2) by
      rw [Complex.sqrt, show (2⁻¹ : ℂ) = (1 : ℂ) / 2 by norm_num]]
    exact Complex.sqrt_re_nonneg (u ^ 2)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp only [add_re, zero_re] at hre; linarith)

/-- Exact contour deformation of the major-arc model integral onto the vertical segment
$w = 1 + i v$ ($|v| \le 2/\sqrt{5}$) plus two horizontal end-segments. -/
theorem major_arc_model_eq_w_deformed {n : ℕ} (hn : 1 ≤ n) :
    let μ : ℝ := Real.pi * Real.sqrt n
    let t : ℝ := Real.pi / (2 * Real.sqrt n)
    let a : ℝ := 3 / Real.sqrt 5
    let b : ℝ := 2 / Real.sqrt 5
    (∫ θ in (-((12 / 5 : ℝ) * t))..((12 / 5 : ℝ) * t),
        (1 / 2 : ℂ) * (((t : ℂ) - Complex.I * (θ : ℂ)) / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2) *
          Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ) +
            (Real.pi : ℂ) ^ 2 / (4 * ((t : ℂ) - Complex.I * (θ : ℂ))))) =
      ((t * Real.sqrt (t / Real.pi) : ℝ) : ℂ) *
        (∫ v in (-b)..b, wKernel μ (1 + Complex.I * (v : ℂ))) +
      (((t * Real.sqrt (t / Real.pi) : ℝ) : ℂ) / Complex.I) *
        ((∫ s in (0 : ℝ)..1,
            wKernel μ ((1 + s * (a - 1) : ℝ) + Complex.I * (b : ℂ)) * ((a - 1 : ℝ) : ℂ)) -
          (∫ s in (0 : ℝ)..1,
            wKernel μ ((1 + s * (a - 1) : ℝ) - Complex.I * (b : ℂ)) * ((a - 1 : ℝ) : ℂ))) := by
  intro μ t a b
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have ht0 : 0 < t := by dsimp only [t]; positivity
  have hb0 : 0 < b := by dsimp only [b]; positivity
  have hnt : (n : ℝ) * t = μ / 2 := by
    dsimp only [t, μ]
    calc (n : ℝ) * (Real.pi / (2 * Real.sqrt n))
        = (Real.sqrt n * Real.sqrt n) * (Real.pi / (2 * Real.sqrt n)) := by
          rw [Real.mul_self_sqrt hn0.le]
      _ = _ := by field_simp [hsn.ne']
  have hpi4t : Real.pi ^ 2 / (4 * t) = μ / 2 := by
    dsimp only [t, μ]; field_simp [Real.pi_ne_zero, hsn.ne']; ring
  let gY : ℝ → ℂ := fun y ↦ (1 / 2 : ℂ) *
    (((t : ℂ) + Complex.I * (y : ℂ)) / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2) *
      Complex.exp (((t : ℂ) + Complex.I * (y : ℂ)) * (n : ℂ) +
        (Real.pi : ℂ) ^ 2 / (4 * ((t : ℂ) + Complex.I * (y : ℂ))))
  have hgY_cont : Continuous gY := by
    refine (continuous_const.mul (Continuous.cpow
      ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).div_const _)
      continuous_const fun y ↦ Or.inl ?_)).mul
      (Complex.continuous_exp.comp ((by fun_prop : Continuous fun y : ℝ ↦ _).add
        (continuous_const.div (by fun_prop) fun y h0 ↦ ?_)))
    · rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
      exact mul_pos (inv_pos.mpr Real.pi_pos) (by simp [ht0])
    · have h0' : (t : ℂ) + Complex.I * (y : ℂ) = 0 := (mul_eq_zero.mp h0).resolve_left (by norm_num)
      have hre := congrArg Complex.re h0'; simp at hre; linarith
  have hflip : (∫ θ in (-((12 / 5 : ℝ) * t))..((12 / 5 : ℝ) * t),
      (1 / 2 : ℂ) * (((t : ℂ) - Complex.I * (θ : ℂ)) / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2) *
        Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ) +
          (Real.pi : ℂ) ^ 2 / (4 * ((t : ℂ) - Complex.I * (θ : ℂ))))) =
      ∫ y in (-((12 / 5 : ℝ) * t))..((12 / 5 : ℝ) * t), gY y := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -((12 / 5 : ℝ) * t))
      (b := (12 / 5 : ℝ) * t) gY
    rw [neg_neg] at hcomp; rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [gY]; push_cast; congr 2; · congr 2; ring
    · congr 1; · ring
      · congr 1; ring
  rw [hflip]
  let φ : ℝ → ℝ := fun v ↦ 2 * t * v * Real.sqrt (1 + v ^ 2)
  let φ' : ℝ → ℝ := fun v ↦ 2 * t * (Real.sqrt (1 + v ^ 2) + v ^ 2 / Real.sqrt (1 + v ^ 2))
  have hφ_deriv : ∀ v : ℝ, HasDerivAt φ (φ' v) v := fun v ↦
    ((by simpa using (hasDerivAt_id v).const_mul (2 * t) : HasDerivAt (fun x ↦ 2 * t * x) _ v).mul
      (hasDerivAt_sqrt_one_add_sq v)).congr_deriv (by dsimp only [φ']; ring)
  have hφ'_cont : Continuous φ' :=
    continuous_const.mul ((Real.continuous_sqrt.comp (by fun_prop)).add
      ((continuous_pow 2).div (Real.continuous_sqrt.comp (by fun_prop))
        fun v ↦ (Real.sqrt_pos.mpr (by positivity)).ne'))
  have hab_sq : Real.sqrt (1 + b ^ 2) = a := by
    dsimp only [a, b]
    rw [show 1 + (2 / Real.sqrt 5) ^ 2 = (3 / Real.sqrt 5) ^ 2 by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num, Real.sqrt_sq (by positivity)]
  have hφ_b : φ b = (12 / 5 : ℝ) * t := by
    dsimp only [φ]; rw [hab_sq]; dsimp only [a, b]
    calc 2 * t * (2 / Real.sqrt 5) * (3 / Real.sqrt 5)
        = (12 * t) / (Real.sqrt 5 * Real.sqrt 5) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (by norm_num)]; ring
  have hφ_nb : φ (-b) = -((12 / 5 : ℝ) * t) := by
    rw [show φ (-b) = -φ b by dsimp only [φ]; rw [neg_sq]; ring, hφ_b]
  have hsub := intervalIntegral.integral_deriv_smul_comp
    (fun v _ ↦ hφ_deriv v) hφ'_cont.continuousOn hgY_cont (a := -b) (b := b)
  rw [hφ_nb, hφ_b] at hsub; rw [← hsub]
  let γ₁ : ℝ → ℂ := fun v ↦ (Real.sqrt (1 + v ^ 2) : ℂ) + Complex.I * (v : ℂ)
  let γ₁' : ℝ → ℂ := fun v ↦ ((v / Real.sqrt (1 + v ^ 2) : ℝ) : ℂ) + Complex.I
  have hpoint : ∀ v : ℝ, φ' v • (gY ∘ φ) v =
      (((t * Real.sqrt (t / Real.pi) : ℝ) : ℂ) / Complex.I) * (wKernel μ (γ₁ v) * γ₁' v) := by
    intro v
    have hv1 : 0 < 1 + v ^ 2 := by positivity
    have hsv1 : (Real.sqrt (1 + v ^ 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hv1).ne'
    have hsq_γ₁ : γ₁ v ^ 2 = 1 + Complex.I * ((2 * v * Real.sqrt (1 + v ^ 2) : ℝ) : ℂ) := by
      dsimp only [γ₁]; push_cast
      calc _ = (Real.sqrt (1 + v ^ 2) : ℂ) ^ 2 + Complex.I ^ 2 * (v : ℂ) ^ 2 +
              Complex.I * (2 * (v : ℂ) * (Real.sqrt (1 + v ^ 2) : ℂ)) := by ring
        _ = _ := by rw [← Complex.ofReal_pow, Real.sq_sqrt hv1.le, Complex.I_sq]; push_cast; ring
    have hz_eq : (t : ℂ) + Complex.I * (φ v : ℂ) = (t : ℂ) * γ₁ v ^ 2 := by
      rw [hsq_γ₁]; dsimp only [φ]; push_cast; ring
    have hγ₁_ne : γ₁ v ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp [γ₁] at hre; linarith [Real.sqrt_pos.mpr hv1]
    have hsqrt_eq : (((t : ℂ) + Complex.I * (φ v : ℂ)) / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2) =
        (Real.sqrt (t / Real.pi) : ℂ) * γ₁ v := by
      rw [show ((t : ℂ) + Complex.I * (φ v : ℂ)) / (Real.pi : ℂ) =
          ((Real.sqrt (t / Real.pi) : ℂ) * γ₁ v) ^ 2 by
        rw [hz_eq, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring]
      refine sq_cpow_one_half_of_re_pos ?_
      rw [show ((Real.sqrt (t / Real.pi) : ℂ) * γ₁ v).re =
        Real.sqrt (t / Real.pi) * Real.sqrt (1 + v ^ 2) by dsimp only [γ₁]; simp [Complex.mul_re]]
      positivity
    have hexp_arg : ((t : ℂ) + Complex.I * (φ v : ℂ)) * (n : ℂ) +
        (Real.pi : ℂ) ^ 2 / (4 * ((t : ℂ) + Complex.I * (φ v : ℂ))) =
        ((μ / 2 : ℝ) : ℂ) * (γ₁ v ^ 2 + (γ₁ v ^ 2)⁻¹) := by
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      have hγ₁2 : γ₁ v ^ 2 ≠ 0 := pow_ne_zero 2 hγ₁_ne
      have hntC : (n : ℂ) * (t : ℂ) = ((μ / 2 : ℝ) : ℂ) := by exact_mod_cast hnt
      have hpiC : (Real.pi : ℂ) ^ 2 = ((μ / 2 : ℝ) : ℂ) * (4 * (t : ℂ)) := by
        exact_mod_cast (by rw [← hpi4t]; field_simp [ht0.ne'] : Real.pi ^ 2 = (μ / 2) * (4 * t))
      rw [hz_eq, mul_right_comm (t : ℂ), mul_comm (t : ℂ) (n : ℂ), hntC, hpiC]
      field_simp [htC, hγ₁2]
    have hderiv_rel : (φ' v : ℂ) * ((1 / 2 : ℂ) * ((Real.sqrt (t / Real.pi) : ℂ) * γ₁ v)) =
        (((t * Real.sqrt (t / Real.pi) : ℝ) : ℂ) / Complex.I) * (γ₁ v ^ 2 * γ₁' v) := by
      let S : ℂ := (Real.sqrt (1 + v ^ 2) : ℂ)
      have hγ₁_S : γ₁ v = S + Complex.I * (v : ℂ) := rfl
      have hγ₁'_S : γ₁' v = (v : ℂ) / S + Complex.I := by dsimp only [γ₁', S]; push_cast; rfl
      have hφ'_S : (φ' v : ℂ) = 2 * (t : ℂ) * (S + (v : ℂ) ^ 2 / S) := by
        dsimp only [φ', S]; push_cast; rfl
      rw [hγ₁_S, hγ₁'_S, hφ'_S]
      have hS_ne : S ≠ 0 := hsv1
      field_simp [Complex.I_ne_zero, hS_ne]
      rw [Complex.ext_iff]; dsimp only [S]
      simp only [mul_re, mul_im, add_re, add_im, pow_two, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      constructor <;> ring
    dsimp only [Function.comp_apply, gY, wKernel]
    rw [Complex.real_smul, hsqrt_eq, hexp_arg, ← mul_assoc, hderiv_rel]; ring
  simp_rw [hpoint, intervalIntegral.integral_const_mul]
  let U : Set ℂ := {w : ℂ | 1 / 2 < w.re}
  let γ₀ : ℝ → ℂ := fun v ↦ 1 + Complex.I * (v : ℂ)
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (-b) b,
      (1 - (s : ℂ)) * γ₀ v + (s : ℂ) * γ₁ v ∈ U := fun s hs v _ ↦ by
    change 1 / 2 < ((1 - (s : ℂ)) * γ₀ v + (s : ℂ) * γ₁ v).re
    have hge1 : 1 ≤ Real.sqrt (1 + v ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    rw [show ((1 - (s : ℂ)) * γ₀ v + (s : ℂ) * γ₁ v).re =
      (1 - s) + s * Real.sqrt (1 + v ^ 2) by dsimp only [γ₀, γ₁]; simp [Complex.mul_re]]
    nlinarith [hs.1, hs.2]
  have hf_deriv : ∀ w ∈ U, HasDerivAt (wKernel μ) (wKernelDeriv μ w) w := fun w hw ↦
    hasDerivAt_wKernel μ fun h0 ↦ by change 1 / 2 < w.re at hw; rw [h0, zero_re] at hw; linarith
  have hf'_cont : ContinuousOn (wKernelDeriv μ) U := by
    have hneU : ∀ w ∈ U, w ≠ 0 := fun w hw h0 ↦ by
      change 1 / 2 < w.re at hw; rw [h0, zero_re] at hw; linarith
    refine ((Continuous.continuousOn (by fun_prop)).add
      ((Continuous.continuousOn (by fun_prop)).mul
        (continuousOn_const.mul ((Continuous.continuousOn (by fun_prop)).sub
          ((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
            fun w hw ↦ pow_ne_zero 2 (pow_ne_zero 2 (hneU w hw))))))).mul
      (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        ((Continuous.continuousOn (by fun_prop)).add ((Continuous.continuousOn (by fun_prop)).inv₀
          fun w hw ↦ pow_ne_zero 2 (hneU w hw)))))
  have hγ₀_deriv : ∀ v ∈ Icc (-b) b, HasDerivAt γ₀ Complex.I v := fun v _ ↦
    ((((hasDerivAt_id v).ofReal_comp).const_mul Complex.I).const_add 1).congr_deriv (mul_one _)
  have hγ₁_deriv : ∀ v ∈ Icc (-b) b, HasDerivAt γ₁ (γ₁' v) v := fun v _ ↦
    (hasDerivAt_sqrt_one_add_sq v).ofReal_comp.add
      ((((hasDerivAt_id v).ofReal_comp).const_mul Complex.I).congr_deriv (mul_one _))
  have hγ₁'_cont : Continuous γ₁' :=
    (Complex.continuous_ofReal.comp (continuous_id.div
      (Real.continuous_sqrt.comp (by fun_prop))
      fun v ↦ (Real.sqrt_pos.mpr (by positivity)).ne')).add continuous_const
  have hhom := intervalIntegral_holomorphic_homotopy (by linarith : -b ≤ b)
    (fun w hw ↦ (hf_deriv w hw).continuousAt.continuousWithinAt) hf'_cont hf_deriv hγ₀_deriv
    hγ₁_deriv continuousOn_const hγ₁'_cont.continuousOn hmaps
  have hγ₁_b : γ₁ b - γ₀ b = ((a - 1 : ℝ) : ℂ) := by
    dsimp only [γ₁, γ₀]; rw [hab_sq]; push_cast; ring
  have hγ₁_nb : γ₁ (-b) - γ₀ (-b) = ((a - 1 : ℝ) : ℂ) := by
    dsimp only [γ₁, γ₀]; rw [neg_sq, hab_sq]; push_cast; ring
  have hW_b : ∀ s : ℝ, (1 - (s : ℂ)) * γ₀ b + (s : ℂ) * γ₁ b =
      (1 + s * (a - 1) : ℝ) + Complex.I * (b : ℂ) := fun s ↦ by
    dsimp only [γ₀, γ₁]; rw [hab_sq]; push_cast; ring
  have hW_nb : ∀ s : ℝ, (1 - (s : ℂ)) * γ₀ (-b) + (s : ℂ) * γ₁ (-b) =
      (1 + s * (a - 1) : ℝ) - Complex.I * (b : ℂ) := fun s ↦ by
    dsimp only [γ₀, γ₁]; rw [neg_sq, hab_sq]; push_cast; ring
  have hγ₀_pull : (∫ v in (-b)..b, wKernel μ (γ₀ v) * Complex.I) =
      Complex.I * ∫ v in (-b)..b, wKernel μ (1 + Complex.I * (v : ℂ)) := by
    simp_rw [mul_comm _ Complex.I, intervalIntegral.integral_const_mul]; rfl
  simp_rw [hγ₁_b, hγ₁_nb, hW_b, hW_nb, hγ₀_pull] at hhom
  rw [show (∫ v in (-b)..b, wKernel μ (γ₁ v) * γ₁' v) =
      Complex.I * (∫ v in (-b)..b, wKernel μ (1 + Complex.I * (v : ℂ))) +
        ((∫ s in (0 : ℝ)..1,
            wKernel μ ((1 + s * (a - 1) : ℝ) + Complex.I * (b : ℂ)) * ((a - 1 : ℝ) : ℂ)) -
          (∫ s in (0 : ℝ)..1,
            wKernel μ ((1 + s * (a - 1) : ℝ) - Complex.I * (b : ℂ)) * ((a - 1 : ℝ) : ℂ))) by
      linear_combination hhom, mul_add, ← mul_assoc, div_mul_cancel₀ _ Complex.I_ne_zero]

/-- Explicit real part of the symmetrized phase $w^2 + w^{-2}$ along the vertical line
$w = 1 + i u$. -/
theorem wLine_phase_re (u : ℝ) :
    let w : ℂ := 1 + Complex.I * (u : ℂ)
    (w ^ 2 + (w ^ 2)⁻¹).re = (1 - u ^ 2) * (1 + 1 / (1 + u ^ 2) ^ 2) := by
  intro w
  have hw2 : w ^ 2 = ((1 - u ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * u : ℝ) : ℂ) := by
    dsimp only [w]
    calc _ = 1 + Complex.I ^ 2 * (u : ℂ) ^ 2 + Complex.I * (2 * (u : ℂ)) := by ring
      _ = _ := by rw [Complex.I_sq]; push_cast; ring
  have hnsq : Complex.normSq (w ^ 2) = (1 + u ^ 2) ^ 2 := by
    rw [hw2, Complex.normSq_apply]
    simp only [add_re, Complex.ofReal_re, mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      zero_mul, sub_zero, add_im, mul_im, one_mul, zero_add]
    ring
  rw [add_re, Complex.inv_re, hnsq, hw2]
  simp only [add_re, Complex.ofReal_re, mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
    zero_mul]
  ring

private lemma integral_cexp_curve_eq_gaussian {μ : ℝ} (hμ : 0 < μ)
    {α β α' β' : ℝ → ℝ} (hα_deriv : ∀ u : ℝ, HasDerivAt α (α' u) u)
    (hβ_deriv : ∀ u : ℝ, HasDerivAt β (β' u) u) (hα'_cont : Continuous α')
    (hβ'_cont : Continuous β') (hα_odd : ∀ u : ℝ, α (-u) = -α u)
    (hα_top : Tendsto α atTop atTop) (hβ_bdd : ∀ u : ℝ, |β u| ≤ 2)
    (hint : Integrable fun u : ℝ ↦
      Complex.exp (-((μ / 2 : ℝ) : ℂ) * ((α u : ℂ) + Complex.I * (β u : ℂ)) ^ 2) *
        ((α' u : ℂ) + Complex.I * (β' u : ℂ))) :
    (∫ u : ℝ,
      Complex.exp (-((μ / 2 : ℝ) : ℂ) * ((α u : ℂ) + Complex.I * (β u : ℂ)) ^ 2) *
        ((α' u : ℂ) + Complex.I * (β' u : ℂ))) = (Real.sqrt (2 * Real.pi / μ) : ℂ) := by
  let f : ℂ → ℂ := fun z ↦ Complex.exp (-((μ / 2 : ℝ) : ℂ) * z ^ 2)
  let f' : ℂ → ℂ := fun z ↦ -((μ : ℂ) * z) * f z
  let γ₀ : ℝ → ℂ := fun u ↦ (α u : ℂ)
  let γ₁ : ℝ → ℂ := fun u ↦ (α u : ℂ) + Complex.I * (β u : ℂ)
  let γ₀' : ℝ → ℂ := fun u ↦ (α' u : ℂ)
  let γ₁' : ℝ → ℂ := fun u ↦ (α' u : ℂ) + Complex.I * (β' u : ℂ)
  have hf_deriv : ∀ z : ℂ, HasDerivAt f (f' z) z := fun z ↦ by
    have hp : HasDerivAt (fun w : ℂ ↦ -((μ / 2 : ℝ) : ℂ) * w ^ 2) (-((μ : ℂ) * z)) z :=
      ((hasDerivAt_pow 2 z).const_mul (-((μ / 2 : ℝ) : ℂ))).congr_deriv (by push_cast; ring)
    exact hp.cexp.congr_deriv (by dsimp only [f, f']; ring)
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hf'_cont : Continuous f' := by dsimp only [f', f]; fun_prop
  have hγ₀_d : ∀ u : ℝ, HasDerivAt γ₀ (γ₀' u) u := fun u ↦ (hα_deriv u).ofReal_comp
  have hγ₁_d : ∀ u : ℝ, HasDerivAt γ₁ (γ₁' u) u := fun u ↦
    (hγ₀_d u).add ((hβ_deriv u).ofReal_comp.const_mul Complex.I)
  have hbnd : ∀ x : ℝ, ‖∫ s in (0 : ℝ)..1,
      f ((1 - (s : ℂ)) * γ₀ x + (s : ℂ) * γ₁ x) * (γ₁ x - γ₀ x)‖ ≤
      2 * Real.exp (2 * μ - (μ / 2) * α x ^ 2) := fun x ↦ by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun s : ℝ ↦ f ((1 - (s : ℂ)) * γ₀ x + (s : ℂ) * γ₁ x) * (γ₁ x - γ₀ x))
      (C := 2 * Real.exp (2 * μ - (μ / 2) * α x ^ 2)) fun s hs ↦ by
        rw [uIoc_of_le zero_le_one] at hs
        rw [show γ₁ x - γ₀ x = Complex.I * (β x : ℂ) by simp [γ₀, γ₁],
          show (1 - (s : ℂ)) * γ₀ x + (s : ℂ) * γ₁ x =
            (α x : ℂ) + Complex.I * ((s * β x : ℝ) : ℂ) by dsimp only [γ₀, γ₁]; push_cast; ring,
          norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have hf_norm : ‖f ((α x : ℂ) + Complex.I * ((s * β x : ℝ) : ℂ))‖ ≤
            Real.exp (2 * μ - (μ / 2) * α x ^ 2) := by
          dsimp only [f]; rw [Complex.norm_exp, Real.exp_le_exp]
          have hsq_c : ((α x : ℂ) + Complex.I * ((s * β x : ℝ) : ℂ)) ^ 2 =
              ((α x ^ 2 - (s * β x) ^ 2 : ℝ) : ℂ) +
                Complex.I * ((2 * α x * (s * β x) : ℝ) : ℂ) := by
            calc _ = (α x : ℂ) ^ 2 + Complex.I ^ 2 * ((s * β x : ℝ) : ℂ) ^ 2 +
                    Complex.I * (2 * (α x : ℂ) * ((s * β x : ℝ) : ℂ)) := by ring
              _ = _ := by rw [Complex.I_sq]; push_cast; ring
          rw [show (-((μ / 2 : ℝ) : ℂ) *
              ((α x : ℂ) + Complex.I * ((s * β x : ℝ) : ℂ)) ^ 2).re =
              -(μ / 2) * (α x ^ 2 - (s * β x) ^ 2) by
            rw [hsq_c, neg_mul, neg_re, Complex.re_ofReal_mul]
            simp only [add_re, mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, zero_mul]
            ring]
          have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
          have hb2 : β x ^ 2 ≤ 4 := by
            have hb_x := hβ_bdd x; rw [← sq_abs]; nlinarith [abs_nonneg (β x)]
          have hsb : (s * β x) ^ 2 ≤ 4 := by rw [mul_pow]; nlinarith [sq_nonneg (β x)]
          nlinarith
        exact (mul_le_mul hf_norm (hβ_bdd x) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    simpa using h
  have hbnd_tend : ∀ sgn : ℝ → ℝ, (∀ R : ℝ, |α (sgn R)| = |α R|) →
      Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..1,
        f ((1 - (s : ℂ)) * γ₀ (sgn R) + (s : ℂ) * γ₁ (sgn R)) * (γ₁ (sgn R) - γ₀ (sgn R)))
        atTop (𝓝 0) := fun sgn hsgn ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun R ↦ hbnd (sgn R)) ?_
    simp_rw [fun R : ℝ ↦ show α (sgn R) ^ 2 = α R ^ 2 by rw [← sq_abs, hsgn R, sq_abs]]
    have h1 : Tendsto (fun R : ℝ ↦ (μ / 2) * α R ^ 2 - 2 * μ) atTop atTop :=
      Filter.Tendsto.atTop_add (((hα_top.atTop_mul_atTop₀ hα_top).const_mul_atTop
        (by positivity : 0 < μ / 2)).congr fun R ↦ by ring) tendsto_const_nhds
    simpa using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)).const_mul 2).congr
      fun R ↦ by dsimp only [Function.comp_apply]; congr 2; ring
  have htop_0 := hbnd_tend id fun _ ↦ rfl
  have hbot_0 := hbnd_tend Neg.neg fun R ↦ by rw [hα_odd R, abs_neg]
  have hreal_tend : Tendsto (fun R : ℝ ↦ ∫ u in (-R)..R, f (γ₀ u) * γ₀' u) atTop
      (𝓝 (Real.sqrt (2 * Real.pi / μ) : ℂ)) := by
    let gR : ℝ → ℂ := fun x ↦ (Real.exp (-(μ / 2) * x ^ 2) : ℂ)
    have hgR_cont : Continuous gR :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))
    have hsub_R : ∀ R : ℝ, ∫ u in (-R)..R, f (γ₀ u) * γ₀' u = ∫ x in (-α R)..(α R), gR x :=
      fun R ↦ by
        have hc := intervalIntegral.integral_deriv_smul_comp
          (fun u _ ↦ hα_deriv u) hα'_cont.continuousOn hgR_cont (a := -R) (b := R)
        rw [hα_odd R] at hc; rw [← hc]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        dsimp only [f, γ₀, γ₀', gR, Function.comp_apply]
        rw [Complex.real_smul, Complex.ofReal_exp]; push_cast; ring
    simp_rw [hsub_R]
    have hgR_int : Integrable gR := (integrable_exp_neg_mul_sq (by positivity : 0 < μ / 2)).ofReal
    have htend_int : Tendsto (fun R : ℝ ↦ ∫ x in (-α R)..(α R), gR x) atTop (𝓝 (∫ x : ℝ, gR x)) :=
      intervalIntegral_tendsto_integral hgR_int (tendsto_neg_atTop_atBot.comp hα_top) hα_top
    rwa [show ∫ x : ℝ, gR x = (Real.sqrt (2 * Real.pi / μ) : ℂ) by
      dsimp only [gR]; rw [integral_complex_ofReal, integral_gaussian (μ / 2),
        show Real.pi / (μ / 2) = 2 * Real.pi / μ by field_simp [hμ.ne']]] at htend_int
  have hdiff_tend : Tendsto (fun R : ℝ ↦
      (∫ u in (-R)..R, f (γ₁ u) * γ₁' u) - (∫ u in (-R)..R, f (γ₀ u) * γ₀' u))
      atTop (𝓝 0) := by
    have h00 : Tendsto (fun R : ℝ ↦
        (∫ s in (0 : ℝ)..1, f ((1 - (s : ℂ)) * γ₀ R + (s : ℂ) * γ₁ R) * (γ₁ R - γ₀ R)) -
        (∫ s in (0 : ℝ)..1, f ((1 - (s : ℂ)) * γ₀ (-R) + (s : ℂ) * γ₁ (-R)) *
          (γ₁ (-R) - γ₀ (-R)))) atTop (𝓝 0) := by simpa using htop_0.sub hbot_0
    refine h00.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
    exact (intervalIntegral_holomorphic_homotopy (U := Set.univ) (by linarith : -R ≤ R)
      hf_cont.continuousOn hf'_cont.continuousOn (fun z _ ↦ hf_deriv z)
      (fun u _ ↦ hγ₀_d u) (fun u _ ↦ hγ₁_d u)
      (Complex.continuous_ofReal.comp hα'_cont).continuousOn
      ((Complex.continuous_ofReal.comp hα'_cont).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hβ'_cont))).continuousOn
      fun _ _ _ _ ↦ Set.mem_univ _).symm
  have hlim_eq := hdiff_tend.add hreal_tend; rw [zero_add] at hlim_eq
  exact tendsto_nhds_unique
    (intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id)
    (hlim_eq.congr fun _ ↦ sub_add_cancel _ _)

private lemma u2_exp_neg_half_le {μ : ℝ} (hμ : 0 < μ) (u : ℝ) :
    (1 + u ^ 2) * (Real.exp μ * Real.exp (-(μ / 2) * u ^ 2)) ≤
      (1 + 4 / μ) * Real.exp μ * Real.exp (-(μ / 4) * u ^ 2) := by
  have hexp_u : (μ / 4) * u ^ 2 ≤ Real.exp ((μ / 4) * u ^ 2) := by
    linarith [Real.add_one_le_exp ((μ / 4) * u ^ 2)]
  have hu2 : u ^ 2 * Real.exp (-(μ / 2) * u ^ 2) ≤ (4 / μ) * Real.exp (-(μ / 4) * u ^ 2) := by
    rw [show -(μ / 2) * u ^ 2 = -(μ / 4) * u ^ 2 - (μ / 4) * u ^ 2 by ring, Real.exp_sub,
      ← mul_div_assoc, div_le_iff₀ (Real.exp_pos _),
      show u ^ 2 * Real.exp (-(μ / 4) * u ^ 2) =
        (4 / μ) * Real.exp (-(μ / 4) * u ^ 2) * ((μ / 4) * u ^ 2) by field_simp [hμ.ne']]
    exact mul_le_mul_of_nonneg_left hexp_u (by positivity)
  have h1_le : Real.exp (-(μ / 2) * u ^ 2) ≤ Real.exp (-(μ / 4) * u ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
  calc _ = Real.exp μ *
        (Real.exp (-(μ / 2) * u ^ 2) + u ^ 2 * Real.exp (-(μ / 2) * u ^ 2)) := by ring
    _ ≤ Real.exp μ * (Real.exp (-(μ / 4) * u ^ 2) + (4 / μ) * Real.exp (-(μ / 4) * u ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1_le hu2) (Real.exp_nonneg _)
    _ = _ := by ring

/-- Exact closed-form evaluation of the improper vertical-line integral
$\int_{-\infty}^{\infty} \mathrm{wKernel}(\mu, 1 + i u)\,du$ for $\mu > 0$. -/
theorem integral_wKernel_vertical_eq {μ : ℝ} (hμ : 0 < μ) :
    (∫ u : ℝ, wKernel μ (1 + Complex.I * (u : ℂ))) =
      (((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / μ) *
        ((1 - 1 / μ) * Real.exp μ - (1 + 1 / μ) * Real.exp (-μ)) : ℝ) : ℂ) := by
  let wL : ℝ → ℂ := fun u ↦ 1 + Complex.I * (u : ℂ)
  let E : ℝ → ℂ := fun u ↦ Complex.exp (((μ / 2 : ℝ) : ℂ) * (wL u ^ 2 + (wL u ^ 2)⁻¹))
  have hwL_ne : ∀ u : ℝ, wL u ≠ 0 := fun u h0 ↦ by
    have hre := congrArg Complex.re h0; simp [wL] at hre
  have hwL_norm : ∀ u : ℝ, ‖wL u‖ = Real.sqrt (1 + u ^ 2) := fun u ↦ by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [wL, sq]
  have hwL2_norm : ∀ u : ℝ, ‖wL u ^ 2‖ = 1 + u ^ 2 := fun u ↦ by
    rw [norm_pow, hwL_norm u, Real.sq_sqrt (by positivity)]
  have hwL2_inv_le : ∀ u : ℝ, ‖(wL u ^ 2)⁻¹‖ ≤ 1 := fun u ↦ by
    rw [norm_inv, hwL2_norm u]; exact inv_le_one_of_one_le₀ (by nlinarith)
  have hE_norm : ∀ u : ℝ, ‖E u‖ ≤ Real.exp μ * Real.exp (-(μ / 2) * u ^ 2) := fun u ↦ by
    dsimp only [E]
    rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp, Complex.re_ofReal_mul, wLine_phase_re u]
    have hfrac : (1 - u ^ 2) / (1 + u ^ 2) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [sq_nonneg u]
    have h1 : (1 - u ^ 2) * (1 + 1 / (1 + u ^ 2) ^ 2) =
        1 - u ^ 2 + (1 - u ^ 2) / (1 + u ^ 2) ^ 2 := by ring
    nlinarith
  have hint_gauss : Integrable fun u : ℝ ↦ Real.exp μ * Real.exp (-(μ / 2) * u ^ 2) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < μ / 2)).const_mul _
  have hint_gauss2 : Integrable fun u : ℝ ↦
      (1 + u ^ 2) * (Real.exp μ * Real.exp (-(μ / 2) * u ^ 2)) :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < μ / 4)).const_mul
      ((1 + 4 / μ) * Real.exp μ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact u2_exp_neg_half_le hμ u)
  have hint_E : Integrable E := hint_gauss.mono' (Continuous.aestronglyMeasurable
    (Complex.continuous_exp.comp (continuous_const.mul
      ((Continuous.pow (by dsimp only [wL]; fun_prop) 2).add
        ((Continuous.pow (by dsimp only [wL]; fun_prop) 2).inv₀
          fun u ↦ pow_ne_zero 2 (hwL_ne u))))))
    (Eventually.of_forall hE_norm)
  have hint_w2E : Integrable fun u : ℝ ↦ wL u ^ 2 * E u :=
    hint_gauss2.mono' ((Continuous.aestronglyMeasurable (by dsimp only [wL]; fun_prop)).mul
      hint_E.aestronglyMeasurable) (Eventually.of_forall fun u ↦ by
        rw [norm_mul, hwL2_norm u]; exact mul_le_mul_of_nonneg_left (hE_norm u) (by positivity))
  have hint_invE : Integrable fun u : ℝ ↦ (wL u ^ 2)⁻¹ * E u :=
    hint_gauss.mono' ((Continuous.aestronglyMeasurable
      ((Continuous.pow (by dsimp only [wL]; fun_prop) 2).inv₀
        fun u ↦ pow_ne_zero 2 (hwL_ne u))).mul hint_E.aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ by
        rw [norm_mul]
        exact (mul_le_mul (hwL2_inv_le u) (hE_norm u) (norm_nonneg _) (by positivity)).trans_eq
          (one_mul _))
  have hibp : ∫ u : ℝ, (1 + (μ : ℂ) * wL u ^ 2 - (μ : ℂ) * (wL u ^ 2)⁻¹) * E u = 0 := by
    let F : ℝ → ℂ := fun u ↦ (-Complex.I) * (wL u * E u)
    have hF_deriv : ∀ u : ℝ,
        HasDerivAt F ((1 + (μ : ℂ) * wL u ^ 2 - (μ : ℂ) * (wL u ^ 2)⁻¹) * E u) u := fun u ↦ by
      have hw : HasDerivAt wL Complex.I u :=
        ((((hasDerivAt_id u).ofReal_comp).const_mul Complex.I).const_add 1).congr_deriv (mul_one _)
      have hw2 : HasDerivAt (fun x : ℝ ↦ wL x ^ 2) (2 * wL u * Complex.I) u :=
        ((hasDerivAt_pow 2 (wL u)).comp u hw).congr_deriv (by ring)
      have hwinv : HasDerivAt (fun x : ℝ ↦ (wL x ^ 2)⁻¹)
          (-(2 * wL u * Complex.I) / (wL u ^ 2) ^ 2) u := hw2.inv (pow_ne_zero 2 (hwL_ne u))
      have hsum : HasDerivAt (fun x : ℝ ↦ wL x ^ 2 + (wL x ^ 2)⁻¹)
          (2 * wL u * Complex.I - (2 * wL u * Complex.I) / (wL u ^ 2) ^ 2) u :=
        (hw2.add hwinv).congr_deriv (by ring)
      have hEd : HasDerivAt E (E u * (((μ / 2 : ℝ) : ℂ) *
          (2 * wL u * Complex.I - (2 * wL u * Complex.I) / (wL u ^ 2) ^ 2))) u :=
        ((hsum.const_mul ((μ / 2 : ℝ) : ℂ)).cexp).congr_deriv (by ring)
      refine ((hw.mul hEd).const_mul (-Complex.I)).congr_deriv ?_
      have hne1 : wL u ≠ 0 := hwL_ne u; push_cast; field_simp [hne1]; rw [Complex.I_sq]; ring
    have hF_zero : Tendsto (fun R : ℝ ↦ F R - F (-R)) atTop (𝓝 0) := by
      have h1 : ∀ sgn : ℝ → ℝ, (∀ R : ℝ, (sgn R) ^ 2 = R ^ 2) →
          Tendsto (fun R : ℝ ↦ F (sgn R)) atTop (𝓝 0) := fun sgn hsgn ↦ by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hdom_t : Tendsto (fun R : ℝ ↦
            (1 + 4 / μ) * Real.exp μ * Real.exp (-(μ / 4) * R ^ 2)) atTop (𝓝 0) := by
          have htq : Tendsto (fun R : ℝ ↦ (μ / 4) * R ^ 2) atTop atTop :=
            ((tendsto_id.atTop_mul_atTop₀ tendsto_id).const_mul_atTop
              (by positivity : 0 < μ / 4)).congr fun R ↦ by dsimp only [id]; ring
          simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htq)).const_mul
            ((1 + 4 / μ) * Real.exp μ)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun R ↦ ?_) hdom_t
        dsimp only [F]; rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, hwL_norm, hsgn R]
        have hsq_le : Real.sqrt (1 + R ^ 2) ≤ 1 + R ^ 2 :=
          Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg R]⟩
        exact (mul_le_mul hsq_le (by simpa [hsgn R] using hE_norm (sgn R))
          (norm_nonneg _) (by positivity)).trans (u2_exp_neg_half_le hμ R)
      simpa using (h1 id fun _ ↦ rfl).sub (h1 Neg.neg fun R ↦ neg_sq R)
    have hint_comb : Integrable fun u : ℝ ↦
        (1 + (μ : ℂ) * wL u ^ 2 - (μ : ℂ) * (wL u ^ 2)⁻¹) * E u :=
      ((hint_E.add (hint_w2E.const_mul (μ : ℂ))).sub (hint_invE.const_mul (μ : ℂ))).congr
        (Eventually.of_forall fun u ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
    exact tendsto_nhds_unique
      (intervalIntegral_tendsto_integral hint_comb tendsto_neg_atTop_atBot tendsto_id)
      (hF_zero.congr fun R ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ hF_deriv u) hint_comb.intervalIntegrable).symm)
  have hwL_inv_eq : ∀ u : ℝ, (wL u)⁻¹ = ((1 : ℝ) / (1 + u ^ 2) : ℂ) -
      Complex.I * ((u / (1 + u ^ 2) : ℝ) : ℂ) := fun u ↦ by
    apply inv_eq_of_mul_eq_one_right; dsimp only [wL]; push_cast
    field_simp [show (1 + (u : ℂ) ^ 2) ≠ 0 by exact_mod_cast (by positivity : (1 + u ^ 2) ≠ 0)]
    rw [Complex.ext_iff]; simp [sq]
  have hwL2_inv_eq : ∀ u : ℝ, (wL u ^ 2)⁻¹ = (((1 - u ^ 2) / (1 + u ^ 2) ^ 2 : ℝ) : ℂ) -
      Complex.I * (((2 * u) / (1 + u ^ 2) ^ 2 : ℝ) : ℂ) := fun u ↦ by
    apply inv_eq_of_mul_eq_one_right; dsimp only [wL]; push_cast
    field_simp [show (1 + (u : ℂ) ^ 2) ≠ 0 by exact_mod_cast (by positivity : (1 + u ^ 2) ≠ 0)]
    rw [Complex.ext_iff]; simp [sq]; constructor <;> ring
  have hden2_ne : ∀ u : ℝ, ((1 + u ^ 2) ^ 2 : ℝ) ≠ 0 := fun u ↦ by positivity
  have hgauss_plus : ∫ u : ℝ, (1 + (wL u ^ 2)⁻¹) * E u =
      (Real.exp μ : ℂ) * (Real.sqrt (2 * Real.pi / μ) : ℂ) := by
    let α : ℝ → ℝ := fun u ↦ u + u / (1 + u ^ 2)
    let β : ℝ → ℝ := fun u ↦ -(u ^ 2 / (1 + u ^ 2))
    let α' : ℝ → ℝ := fun u ↦ 1 + (1 - u ^ 2) / (1 + u ^ 2) ^ 2
    let β' : ℝ → ℝ := fun u ↦ -(2 * u / (1 + u ^ 2) ^ 2)
    have hαd : ∀ u : ℝ, HasDerivAt α (α' u) u := fun u ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * u) u :=
        ((hasDerivAt_pow 2 u).const_add 1).congr_deriv (by norm_num)
      exact ((hasDerivAt_id u).add ((hasDerivAt_id u).div hd1 (by positivity))).congr_deriv
        (by dsimp only [α', id]; field_simp [show (1 + u ^ 2 : ℝ) ≠ 0 by positivity]; ring)
    have hβd : ∀ u : ℝ, HasDerivAt β (β' u) u := fun u ↦ by
      have hd0 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u :=
        (hasDerivAt_pow 2 u).congr_deriv (by norm_num)
      exact ((hd0.div (hd0.const_add 1) (by positivity)).neg).congr_deriv
        (by dsimp only [β']; field_simp [show (1 + u ^ 2 : ℝ) ≠ 0 by positivity]; ring)
    have hpt : ∀ u : ℝ, (1 + (wL u ^ 2)⁻¹) * E u =
        (Real.exp μ : ℂ) * (Complex.exp (-((μ / 2 : ℝ) : ℂ) *
          ((α u : ℂ) + Complex.I * (β u : ℂ)) ^ 2) * ((α' u : ℂ) + Complex.I * (β' u : ℂ))) :=
      fun u ↦ by
        have hγ : ((α u : ℂ) + Complex.I * (β u : ℂ)) = -Complex.I * (wL u - (wL u)⁻¹) := by
          have hc_ne : (1 + (u : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (1 + u ^ 2) ≠ 0)
          rw [hwL_inv_eq u]; dsimp only [α, β, wL]; push_cast; field_simp [hc_ne]
          rw [Complex.ext_iff]; simp [sq]; ring
        rw [hγ, show ((α' u : ℂ) + Complex.I * (β' u : ℂ)) = 1 + (wL u ^ 2)⁻¹ by
          rw [hwL2_inv_eq u]; dsimp only [α', β']; push_cast; ring]
        dsimp only [E]
        rw [Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add, mul_comm (1 + (wL u ^ 2)⁻¹)]
        congr 1; congr 1
        rw [show (-Complex.I * (wL u - (wL u)⁻¹)) ^ 2 = -(wL u - (wL u)⁻¹) ^ 2 by
          calc _ = Complex.I ^ 2 * (wL u - (wL u)⁻¹) ^ 2 := by ring
            _ = _ := by rw [Complex.I_sq]; ring]
        have hne : wL u ≠ 0 := hwL_ne u; push_cast; field_simp [hne]; ring
    have hα_top : Tendsto α atTop atTop := Filter.tendsto_atTop_mono' atTop (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      dsimp only [α, id]; linarith [div_nonneg hu (by positivity : 0 ≤ 1 + u ^ 2)]) tendsto_id
    have hβ_bdd : ∀ u : ℝ, |β u| ≤ 2 := fun u ↦ by
      dsimp only [β]; rw [abs_neg, abs_of_nonneg (by positivity)]
      exact ((div_le_one (by positivity)).mpr (by linarith)).trans (by norm_num)
    have hint_c : Integrable fun u : ℝ ↦
        Complex.exp (-((μ / 2 : ℝ) : ℂ) * ((α u : ℂ) + Complex.I * (β u : ℂ)) ^ 2) *
          ((α' u : ℂ) + Complex.I * (β' u : ℂ)) := by
      have hne_exp : (Real.exp μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos μ).ne'
      exact ((hint_E.add hint_invE).const_mul (Real.exp μ : ℂ)⁻¹).congr
        (Eventually.of_forall fun u ↦ by
          dsimp only [Pi.add_apply]
          rw [show E u + (wL u ^ 2)⁻¹ * E u = (1 + (wL u ^ 2)⁻¹) * E u by ring, hpt u,
            ← mul_assoc, inv_mul_cancel₀ hne_exp, one_mul])
    simp_rw [hpt, integral_const_mul]
    exact congrArg ((Real.exp μ : ℂ) * ·) (integral_cexp_curve_eq_gaussian hμ hαd hβd
      (continuous_const.add ((by fun_prop : Continuous fun u : ℝ ↦ 1 - u ^ 2).div (by fun_prop)
        hden2_ne)) (((by fun_prop : Continuous fun u : ℝ ↦ 2 * u).div (by fun_prop) hden2_ne).neg)
      (fun u ↦ by dsimp only [α]; rw [neg_sq]; ring) hα_top hβ_bdd hint_c)
  have hgauss_minus : ∫ u : ℝ, (1 - (wL u ^ 2)⁻¹) * E u =
      (Real.exp (-μ) : ℂ) * (Real.sqrt (2 * Real.pi / μ) : ℂ) := by
    let α : ℝ → ℝ := fun u ↦ u ^ 3 / (1 + u ^ 2)
    let β : ℝ → ℝ := fun u ↦ -(1 + 1 / (1 + u ^ 2))
    let α' : ℝ → ℝ := fun u ↦ 1 - (1 - u ^ 2) / (1 + u ^ 2) ^ 2
    let β' : ℝ → ℝ := fun u ↦ 2 * u / (1 + u ^ 2) ^ 2
    have hαd : ∀ u : ℝ, HasDerivAt α (α' u) u := fun u ↦ by
      have hd3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * u ^ 2) u :=
        (hasDerivAt_pow 3 u).congr_deriv (by norm_num)
      have hd1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * u) u :=
        ((hasDerivAt_pow 2 u).const_add 1).congr_deriv (by norm_num)
      exact (hd3.div hd1 (by positivity)).congr_deriv
        (by dsimp only [α']; field_simp [show (1 + u ^ 2 : ℝ) ≠ 0 by positivity]; ring)
    have hβd : ∀ u : ℝ, HasDerivAt β (β' u) u := fun u ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * u) u :=
        ((hasDerivAt_pow 2 u).const_add 1).congr_deriv (by norm_num)
      have hd_inv : HasDerivAt (fun x : ℝ ↦ 1 / (1 + x ^ 2)) (-(2 * u) / (1 + u ^ 2) ^ 2) u :=
        (hasDerivAt_const u (1 : ℝ)).div hd1 (by positivity) |>.congr_deriv (by ring)
      exact ((hd_inv.const_add 1).neg).congr_deriv (by dsimp only [β']; ring)
    have hpt : ∀ u : ℝ, (1 - (wL u ^ 2)⁻¹) * E u =
        (Real.exp (-μ) : ℂ) * (Complex.exp (-((μ / 2 : ℝ) : ℂ) *
          ((α u : ℂ) + Complex.I * (β u : ℂ)) ^ 2) * ((α' u : ℂ) + Complex.I * (β' u : ℂ))) :=
      fun u ↦ by
        have hγ : ((α u : ℂ) + Complex.I * (β u : ℂ)) = -Complex.I * (wL u + (wL u)⁻¹) := by
          have hc_ne : (1 + (u : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (1 + u ^ 2) ≠ 0)
          rw [hwL_inv_eq u]; dsimp only [α, β, wL]; push_cast; field_simp [hc_ne]
          rw [Complex.ext_iff]; simp [sq, pow_three]; ring
        rw [hγ, show ((α' u : ℂ) + Complex.I * (β' u : ℂ)) = 1 - (wL u ^ 2)⁻¹ by
          rw [hwL2_inv_eq u]; dsimp only [α', β']; push_cast; ring]
        dsimp only [E]
        rw [Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add, mul_comm (1 - (wL u ^ 2)⁻¹)]
        congr 1; congr 1
        rw [show (-Complex.I * (wL u + (wL u)⁻¹)) ^ 2 = -(wL u + (wL u)⁻¹) ^ 2 by
          calc _ = Complex.I ^ 2 * (wL u + (wL u)⁻¹) ^ 2 := by ring
            _ = _ := by rw [Complex.I_sq]; ring]
        have hne : wL u ≠ 0 := hwL_ne u; push_cast; field_simp [hne]; ring
    have hα_top : Tendsto α atTop atTop := Filter.tendsto_atTop_mono' atTop (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      dsimp only [α, id]; rw [le_div_iff₀ (by positivity)]
      have h1 : 1 ≤ u ^ 2 := by nlinarith
      nlinarith) (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    have hβ_bdd : ∀ u : ℝ, |β u| ≤ 2 := fun u ↦ by
      dsimp only [β]; rw [abs_neg, abs_of_nonneg (by positivity)]
      linarith [div_le_one_of_le₀ (by nlinarith [sq_nonneg u] : 1 ≤ 1 + u ^ 2) (by positivity)]
    have hint_c : Integrable fun u : ℝ ↦
        Complex.exp (-((μ / 2 : ℝ) : ℂ) * ((α u : ℂ) + Complex.I * (β u : ℂ)) ^ 2) *
          ((α' u : ℂ) + Complex.I * (β' u : ℂ)) := by
      have hne_exp : (Real.exp (-μ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos (-μ)).ne'
      exact ((hint_E.sub hint_invE).const_mul (Real.exp (-μ) : ℂ)⁻¹).congr
        (Eventually.of_forall fun u ↦ by
          dsimp only [Pi.sub_apply]
          rw [show E u - (wL u ^ 2)⁻¹ * E u = (1 - (wL u ^ 2)⁻¹) * E u by ring, hpt u,
            ← mul_assoc, inv_mul_cancel₀ hne_exp, one_mul])
    simp_rw [hpt, integral_const_mul]
    exact congrArg ((Real.exp (-μ) : ℂ) * ·) (integral_cexp_curve_eq_gaussian hμ hαd hβd
      (continuous_const.sub ((by fun_prop : Continuous fun u : ℝ ↦ 1 - u ^ 2).div (by fun_prop)
        hden2_ne)) ((by fun_prop : Continuous fun u : ℝ ↦ 2 * u).div (by fun_prop) hden2_ne)
      (fun u ↦ by dsimp only [α]; rw [neg_sq]; ring) hα_top hβ_bdd hint_c)
  have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  let f1 : ℝ → ℂ := fun u ↦ ((μ : ℂ)⁻¹) * ((1 + (μ : ℂ) * wL u ^ 2 - (μ : ℂ) * (wL u ^ 2)⁻¹) * E u)
  let f2 : ℝ → ℂ := fun u ↦ (((1 - 1 / μ) / 2 : ℝ) : ℂ) * ((1 + (wL u ^ 2)⁻¹) * E u)
  let f3 : ℝ → ℂ := fun u ↦ (((1 + 1 / μ) / 2 : ℝ) : ℂ) * ((1 - (wL u ^ 2)⁻¹) * E u)
  have hdecomp : ∀ u : ℝ, wKernel μ (wL u) = f1 u + f2 u - f3 u := fun u ↦ by
    change wL u ^ 2 * E u = _; dsimp only [f1, f2, f3]; push_cast; field_simp [hμC]; ring
  have hint1 : Integrable f1 := (((hint_E.add (hint_w2E.const_mul (μ : ℂ))).sub
    (hint_invE.const_mul (μ : ℂ))).congr (Eventually.of_forall fun u ↦ by
      simp only [Pi.add_apply, Pi.sub_apply]; ring)).const_mul _
  have hint2 : Integrable f2 := ((hint_E.add hint_invE).congr (Eventually.of_forall fun u ↦ by
    simp only [Pi.add_apply]; ring)).const_mul _
  have hint3 : Integrable f3 := ((hint_E.sub hint_invE).congr (Eventually.of_forall fun u ↦ by
    simp only [Pi.sub_apply]; ring)).const_mul _
  change ∫ u : ℝ, wKernel μ (wL u) = _
  have hint_all : (∫ u : ℝ, wKernel μ (wL u)) = ∫ u : ℝ, (f1 u + f2 u - f3 u) :=
    integral_congr_ae (Eventually.of_forall hdecomp)
  have hint_sub : ∫ u : ℝ, (f1 u + f2 u - f3 u) =
      (∫ u : ℝ, (f1 u + f2 u)) - (∫ u : ℝ, f3 u) := integral_sub (hint1.add hint2) hint3
  have hint_add : ∫ u : ℝ, (f1 u + f2 u) = (∫ u : ℝ, f1 u) + (∫ u : ℝ, f2 u) :=
    integral_add hint1 hint2
  rw [hint_all, hint_sub, hint_add]
  dsimp only [f1, f2, f3]
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    hibp, mul_zero, zero_add, hgauss_plus, hgauss_minus]
  push_cast; ring


end Papers.arxiv_2201_07836
