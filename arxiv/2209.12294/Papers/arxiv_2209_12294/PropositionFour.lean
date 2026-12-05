module

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2209_12294.TrigPoly

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Alternating Reciprocal-Fourier Trigonometric Sums (`Proposition 4`)

Constructs the canonical trigonometric sum
$$p_u(x) = \sum_{m=-N+1}^N \tau_m e^{-i\pi m x / N}$$
inverting the Fourier transform $\widehat{u}(n)$ on $\{-N, \dots, N\}$ for any nonzero continuous,
nonnegative, even function $u \in L^q(\mathbb{T})$ ($1 \le q \le \infty$) supported in
$[-\pi/(2N), \pi/(2N)]$:

1. **Derivatives and convexity of $v = 1/\widehat{u}$**: proves $\widehat{u}(x) > 0$ on $[-N, N]$,
   $(\widehat{u})'(x) < 0$ on $(0, N]$, and $(\widehat{u})''(x) < 0$ on $[0, N]$, so
   $v = 1/\widehat{u}$ is even, positive, strictly increasing on $[0, N]$, and strictly convex on
   $[0, N]$ ($v'(0) = 0$, $v'(x) > 0$ on $(0, N]$, and $v''(x) > 0$ on $[0, N]$).
2. **Absolute Fourier convergence & alternating coefficients**: rescales $v|_{[-N, N]}$ to a
   continuous piecewise-$C^1$ function `vTildeFun` on $\mathbb{T} = \mathrm{AddCircle}(2\pi)$,
   proves summability of its Fourier coefficients $a_k$ via $C^1$ integration by parts on
   $[-\pi, \pi]$ and Parseval's identity, and establishes $(-1)^k a_k > 0$ for all
   $k \in \mathbb{Z}$ via the alternating half-period integral comparison
   $0 < J_0 < J_1 < \dots < J_{k-1}$.
3. **Aliased coefficients $\tau_m$ (`Papers.arxiv_2209_12294.tauCoeff`)**: sums
   $a_{m+2jN}$ over $j \in \mathbb{Z}$ to obtain $(-1)^m \tau_m > 0$ for all $m \in \mathbb{Z}$
   and $p_u(n) = 1 / \widehat{u}(n)$ for all $n \in \{-N, \dots, N\}$.

## Main declarations

* `Papers.arxiv_2209_12294.uHatReal`, `Papers.arxiv_2209_12294.fourierTorus_eq_uHatReal`:
  real cosine integral formula for $\widehat{u}(x)$ and positivity on $[-N, N]$.
* `Papers.arxiv_2209_12294.aCoeff`, `Papers.arxiv_2209_12294.tauCoeff`,
  `Papers.arxiv_2209_12294.trigSumPu`: Fourier coefficients $a_k$ of $v = 1/\widehat{u}$,
  coset sums $\tau_m = \sum_{j \in \mathbb{Z}} a_{m + 2jN}$, and the trigonometric sum $p_u$.
* `Papers.arxiv_2209_12294.sign_tauCoeff`, `Papers.arxiv_2209_12294.trigSumPu_eval_int`:
  strict sign alternation $(-1)^m \tau_m > 0$ and exact interpolation
  $p_u(n) = \widehat{u}(n)^{-1}$.
* `Papers.arxiv_2209_12294.proposition_four`: Proposition 4 of the paper.
-/

public section

namespace Papers.arxiv_2209_12294

open scoped ENNReal Real
open MeasureTheory

/-! ### Real Fourier integral `uHatReal`, derivatives, and positivity -/

/-- Real cosine integral representation
`uHatReal N u x = 2 * ∫ t in 0..(π / (2 * N)), u t * cos (x * t)` of `û(x)`. -/
noncomputable def uHatReal (N : ℕ) (u : AddCircle (2 * Real.pi) → ℝ) (x : ℝ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..(Real.pi / (2 * N)), u (t : AddCircle (2 * Real.pi)) * Real.cos (x * t)

/-- Definitional formula for `uHatReal`. -/
theorem uHatReal_def (N : ℕ) (u : AddCircle (2 * Real.pi) → ℝ) (x : ℝ) :
    uHatReal N u x =
      2 * ∫ t in (0 : ℝ)..(Real.pi / (2 * N)),
        u (t : AddCircle (2 * Real.pi)) * Real.cos (x * t) := by
  rfl

/-- `uHatReal N u` is even on `ℝ`. -/
theorem uHatReal_neg (N : ℕ) (u : AddCircle (2 * Real.pi) → ℝ) (x : ℝ) :
    uHatReal N u (-x) = uHatReal N u x := by
  simp only [uHatReal_def, neg_mul, Real.cos_neg]

/-- First derivative formula for `uHatReal N u`. -/
noncomputable def uHatRealDeriv (N : ℕ) (u : AddCircle (2 * Real.pi) → ℝ) (x : ℝ) : ℝ :=
  -2 * ∫ t in (0 : ℝ)..(Real.pi / (2 * N)),
    t * u (t : AddCircle (2 * Real.pi)) * Real.sin (x * t)

/-- Second derivative formula for `uHatReal N u`. -/
noncomputable def uHatRealSecondDeriv (N : ℕ) (u : AddCircle (2 * Real.pi) → ℝ) (x : ℝ) : ℝ :=
  -2 * ∫ t in (0 : ℝ)..(Real.pi / (2 * N)),
    t ^ 2 * u (t : AddCircle (2 * Real.pi)) * Real.cos (x * t)

private lemma coe_u_eq_zero_of_notMem_Icc {N : ℕ} (hN : 0 < N)
    {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N)))
    {t : ℝ} (ht_Ioc : t ∈ Set.Ioc (-Real.pi) Real.pi)
    (ht_not : t ∉ Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N))) :
    u (t : AddCircle (2 * Real.pi)) = 0 := by
  have hnot_img : (t : AddCircle (2 * Real.pi)) ∉
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N)) := by
    rintro ⟨s, hs, hst⟩
    have hL_lt : Real.pi / (2 * (N : ℝ)) < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos, show (1 : ℝ) ≤ N from Nat.one_le_cast.mpr hN]
    have hs_Ioc : s ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have ht_Ioc' : t ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
      ⟨ht_Ioc.1, by linarith [ht_Ioc.2]⟩
    have hst_eq := (AddCircle.coe_eq_coe_iff_of_mem_Ioc hs_Ioc ht_Ioc').mp hst
    exact ht_not (hst_eq ▸ hs)
  have hnot_tsupp : (t : AddCircle (2 * Real.pi)) ∉ tsupport (⇑u) :=
    fun h ↦ hnot_img (hu_supp h)
  by_contra hne
  exact hnot_tsupp (subset_tsupport (⇑u) hne)

/-- For continuous, even `u` supported in `[-π / (2 * N), π / (2 * N)]`, `fourierTorus u x`
equals `(uHatReal N u x : ℂ)` for every `x : ℝ`. -/
theorem fourierTorus_eq_uHatReal {N : ℕ} (hN : 0 < N)
    {u : C(AddCircle (2 * Real.pi), ℝ)} (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N)))
    (x : ℝ) :
    fourierTorus (fun t ↦ (u t : ℂ)) x = (uHatReal N u x : ℂ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set L : ℝ := Real.pi / (2 * N)
  have hL_pos : 0 < L := by positivity
  have hL_lt : L < Real.pi := by
    dsimp only [L]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, show (1 : ℝ) ≤ N from Nat.one_le_cast.mpr hN]
  rw [fourierTorus_def, ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi)]
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
  have hpre : ∫ a in (-Real.pi)..Real.pi,
        Complex.exp (-Complex.I * (x : ℂ) * (circleAngle (a : AddCircle (2 * Real.pi)) : ℂ)) *
          (u (a : AddCircle (2 * Real.pi)) : ℂ) =
      ∫ a in (-Real.pi)..Real.pi,
        Complex.exp (-Complex.I * (x : ℂ) * (a : ℂ)) * (u (a : AddCircle (2 * Real.pi)) : ℂ) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun a ha ↦ ?_)
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at ha
    rw [circleAngle_coe_of_mem ha]
  rw [hpre]
  let F : ℝ → ℂ := fun a ↦
    Complex.exp (-Complex.I * (x : ℂ) * (a : ℂ)) * (u (a : AddCircle (2 * Real.pi)) : ℂ)
  have hF_cont : Continuous F := by fun_prop
  have h1 : ∫ a in (-Real.pi)..(-L), F a = 0 := by
    refine (intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun a ha ↦ ?_).trans
      intervalIntegral.integral_zero
    have hmem : a ∈ Set.Ioc (-Real.pi) Real.pi := ⟨ha.1, by linarith [ha.2, hL_pos]⟩
    have hnot : a ∉ Set.Icc (-L) L := fun h ↦ by linarith [h.1, ha.2]
    simp [F, coe_u_eq_zero_of_notMem_Icc hN hu_supp hmem hnot]
  have h3 : ∫ a in L..Real.pi, F a = 0 := by
    refine (intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun a ha ↦ ?_).trans
      intervalIntegral.integral_zero
    have hmem : a ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith [ha.1, hL_pos], ha.2.le⟩
    have hnot : a ∉ Set.Icc (-L) L := fun h ↦ by linarith [h.2, ha.1]
    simp [F, coe_u_eq_zero_of_notMem_Icc hN hu_supp hmem hnot]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hF_cont.intervalIntegrable (-Real.pi) (-L) (μ := volume))
    (hF_cont.intervalIntegrable (-L) L (μ := volume))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hF_cont.intervalIntegrable (-Real.pi) L (μ := volume))
    (hF_cont.intervalIntegrable L Real.pi (μ := volume))
  have h_mid : ∫ a in (-Real.pi)..Real.pi, F a = ∫ a in (-L)..L, F a := by
    rw [← hsplit2, ← hsplit, h1, h3, zero_add, add_zero]
  change (∫ a in (-Real.pi)..Real.pi, F a) = _
  rw [h_mid]
  have hF_split : ∫ a in (-L)..L, F a =
      ((∫ a in (-L)..L, u (a : AddCircle (2 * Real.pi)) * Real.cos (x * a) : ℝ) : ℂ) -
        Complex.I * ((∫ a in (-L)..L, u (a : AddCircle (2 * Real.pi)) *
          Real.sin (x * a) : ℝ) : ℂ) := by
    have hpt : ∀ a : ℝ, F a =
        ((u (a : AddCircle (2 * Real.pi)) * Real.cos (x * a) : ℝ) : ℂ) -
          Complex.I * ((u (a : AddCircle (2 * Real.pi)) * Real.sin (x * a) : ℝ) : ℂ) := fun a ↦ by
      simp only [F]
      have hexp : Complex.exp (-Complex.I * (x : ℂ) * (a : ℂ)) =
          (Real.cos (x * a) : ℂ) - Complex.I * (Real.sin (x * a) : ℂ) := by
        rw [show -Complex.I * (x : ℂ) * (a : ℂ) = (-((x : ℂ) * (a : ℂ))) * Complex.I by ring,
          Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
          show (x : ℂ) * (a : ℂ) = ((x * a : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
      rw [hexp]
      push_cast; ring
    simp_rw [hpt]
    have hc1 : IntervalIntegrable (fun a : ℝ ↦
        ((u (a : AddCircle (2 * Real.pi)) * Real.cos (x * a) : ℝ) : ℂ)) volume (-L) L :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun a : ℝ ↦
        Complex.I * ((u (a : AddCircle (2 * Real.pi)) * Real.sin (x * a) : ℝ) : ℂ))
        volume (-L) L :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have hodd : ∫ a in (-L)..L, u (a : AddCircle (2 * Real.pi)) * Real.sin (x * a) = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -L) (b := L)
      (fun a : ℝ ↦ u (a : AddCircle (2 * Real.pi)) * Real.sin (x * a))
    rw [neg_neg] at hcomp
    have heq : (fun a : ℝ ↦ u ((-a : ℝ) : AddCircle (2 * Real.pi)) * Real.sin (x * -a)) =
        fun a : ℝ ↦ -(u (a : AddCircle (2 * Real.pi)) * Real.sin (x * a)) := by
      ext a
      rw [AddCircle.coe_neg, hu_even, mul_neg, Real.sin_neg, mul_neg]
    rw [heq, intervalIntegral.integral_neg] at hcomp
    linarith
  have heven : ∫ a in (-L)..L, u (a : AddCircle (2 * Real.pi)) * Real.cos (x * a) =
      2 * ∫ a in (0 : ℝ)..L, u (a : AddCircle (2 * Real.pi)) * Real.cos (x * a) := by
    have hc : Continuous (fun a : ℝ ↦ u (a : AddCircle (2 * Real.pi)) * Real.cos (x * a)) := by
      fun_prop
    have hcomp : ∫ a in (-L)..(0 : ℝ), u (a : AddCircle (2 * Real.pi)) * Real.cos (x * a) =
        ∫ a in (0 : ℝ)..L, u (a : AddCircle (2 * Real.pi)) * Real.cos (x * a) := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := L)
        (fun a : ℝ ↦ u (a : AddCircle (2 * Real.pi)) * Real.cos (x * a))
      rw [neg_zero] at h
      have heq : (fun a : ℝ ↦ u ((-a : ℝ) : AddCircle (2 * Real.pi)) * Real.cos (x * -a)) =
          fun a : ℝ ↦ u (a : AddCircle (2 * Real.pi)) * Real.cos (x * a) := by
        ext a
        rw [AddCircle.coe_neg, hu_even, mul_neg, Real.cos_neg]
      rw [heq] at h
      exact h.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-L) 0)
      (hc.intervalIntegrable 0 L), hcomp, ← two_mul]
  rw [hF_split, hodd, Complex.ofReal_zero, mul_zero, sub_zero, heven, uHatReal_def]

/-- `uHatReal N u` has derivative `uHatRealDeriv N u` everywhere on `ℝ`. -/
theorem hasDerivAt_uHatReal (N : ℕ) (u : C(AddCircle (2 * Real.pi), ℝ)) (x₀ : ℝ) :
    HasDerivAt (uHatReal N u) (uHatRealDeriv N u x₀) x₀ := by
  let L : ℝ := Real.pi / (2 * N)
  let F : ℝ → ℝ → ℝ := fun x t ↦ u (t : AddCircle (2 * Real.pi)) * Real.cos (x * t)
  let F' : ℝ → ℝ → ℝ := fun x t ↦ -(t * u (t : AddCircle (2 * Real.pi)) * Real.sin (x * t))
  let bound : ℝ → ℝ := fun t ↦ |t * u (t : AddCircle (2 * Real.pi))|
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (μ := volume) (a := (0 : ℝ)) (b := L) (x₀ := x₀) (s := Set.univ) (F := F) (F' := F')
    (bound := bound) Filter.univ_mem
    (Filter.Eventually.of_forall fun x ↦
      (show Continuous (F x) by fun_prop).aestronglyMeasurable)
    ((show Continuous (F x₀) by fun_prop).intervalIntegrable 0 L)
    (show Continuous (F' x₀) by fun_prop).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t _ x _ ↦ by
      simp only [F', Real.norm_eq_abs, abs_neg]
      rw [abs_mul (t * u (t : AddCircle (2 * Real.pi)))]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    ((show Continuous bound by fun_prop).intervalIntegrable 0 L)
    (Filter.Eventually.of_forall fun t _ x _ ↦ by
      have hm : HasDerivAt (fun y : ℝ ↦ y * t) (1 * t) x := (hasDerivAt_id' x).mul_const t
      convert hm.cos.const_mul (u (t : AddCircle (2 * Real.pi))) using 1
      simp only [F']; ring)
  refine (hmain.2.const_mul (2 : ℝ)).congr_deriv ?_
  simp only [uHatRealDeriv, F', intervalIntegral.integral_neg]
  ring

/-- `uHatRealDeriv N u` has derivative `uHatRealSecondDeriv N u` everywhere on `ℝ`. -/
theorem hasDerivAt_uHatRealDeriv (N : ℕ) (u : C(AddCircle (2 * Real.pi), ℝ)) (x₀ : ℝ) :
    HasDerivAt (uHatRealDeriv N u) (uHatRealSecondDeriv N u x₀) x₀ := by
  let L : ℝ := Real.pi / (2 * N)
  let F : ℝ → ℝ → ℝ := fun x t ↦ t * u (t : AddCircle (2 * Real.pi)) * Real.sin (x * t)
  let F' : ℝ → ℝ → ℝ := fun x t ↦ t ^ 2 * u (t : AddCircle (2 * Real.pi)) * Real.cos (x * t)
  let bound : ℝ → ℝ := fun t ↦ |t ^ 2 * u (t : AddCircle (2 * Real.pi))|
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (μ := volume) (a := (0 : ℝ)) (b := L) (x₀ := x₀) (s := Set.univ) (F := F) (F' := F')
    (bound := bound) Filter.univ_mem
    (Filter.Eventually.of_forall fun x ↦
      (show Continuous (F x) by fun_prop).aestronglyMeasurable)
    ((show Continuous (F x₀) by fun_prop).intervalIntegrable 0 L)
    (show Continuous (F' x₀) by fun_prop).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t _ x _ ↦ by
      simp only [F', Real.norm_eq_abs]
      rw [abs_mul (t ^ 2 * u (t : AddCircle (2 * Real.pi)))]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    ((show Continuous bound by fun_prop).intervalIntegrable 0 L)
    (Filter.Eventually.of_forall fun t _ x _ ↦ by
      have hm : HasDerivAt (fun y : ℝ ↦ y * t) (1 * t) x := (hasDerivAt_id' x).mul_const t
      convert hm.sin.const_mul (t * u (t : AddCircle (2 * Real.pi))) using 1
      simp only [F']; ring)
  exact hmain.2.const_mul (-2 : ℝ)

private lemma exists_mem_Ioo_pos_of_eLpNorm_ne_zero {N : ℕ} (hN : 0 < N)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) q (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N))) :
    ∃ t₀ ∈ Set.Ioo 0 (Real.pi / (2 * N)), 0 < u (t₀ : AddCircle (2 * Real.pi)) := by
  have hq_ne : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq).ne'
  have hu_nz : ∃ θ : AddCircle (2 * Real.pi), u θ ≠ 0 := by
    by_contra! hzero
    exact hu_ne ((eLpNorm_eq_zero_iff hq_ne).mpr (Filter.Eventually.of_forall hzero))
  obtain ⟨θ, hθ⟩ := hu_nz
  obtain ⟨y, hy_Icc, hy_eq⟩ := hu_supp (subset_tsupport (⇑u) hθ)
  have hθ' : u (y : AddCircle (2 * Real.pi)) ≠ 0 := hy_eq ▸ hθ
  have hy_abs : |y| ∈ Set.Icc 0 (Real.pi / (2 * N)) :=
    ⟨abs_nonneg y, abs_le.mpr hy_Icc⟩
  have hu_abs_pos : 0 < u ((|y| : ℝ) : AddCircle (2 * Real.pi)) := by
    have heq : u ((|y| : ℝ) : AddCircle (2 * Real.pi)) = u (y : AddCircle (2 * Real.pi)) := by
      rcases le_total 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0]
      · rw [abs_of_nonpos hy0, AddCircle.coe_neg, hu_even]
    rw [heq]
    exact lt_of_le_of_ne (hu_nn _) (Ne.symm hθ')
  have hcont : Continuous (fun t : ℝ ↦ u (t : AddCircle (2 * Real.pi))) := by fun_prop
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := |y|))
    (u ((|y| : ℝ) : AddCircle (2 * Real.pi)) / 2) (half_pos hu_abs_pos)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set L : ℝ := Real.pi / (2 * N)
  have hL_pos : 0 < L := by positivity
  rcases eq_or_lt_of_le hy_abs.1 with hy0 | hy_pos
  · refine ⟨min (L / 2) (δ / 2), ⟨lt_min (half_pos hL_pos) (half_pos hδ_pos),
      (min_le_left _ _).trans_lt (half_lt_self hL_pos)⟩, ?_⟩
    have hdist : dist (min (L / 2) (δ / 2)) |y| < δ := by
      rw [← hy0, Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hL_pos) (half_pos hδ_pos))]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    have h1 := abs_lt.mp (Real.dist_eq _ _ ▸ hδ hdist)
    linarith
  · refine ⟨max (|y| / 2) (|y| - δ / 2),
      ⟨lt_max_of_lt_left (half_pos hy_pos),
        (max_lt (half_lt_self hy_pos) (by linarith)).trans_le hy_abs.2⟩, ?_⟩
    have hdist : dist (max (|y| / 2) (|y| - δ / 2)) |y| < δ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [le_max_right (|y| / 2) (|y| - δ / 2),
        max_lt (half_lt_self hy_pos) (by linarith : |y| - δ / 2 < |y|)]
    have h1 := abs_lt.mp (Real.dist_eq _ _ ▸ hδ hdist)
    linarith

private lemma mul_le_pi_div_two_of_le_N {N : ℕ} (hN : 0 < N) {x t : ℝ} (hx : |x| ≤ N)
    (ht : t ∈ Set.Icc 0 (Real.pi / (2 * N))) : |x * t| ≤ Real.pi / 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [abs_mul, abs_of_nonneg ht.1]
  calc |x| * t ≤ N * (Real.pi / (2 * N)) := mul_le_mul hx ht.2 ht.1 hN_pos.le
    _ = Real.pi / 2 := by field_simp

private lemma mul_lt_pi_div_two_of_le_N {N : ℕ} (hN : 0 < N) {x t₀ : ℝ} (hx : |x| ≤ N)
    (ht₀ : t₀ ∈ Set.Ioo 0 (Real.pi / (2 * N))) : |x * t₀| < Real.pi / 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [abs_mul, abs_of_pos ht₀.1]
  calc |x| * t₀ ≤ N * t₀ := mul_le_mul_of_nonneg_right hx ht₀.1.le
    _ < N * (Real.pi / (2 * N)) := mul_lt_mul_of_pos_left ht₀.2 hN_pos
    _ = Real.pi / 2 := by field_simp

private lemma uHat_weighted_integral_pos {N : ℕ} (hN : 0 < N) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) q (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N)))
    {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_nn : ∀ t ∈ Set.Icc 0 (Real.pi / (2 * N)), 0 ≤ w t)
    (hw_pos : ∀ t ∈ Set.Ioo 0 (Real.pi / (2 * N)), 0 < w t) :
    0 < ∫ t in (0 : ℝ)..(Real.pi / (2 * N)), u (t : AddCircle (2 * Real.pi)) * w t := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hL_pos : 0 < Real.pi / (2 * (N : ℝ)) := by positivity
  obtain ⟨t₀, ht₀_mem, ht₀_pos⟩ :=
    exists_mem_Ioo_pos_of_eLpNorm_ne_zero hN hq hu_ne hu_nn hu_even hu_supp
  exact intervalIntegral.integral_pos hL_pos (by fun_prop)
    (fun t ht ↦ mul_nonneg (hu_nn _) (hw_nn t (Set.Ioc_subset_Icc_self ht)))
    ⟨t₀, Set.Ioo_subset_Icc_self ht₀_mem, mul_pos ht₀_pos (hw_pos t₀ ht₀_mem)⟩

/-- `uHatReal N u x > 0` for all `x ∈ [-N, N]`. -/
theorem uHatReal_pos {N : ℕ} (hN : 0 < N) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) q (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N)))
    {x : ℝ} (hx : x ∈ Set.Icc (-(N : ℝ)) N) :
    0 < uHatReal N u x := by
  rw [uHatReal_def]
  refine mul_pos two_pos
    (uHat_weighted_integral_pos hN hq hu_ne hu_nn hu_even hu_supp (by fun_prop) ?_ ?_)
  · exact fun t ht ↦ Real.cos_nonneg_of_mem_Icc
      (abs_le.mp (mul_le_pi_div_two_of_le_N hN (abs_le.mpr hx) ht))
  · exact fun t ht ↦ Real.cos_pos_of_mem_Ioo
      (abs_lt.mp (mul_lt_pi_div_two_of_le_N hN (abs_le.mpr hx) ht))

/-- `uHatRealDeriv N u 0 = 0`. -/
@[simp]
theorem uHatRealDeriv_zero (N : ℕ) (u : AddCircle (2 * Real.pi) → ℝ) :
    uHatRealDeriv N u 0 = 0 := by
  simp [uHatRealDeriv]

/-- `uHatRealDeriv N u x < 0` for all `x ∈ (0, N]`. -/
theorem uHatRealDeriv_neg {N : ℕ} (hN : 0 < N) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) q (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N)))
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) N) :
    uHatRealDeriv N u x < 0 := by
  have hx_abs : |x| ≤ N := abs_le.mpr ⟨by linarith [hx.1, Nat.cast_nonneg (α := ℝ) N], hx.2⟩
  have hint_pos : 0 < ∫ t in (0 : ℝ)..(Real.pi / (2 * N)),
      u (t : AddCircle (2 * Real.pi)) * (t * Real.sin (x * t)) := by
    refine uHat_weighted_integral_pos hN hq hu_ne hu_nn hu_even hu_supp (by fun_prop) ?_ ?_
    · intro t ht
      have hbd := abs_le.mp (mul_le_pi_div_two_of_le_N hN hx_abs ht)
      exact mul_nonneg ht.1 (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hx.1.le ht.1)
        (by linarith [hbd.2, Real.pi_pos]))
    · intro t ht
      have hbd := abs_lt.mp (mul_lt_pi_div_two_of_le_N hN hx_abs ht)
      exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi (mul_pos hx.1 ht.1)
        (by linarith [hbd.2, Real.pi_pos]))
  have heq : ∫ t in (0 : ℝ)..(Real.pi / (2 * N)),
        t * u (t : AddCircle (2 * Real.pi)) * Real.sin (x * t) =
      ∫ t in (0 : ℝ)..(Real.pi / (2 * N)),
        u (t : AddCircle (2 * Real.pi)) * (t * Real.sin (x * t)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [uHatRealDeriv, heq]
  linarith

/-- `uHatRealSecondDeriv N u x < 0` for all `x ∈ [0, N]`. -/
theorem uHatRealSecondDeriv_neg {N : ℕ} (hN : 0 < N) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) q (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N)))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) N) :
    uHatRealSecondDeriv N u x < 0 := by
  have hx_abs : |x| ≤ N := abs_le.mpr ⟨by linarith [hx.1, Nat.cast_nonneg (α := ℝ) N], hx.2⟩
  have hint_pos : 0 < ∫ t in (0 : ℝ)..(Real.pi / (2 * N)),
      u (t : AddCircle (2 * Real.pi)) * (t ^ 2 * Real.cos (x * t)) := by
    refine uHat_weighted_integral_pos hN hq hu_ne hu_nn hu_even hu_supp (by fun_prop) ?_ ?_
    · intro t ht
      exact mul_nonneg (sq_nonneg t) (Real.cos_nonneg_of_mem_Icc
        (abs_le.mp (mul_le_pi_div_two_of_le_N hN hx_abs ht)))
    · intro t ht
      exact mul_pos (sq_pos_of_pos ht.1) (Real.cos_pos_of_mem_Ioo
        (abs_lt.mp (mul_lt_pi_div_two_of_le_N hN hx_abs ht)))
  have heq : ∫ t in (0 : ℝ)..(Real.pi / (2 * N)),
        t ^ 2 * u (t : AddCircle (2 * Real.pi)) * Real.cos (x * t) =
      ∫ t in (0 : ℝ)..(Real.pi / (2 * N)),
        u (t : AddCircle (2 * Real.pi)) * (t ^ 2 * Real.cos (x * t)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [uHatRealSecondDeriv, heq]
  linarith

/-! ### Reciprocal `v = 1 / û`, periodic rescaling, and Fourier coefficients `a_k` -/

/-- The reciprocal Fourier transform `v(x) = (uHatReal N u x)⁻¹`. -/
noncomputable def vRecip (N : ℕ) (u : AddCircle (2 * Real.pi) → ℝ) (x : ℝ) : ℝ :=
  (uHatReal N u x)⁻¹

/-- Derivative of `vRecip N u`. -/
noncomputable def vRecipDeriv (N : ℕ) (u : AddCircle (2 * Real.pi) → ℝ) (x : ℝ) : ℝ :=
  -uHatRealDeriv N u x / uHatReal N u x ^ 2

private lemma vRecip_neg (N : ℕ) (u : AddCircle (2 * Real.pi) → ℝ) (x : ℝ) :
    vRecip N u (-x) = vRecip N u x := by
  simp only [vRecip, uHatReal_neg]

private lemma hasDerivAt_vRecip {N : ℕ} (hN : 0 < N) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) q (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N)))
    {x : ℝ} (hx : x ∈ Set.Icc (-(N : ℝ)) N) :
    HasDerivAt (vRecip N u) (vRecipDeriv N u x) x :=
  (hasDerivAt_uHatReal N u x).inv (uHatReal_pos hN hq hu_ne hu_nn hu_even hu_supp hx).ne'

private lemma strictMonoOn_vRecipDeriv {N : ℕ} (hN : 0 < N) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) q (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N))) :
    StrictMonoOn (vRecipDeriv N u) (Set.Icc (0 : ℝ) N) := by
  let v'₂ : ℝ → ℝ := fun x ↦
    (-uHatRealSecondDeriv N u x * uHatReal N u x + 2 * uHatRealDeriv N u x ^ 2) /
      uHatReal N u x ^ 3
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) N, HasDerivAt (vRecipDeriv N u) (v'₂ x) x := by
    intro x hx
    have hx' : x ∈ Set.Icc (-(N : ℝ)) N := ⟨by linarith [hx.1, Nat.cast_nonneg (α := ℝ) N], hx.2⟩
    have hpos := uHatReal_pos hN hq hu_ne hu_nn hu_even hu_supp hx'
    have hd1 := (hasDerivAt_uHatRealDeriv N u x).neg
    have hd2 := (hasDerivAt_uHatReal N u x).pow 2
    change HasDerivAt (fun y ↦ -uHatRealDeriv N u y / uHatReal N u y ^ 2) (v'₂ x) x
    convert hd1.div hd2 (pow_ne_zero 2 hpos.ne') using 1
    simp only [Pi.pow_apply, Pi.neg_apply, v'₂]
    field_simp [hpos.ne']
    ring
  have hpos₂ : ∀ x ∈ Set.Icc (0 : ℝ) N, 0 < v'₂ x := by
    intro x hx
    have hx' : x ∈ Set.Icc (-(N : ℝ)) N := ⟨by linarith [hx.1, Nat.cast_nonneg (α := ℝ) N], hx.2⟩
    have hpos := uHatReal_pos hN hq hu_ne hu_nn hu_even hu_supp hx'
    have hneg₂ := uHatRealSecondDeriv_neg hN hq hu_ne hu_nn hu_even hu_supp hx
    have hnum : 0 < -uHatRealSecondDeriv N u x * uHatReal N u x + 2 * uHatRealDeriv N u x ^ 2 := by
      have h1 : 0 < -uHatRealSecondDeriv N u x * uHatReal N u x :=
        mul_pos (neg_pos.mpr hneg₂) hpos
      have h2 : 0 ≤ 2 * uHatRealDeriv N u x ^ 2 := by positivity
      linarith
    exact div_pos hnum (pow_pos hpos 3)
  refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) N) ?_ ?_
  · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx_Icc := interior_subset hx
    rw [(hderiv x hx_Icc).deriv]
    exact hpos₂ x hx_Icc

/-- The `2π`-periodic rescaling `θ ↦ (vRecip N u ((N / π) * ‖θ‖) : ℂ)` on `AddCircle (2 * π)`. -/
noncomputable def vTildeFun (N : ℕ) (u : AddCircle (2 * Real.pi) → ℝ)
    (θ : AddCircle (2 * Real.pi)) : ℂ :=
  (vRecip N u ((N : ℝ) / Real.pi * ‖θ‖) : ℂ)

private lemma norm_addCircle_le_pi (θ : AddCircle (2 * Real.pi)) : ‖θ‖ ≤ Real.pi := by
  have hmem := circleAngle_mem_Ioc θ
  have habs : |circleAngle θ| ≤ |2 * Real.pi| / 2 := by
    rw [abs_of_pos Real.two_pi_pos, show 2 * Real.pi / 2 = Real.pi by ring]
    exact abs_le.mpr ⟨hmem.1.le, hmem.2⟩
  have hnorm := (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').2 habs
  rw [coe_circleAngle] at hnorm
  rw [hnorm, abs_le]
  exact ⟨hmem.1.le, hmem.2⟩

private lemma vTildeFun_coe_of_abs_le (N : ℕ) (u : AddCircle (2 * Real.pi) → ℝ)
    {y : ℝ} (hy : |y| ≤ Real.pi) :
    vTildeFun N u (y : AddCircle (2 * Real.pi)) = (vRecip N u ((N : ℝ) / Real.pi * y) : ℂ) := by
  have habs : |y| ≤ |2 * Real.pi| / 2 := by
    rw [abs_of_pos Real.two_pi_pos, show 2 * Real.pi / 2 = Real.pi by ring]
    exact hy
  have hnorm := (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').2 habs
  simp only [vTildeFun, hnorm]
  rcases le_total 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0]
  · rw [abs_of_nonpos hy0, mul_neg, vRecip_neg]

private lemma mul_div_pi_mem_Icc {N : ℕ} (hN : 0 < N) {y : ℝ}
    (hy : y ∈ Set.Icc (-Real.pi) Real.pi) :
    (N : ℝ) / Real.pi * y ∈ Set.Icc (-(N : ℝ)) N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h_nn : (0 : ℝ) ≤ (N : ℝ) / Real.pi := div_nonneg hN_pos.le Real.pi_pos.le
  constructor
  · calc -(N : ℝ) = (N : ℝ) / Real.pi * (-Real.pi) := by field_simp
      _ ≤ (N : ℝ) / Real.pi * y := mul_le_mul_of_nonneg_left hy.1 h_nn
  · calc (N : ℝ) / Real.pi * y ≤ (N : ℝ) / Real.pi * Real.pi :=
          mul_le_mul_of_nonneg_left hy.2 h_nn
      _ = N := by field_simp

private lemma continuous_vTildeFun {N : ℕ} (hN : 0 < N) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) q (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N))) :
    Continuous (vTildeFun N u) := by
  have hu_cont : Continuous (uHatReal N u) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_uHatReal N u x).continuousAt
  refine Continuous.comp Complex.continuous_ofReal ?_
  rw [continuous_iff_continuousAt]
  intro θ
  have hmem : (N : ℝ) / Real.pi * ‖θ‖ ∈ Set.Icc (-(N : ℝ)) N := by
    have h0 : 0 ≤ (N : ℝ) / Real.pi * ‖θ‖ := by positivity
    have hle : (N : ℝ) / Real.pi * ‖θ‖ ≤ N := by
      calc (N : ℝ) / Real.pi * ‖θ‖ ≤ (N : ℝ) / Real.pi * Real.pi :=
            mul_le_mul_of_nonneg_left (norm_addCircle_le_pi θ) (by positivity)
        _ = N := div_mul_cancel₀ _ Real.pi_ne_zero
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) N], hle⟩
  have hne : uHatReal N u ((N : ℝ) / Real.pi * ‖θ‖) ≠ 0 :=
    (uHatReal_pos hN hq hu_ne hu_nn hu_even hu_supp hmem).ne'
  have hcomp : Continuous (fun φ : AddCircle (2 * Real.pi) ↦
      uHatReal N u ((N : ℝ) / Real.pi * ‖φ‖)) :=
    hu_cont.comp (by fun_prop)
  exact hcomp.continuousAt.inv₀ hne

/-- The real Fourier coefficients `a_k` of the periodic rescaling `vTildeFun N u`. -/
noncomputable def aCoeff (N : ℕ) (u : AddCircle (2 * Real.pi) → ℝ) (k : ℤ) : ℝ :=
  (fourierCoeff (T := 2 * Real.pi) (vTildeFun N u) k).re

/-- Definitional formula for `aCoeff`. -/
theorem aCoeff_def (N : ℕ) (u : AddCircle (2 * Real.pi) → ℝ) (k : ℤ) :
    aCoeff N u k = (fourierCoeff (T := 2 * Real.pi) (vTildeFun N u) k).re := by
  rfl

private lemma aCoeff_neg (N : ℕ) (u : AddCircle (2 * Real.pi) → ℝ) (k : ℤ) :
    aCoeff N u (-k) = aCoeff N u k := by
  have h_even : (fun θ : AddCircle (2 * Real.pi) ↦ vTildeFun N u (-θ)) = vTildeFun N u := by
    ext θ; simp [vTildeFun]
  have h := TauCeti.fourierCoeff_comp_neg (T := 2 * Real.pi) (vTildeFun N u) k
  rw [h_even] at h
  exact congrArg Complex.re h.symm

/-- Exact interval integral formula `a_k = N⁻¹ * ∫_0^N v(t) * cos(π k t / N) dt`, and
verification that `fourierCoeff (vTildeFun N u) k = (aCoeff N u k : ℂ)`. -/
theorem fourierCoeff_vTildeFun_eq_ofReal_and_integral {N : ℕ} (hN : 0 < N)
    (u : C(AddCircle (2 * Real.pi), ℝ)) (k : ℤ)
    (hv_cont : ContinuousOn (vRecip N u) (Set.Icc (-(N : ℝ)) N)) :
    fourierCoeff (T := 2 * Real.pi) (vTildeFun N u) k = (aCoeff N u k : ℂ) ∧
      aCoeff N u k =
        (N : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(N : ℝ),
          vRecip N u t * Real.cos (Real.pi * k * t / N) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [fourierCoeff_eq_intervalIntegral (T := 2 * Real.pi) _ k (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring]
  have hpt : ∀ y ∈ Set.Icc (-Real.pi) Real.pi,
      fourier (T := 2 * Real.pi) (-k) (y : AddCircle (2 * Real.pi)) •
          vTildeFun N u (y : AddCircle (2 * Real.pi)) =
        ((vRecip N u ((N : ℝ) / Real.pi * y) * Real.cos (k * y) : ℝ) : ℂ) -
          Complex.I * ((vRecip N u ((N : ℝ) / Real.pi * y) * Real.sin (k * y) : ℝ) : ℂ) := by
    intro y hy
    rw [vTildeFun_coe_of_abs_le N u (abs_le.mpr hy), smul_eq_mul, fourier_coe_apply]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-k : ℤ) * (y : ℂ) /
          ((2 * Real.pi : ℝ) : ℂ)) =
        (Real.cos (k * y) : ℂ) - Complex.I * (Real.sin (k * y) : ℂ) := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (-k : ℤ) * (y : ℂ) /
            ((2 * Real.pi : ℝ) : ℂ) = (-((k : ℂ) * (y : ℂ))) * Complex.I := by
        push_cast; field_simp
      have hk_c : (k : ℂ) * (y : ℂ) = (((k : ℝ) * y : ℝ) : ℂ) := by push_cast; rfl
      rw [harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, hk_c,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at hexp ⊢
    rw [hexp]
    push_cast; ring
  have h_congr : ∫ y in (-Real.pi)..Real.pi,
        fourier (T := 2 * Real.pi) (-k) (y : AddCircle (2 * Real.pi)) •
          vTildeFun N u (y : AddCircle (2 * Real.pi)) =
      ∫ y in (-Real.pi)..Real.pi,
        (((vRecip N u ((N : ℝ) / Real.pi * y) * Real.cos (k * y) : ℝ) : ℂ) -
          Complex.I * ((vRecip N u ((N : ℝ) / Real.pi * y) * Real.sin (k * y) : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hy
    exact hpt y hy
  have hc_v : ContinuousOn (fun y : ℝ ↦ vRecip N u ((N : ℝ) / Real.pi * y))
      (Set.Icc (-Real.pi) Real.pi) :=
    hv_cont.comp (by fun_prop) fun _ hy ↦ mul_div_pi_mem_Icc hN hy
  have hi_cos_c : IntervalIntegrable (fun y : ℝ ↦
      ((vRecip N u ((N : ℝ) / Real.pi * y) * Real.cos (k * y) : ℝ) : ℂ))
      volume (-Real.pi) Real.pi :=
    (Complex.continuous_ofReal.comp_continuousOn
      (hc_v.mul (by fun_prop))).intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
  have hi_sin_c : IntervalIntegrable (fun y : ℝ ↦
      ((vRecip N u ((N : ℝ) / Real.pi * y) * Real.sin (k * y) : ℝ) : ℂ))
      volume (-Real.pi) Real.pi :=
    (Complex.continuous_ofReal.comp_continuousOn
      (hc_v.mul (by fun_prop))).intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
  have hodd : ∫ y in (-Real.pi)..Real.pi,
      vRecip N u ((N : ℝ) / Real.pi * y) * Real.sin (k * y) = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
      (fun y : ℝ ↦ vRecip N u ((N : ℝ) / Real.pi * y) * Real.sin (k * y))
    rw [neg_neg] at hcomp
    have heq : (fun y : ℝ ↦ vRecip N u ((N : ℝ) / Real.pi * -y) * Real.sin (k * -y)) =
        fun y : ℝ ↦ -(vRecip N u ((N : ℝ) / Real.pi * y) * Real.sin (k * y)) := by
      ext y; rw [mul_neg, vRecip_neg, mul_neg, Real.sin_neg, mul_neg]
    rw [heq, intervalIntegral.integral_neg] at hcomp
    linarith
  have h_split : ∫ y in (-Real.pi)..Real.pi,
      (((vRecip N u ((N : ℝ) / Real.pi * y) * Real.cos (k * y) : ℝ) : ℂ) -
        Complex.I * ((vRecip N u ((N : ℝ) / Real.pi * y) * Real.sin (k * y) : ℝ) : ℂ)) =
      ((∫ y in (-Real.pi)..Real.pi,
        vRecip N u ((N : ℝ) / Real.pi * y) * Real.cos (k * y) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_sub hi_cos_c (hi_sin_c.const_mul Complex.I),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, hodd, Complex.ofReal_zero, mul_zero, sub_zero]
  have hfc_eq : (1 / (2 * Real.pi)) • ∫ y in (-Real.pi)..Real.pi,
        fourier (T := 2 * Real.pi) (-k) (y : AddCircle (2 * Real.pi)) •
          vTildeFun N u (y : AddCircle (2 * Real.pi)) =
      (((1 / (2 * Real.pi)) * ∫ y in (-Real.pi)..Real.pi,
        vRecip N u ((N : ℝ) / Real.pi * y) * Real.cos (k * y) : ℝ) : ℂ) := by
    rw [h_congr, h_split, Complex.real_smul, Complex.ofReal_mul]
  have hre : aCoeff N u k = (1 / (2 * Real.pi)) * ∫ y in (-Real.pi)..Real.pi,
      vRecip N u ((N : ℝ) / Real.pi * y) * Real.cos (k * y) := by
    rw [aCoeff_def, fourierCoeff_eq_intervalIntegral (T := 2 * Real.pi) _ k (-Real.pi),
      show -Real.pi + 2 * Real.pi = Real.pi by ring, hfc_eq, Complex.ofReal_re]
  refine ⟨by rw [hfc_eq, hre], ?_⟩
  rw [hre]
  have hi_cos1 : IntervalIntegrable (fun y : ℝ ↦
      vRecip N u ((N : ℝ) / Real.pi * y) * Real.cos (k * y)) volume (-Real.pi) 0 := by
    refine ((hc_v.mono (Set.Icc_subset_Icc_right Real.pi_pos.le)).mul
      (by fun_prop)).intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
  have hi_cos2 : IntervalIntegrable (fun y : ℝ ↦
      vRecip N u ((N : ℝ) / Real.pi * y) * Real.cos (k * y)) volume 0 Real.pi := by
    refine ((hc_v.mono (Set.Icc_subset_Icc_left (by linarith [Real.pi_pos]))).mul
      (by fun_prop)).intervalIntegrable_of_Icc Real.pi_pos.le
  have h_even_int : ∫ y in (-Real.pi)..(0 : ℝ),
        vRecip N u ((N : ℝ) / Real.pi * y) * Real.cos (k * y) =
      ∫ y in (0 : ℝ)..Real.pi,
        vRecip N u ((N : ℝ) / Real.pi * y) * Real.cos (k * y) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi)
      (fun y : ℝ ↦ vRecip N u ((N : ℝ) / Real.pi * y) * Real.cos (k * y))
    rw [neg_zero] at h
    have heq : (fun y : ℝ ↦ vRecip N u ((N : ℝ) / Real.pi * -y) * Real.cos (k * -y)) =
        fun y : ℝ ↦ vRecip N u ((N : ℝ) / Real.pi * y) * Real.cos (k * y) := by
      ext y; rw [mul_neg, vRecip_neg, mul_neg, Real.cos_neg]
    rw [heq] at h
    exact h.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_cos1 hi_cos2, h_even_int, ← two_mul]
  have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := Real.pi)
    (fun t : ℝ ↦ vRecip N u t * Real.cos (Real.pi * k * t / N))
    (div_ne_zero hN_pos.ne' Real.pi_ne_zero)
  rw [mul_zero, show (N : ℝ) / Real.pi * Real.pi = N by field_simp, smul_eq_mul] at hsub
  have h_arg_eq : ∫ y in (0 : ℝ)..Real.pi,
        vRecip N u ((N : ℝ) / Real.pi * y) * Real.cos (Real.pi * k * ((N : ℝ) / Real.pi * y) / N) =
      ∫ y in (0 : ℝ)..Real.pi,
        vRecip N u ((N : ℝ) / Real.pi * y) * Real.cos (k * y) := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    congr 2; field_simp
  rw [h_arg_eq] at hsub
  have hsub' : ∫ y in (0 : ℝ)..Real.pi,
        vRecip N u ((N : ℝ) / Real.pi * y) * Real.cos (k * y) =
      (Real.pi / N) * ∫ t in (0 : ℝ)..(N : ℝ),
        vRecip N u t * Real.cos (Real.pi * k * t / N) := by
    rw [hsub, inv_div]
  rw [hsub']
  have hscalar : 1 / (2 * Real.pi) * 2 * (Real.pi / (N : ℝ)) = (N : ℝ)⁻¹ := by
    field_simp
  rw [← mul_assoc, ← mul_assoc, hscalar]

/-- Summability of the Fourier series of `vTildeFun N u`. -/
theorem summable_fourierCoeff_vTildeFun {N : ℕ} (hN : 0 < N) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) q (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N))) :
    Summable (fourierCoeff (T := 2 * Real.pi) (vTildeFun N u)) := by
  have hpi_lt : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  let f : ℝ → ℂ := fun y ↦ (vRecip N u ((N : ℝ) / Real.pi * y) : ℂ)
  let f' : ℝ → ℂ := fun y ↦ (((N : ℝ) / Real.pi * vRecipDeriv N u ((N : ℝ) / Real.pi * y) : ℝ) : ℂ)
  have h_deriv : ∀ y ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt f (f' y) y := by
    intro y hy
    rw [Set.uIcc_of_le hpi_lt.le] at hy
    have hv := (hasDerivAt_vRecip hN hq hu_ne hu_nn hu_even hu_supp
      (mul_div_pi_mem_Icc hN hy)).comp y
      (((hasDerivAt_id' y).const_mul ((N : ℝ) / Real.pi)).congr_deriv (mul_one _))
    exact hv.ofReal_comp.congr_deriv (by dsimp only [f']; push_cast; ring)
  have hf'_cont : ContinuousOn f' (Set.Icc (-Real.pi) Real.pi) := by
    intro y hy
    have hpos := uHatReal_pos hN hq hu_ne hu_nn hu_even hu_supp (mul_div_pi_mem_Icc hN hy)
    have hc_u : ContinuousAt (uHatReal N u) ((N : ℝ) / Real.pi * y) :=
      (hasDerivAt_uHatReal N u _).continuousAt
    have hc_d : ContinuousAt (uHatRealDeriv N u) ((N : ℝ) / Real.pi * y) :=
      (hasDerivAt_uHatRealDeriv N u _).continuousAt
    have hc_vd : ContinuousAt (vRecipDeriv N u) ((N : ℝ) / Real.pi * y) :=
      hc_d.neg.div (hc_u.pow 2) (pow_ne_zero 2 hpos.ne')
    exact (Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_const.mul (hc_vd.comp
        (continuousAt_const.mul continuous_id.continuousAt)))).continuousWithinAt
  have hf'_int : IntervalIntegrable f' volume (-Real.pi) Real.pi :=
    hf'_cont.intervalIntegrable_of_Icc hpi_lt.le
  have hf'_L2 : MemLp f' 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
    (hf'_cont.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Set.Ioc_subset_Icc_self).mono_exponent le_top
  have h_l2_sum : Summable (fun k : ℤ ↦ ‖fourierCoeffOn hpi_lt f' k‖ ^ 2) :=
    (hasSum_sq_fourierCoeffOn hpi_lt hf'_L2).summable
  have h_inv_sq_nat : Summable (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ 2) := by
    simp [inv_pow]
  have h_inv_sq : Summable (fun k : ℤ ↦ ((k : ℝ)⁻¹) ^ 2) := by
    refine Summable.of_nat_of_neg h_inv_sq_nat ?_
    simp [inv_pow]
  have h_fc_eq : ∀ k : ℤ, fourierCoeff (T := 2 * Real.pi) (vTildeFun N u) k =
      fourierCoeffOn hpi_lt f k := by
    intro k
    rw [TauCeti.fourierCoeff_eq_fourierCoeffOn (-Real.pi) (vTildeFun N u) k]
    have heq_on : (fun x : ℝ ↦ vTildeFun N u (x : AddCircle (2 * Real.pi))) =ᵐ[
        volume.restrict (Set.Ioc (-Real.pi) Real.pi)] f := by
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun y hy ↦ ?_)
      exact vTildeFun_coe_of_abs_le N u (abs_le.mpr ⟨hy.1.le, hy.2⟩)
    have heq_ab : fourierCoeffOn (lt_add_of_pos_right (-Real.pi) Real.two_pi_pos)
          (fun x : ℝ ↦ vTildeFun N u (x : AddCircle (2 * Real.pi))) k =
        fourierCoeffOn hpi_lt (fun x : ℝ ↦ vTildeFun N u (x : AddCircle (2 * Real.pi))) k := by
      simp only [fourierCoeffOn_eq_integral, show -Real.pi + 2 * Real.pi = Real.pi by ring]
    rw [heq_ab]
    exact congrFun (fourierCoeffOn_congr_ae hpi_lt heq_on) k
  have h_norm_le : ∀ k : ℤ, k ≠ 0 →
      ‖fourierCoeff (T := 2 * Real.pi) (vTildeFun N u) k‖ ≤
        (1 / 2 : ℝ) * (((k : ℝ)⁻¹) ^ 2 + ‖fourierCoeffOn hpi_lt f' k‖ ^ 2) := by
    intro k hk
    rw [h_fc_eq k, fourierCoeffOn_of_hasDerivAt hpi_lt hk h_deriv hf'_int]
    have hfb : f Real.pi - f (-Real.pi) = 0 := by
      simp only [f, mul_neg, vRecip_neg, sub_self]
    have h_two_pi : ((Real.pi : ℂ) - ((-Real.pi : ℝ) : ℂ)) = 2 * (Real.pi : ℂ) := by
      push_cast; ring
    rw [hfb, mul_zero, zero_sub, h_two_pi]
    have h_val : ‖(1 : ℂ) / (-2 * Real.pi * Complex.I * k) * -(2 * Real.pi *
        fourierCoeffOn hpi_lt f' k)‖ = |(k : ℝ)|⁻¹ * ‖fourierCoeffOn hpi_lt f' k‖ := by
      have hk_ne : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h_simp : (1 : ℂ) / (-2 * Real.pi * Complex.I * k) *
          -(2 * Real.pi * fourierCoeffOn hpi_lt f' k) =
          (Complex.I * k)⁻¹ * fourierCoeffOn hpi_lt f' k := by
        field_simp [hk_ne, hpi_ne]
      rw [h_simp, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    rw [h_val]
    have hsq := two_mul_le_add_sq |(k : ℝ)|⁻¹ ‖fourierCoeffOn hpi_lt f' k‖
    rw [inv_pow, sq_abs, ← inv_pow] at hsq
    linarith
  refine Summable.of_norm_bounded_eventually (g := fun k : ℤ ↦
      (1 / 2 : ℝ) * (((k : ℝ)⁻¹) ^ 2 + ‖fourierCoeffOn hpi_lt f' k‖ ^ 2)) ?_ ?_
  · exact (h_inv_sq.add h_l2_sum).const_smul (1 / 2 : ℝ)
  · rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : ℤ)).subset fun k hk ↦ ?_
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hk ⊢
    by_contra hne
    exact hk (h_norm_le k hne)

/-- Pointwise Fourier series convergence of `vTildeFun N u` everywhere on `AddCircle (2 * π)`. -/
theorem hasSum_vTildeFun {N : ℕ} (hN : 0 < N) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) q (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N)))
    (θ : AddCircle (2 * Real.pi)) :
    HasSum (fun k : ℤ ↦ (aCoeff N u k : ℂ) * fourier (T := 2 * Real.pi) k θ) (vTildeFun N u θ) := by
  have hv_cont : ContinuousOn (vRecip N u) (Set.Icc (-(N : ℝ)) N) := fun x hx ↦
    (hasDerivAt_vRecip hN hq hu_ne hu_nn hu_even hu_supp hx).continuousAt.continuousWithinAt
  have hsum := has_pointwise_sum_fourier_series_of_summable
    (f := ⟨vTildeFun N u, continuous_vTildeFun hN hq hu_ne hu_nn hu_even hu_supp⟩)
    (summable_fourierCoeff_vTildeFun hN hq hu_ne hu_nn hu_even hu_supp) θ
  refine hsum.congr_fun fun k ↦ ?_
  rw [smul_eq_mul]
  change (aCoeff N u k : ℂ) * fourier (T := 2 * Real.pi) k θ =
    fourierCoeff (T := 2 * Real.pi) (vTildeFun N u) k * fourier (T := 2 * Real.pi) k θ
  rw [(fourierCoeff_vTildeFun_eq_ofReal_and_integral hN u k hv_cont).1]

/-! ### Alternating signs of `a_k` via half-period integral comparison -/

private lemma alternating_sum_pos_of_strictMono {k : ℕ} (hk : 0 < k) {J : ℕ → ℝ}
    (hJ0 : 0 < J 0) (hJ_mono : ∀ j, j + 1 < k → J j < J (j + 1)) :
    0 < (-1 : ℝ) ^ (k - 1) * ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * J j := by
  induction k using Nat.twoStepInduction generalizing J with
  | zero => omega
  | one =>
    simp [hJ0]
  | more k ih _ =>
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.reduceSub, pow_one, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, one_mul]
      have h01 := hJ_mono 0 (by omega)
      linarith
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have ih' := ih hk_pos hJ0 (fun j hj ↦ hJ_mono j (by omega))
      have h_pair := hJ_mono k (by omega)
      have h_pow1 : (-1 : ℝ) ^ (k + 2 - 1) = (-1 : ℝ) ^ (k - 1) := by
        rw [show k + 2 - 1 = (k - 1) + 2 by omega, pow_add, neg_one_sq, mul_one]
      have h_pow2 : (-1 : ℝ) ^ (k + 2 - 1) * (-1 : ℝ) ^ k = -1 := by
        rw [show k + 2 - 1 = k + 1 by omega, ← pow_add, show k + 1 + k = 2 * k + 1 by omega,
          pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      have h_pow3 : (-1 : ℝ) ^ (k + 2 - 1) * (-1 : ℝ) ^ (k + 1) = 1 := by
        rw [show k + 2 - 1 = k + 1 by omega, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add,
        show (-1 : ℝ) ^ (k + 2 - 1) * ((-1 : ℝ) ^ k * J k) =
          ((-1 : ℝ) ^ (k + 2 - 1) * (-1 : ℝ) ^ k) * J k by ring,
        show (-1 : ℝ) ^ (k + 2 - 1) * ((-1 : ℝ) ^ (k + 1) * J (k + 1)) =
          ((-1 : ℝ) ^ (k + 2 - 1) * (-1 : ℝ) ^ (k + 1)) * J (k + 1) by ring,
        h_pow2, h_pow3, h_pow1]
      linarith

private lemma aCoeff_nat_eq_neg_pi_mul_inv_integral_deriv {N : ℕ} (hN : 0 < N)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) q (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N)))
    {n : ℕ} (hn_pos : 0 < n) :
    aCoeff N u n = -(Real.pi * n)⁻¹ *
      ∫ t in (0 : ℝ)..(N : ℝ), vRecipDeriv N u t * Real.sin (Real.pi * n * t / N) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hv_cont : ContinuousOn (vRecip N u) (Set.Icc (-(N : ℝ)) N) := fun x hx ↦
    (hasDerivAt_vRecip hN hq hu_ne hu_nn hu_even hu_supp hx).continuousAt.continuousWithinAt
  have ha_int := (fourierCoeff_vTildeFun_eq_ofReal_and_integral hN u n hv_cont).2
  simp only [Int.cast_natCast] at ha_int
  let F_sin : ℝ → ℝ := fun t ↦ (N : ℝ) / (Real.pi * n) * Real.sin (Real.pi * n * t / N)
  have hF_sin_deriv : ∀ t ∈ Set.uIcc 0 (N : ℝ),
      HasDerivAt F_sin (Real.cos (Real.pi * n * t / N)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.pi * n * s / N) (Real.pi * n * 1 / N) t :=
      ((hasDerivAt_id' t).const_mul (Real.pi * n)).div_const (N : ℝ)
    exact (h1.sin.const_mul ((N : ℝ) / (Real.pi * n))).congr_deriv (by field_simp)
  have hv_deriv : ∀ t ∈ Set.uIcc 0 (N : ℝ),
      HasDerivAt (vRecip N u) (vRecipDeriv N u t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hN_pos.le] at ht
    exact hasDerivAt_vRecip hN hq hu_ne hu_nn hu_even hu_supp ⟨by linarith [ht.1], ht.2⟩
  have hvd_cont : ContinuousOn (vRecipDeriv N u) (Set.Icc (0 : ℝ) N) := fun x hx ↦ by
    have hx' : x ∈ Set.Icc (-(N : ℝ)) N := ⟨by linarith [hx.1], hx.2⟩
    have hc_u := (hasDerivAt_uHatReal N u x).continuousAt
    have hc_d := (hasDerivAt_uHatRealDeriv N u x).continuousAt
    exact (hc_d.neg.div (hc_u.pow 2)
      (pow_ne_zero 2 (uHatReal_pos hN hq hu_ne hu_nn hu_even hu_supp hx').ne')).continuousWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hv_deriv hF_sin_deriv
    (hvd_cont.intervalIntegrable_of_Icc hN_pos.le)
    ((show Continuous (fun x : ℝ ↦ Real.cos (Real.pi * n * x / N)) by fun_prop).intervalIntegrable
      0 N)
  have hbdry : vRecip N u N * F_sin N - vRecip N u 0 * F_sin 0 = 0 := by
    have hsN : Real.sin (Real.pi * n * N / N) = 0 := by
      rw [mul_div_cancel_right₀ _ hN_pos.ne', mul_comm, Real.sin_nat_mul_pi]
    simp [F_sin, hsN]
  rw [hbdry, zero_sub] at hibp
  rw [ha_int, hibp]
  have hmul : ∫ t in (0 : ℝ)..(N : ℝ), vRecipDeriv N u t * F_sin t =
      (N : ℝ) / (Real.pi * n) *
        ∫ t in (0 : ℝ)..(N : ℝ), vRecipDeriv N u t * Real.sin (Real.pi * n * t / N) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [F_sin]; ring
  rw [hmul]
  field_simp

private lemma halfPeriod_vRecipDeriv_zero_pos {N : ℕ} (hN : 0 < N) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) q (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N)))
    {n : ℕ} (hn_pos : 0 < n)
    (hvd_cont : ContinuousOn (vRecipDeriv N u) (Set.Icc (0 : ℝ) N)) :
    0 < ∫ s in (0 : ℝ)..((N : ℝ) / n),
      vRecipDeriv N u (s + 0) * Real.sin (Real.pi * n * s / N) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hn_pos' : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hlen : 0 < (N : ℝ) / n := div_pos hN_pos hn_pos'
  have hvd_sub : ContinuousOn (fun s ↦ vRecipDeriv N u (s + 0) *
      Real.sin (Real.pi * n * s / N)) (Set.Icc 0 ((N : ℝ) / n)) := by
    refine ContinuousOn.mul ?_ (by fun_prop)
    refine hvd_cont.comp (by fun_prop) fun s hs ↦ ?_
    simp only [add_zero]
    exact ⟨hs.1, hs.2.trans (div_le_self hN_pos.le (by exact_mod_cast hn_pos))⟩
  refine intervalIntegral.integral_pos hlen hvd_sub ?_ ?_
  · intro s hs
    have hs0 : 0 < s := hs.1
    have hs_mem : s ∈ Set.Icc (0 : ℝ) N :=
      ⟨hs0.le, hs.2.trans (div_le_self hN_pos.le (by exact_mod_cast hn_pos))⟩
    have hvd_nn : 0 ≤ vRecipDeriv N u (s + 0) := by
      rw [add_zero]
      have h_dneg := uHatRealDeriv_neg hN hq hu_ne hu_nn hu_even hu_supp ⟨hs0, hs_mem.2⟩
      exact div_nonneg (neg_pos.mpr h_dneg).le (sq_nonneg _)
    have hsin_nn : 0 ≤ Real.sin (Real.pi * n * s / N) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      calc Real.pi * n * s / N ≤ Real.pi * n * ((N : ℝ) / n) / N := by gcongr; exact hs.2
        _ = Real.pi := by field_simp
    exact mul_nonneg hvd_nn hsin_nn
  · refine ⟨(N : ℝ) / (2 * n), ⟨by positivity, by gcongr; linarith⟩, ?_⟩
    rw [add_zero]
    have hs_mem : (N : ℝ) / (2 * n) ∈ Set.Ioc (0 : ℝ) N :=
      ⟨by positivity, div_le_self hN_pos.le
        (by nlinarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn_pos])⟩
    have hvd_pos : 0 < vRecipDeriv N u ((N : ℝ) / (2 * n)) := by
      have h_dneg := uHatRealDeriv_neg hN hq hu_ne hu_nn hu_even hu_supp hs_mem
      have h_pos := uHatReal_pos hN hq hu_ne hu_nn hu_even hu_supp
        ⟨by linarith [hs_mem.1], hs_mem.2⟩
      exact div_pos (neg_pos.mpr h_dneg) (sq_pos_of_pos h_pos)
    have hsin_pos : Real.sin (Real.pi * n * ((N : ℝ) / (2 * n)) / N) = 1 := by
      rw [show Real.pi * n * ((N : ℝ) / (2 * n)) / N = Real.pi / 2 by field_simp,
        Real.sin_pi_div_two]
    rw [hsin_pos, mul_one]
    exact hvd_pos

private lemma halfPeriod_vRecipDeriv_strictMono {N : ℕ} (hN : 0 < N) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) q (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N)))
    {n : ℕ} (hn_pos : 0 < n)
    (hvd_cont : ContinuousOn (vRecipDeriv N u) (Set.Icc (0 : ℝ) N))
    {j : ℕ} (hj : j + 1 < n) :
    let ePt : ℕ → ℝ := fun m ↦ (N : ℝ) * m / n
    (∫ s in (0 : ℝ)..((N : ℝ) / n),
        vRecipDeriv N u (s + ePt j) * Real.sin (Real.pi * n * s / N)) <
      (∫ s in (0 : ℝ)..((N : ℝ) / n),
        vRecipDeriv N u (s + ePt (j + 1)) * Real.sin (Real.pi * n * s / N)) := by
  intro ePt
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hn_pos' : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hlen : 0 < (N : ℝ) / n := div_pos hN_pos hn_pos'
  have hePt_mem : ∀ (m : ℕ), m + 1 ≤ n → ∀ s' ∈ Set.Icc (0 : ℝ) ((N : ℝ) / n),
      s' + ePt m ∈ Set.Icc (0 : ℝ) N := fun m hm s' hs' ↦ by
    refine ⟨add_nonneg hs'.1 (by dsimp only [ePt]; positivity), ?_⟩
    calc s' + ePt m ≤ (N : ℝ) / n + ePt m := by gcongr; exact hs'.2
      _ = (N : ℝ) * ((m + 1 : ℕ) : ℝ) / n := by dsimp only [ePt]; push_cast; ring
      _ ≤ N := by
        rw [div_le_iff₀ hn_pos']
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) hN_pos.le
  have hsmono := strictMonoOn_vRecipDeriv hN hq hu_ne hu_nn hu_even hu_supp
  have hc1 : ContinuousOn (fun s ↦ vRecipDeriv N u (s + ePt j) *
      Real.sin (Real.pi * n * s / N)) (Set.Icc 0 ((N : ℝ) / n)) :=
    ContinuousOn.mul (hvd_cont.comp (by fun_prop) (hePt_mem j hj.le)) (by fun_prop)
  have hc2 : ContinuousOn (fun s ↦ vRecipDeriv N u (s + ePt (j + 1)) *
      Real.sin (Real.pi * n * s / N)) (Set.Icc 0 ((N : ℝ) / n)) :=
    ContinuousOn.mul (hvd_cont.comp (by fun_prop) (hePt_mem (j + 1) hj)) (by fun_prop)
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hlen hc1 hc2 ?_ ?_
  · intro s hs
    have hsin_nn : 0 ≤ Real.sin (Real.pi * n * s / N) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
        (div_nonneg (mul_nonneg (by positivity) hs.1.le) hN_pos.le)
      calc Real.pi * n * s / N ≤ Real.pi * n * ((N : ℝ) / n) / N := by gcongr; exact hs.2
        _ = Real.pi := by field_simp
    refine mul_le_mul_of_nonneg_right (hsmono.monotoneOn
      (hePt_mem j hj.le s ⟨hs.1.le, hs.2⟩)
      (hePt_mem (j + 1) hj s ⟨hs.1.le, hs.2⟩) ?_) hsin_nn
    dsimp only [ePt]; push_cast
    rw [mul_add, mul_one, add_div]
    linarith [div_pos hN_pos hn_pos']
  · refine ⟨(N : ℝ) / (2 * n), ⟨by positivity, by gcongr; linarith⟩, ?_⟩
    have hsin_pos : Real.sin (Real.pi * n * ((N : ℝ) / (2 * n)) / N) = 1 := by
      rw [show Real.pi * n * ((N : ℝ) / (2 * n)) / N = Real.pi / 2 by field_simp,
        Real.sin_pi_div_two]
    rw [hsin_pos, mul_one, mul_one]
    refine hsmono
      (hePt_mem j hj.le _ ⟨by positivity, by gcongr; linarith⟩)
      (hePt_mem (j + 1) hj _ ⟨by positivity, by gcongr; linarith⟩) ?_
    dsimp only [ePt]; push_cast
    rw [mul_add, mul_one, add_div]
    linarith [div_pos hN_pos hn_pos']

/-- Strict alternating sign property `(-1)^k * a_k > 0` for all `k ∈ ℤ`. -/
theorem sign_aCoeff {N : ℕ} (hN : 0 < N) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) q (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N)))
    (k : ℤ) :
    0 < (-1 : ℝ) ^ k * aCoeff N u k := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hv_cont : ContinuousOn (vRecip N u) (Set.Icc (-(N : ℝ)) N) := fun x hx ↦
    (hasDerivAt_vRecip hN hq hu_ne hu_nn hu_even hu_supp hx).continuousAt.continuousWithinAt
  suffices hnat : ∀ n : ℕ, 0 < (-1 : ℝ) ^ n * aCoeff N u n by
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · exact hnat n
    · rw [zpow_neg, zpow_natCast, aCoeff_neg, ← inv_pow, show (-1 : ℝ)⁻¹ = -1 by norm_num]
      exact hnat n
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [pow_zero, one_mul, CharP.cast_eq_zero]
    rw [(fourierCoeff_vTildeFun_eq_ofReal_and_integral hN u 0 hv_cont).2]
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, mul_one]
    refine mul_pos (inv_pos.mpr hN_pos) (intervalIntegral.integral_pos hN_pos ?_ ?_ ?_)
    · exact hv_cont.mono (Set.Icc_subset_Icc_left (neg_nonpos.mpr hN_pos.le))
    · intro t ht
      have hmem : t ∈ Set.Icc (-(N : ℝ)) N := ⟨by linarith [ht.1], ht.2⟩
      exact (inv_pos.mpr (uHatReal_pos hN hq hu_ne hu_nn hu_even hu_supp hmem)).le
    · refine ⟨0, ⟨le_rfl, hN_pos.le⟩, ?_⟩
      exact inv_pos.mpr (uHatReal_pos hN hq hu_ne hu_nn hu_even hu_supp
        ⟨by linarith, hN_pos.le⟩)
  · have hn_pos' : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hvd_cont : ContinuousOn (vRecipDeriv N u) (Set.Icc (0 : ℝ) N) := fun x hx ↦ by
      have hx' : x ∈ Set.Icc (-(N : ℝ)) N := ⟨by linarith [hx.1], hx.2⟩
      have hc_u := (hasDerivAt_uHatReal N u x).continuousAt
      have hc_d := (hasDerivAt_uHatRealDeriv N u x).continuousAt
      exact (hc_d.neg.div (hc_u.pow 2)
        (pow_ne_zero 2 (uHatReal_pos hN hq hu_ne hu_nn hu_even hu_supp hx').ne')).continuousWithinAt
    have ha_deriv := aCoeff_nat_eq_neg_pi_mul_inv_integral_deriv hN hq hu_ne hu_nn hu_even hu_supp
      hn_pos
    let ePt : ℕ → ℝ := fun j ↦ (N : ℝ) * j / n
    have he0 : ePt 0 = 0 := by simp [ePt]
    have hen : ePt n = N := by simp [ePt, mul_div_cancel_right₀ _ hn_pos'.ne']
    have hsum_split : ∫ t in (0 : ℝ)..(N : ℝ),
          vRecipDeriv N u t * Real.sin (Real.pi * n * t / N) =
        ∑ j ∈ Finset.range n, ∫ t in ePt j..ePt (j + 1),
          vRecipDeriv N u t * Real.sin (Real.pi * n * t / N) := by
      have hint_j : ∀ j < n, IntervalIntegrable
          (fun t ↦ vRecipDeriv N u t * Real.sin (Real.pi * n * t / N)) volume (ePt j)
            (ePt (j + 1)) := fun j hj ↦ by
        have hj_le : ePt j ≤ ePt (j + 1) := by
          dsimp only [ePt]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ j) hN_pos.le) hn_pos'.le
        have hsub : Set.Icc (ePt j) (ePt (j + 1)) ⊆ Set.Icc (0 : ℝ) N :=
          Set.Icc_subset_Icc (by dsimp only [ePt]; positivity)
            (by
              dsimp only [ePt]
              rw [div_le_iff₀ hn_pos']
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hN_pos.le)
        exact (ContinuousOn.mul (hvd_cont.mono hsub) (by fun_prop)).intervalIntegrable_of_Icc hj_le
      have hs := intervalIntegral.sum_integral_adjacent_intervals hint_j
      rw [he0, hen] at hs
      exact hs.symm
    let J : ℕ → ℝ := fun j ↦ ∫ s in (0 : ℝ)..((N : ℝ) / n),
      vRecipDeriv N u (s + ePt j) * Real.sin (Real.pi * n * s / N)
    have hI_eq : ∀ j < n,
        ∫ t in ePt j..ePt (j + 1), vRecipDeriv N u t * Real.sin (Real.pi * n * t / N) =
          (-1 : ℝ) ^ j * J j := by
      intro j _
      have hcomp := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := (N : ℝ) / n)
        (fun t ↦ vRecipDeriv N u t * Real.sin (Real.pi * n * t / N)) (ePt j)
      have h0 : 0 + ePt j = ePt j := zero_add _
      have h1 : (N : ℝ) / n + ePt j = ePt (j + 1) := by
        dsimp only [ePt]; push_cast; ring
      rw [h0, h1] at hcomp
      rw [← hcomp]
      have hsin_shift : ∀ s : ℝ,
          Real.sin (Real.pi * n * (s + ePt j) / N) =
            (-1 : ℝ) ^ j * Real.sin (Real.pi * n * s / N) := fun s ↦ by
        have harg : Real.pi * n * (s + ePt j) / N = Real.pi * n * s / N + j * Real.pi := by
          dsimp only [ePt]; field_simp
        rw [harg, Real.sin_add_nat_mul_pi]
      simp_rw [hsin_shift]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      ring
    have hJ0_pos : 0 < J 0 := by
      simpa only [J, ePt, Nat.cast_zero, mul_zero, zero_div] using
        halfPeriod_vRecipDeriv_zero_pos hN hq hu_ne hu_nn hu_even hu_supp hn_pos hvd_cont
    have hJ_mono : ∀ j, j + 1 < n → J j < J (j + 1) := fun j hj ↦
      halfPeriod_vRecipDeriv_strictMono hN hq hu_ne hu_nn hu_even hu_supp hn_pos hvd_cont hj
    have h_alt := alternating_sum_pos_of_strictMono hn_pos hJ0_pos hJ_mono
    have hsum_eq : ∑ j ∈ Finset.range n,
          ∫ t in ePt j..ePt (j + 1), vRecipDeriv N u t * Real.sin (Real.pi * n * t / N) =
        ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * J j :=
      Finset.sum_congr rfl fun j hj ↦ hI_eq j (Finset.mem_range.mp hj)
    rw [ha_deriv, hsum_split, hsum_eq]
    have hpow_neg : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - 1) * (-1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ]
    have hpow : (-1 : ℝ) ^ n * (-(Real.pi * n)⁻¹) = (Real.pi * n)⁻¹ * (-1 : ℝ) ^ (n - 1) := by
      rw [hpow_neg]; ring
    calc (-1 : ℝ) ^ n * (-(Real.pi * n)⁻¹ * ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * J j)
        = (Real.pi * n)⁻¹ * ((-1 : ℝ) ^ (n - 1) * ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * J j) := by
          rw [← mul_assoc, hpow, mul_assoc]
      _ > 0 := mul_pos (inv_pos.mpr (mul_pos Real.pi_pos hn_pos')) h_alt

/-! ### Coset sums `τ_m`, trigonometric sum `p_u`, and Proposition 4 -/

/-- The aliased coefficient `τ_m = ∑_{j ∈ ℤ} a_{m + 2 j N}`. -/
noncomputable def tauCoeff (N : ℕ) (u : AddCircle (2 * Real.pi) → ℝ) (m : ℤ) : ℝ :=
  ∑' j : ℤ, aCoeff N u (m + 2 * j * N)

/-- Definitional formula for `tauCoeff`. -/
theorem tauCoeff_def (N : ℕ) (u : AddCircle (2 * Real.pi) → ℝ) (m : ℤ) :
    tauCoeff N u m = ∑' j : ℤ, aCoeff N u (m + 2 * j * N) := by
  rfl

/-- Trigonometric sum `p_u(x) = ∑_{m=-N+1}^N τ_m e^{-i π m x / N}`. -/
noncomputable def trigSumPu (N : ℕ) (τ : ℤ → ℝ) (x : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(N : ℤ) + 1) N,
    (τ m : ℂ) * Complex.exp (-Complex.I * Real.pi * m * x / N)

/-- Definitional formula for `trigSumPu`. -/
theorem trigSumPu_def (N : ℕ) (τ : ℤ → ℝ) (x : ℝ) :
    trigSumPu N τ x =
      ∑ m ∈ Finset.Icc (-(N : ℤ) + 1) N,
        (τ m : ℂ) * Complex.exp (-Complex.I * Real.pi * m * x / N) := by
  rfl

private def intModTwoNEquiv (N : ℕ) (hN : 0 < N) :
    (Finset.Icc (-(N : ℤ) + 1) N) × ℤ ≃ ℤ where
  toFun p := p.1.1 + 2 * p.2 * (N : ℤ)
  invFun k :=
    let twoN : ℤ := 2 * (N : ℤ)
    let r : ℤ := (k + (N : ℤ) - 1) % twoN
    let j : ℤ := (k + (N : ℤ) - 1) / twoN
    (⟨r - (N : ℤ) + 1, Finset.mem_Icc.mpr (by
      have h0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
      have hlt : r < twoN := Int.emod_lt_of_pos _ (by omega)
      omega)⟩, j)
  left_inv p := by
    rcases p with ⟨⟨m, hm⟩, j⟩
    have hm' := Finset.mem_Icc.mp hm
    have h2N : (0 : ℤ) < 2 * (N : ℤ) := by omega
    have h_sum : m + 2 * j * (N : ℤ) + (N : ℤ) - 1 =
        (m + (N : ℤ) - 1) + 2 * (N : ℤ) * j := by ring
    have hr0 : 0 ≤ m + (N : ℤ) - 1 := by omega
    have hr1 : m + (N : ℤ) - 1 < 2 * (N : ℤ) := by omega
    ext
    · dsimp only
      rw [h_sum, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr0 hr1]
      ring
    · dsimp only
      rw [h_sum, Int.add_mul_ediv_left _ _ h2N.ne', Int.ediv_eq_zero_of_lt hr0 hr1, zero_add]
  right_inv k := by
    dsimp only
    have hdiv := Int.mul_ediv_add_emod (k + (N : ℤ) - 1) (2 * (N : ℤ))
    linarith

/-- Summability of the coset series defining `tauCoeff N u m`. -/
theorem summable_aCoeff_coset {N : ℕ} (hN : 0 < N) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) q (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N)))
    (m : ℤ) :
    Summable (fun j : ℤ ↦ aCoeff N u (m + 2 * j * N)) := by
  have hfc_sum := summable_fourierCoeff_vTildeFun hN hq hu_ne hu_nn hu_even hu_supp
  have ha_sum : Summable (aCoeff N u) := by
    refine hfc_sum.norm.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) |>.of_abs
    rw [← Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  have hinj : Function.Injective (fun j : ℤ ↦ m + 2 * j * (N : ℤ)) := fun j₁ j₂ h ↦ by
    have hN0 : (N : ℤ) ≠ 0 := by omega
    linarith [mul_right_cancel₀ hN0 (by linarith : 2 * j₁ * (N : ℤ) = 2 * j₂ * (N : ℤ))]
  exact ha_sum.comp_injective hinj

/-- Strict alternating sign `(-1)^m * tauCoeff N u m > 0` for all `m ∈ ℤ`. -/
theorem sign_tauCoeff {N : ℕ} (hN : 0 < N) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) q (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N)))
    (m : ℤ) :
    0 < (-1 : ℝ) ^ m * tauCoeff N u m := by
  have hsum := summable_aCoeff_coset hN hq hu_ne hu_nn hu_even hu_supp m
  have hsum' := hsum.mul_left ((-1 : ℝ) ^ m)
  rw [tauCoeff_def, ← tsum_mul_left]
  refine hsum'.tsum_pos (fun j ↦ ?_) 0 ?_
  · have hpow : (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m + 2 * j * (N : ℤ)) := by
      rw [zpow_add₀ (by norm_num), mul_assoc (2 : ℤ) j (N : ℤ), zpow_mul,
        show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one]
    rw [hpow]
    exact (sign_aCoeff hN hq hu_ne hu_nn hu_even hu_supp (m + 2 * j * N)).le
  · simp only [mul_zero, zero_mul, add_zero]
    exact sign_aCoeff hN hq hu_ne hu_nn hu_even hu_supp m

private lemma tauCoeff_neg (N : ℕ) (u : AddCircle (2 * Real.pi) → ℝ) (m : ℤ) :
    tauCoeff N u (-m) = tauCoeff N u m := by
  rw [tauCoeff_def, tauCoeff_def]
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  simp only [Equiv.neg_apply]
  rw [show -m + 2 * -j * (N : ℤ) = -(m + 2 * j * (N : ℤ)) by ring, aCoeff_neg]

/-- Exact interpolation identity `p_u(n) = 1 / û(n)` for all `n ∈ {-N, ..., N}`. -/
theorem trigSumPu_eval_int {N : ℕ} (hN : 0 < N) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) q (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N)))
    {n : ℤ} (hn : n ∈ Finset.Icc (-(N : ℤ)) N) :
    trigSumPu N (tauCoeff N u) n = (fourierTorus (fun t ↦ (u t : ℂ)) n)⁻¹ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_pos.ne'
  rw [fourierTorus_eq_uHatReal hN hu_even hu_supp n]
  have hn_Icc : (n : ℝ) ∈ Set.Icc (-(N : ℝ)) N := by
    have := Finset.mem_Icc.mp hn
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have h_abs : |Real.pi * n / N| ≤ Real.pi := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hN_pos]
    calc Real.pi * |(n : ℝ)| / N ≤ Real.pi * N / N := by gcongr; exact abs_le.mpr hn_Icc
      _ = Real.pi := mul_div_cancel_right₀ _ hN_pos.ne'
  have hv_eval : vTildeFun N u ((Real.pi * n / N : ℝ) : AddCircle (2 * Real.pi)) =
      ((uHatReal N u n : ℂ))⁻¹ := by
    rw [vTildeFun_coe_of_abs_le N u h_abs,
      show (N : ℝ) / Real.pi * (Real.pi * n / N) = n by field_simp, vRecip, Complex.ofReal_inv]
  have h_hasSum := hasSum_vTildeFun hN hq hu_ne hu_nn hu_even hu_supp
    ((Real.pi * n / N : ℝ) : AddCircle (2 * Real.pi))
  rw [hv_eval] at h_hasSum
  have h_tsum_inv : ((uHatReal N u n : ℂ))⁻¹ =
      ∑' k : ℤ, (aCoeff N u k : ℂ) *
        fourier (T := 2 * Real.pi) k ((Real.pi * n / N : ℝ) : AddCircle (2 * Real.pi)) :=
    h_hasSum.tsum_eq.symm
  have h_summable_prod : Summable (fun p : (Finset.Icc (-(N : ℤ) + 1) N) × ℤ ↦
      (aCoeff N u (p.1.1 + 2 * p.2 * N) : ℂ) *
        fourier (T := 2 * Real.pi) (p.1.1 + 2 * p.2 * N)
          ((Real.pi * n / N : ℝ) : AddCircle (2 * Real.pi))) :=
    (intModTwoNEquiv N hN).summable_iff.mpr h_hasSum.summable
  have h_reidx : (∑' k : ℤ, (aCoeff N u k : ℂ) *
        fourier (T := 2 * Real.pi) k ((Real.pi * n / N : ℝ) : AddCircle (2 * Real.pi))) =
      ∑ m ∈ Finset.Icc (-(N : ℤ) + 1) N,
        (tauCoeff N u m : ℂ) * Complex.exp (Complex.I * Real.pi * m * n / N) := by
    rw [← (intModTwoNEquiv N hN).tsum_eq]
    dsimp only [intModTwoNEquiv, Equiv.coe_fn_mk]
    rw [Summable.tsum_prod h_summable_prod, tsum_fintype,
      ← Finset.sum_coe_sort (Finset.Icc (-(N : ℤ) + 1) N)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h_f_coset : ∀ j : ℤ,
        fourier (T := 2 * Real.pi) (m + 2 * j * N)
            ((Real.pi * n / N : ℝ) : AddCircle (2 * Real.pi)) =
          Complex.exp (Complex.I * Real.pi * m * n / N) := fun j ↦ by
      rw [fourier_coe_apply]
      have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((m.1 : ℂ) + 2 * (j : ℂ) * (N : ℂ)) *
            ((Real.pi : ℂ) * (n : ℂ) / (N : ℂ)) / (2 * (Real.pi : ℂ)) =
          Complex.I * (Real.pi : ℂ) * (m.1 : ℂ) * (n : ℂ) / (N : ℂ) +
            ((j * n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; field_simp
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp_rw [h_f_coset]
    have hsum_coset := summable_aCoeff_coset hN hq hu_ne hu_nn hu_even hu_supp m
    rw [tsum_mul_right, tauCoeff_def, Complex.ofReal_tsum]
  have h_pos_eq : (∑ m ∈ Finset.Icc (-(N : ℤ) + 1) N,
        (tauCoeff N u m : ℂ) * Complex.exp (Complex.I * Real.pi * m * n / N)) =
      trigSumPu N (tauCoeff N u) n := by
    rw [trigSumPu_def]
    have hIcc : Finset.Icc (-(N : ℤ) + 1) N =
        insert (N : ℤ) (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hN_notMem : (N : ℤ) ∉ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hN_notMem, Finset.sum_insert hN_notMem]
    congr 1
    · congr 1
      push_cast
      have harg1 : Complex.I * (Real.pi : ℂ) * (N : ℂ) * (n : ℂ) / (N : ℂ) =
          ((n : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
        field_simp [hN_ne]
      have harg2 : -Complex.I * (Real.pi : ℂ) * (N : ℂ) * (n : ℂ) / (N : ℂ) =
          ((-n : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
        push_cast; field_simp [hN_ne]
      rw [harg1, harg2, Complex.exp_int_mul, Complex.exp_int_mul, Complex.exp_pi_mul_I,
        zpow_neg, ← inv_zpow, show (-1 : ℂ)⁻¹ = -1 by norm_num]
    · refine Finset.sum_bij (fun m _ ↦ -m) ?_ (fun _ _ _ _ h ↦ neg_inj.mp h) ?_ ?_
      · intro m hm
        simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro m hm
        refine ⟨-m, ?_, neg_neg m⟩
        simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro m _
        rw [tauCoeff_neg]
        congr 2
        push_cast; ring
  exact h_pos_eq.symm.trans (h_reidx.symm.trans h_tsum_inv.symm)

/-- For any positive integer `N` and any nonzero continuous, nonnegative, even function
`u ∈ L^q(𝕋)` (`1 ≤ q ≤ ∞`) supported in `[-π/(2N), π/(2N)]`, there exist real coefficients
`τ_m` (`-N + 1 ≤ m ≤ N`) with `(-1)^m τ_m > 0` such that
`p_u(x) = ∑_{m=-N+1}^N τ_m e^{-i π m x / N}` satisfies `p_u(n) = 1 / û(n)` for all
`n ∈ {-N, ..., N}`. -/
theorem proposition_four {N : ℕ} (hN : 0 < N) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) q (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N))) :
    ∃ τ : ℤ → ℝ,
      (∀ m ∈ Finset.Icc (-(N : ℤ) + 1) N, 0 < (-1 : ℝ) ^ m * τ m) ∧
      (∀ n ∈ Finset.Icc (-(N : ℤ)) N,
        trigSumPu N τ n = (fourierTorus (fun t ↦ (u t : ℂ)) n)⁻¹) :=
  ⟨tauCoeff N u,
    fun m _ ↦ sign_tauCoeff hN hq hu_ne hu_nn hu_even hu_supp m,
    fun _ hn ↦ trigSumPu_eval_int hN hq hu_ne hu_nn hu_even hu_supp hn⟩

end Papers.arxiv_2209_12294
