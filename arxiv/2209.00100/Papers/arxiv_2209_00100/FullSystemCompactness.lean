module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Emmanuel Jabin and Benoît Perthame,
   "Collective motion driven by nutrient consumption", arXiv:2209.00100 (staged 2022-08-31),
   https://arxiv.org/abs/2209.00100. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00100.EntropyDissipationExplicit

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatial Gradient and Space-Time $BV$ Translation Bounds for the Nutrient Field

Formalization of the first part of Lemma 5 (`\label{lm:vepscompact}`, `\eqref{BVPhi}`) from Jabin
and Perthame (`arXiv:2209.00100`, Section 3, lines 456--491): the $O(1/\varepsilon)$ spatial
Lipschitz bound on $w_\varepsilon = \ln v_\varepsilon$, the $O(\varepsilon)$ space-time
$L^1_{\mathrm{loc}}$ entropy gap estimate, and the uniform-in-$\varepsilon$ spatial and temporal
$L^1$-translation bounds on the cubic-coercive auxiliary variable $\Phi(x, w_\varepsilon(t, x))$.

## Main declarations

- `IsSmoothHopfColeSol.abs_deriv_x_fullLogV_le`: uniform $O(1/\varepsilon)$ spatial gradient bound
  $|\partial_x w_\varepsilon(t, x)| \le C_T / \varepsilon$.
- `IsClassicalFullSol.integral_time_space_abs_entropyQTilde_sub_le`: $O(\varepsilon)$ space-time
  $L^1((0, T) \times (-R, R))$ bound on $|\widetilde{Q}_\mu(w_\varepsilon^0(x)) -
  \widetilde{Q}_\mu(w_\varepsilon(t, x))|$.
- `IsSmoothHopfColeSol.integral_abs_phiAux_shift_x_le`: uniform-in-$\varepsilon$ spatial
  translation bound on $\Phi(x, w_\varepsilon(t, x))$ (`\eqref{BVPhi}`).
- `IsSmoothHopfColeSol.integral_abs_phiAux_shift_t_le`: uniform-in-$\varepsilon$ time
  translation bound on $\Phi(x, w_\varepsilon(t, x))$.

## Source correspondence

Reference: `NutrientConsume_dim1_29_8.tex` (`arXiv:2209.00100`),
Section 3 (`\label{sec:full}`, lines 456--491).

- `\label{lm:vepscompact}` — `IsSmoothHopfColeSol.abs_deriv_x_fullLogV_le`,
  `IsSmoothHopfColeSol.integral_abs_phiAux_shift_x_le`.
- `\eqref{BVPhi}` — `IsSmoothHopfColeSol.integral_abs_phiAux_shift_x_le`.

## Formalization notes

None.
-/

public section


namespace Papers.arxiv_2209_00100

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Interval NNReal Topology

noncomputable section

private lemma contDiff_two_deriv1 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  have hf' : ContDiff ℝ (1 + 1) f := hf
  exact (contDiff_succ_iff_deriv.mp hf').2.2

private lemma contDiff_two_deriv2_cont {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv (deriv f)) := by
  have h1 : ContDiff ℝ (0 + 1) (deriv f) := contDiff_two_deriv1 hf
  exact contDiff_zero.mp (contDiff_succ_iff_deriv.mp h1).2.2

/-- Smooth polynomial cutoff $\psi_R(x) = ((2R)^2 - x^2)^3 / (27 R^6)$ supported to order $2$
at $\pm 2R$ and satisfying $\psi_R \ge 1$ on $[-R, R]$. -/
private def polyCutoffLimit (R x : ℝ) : ℝ := ((2 * R) ^ 2 - x ^ 2) ^ 3 / (27 * R ^ 6)

private lemma contDiff_polyCutoffLimit (R : ℝ) : ContDiff ℝ 2 (polyCutoffLimit R) := by
  unfold polyCutoffLimit
  exact (((contDiff_const.sub (contDiff_id.pow 2)).pow 3).div_const _)

private lemma deriv_polyCutoffLimit (R x : ℝ) :
    deriv (polyCutoffLimit R) x = (-6 * x * ((2 * R) ^ 2 - x ^ 2) ^ 2) / (27 * R ^ 6) := by
  unfold polyCutoffLimit
  have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
  have h1 : HasDerivAt (fun y : ℝ ↦ (2 * R) ^ 2 - y ^ 2) (-(2 * x)) x := by
    have hd := (hid.mul hid).const_sub ((2 * R) ^ 2)
    refine (hd.congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp only [Pi.mul_apply]; ring)
  have hpow3 : HasDerivAt (fun y : ℝ ↦ ((2 * R) ^ 2 - y ^ 2) ^ 3)
      (-(2 * x) * (((2 * R) ^ 2 - x ^ 2) * ((2 * R) ^ 2 - x ^ 2)) +
        ((2 * R) ^ 2 - x ^ 2) * (-(2 * x) * ((2 * R) ^ 2 - x ^ 2) +
          ((2 * R) ^ 2 - x ^ 2) * -(2 * x))) x :=
    (h1.mul (h1.mul h1)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp only [Pi.mul_apply]; ring)
  have h2 := hpow3.div_const (27 * R ^ 6)
  rw [h2.deriv]
  ring

private lemma deriv2_polyCutoffLimit (R x : ℝ) :
    deriv (deriv (polyCutoffLimit R)) x =
      (6 * ((2 * R) ^ 2 - x ^ 2) * (5 * x ^ 2 - (2 * R) ^ 2)) / (27 * R ^ 6) := by
  have hfn : deriv (polyCutoffLimit R) =
      fun y ↦ (-6 * y * ((2 * R) ^ 2 - y ^ 2) ^ 2) / (27 * R ^ 6) :=
    funext (deriv_polyCutoffLimit R)
  rw [hfn]
  have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
  have h1 : HasDerivAt (fun y : ℝ ↦ -6 * y) (-6) x := by simpa using hid.const_mul (-6 : ℝ)
  have h2 : HasDerivAt (fun y : ℝ ↦ (2 * R) ^ 2 - y ^ 2) (-(2 * x)) x := by
    have hd := (hid.mul hid).const_sub ((2 * R) ^ 2)
    refine (hd.congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp only [Pi.mul_apply]; ring)
  have h3 : HasDerivAt (fun y : ℝ ↦ ((2 * R) ^ 2 - y ^ 2) ^ 2)
      (-(2 * x) * ((2 * R) ^ 2 - x ^ 2) + ((2 * R) ^ 2 - x ^ 2) * -(2 * x)) x :=
    (h2.mul h2).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp only [Pi.mul_apply]; ring)
  have h4 := (h1.fun_mul h3).div_const (27 * R ^ 6)
  rw [h4.deriv]
  ring

private lemma polyCutoffLimit_properties {R : ℝ} (hR : 0 < R) :
    polyCutoffLimit R (-2 * R) = 0 ∧ polyCutoffLimit R (2 * R) = 0 ∧
    deriv (polyCutoffLimit R) (-2 * R) = 0 ∧ deriv (polyCutoffLimit R) (2 * R) = 0 ∧
    (∀ x ∈ Icc (-R) R, 1 ≤ polyCutoffLimit R x) ∧
    (∀ x ∈ Icc (-2 * R) (2 * R),
      0 ≤ polyCutoffLimit R x ∧ polyCutoffLimit R x ≤ 3 ∧
        |deriv (deriv (polyCutoffLimit R)) x| ≤ 15 / R ^ 2) := by
  have hR6 : 0 < 27 * R ^ 6 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [polyCutoffLimit]
  · simp [polyCutoffLimit]
  · rw [deriv_polyCutoffLimit]; ring
  · rw [deriv_polyCutoffLimit]; ring
  · intro x hx
    have hx2 : x ^ 2 ≤ R ^ 2 := by nlinarith [hx.1, hx.2]
    have hbase : 3 * R ^ 2 ≤ (2 * R) ^ 2 - x ^ 2 := by linarith
    have hpow : (3 * R ^ 2) ^ 3 ≤ ((2 * R) ^ 2 - x ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hbase 3
    rw [polyCutoffLimit, one_le_div hR6]
    linarith [show (3 * R ^ 2) ^ 3 = 27 * R ^ 6 by ring]
  · intro x hx
    have hx2_le : x ^ 2 ≤ 4 * R ^ 2 := by nlinarith [hx.1, hx.2]
    have hx2_nn : 0 ≤ x ^ 2 := sq_nonneg x
    have hbase_nn : 0 ≤ (2 * R) ^ 2 - x ^ 2 := by linarith
    have hbase_le : (2 * R) ^ 2 - x ^ 2 ≤ 4 * R ^ 2 := by linarith
    refine ⟨div_nonneg (pow_nonneg hbase_nn 3) hR6.le, ?_, ?_⟩
    · rw [polyCutoffLimit, div_le_iff₀ hR6]
      have hpow : ((2 * R) ^ 2 - x ^ 2) ^ 3 ≤ (4 * R ^ 2) ^ 3 :=
        pow_le_pow_left₀ hbase_nn hbase_le 3
      linarith [show (4 * R ^ 2) ^ 3 = 64 * R ^ 6 by ring, show 0 < R ^ 6 by positivity]
    · rw [deriv2_polyCutoffLimit, abs_div, abs_of_pos hR6, div_le_iff₀ hR6]
      have hmid : |5 * x ^ 2 - (2 * R) ^ 2| ≤ 16 * R ^ 2 := by
        rw [abs_le]; constructor <;> linarith
      have habs : |6 * ((2 * R) ^ 2 - x ^ 2) * (5 * x ^ 2 - (2 * R) ^ 2)| ≤
          6 * (4 * R ^ 2) * (16 * R ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_nonneg hbase_nn]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hbase_le (by norm_num)) hmid
          (abs_nonneg _) (by positivity)
      have hR2 : R ^ 2 ≠ 0 := (sq_pos_of_pos hR).ne'
      have hcalc : (15 / R ^ 2) * (27 * R ^ 6) = 405 * R ^ 4 := by
        field_simp [hR2]; ring
      linarith [show 6 * (4 * R ^ 2) * (16 * R ^ 2) = 384 * R ^ 4 by ring,
        show 0 < R ^ 4 by positivity]

private lemma integral_deriv2_mul_eq_integral_mul_deriv2_limit {F ψ : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hψ : ContDiff ℝ 2 ψ) {a b : ℝ} (hab : a ≤ b)
    (hψa : ψ a = 0) (hψb : ψ b = 0) (hdψa : deriv ψ a = 0) (hdψb : deriv ψ b = 0) :
    (∫ x in a..b, deriv (deriv F) x * ψ x) = ∫ x in a..b, F x * deriv (deriv ψ) x := by
  let G : ℝ → ℝ := fun x ↦ deriv F x * ψ x - F x * deriv ψ x
  have hG_deriv : ∀ x, HasDerivAt G (deriv (deriv F) x * ψ x - F x * deriv (deriv ψ) x) x :=
    fun x ↦ by
      have hdF : HasDerivAt F (deriv F x) x :=
        (hF.differentiable (by norm_num)).differentiableAt.hasDerivAt
      have hd2F : HasDerivAt (deriv F) (deriv (deriv F) x) x :=
        ((contDiff_two_deriv1 hF).differentiable one_ne_zero).differentiableAt.hasDerivAt
      have hdψ : HasDerivAt ψ (deriv ψ x) x :=
        (hψ.differentiable (by norm_num)).differentiableAt.hasDerivAt
      have hd2ψ : HasDerivAt (deriv ψ) (deriv (deriv ψ) x) x :=
        ((contDiff_two_deriv1 hψ).differentiable one_ne_zero).differentiableAt.hasDerivAt
      refine ((hd2F.mul hdψ).sub (hdF.mul hd2ψ)).congr_deriv ?_
      ring
  have hcont : ContinuousOn (fun x ↦ deriv (deriv F) x * ψ x - F x * deriv (deriv ψ) x)
      (Icc a b) :=
    (((contDiff_two_deriv2_cont hF).mul hψ.continuous).sub
      (hF.continuous.mul (contDiff_two_deriv2_cont hψ))).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun x _ ↦ (hG_deriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hG_deriv x)
    (hcont.intervalIntegrable_of_Icc hab)
  have hG0 : G b - G a = 0 := by simp [G, hψa, hψb, hdψa, hdψb]
  rw [hG0] at hftc
  have hint1 : IntervalIntegrable (fun x ↦ deriv (deriv F) x * ψ x) volume a b :=
    ((contDiff_two_deriv2_cont hF).mul hψ.continuous).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun x ↦ F x * deriv (deriv ψ) x) volume a b :=
    (hF.continuous.mul (contDiff_two_deriv2_cont hψ)).intervalIntegrable a b
  rw [intervalIntegral.integral_sub hint1 hint2, sub_eq_zero] at hftc
  exact hftc

/-! ### Uniform $O(1/\varepsilon)$ spatial gradient bound on $w_\varepsilon$ -/

/-- Uniform $O(1/\varepsilon)$ spatial gradient bound on $w_\varepsilon = \ln v_\varepsilon$
(`\label{lm:vepscompact}` first bound): for $0 < \varepsilon \le 1$, $0 \le t \le T$, and
$x \in \mathbb{R}$,
$|\partial_x w_\varepsilon(t, x)| \le \frac{C_0 + L B_T}{\varepsilon}$
where $L = \sqrt{C_0 + C_0^2 + e^{C_0} + \mu}$ and
$B_T = C_0 + \max(C_0, (e^{C_0} + \mu C_0 + 2 C_0 + 1) / \mu)$. -/
theorem IsSmoothHopfColeSol.abs_deriv_x_fullLogV_le {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsSmoothHopfColeSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {T t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    let L : ℝ := Real.sqrt (C₀ + C₀ ^ 2 + Real.exp C₀ + μ)
    let B_T : ℝ := C₀ + max C₀ ((Real.exp C₀ + μ * C₀ + 2 * C₀ + 1) / μ)
    |deriv (fullLogV v t) x| ≤ (C₀ + L * B_T) / ε := by
  intro L B_T
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hdx_φ : ∀ s, 0 ≤ s → ∀ y, |deriv (fullHopfCole ε u s) y| ≤ L :=
    fun s hs y ↦ h.fullHopfCole_abs_deriv_x_le hAssump hs y
  have hint_u := h.1.integral_u_time_le hε1 hAssump hT x
  obtain ⟨hε, hμ, hC₀, _, hv₀_c2, hu₀_bd, _, _, hv₀_pos, _, _, _, _, hw₀_bd⟩ := id hAssump
  have hw_deriv := (h.1.hasDerivAt_fullLogV_x hv₀_pos hv₀_c2 ht.1 x).deriv
  rw [hw_deriv]
  have hw₀_le : |deriv (fun y ↦ Real.log (v₀ y)) x| ≤ C₀ := by
    linarith [hw₀_bd x, abs_nonneg (Real.log (v₀ x))]
  have hpt_u : ∀ s ∈ Icc (0 : ℝ) t, |deriv (u s) x| ≤ (L / ε) * u s x := fun s hs ↦ by
    have hφ_dx := (h.1.hasDerivAt_fullHopfCole_x hε (fun z ↦ (hu₀_bd z).1) hs.1 x).deriv
    have hupos : 0 < u s x := h.1.1.pos_u hε (fun z ↦ (hu₀_bd z).1) s hs.1 x
    have habs_eq : |deriv (fullHopfCole ε u s) x| = ε * |deriv (u s) x| / u s x := by
      rw [hφ_dx, abs_div, abs_mul, abs_of_pos hε, abs_of_pos hupos]
    have h1 : ε * |deriv (u s) x| / u s x ≤ L := habs_eq ▸ hdx_φ s hs.1 x
    have h2 : ε * |deriv (u s) x| ≤ L * u s x := (div_le_iff₀ hupos).mp h1
    calc |deriv (u s) x| = (ε * |deriv (u s) x|) / ε := (mul_div_cancel_left₀ _ hε.ne').symm
      _ ≤ (L * u s x) / ε := div_le_div_of_nonneg_right h2 hε.le
      _ = (L / ε) * u s x := by ring
  have hduc : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (Icc 0 t ×ˢ univ) :=
    h.1.2.2.2.1.mono (prod_mono Icc_subset_Ici_self (subset_univ _))
  have hdu_slice : ContinuousOn (fun s ↦ deriv (u s) x) (Icc 0 t) :=
    hduc.comp (continuous_id.prodMk continuous_const).continuousOn
      (s := Icc 0 t) fun s hs ↦ ⟨hs, mem_univ x⟩
  have hu_slice : ContinuousOn (fun s ↦ u s x) (Icc 0 t) :=
    (h.1.1.continuousOn_u.mono (prod_mono Icc_subset_Ici_self (subset_univ _))).comp
      (continuous_id.prodMk continuous_const).continuousOn
      (s := Icc 0 t) fun s hs ↦ ⟨hs, mem_univ x⟩
  have hint_abs : |∫ s in (0 : ℝ)..t, deriv (u s) x| ≤ ∫ s in (0 : ℝ)..t, |deriv (u s) x| :=
    intervalIntegral.abs_integral_le_integral_abs ht.1
  have hint_mono : (∫ s in (0 : ℝ)..t, |deriv (u s) x|) ≤
      ∫ s in (0 : ℝ)..t, ((L / ε) * u s x) :=
    intervalIntegral.integral_mono_on (μ := volume) ht.1
      (hdu_slice.abs.intervalIntegrable_of_Icc ht.1)
      ((continuousOn_const.mul hu_slice).intervalIntegrable_of_Icc ht.1) hpt_u
  rw [intervalIntegral.integral_const_mul] at hint_mono
  have hint_t_T : (∫ s in (0 : ℝ)..t, u s x) ≤ ∫ s in (0 : ℝ)..T, u s x := by
    have hu_T : ContinuousOn (fun s ↦ u s x) (Icc 0 T) :=
      (h.1.1.continuousOn_u.mono (prod_mono Icc_subset_Ici_self (subset_univ _))).comp
        (continuous_id.prodMk continuous_const).continuousOn
        (s := Icc 0 T) fun s hs ↦ ⟨hs, mem_univ x⟩
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_set ((hu_T.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
        h.1.1.nonneg_u hε (fun z ↦ (hu₀_bd z).1.le) s hs.1.le x)
      (Eventually.of_forall fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩)
  have hL_nn : 0 ≤ L := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B_T := by dsimp only [B_T]; positivity
  have hint_prod : (L / ε) * (∫ s in (0 : ℝ)..t, u s x) ≤ (L / ε) * B_T :=
    mul_le_mul_of_nonneg_left (hint_t_T.trans hint_u) (by positivity)
  have hC₀_eps : C₀ ≤ C₀ / ε := le_div_self hC₀.le hε hε1
  have htri := abs_sub (deriv (fun y ↦ Real.log (v₀ y)) x) (∫ s in (0 : ℝ)..t, deriv (u s) x)
  calc |deriv (fun y ↦ Real.log (v₀ y)) x - ∫ s in (0 : ℝ)..t, deriv (u s) x|
      ≤ |deriv (fun y ↦ Real.log (v₀ y)) x| + |∫ s in (0 : ℝ)..t, deriv (u s) x| := htri
    _ ≤ C₀ / ε + (L / ε) * B_T := by linarith
    _ = (C₀ + L * B_T) / ε := by ring

/-! ### $O(\varepsilon)$ space-time $L^1((0, T) \times (-R, R))$ entropy gap estimate -/

/-- Space-time $O(\varepsilon)$ entropy gap bound (`\eqref{BVPhi}` ingredient): for any
$0 < \varepsilon \le 1$, $T > 0$, and $R > 0$,
$\int_0^T \int_{-R}^R |\widetilde{Q}_\mu(w_\varepsilon^0(x)) -
\widetilde{Q}_\mu(w_\varepsilon(t, x))|\,dx\,dt \le K_{\mathrm{ent}}(T, R)\,\varepsilon$. -/
theorem IsClassicalFullSol.integral_time_space_abs_entropyQTilde_sub_le {ε μ C₀ : ℝ}
    (hε1 : ε ≤ 1) {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsClassicalFullSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀)
    {T R : ℝ} (hT : 0 < T) (hR : 0 < R) :
    let B₀ : ℝ := Real.exp C₀ + μ * C₀ + 2 * C₀
    let M₁ : ℝ := max C₀ ((B₀ + 1) / μ)
    let B_T_unif : ℝ := C₀ + max C₀ ((Real.exp C₀ + μ * C₀ + 2 * C₀ + 1) / μ)
    let CR : ℝ := entropyNegExplicitBound μ C₀ (2 * R)
    (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
      |entropyQTilde μ (Real.log (v₀ x)) - entropyQTilde μ (fullLogV v t x)|) ≤
    (12 * R * B_T_unif + T * (60 * (C₀ + M₁) / R) + 6 * T * CR + 1) * ε := by
  intro B₀ M₁ B_T_unif CR
  have hneg_2R := fun t (ht : 0 ≤ t) ↦ h.integral_entropyQTilde_neg_explicit hε1 hAssump
    (by positivity : 0 < 2 * R) t ht
  obtain ⟨hε, hμ, hC₀, hu₀_c2, hv₀_c2, hu₀_bd, _, _, hv₀_pos, _, _, _, _, hw₀_bd⟩ := id hAssump
  have hM₁_nn : 0 ≤ M₁ := hC₀.le.trans (le_max_left _ _)
  have hB_T_nn : 0 ≤ B_T_unif := by dsimp only [B_T_unif]; positivity
  let K_ent : ℝ := 12 * R * B_T_unif + T * (60 * (C₀ + M₁) / R) + 6 * T * CR + 1
  obtain ⟨hψ_a, hψ_b, hdψ_a, hdψ_b, hψ_ge1, hψ_bd⟩ := polyCutoffLimit_properties hR
  let ψ : ℝ → ℝ := polyCutoffLimit R
  have hψ_cd : ContDiff ℝ 2 ψ := contDiff_polyCutoffLimit R
  let w₀ : ℝ → ℝ := fun x ↦ Real.log (v₀ x)
  have hw₀_c2 : ContDiff ℝ 2 w₀ := ContDiff.log hv₀_c2 fun x ↦ (hv₀_pos x).ne'
  have hw₀_abs : ∀ x, |w₀ x| ≤ C₀ := fun x ↦ by
    linarith [hw₀_bd x, abs_nonneg (deriv (fun y ↦ Real.log (v₀ y)) x)]
  have hw_abs_bd : ∀ t ≥ 0, ∀ x, |fullLogV v t x| ≤ M₁ := fun t ht x ↦ by
    have hlo := (h.fullLogV_lower_bound hε1 hAssump t ht x).1
    have hhi := h.1.fullLogV_le_branchPosOf hε hμ (fun z ↦ (hu₀_bd z).1.le) hv₀_pos ht x
    have h2 : (B₀ + 1) / μ ≤ M₁ := le_max_right _ _
    dsimp only [B₀] at h2
    rw [abs_le]
    exact ⟨by linarith, hhi.1.trans ((abs_le.mp (hw₀_abs x)).2.trans (le_max_left _ _))⟩
  have hslice : ∀ t ∈ Icc (0 : ℝ) T,
      (∫ x in (-R)..R, |entropyQTilde μ (w₀ x) - entropyQTilde μ (fullLogV v t x)|) ≤
      ε * (∫ x in (-2 * R)..(2 * R), u t x * ψ x) +
      ε ^ 2 * (60 * (C₀ + M₁) / R) + 6 * CR * ε := fun t ht ↦ by
    let wt : ℝ → ℝ := fullLogV v t
    have hfkpp : ∀ x, entropyQTilde μ (w₀ x) - entropyQTilde μ (wt x) =
        ε * u t x - ε * u₀ x - ε ^ 2 * deriv (deriv (fun y ↦ w₀ y - wt y)) x := fun x ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · have hwt0 : wt x = w₀ x := by simp [wt, w₀, fullLogV_def, h.1.v_zero x]
        have hu0 : u 0 x = u₀ x := h.1.u_zero x
        have hd2_0 : deriv (deriv (fun y ↦ w₀ y - wt y)) x = 0 := by
          have hzero_fn : (fun y ↦ w₀ y - wt y) = fun _ ↦ (0 : ℝ) := by
            ext y; simp [wt, w₀, fullLogV_def, h.1.v_zero y]
          rw [hzero_fn]; simp
        rw [hwt0, hu0, hd2_0]; ring
      · have hpde := h.fullLogV_fisherKPP_pde hε.ne' hv₀_pos hv₀_c2 ht_pos x
        have hdt : deriv (fun s ↦ fullLogV v s x) t = -u t x :=
          (h.1.hasDerivAt_fullLogV_t hv₀_pos ht_pos x).deriv
        rw [hdt] at hpde
        have hd2_sub : deriv (deriv (fun y ↦ Real.log (v₀ y) - fullLogV v t y)) x =
            deriv (deriv (fun y ↦ Real.log (v₀ y))) x - deriv (deriv (fullLogV v t)) x := by
          have hw₀_c2' : ContDiff ℝ 2 (fun y ↦ Real.log (v₀ y)) :=
            hv₀_c2.log fun y ↦ (hv₀_pos y).ne'
          have hwt_c2' : ContDiff ℝ 2 (fullLogV v t) :=
            h.contDiff_fullLogV_x hv₀_pos hv₀_c2 ht.1
          have hd1_eq : deriv (fun y ↦ Real.log (v₀ y) - fullLogV v t y) =
              fun y ↦ deriv (fun z ↦ Real.log (v₀ z)) y - deriv (fullLogV v t) y := by
            ext y
            exact deriv_sub
              ((hw₀_c2'.differentiable (by norm_num)).differentiableAt)
              ((hwt_c2'.differentiable (by norm_num)).differentiableAt)
          rw [hd1_eq]
          exact deriv_sub
            (((contDiff_succ_iff_deriv.mp hw₀_c2').2.2.differentiable one_ne_zero).differentiableAt)
            (((contDiff_succ_iff_deriv.mp hwt_c2').2.2.differentiable one_ne_zero).differentiableAt)
        rw [hd2_sub]
        simp only [w₀, wt] at hpde ⊢
        linear_combination hpde
    have hw_sub_cd : ContDiff ℝ 2 (fun y ↦ w₀ y - wt y) :=
      hw₀_c2.sub (h.contDiff_fullLogV_x hv₀_pos hv₀_c2 ht.1)
    have hibp := integral_deriv2_mul_eq_integral_mul_deriv2_limit hw_sub_cd hψ_cd
      (by linarith : -2 * R ≤ 2 * R) hψ_a hψ_b hdψ_a hdψ_b
    have hint_id :
        (∫ x in (-2 * R)..(2 * R), (entropyQTilde μ (w₀ x) - entropyQTilde μ (wt x)) * ψ x) =
        ε * (∫ x in (-2 * R)..(2 * R), u t x * ψ x) -
        ε * (∫ x in (-2 * R)..(2 * R), u₀ x * ψ x) -
        ε ^ 2 * (∫ x in (-2 * R)..(2 * R), (w₀ x - wt x) * deriv (deriv ψ) x) := by
      have hcongr : (∫ x in (-2 * R)..(2 * R),
          (entropyQTilde μ (w₀ x) - entropyQTilde μ (wt x)) * ψ x) =
          ∫ x in (-2 * R)..(2 * R), (ε * (u t x * ψ x) - ε * (u₀ x * ψ x) -
            ε ^ 2 * (deriv (deriv (fun y ↦ w₀ y - wt y)) x * ψ x)) :=
        intervalIntegral.integral_congr fun x _ ↦ by rw [hfkpp x]; ring
      rw [hcongr]
      have hc1 : IntervalIntegrable (fun x ↦ ε * (u t x * ψ x)) volume (-2 * R) (2 * R) :=
        (continuous_const.mul
          ((h.2.1 t ht.1).continuous.mul hψ_cd.continuous)).intervalIntegrable _ _
      have hc2 : IntervalIntegrable (fun x ↦ ε * (u₀ x * ψ x)) volume (-2 * R) (2 * R) :=
        (continuous_const.mul (hu₀_c2.continuous.mul hψ_cd.continuous)).intervalIntegrable _ _
      have hc3 : IntervalIntegrable (fun x ↦ ε ^ 2 * (deriv (deriv (fun y ↦ w₀ y - wt y)) x * ψ x))
          volume (-2 * R) (2 * R) :=
        (continuous_const.mul
          ((contDiff_two_deriv2_cont hw_sub_cd).mul hψ_cd.continuous)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (hc1.sub hc2) hc3,
        intervalIntegral.integral_sub hc1 hc2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hibp]
    have hterm2 : 0 ≤ ε * (∫ x in (-2 * R)..(2 * R), u₀ x * ψ x) :=
      mul_nonneg hε.le (intervalIntegral.integral_nonneg (by linarith) fun x hx ↦
        mul_nonneg (hu₀_bd x).1.le (hψ_bd x hx).1)
    have hterm3 : -(ε ^ 2 * (∫ x in (-2 * R)..(2 * R), (w₀ x - wt x) * deriv (deriv ψ) x)) ≤
        ε ^ 2 * (60 * (C₀ + M₁) / R) := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -2 * R ≤ 2 * R)
        (((hw_sub_cd.continuous.mul (contDiff_two_deriv2_cont hψ_cd)).neg).intervalIntegrable _ _)
        intervalIntegrable_const
        fun x hx ↦ by
          dsimp only [Pi.neg_apply, Pi.mul_apply]
          have habs_w : |w₀ x - wt x| ≤ C₀ + M₁ := by
            have h1 := abs_sub (w₀ x) (wt x)
            linarith [hw₀_abs x, hw_abs_bd t ht.1 x]
          have hcalc : -((w₀ x - wt x) * deriv (deriv ψ) x) ≤
              |w₀ x - wt x| * |deriv (deriv ψ) x| := by
            rw [← abs_mul]; exact neg_le_abs _
          calc -((w₀ x - wt x) * deriv (deriv ψ) x)
              ≤ |w₀ x - wt x| * |deriv (deriv ψ) x| := hcalc
            _ ≤ (C₀ + M₁) * (15 / R ^ 2) :=
                mul_le_mul habs_w (hψ_bd x hx).2.2 (abs_nonneg _) (by positivity)
      dsimp only [Pi.neg_apply, Pi.mul_apply] at hm
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_const, smul_eq_mul] at hm
      have hR2 : R ^ 2 ≠ 0 := (sq_pos_of_pos hR).ne'
      have hsimp : (2 * R - -2 * R) * ((C₀ + M₁) * (15 / R ^ 2)) = 60 * (C₀ + M₁) / R := by
        field_simp [hR.ne', hR2]; ring
      rw [hsimp] at hm
      have hmul := mul_le_mul_of_nonneg_left hm (sq_nonneg ε)
      linarith
    have hpt_bound : ∀ x,
        |entropyQTilde μ (w₀ x) - entropyQTilde μ (wt x)| ≤
          (entropyQTilde μ (w₀ x) - entropyQTilde μ (wt x)) +
          2 * (|entropyQTilde μ (wt x) - entropyQTilde μ (w₀ x)| *
            Set.indicator (Iic (branchNegOf μ (w₀ x))) (fun _ ↦ (1 : ℝ)) (wt x)) := fun x ↦ by
      by_cases hle : wt x ≤ branchNegOf μ (w₀ x)
      · rw [Set.indicator_of_mem hle, mul_one, abs_sub_comm (entropyQTilde μ (wt x))]
        linarith [neg_abs_le (entropyQTilde μ (w₀ x) - entropyQTilde μ (wt x))]
      · rw [Set.indicator_of_notMem hle, mul_zero, mul_zero, add_zero]
        have hhi := h.1.fullLogV_le_branchPosOf hε hμ (fun z ↦ (hu₀_bd z).1.le) hv₀_pos ht.1 x
        have hmem : wt x ∈ Icc (branchNegOf μ (w₀ x)) (branchPosOf μ (w₀ x)) :=
          ⟨(not_le.mp hle).le, hhi.1.trans hhi.2⟩
        have hqle : entropyQTilde μ (wt x) ≤ entropyQTilde μ (w₀ x) :=
          (entropyQTilde_le_iff_mem_Icc_branch hμ).mpr hmem
        rw [abs_of_nonneg (sub_nonneg.mpr hqle)]
    let g_neg : ℝ → ℝ := fun x ↦
      |entropyQTilde μ (wt x) - entropyQTilde μ (w₀ x)| *
        Set.indicator (Iic (branchNegOf μ (w₀ x))) (fun _ ↦ (1 : ℝ)) (wt x)
    have hQ_cont : Continuous (fun x ↦ |entropyQTilde μ (w₀ x) - entropyQTilde μ (wt x)|) :=
      (((continuous_entropyQTilde μ).comp hw₀_c2.continuous).sub
        ((continuous_entropyQTilde μ).comp
          (h.contDiff_fullLogV_x hv₀_pos hv₀_c2 ht.1).continuous)).abs
    have hg_meas : AEStronglyMeasurable g_neg (volume.restrict (uIoc (-2 * R) (2 * R))) := by
      have hm_set : MeasurableSet {x : ℝ | wt x ≤ branchNegOf μ (w₀ x)} :=
        isClosed_le (h.contDiff_fullLogV_x hv₀_pos hv₀_c2 ht.1).continuous
          ((continuous_branchNegOf μ).comp hw₀_c2.continuous) |>.measurableSet
      have heq : g_neg = Set.indicator {x : ℝ | wt x ≤ branchNegOf μ (w₀ x)}
          (fun x ↦ |entropyQTilde μ (wt x) - entropyQTilde μ (w₀ x)|) := by
        ext x; by_cases hx : wt x ≤ branchNegOf μ (w₀ x) <;> simp [g_neg, hx]
      rw [heq]
      exact (hQ_cont.aestronglyMeasurable.indicator hm_set |>.congr (ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ {x : ℝ | wt x ≤ branchNegOf μ (w₀ x)} <;>
          simp [hx, abs_sub_comm])).mono_measure le_rfl
    have hg_bd : ∀ x ∈ uIoc (-2 * R) (2 * R), ‖g_neg x‖ ≤
        Real.exp M₁ + μ * M₁ + Real.exp C₀ + μ * C₀ := fun x _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
      have h1 : g_neg x ≤ |entropyQTilde μ (wt x) - entropyQTilde μ (w₀ x)| := by
        dsimp only [g_neg]
        by_cases hx : wt x ≤ branchNegOf μ (w₀ x) <;> simp [hx]
      have hwt_abs : |entropyQTilde μ (wt x)| ≤ Real.exp M₁ + μ * M₁ := by
        rw [entropyQTilde_def]
        calc |Real.exp (wt x) - μ * wt x|
            ≤ |Real.exp (wt x)| + |μ * wt x| := abs_sub _ _
          _ ≤ Real.exp M₁ + μ * M₁ := by
              rw [abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hμ]
              exact add_le_add (Real.exp_le_exp.mpr (abs_le.mp (hw_abs_bd t ht.1 x)).2)
                (mul_le_mul_of_nonneg_left (hw_abs_bd t ht.1 x) hμ.le)
      have hw₀_a : |entropyQTilde μ (w₀ x)| ≤ Real.exp C₀ + μ * C₀ := by
        rw [entropyQTilde_def]
        calc |Real.exp (w₀ x) - μ * w₀ x|
            ≤ |Real.exp (w₀ x)| + |μ * w₀ x| := abs_sub _ _
          _ ≤ Real.exp C₀ + μ * C₀ := by
              rw [abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hμ]
              exact add_le_add (Real.exp_le_exp.mpr (abs_le.mp (hw₀_abs x)).2)
                (mul_le_mul_of_nonneg_left (hw₀_abs x) hμ.le)
      linarith [abs_sub (entropyQTilde μ (wt x)) (entropyQTilde μ (w₀ x))]
    have hg_int : IntervalIntegrable g_neg volume (-2 * R) (2 * R) :=
      IntervalIntegrable.mono_fun' intervalIntegrable_const hg_meas
        (ae_restrict_of_forall_mem measurableSet_uIoc hg_bd)
    have hneg_weighted : (∫ x in (-2 * R)..(2 * R), g_neg x * ψ x) ≤ 3 * CR * ε := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -2 * R ≤ 2 * R)
        (hg_int.mul_continuousOn hψ_cd.continuous.continuousOn) (hg_int.const_mul 3)
        fun x hx ↦ by
          have hgnn : 0 ≤ g_neg x := mul_nonneg (abs_nonneg _)
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          nlinarith [(hψ_bd x hx).2.1]
      rw [intervalIntegral.integral_const_mul] at hm
      have hneg := hneg_2R t ht.1
      have hneg3 : 3 * (∫ x in -(2 * R)..2 * R, g_neg x) ≤ 3 * (CR * ε) :=
        mul_le_mul_of_nonneg_left hneg (by norm_num)
      have hlim_eq : -(2 * R) = -2 * R := by ring
      rw [hlim_eq] at hneg3
      linarith
    have hstep_R : (∫ x in (-R)..R, |entropyQTilde μ (w₀ x) - entropyQTilde μ (wt x)|) ≤
        ∫ x in (-2 * R)..(2 * R), |entropyQTilde μ (w₀ x) - entropyQTilde μ (wt x)| * ψ x := by
      have h1 := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -R ≤ R)
        (hQ_cont.intervalIntegrable (-R) R)
        ((hQ_cont.mul hψ_cd.continuous).intervalIntegrable (-R) R)
        fun x hx ↦ by
          dsimp only [Pi.mul_apply]
          have hnn : 0 ≤ |entropyQTilde μ (w₀ x) - entropyQTilde μ (wt x)| := abs_nonneg _
          nlinarith [hψ_ge1 x hx]
      have h2 : (∫ x in (-R)..R, |entropyQTilde μ (w₀ x) - entropyQTilde μ (wt x)| * ψ x) ≤
          ∫ x in (-2 * R)..(2 * R), |entropyQTilde μ (w₀ x) - entropyQTilde μ (wt x)| * ψ x := by
        rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R),
          intervalIntegral.integral_of_le (by linarith : -2 * R ≤ 2 * R)]
        exact setIntegral_mono_set
          ((hQ_cont.mul hψ_cd.continuous).integrableOn_Ioc (μ := volume))
          (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
            mul_nonneg (abs_nonneg _) (hψ_bd x ⟨hx.1.le, hx.2⟩).1)
          (Eventually.of_forall fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      exact h1.trans h2
    have hstep_2R :
        (∫ x in (-2 * R)..(2 * R), |entropyQTilde μ (w₀ x) - entropyQTilde μ (wt x)| * ψ x) ≤
        (∫ x in (-2 * R)..(2 * R), (entropyQTilde μ (w₀ x) - entropyQTilde μ (wt x)) * ψ x) +
        2 * (∫ x in (-2 * R)..(2 * R), g_neg x * ψ x) := by
      have hdiff_cont :
          Continuous (fun x ↦ (entropyQTilde μ (w₀ x) - entropyQTilde μ (wt x)) * ψ x) :=
        (((continuous_entropyQTilde μ).comp hw₀_c2.continuous).sub
          ((continuous_entropyQTilde μ).comp
            (h.contDiff_fullLogV_x hv₀_pos hv₀_c2 ht.1).continuous)).mul hψ_cd.continuous
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -2 * R ≤ 2 * R)
        ((hQ_cont.mul hψ_cd.continuous).intervalIntegrable _ _)
        ((hdiff_cont.intervalIntegrable _ _).add
          ((hg_int.mul_continuousOn hψ_cd.continuous.continuousOn).const_mul 2))
        fun x hx ↦ by
          dsimp only [Pi.add_apply, Pi.mul_apply]
          have hp := hpt_bound x
          nlinarith [(hψ_bd x hx).1]
      rw [intervalIntegral.integral_add (hdiff_cont.intervalIntegrable _ _)
        ((hg_int.mul_continuousOn hψ_cd.continuous.continuousOn).const_mul 2),
        intervalIntegral.integral_const_mul] at hm
      exact hm
    dsimp only [w₀, wt] at hstep_R hstep_2R hint_id hterm2 hterm3 hneg_weighted
    linarith
  have hQ_joint_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ |entropyQTilde μ (w₀ p.2) - entropyQTilde μ (fullLogV v p.1 p.2)|)
      (Ici 0 ×ˢ univ) := by
    have hv_pos_joint : ∀ p ∈ Ici (0 : ℝ) ×ˢ (univ : Set ℝ), 0 < v p.1 p.2 :=
      fun p hp ↦ h.1.v_pos hv₀_pos p.1 hp.1 p.2
    have hw_joint : ContinuousOn (fun p : ℝ × ℝ ↦ fullLogV v p.1 p.2) (Ici 0 ×ˢ univ) :=
      (h.1.continuousOn_v.log fun p hp ↦ (hv_pos_joint p hp).ne')
    exact (((continuous_entropyQTilde μ).comp_continuousOn
      (hw₀_c2.continuous.comp continuous_snd).continuousOn).sub
      ((continuous_entropyQTilde μ).comp_continuousOn hw_joint)).abs
  have hlhs_cont : ContinuousOn
      (fun t ↦ ∫ x in (-R)..R, |entropyQTilde μ (w₀ x) - entropyQTilde μ (fullLogV v t x)|)
      (Icc 0 T) := by
    intro t ht
    obtain ⟨M_q, hM_q⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc 0 T ×ˢ Icc (-R) R)).exists_bound_of_continuousOn
      (hQ_joint_cont.mono (prod_mono Icc_subset_Ici_self (subset_univ _)))
    have hdom := intervalIntegral.continuousAt_of_dominated_interval (μ := volume) (x₀ := t)
      (F := fun s x ↦ |entropyQTilde μ (w₀ x) - entropyQTilde μ (fullLogV v (max (min s T) 0) x)|)
      (Eventually.of_forall fun s ↦ by
        rw [Set.uIoc_of_le (by linarith : -R ≤ R)]
        have hs0 : 0 ≤ max (min s T) 0 := le_max_right _ _
        exact ((((continuous_entropyQTilde μ).comp hw₀_c2.continuous).sub
          ((continuous_entropyQTilde μ).comp
            (h.contDiff_fullLogV_x hv₀_pos hv₀_c2 hs0).continuous)).abs).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ ae_of_all _ fun x hx ↦ by
        rw [Set.uIoc_of_le (by linarith : -R ≤ R)] at hx
        have hs_mem : max (min s T) 0 ∈ Icc 0 T :=
          ⟨le_max_right _ _, max_le (min_le_right _ _) hT.le⟩
        rw [Real.norm_eq_abs]
        exact hM_q (max (min s T) 0, x) ⟨hs_mem, ⟨hx.1.le, hx.2⟩⟩)
      intervalIntegrable_const
      (ae_of_all _ fun x hx ↦ by
        rw [Set.uIoc_of_le (by linarith : -R ≤ R)] at hx
        have hclamp_cont : Continuous (fun s : ℝ ↦ (max (min s T) 0, x)) :=
          ((continuous_id.min continuous_const).max continuous_const).prodMk continuous_const
        have hcomp : Continuous
            (fun s : ℝ ↦
              |entropyQTilde μ (w₀ x) - entropyQTilde μ (fullLogV v (max (min s T) 0) x)|) :=
          (hQ_joint_cont.mono (prod_mono Icc_subset_Ici_self (subset_univ _))).comp_continuous
            hclamp_cont fun s ↦
              show (max (min s T) 0, x) ∈ Icc 0 T ×ˢ Icc (-R) R from
                ⟨⟨le_max_right _ _, max_le (min_le_right _ _) hT.le⟩, ⟨hx.1.le, hx.2⟩⟩
        exact hcomp.continuousAt)
    have hcongr_eq : EqOn
        (fun s ↦ ∫ x in (-R)..R, |entropyQTilde μ (w₀ x) - entropyQTilde μ (fullLogV v s x)|)
        (fun s ↦ ∫ x in (-R)..R,
          |entropyQTilde μ (w₀ x) - entropyQTilde μ (fullLogV v (max (min s T) 0) x)|)
        (Icc 0 T) := fun s hs ↦ by
      have hclamp : max (min s T) 0 = s := by
        rw [min_eq_left hs.2, max_eq_left hs.1]
      simp only [hclamp]
    exact (hdom.continuousWithinAt).congr hcongr_eq (hcongr_eq ht)
  have huψ_joint :
      ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2 * ψ p.2) (Icc 0 T ×ˢ Icc (-2 * R) (2 * R)) :=
    (h.1.continuousOn_u.mono (prod_mono Icc_subset_Ici_self (subset_univ _))).mul
      (hψ_cd.continuous.comp continuous_snd).continuousOn
  have huψ_t_cont : ContinuousOn (fun t ↦ ∫ x in (-2 * R)..(2 * R), u t x * ψ x) (Icc 0 T) := by
    intro t ht
    obtain ⟨M_u, hM_u⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc 0 T ×ˢ Icc (-2 * R) (2 * R))).exists_bound_of_continuousOn huψ_joint
    have hdom := intervalIntegral.continuousAt_of_dominated_interval (μ := volume) (x₀ := t)
      (F := fun s x ↦ u (max (min s T) 0) x * ψ x)
      (Eventually.of_forall fun s ↦ by
        rw [Set.uIoc_of_le (by linarith : -2 * R ≤ 2 * R)]
        have hs0 : 0 ≤ max (min s T) 0 := le_max_right _ _
        exact ((h.2.1 _ hs0).continuous.mul hψ_cd.continuous).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ ae_of_all _ fun x hx ↦ by
        rw [Set.uIoc_of_le (by linarith : -2 * R ≤ 2 * R)] at hx
        have hs_mem : max (min s T) 0 ∈ Icc 0 T :=
          ⟨le_max_right _ _, max_le (min_le_right _ _) hT.le⟩
        rw [Real.norm_eq_abs]
        exact hM_u (max (min s T) 0, x) ⟨hs_mem, ⟨hx.1.le, hx.2⟩⟩)
      intervalIntegrable_const
      (ae_of_all _ fun x hx ↦ by
        rw [Set.uIoc_of_le (by linarith : -2 * R ≤ 2 * R)] at hx
        have hclamp_cont : Continuous (fun s : ℝ ↦ (max (min s T) 0, x)) :=
          ((continuous_id.min continuous_const).max continuous_const).prodMk continuous_const
        have hcomp : Continuous (fun s : ℝ ↦ u (max (min s T) 0) x * ψ x) :=
          huψ_joint.comp_continuous hclamp_cont fun s ↦
            show (max (min s T) 0, x) ∈ Icc 0 T ×ˢ Icc (-2 * R) (2 * R) from
              ⟨⟨le_max_right _ _, max_le (min_le_right _ _) hT.le⟩, ⟨hx.1.le, hx.2⟩⟩
        exact hcomp.continuousAt)
    have hcongr_eq : EqOn
        (fun s ↦ ∫ x in (-2 * R)..(2 * R), u s x * ψ x)
        (fun s ↦ ∫ x in (-2 * R)..(2 * R), u (max (min s T) 0) x * ψ x)
        (Icc 0 T) := fun s hs ↦ by
      have hclamp : max (min s T) 0 = s := by
        rw [min_eq_left hs.2, max_eq_left hs.1]
      simp only [hclamp]
    exact (hdom.continuousWithinAt).congr hcongr_eq (hcongr_eq ht)
  have h_rhs_cont : ContinuousOn
      (fun t ↦ ε * (∫ x in (-2 * R)..(2 * R), u t x * ψ x) +
        (ε ^ 2 * (60 * (C₀ + M₁) / R) + 6 * CR * ε)) (Icc 0 T) :=
    (continuousOn_const.mul huψ_t_cont).add continuousOn_const
  have hint_mono := intervalIntegral.integral_mono_on (μ := volume) hT.le
    (hlhs_cont.intervalIntegrable_of_Icc hT.le)
    (h_rhs_cont.intervalIntegrable_of_Icc hT.le)
    fun t ht ↦ show (∫ x in (-R)..R, |entropyQTilde μ (w₀ x) - entropyQTilde μ (fullLogV v t x)|) ≤
      ε * (∫ x in (-2 * R)..(2 * R), u t x * ψ x) +
      (ε ^ 2 * (60 * (C₀ + M₁) / R) + 6 * CR * ε) by linarith [hslice t ht]
  have h_rhs_eq : (∫ t in (0 : ℝ)..T,
      ε * (∫ x in (-2 * R)..(2 * R), u t x * ψ x) +
      (ε ^ 2 * (60 * (C₀ + M₁) / R) + 6 * CR * ε)) =
      ε * (∫ t in (0 : ℝ)..T, ∫ x in (-2 * R)..(2 * R), u t x * ψ x) +
      (ε ^ 2 * (60 * (C₀ + M₁) / R) + 6 * CR * ε) * T := by
    have hadd := intervalIntegral.integral_add
      (((continuousOn_const (c := ε)).mul huψ_t_cont).intervalIntegrable_of_Icc (μ := volume) hT.le)
      (intervalIntegrable_const (c := ε ^ 2 * (60 * (C₀ + M₁) / R) + 6 * CR * ε))
    dsimp only [Pi.mul_apply] at hadd
    rw [hadd, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  rw [h_rhs_eq] at hint_mono
  have hfubini : (∫ t in (0 : ℝ)..T, ∫ x in (-2 * R)..(2 * R), u t x * ψ x) =
      ∫ x in (-2 * R)..(2 * R), (∫ t in (0 : ℝ)..T, u t x) * ψ x := by
    have h_int_prod : Integrable
        (Function.uncurry fun t x ↦ u t x * ψ x)
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-2 * R) (2 * R)))) := by
      have hprod_eq :
          (volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-2 * R) (2 * R))) =
          volume.restrict (Ioc 0 T ×ˢ Ioc (-2 * R) (2 * R)) := by
        rw [Measure.volume_eq_prod, Measure.prod_restrict]
      rw [hprod_eq]
      exact (huψ_joint.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [intervalIntegral.integral_of_le hT.le]
    simp_rw [intervalIntegral.integral_of_le (by linarith : -2 * R ≤ 2 * R)]
    rw [MeasureTheory.integral_integral_swap h_int_prod]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    rw [← intervalIntegral.integral_of_le hT.le]
    exact intervalIntegral.integral_mul_const (r := ψ x) (f := fun t ↦ u t x)
  have hu_t_cont : ContinuousOn (fun x ↦ ∫ t in (0 : ℝ)..T, u t x) (Icc (-2 * R) (2 * R)) := by
    intro x hx
    obtain ⟨M_u, hM_u⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc 0 T ×ˢ Icc (-2 * R) (2 * R))).exists_bound_of_continuousOn
      (h.1.continuousOn_u.mono (prod_mono Icc_subset_Ici_self (subset_univ _)))
    have hdom : ContinuousAt (fun y ↦ ∫ t in (0 : ℝ)..T, u t (max (min y (2 * R)) (-2 * R))) x :=
      intervalIntegral.continuousAt_of_dominated_interval (μ := volume)
        (F := fun y t ↦ u t (max (min y (2 * R)) (-2 * R)))
        (Eventually.of_forall fun y ↦ by
          rw [Set.uIoc_of_le hT.le]
          exact ((h.1.continuousOn_u.mono (prod_mono Icc_subset_Ici_self (subset_univ _))).comp
            (continuous_id.prodMk continuous_const).continuousOn
            (s := Icc 0 T) fun t ht ↦ ⟨ht, mem_univ _⟩).aestronglyMeasurable
            measurableSet_Icc |>.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
        (Eventually.of_forall fun y ↦ ae_of_all _ fun t ht ↦ by
          rw [Set.uIoc_of_le hT.le] at ht
          have hy_mem : max (min y (2 * R)) (-2 * R) ∈ Icc (-2 * R) (2 * R) :=
            ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩
          rw [Real.norm_eq_abs]
          exact hM_u (t, max (min y (2 * R)) (-2 * R)) ⟨⟨ht.1.le, ht.2⟩, hy_mem⟩)
        intervalIntegrable_const
        (ae_of_all _ fun t ht ↦ by
          rw [Set.uIoc_of_le hT.le] at ht
          have hclamp_cont : Continuous (fun y : ℝ ↦ (t, max (min y (2 * R)) (-2 * R))) :=
            continuous_const.prodMk ((continuous_id.min continuous_const).max continuous_const)
          have hcomp : Continuous (fun y : ℝ ↦ u t (max (min y (2 * R)) (-2 * R))) :=
            (h.1.continuousOn_u.mono
              (prod_mono Icc_subset_Ici_self (subset_univ _))).comp_continuous
              hclamp_cont fun y ↦
                show (t, max (min y (2 * R)) (-2 * R)) ∈ Icc 0 T ×ˢ Icc (-2 * R) (2 * R) from
                  ⟨⟨ht.1.le, ht.2⟩, ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩⟩
          exact hcomp.continuousAt)
    have hcongr_eq : EqOn
        (fun y ↦ ∫ t in (0 : ℝ)..T, u t y)
        (fun y ↦ ∫ t in (0 : ℝ)..T, u t (max (min y (2 * R)) (-2 * R)))
        (Icc (-2 * R) (2 * R)) := fun y hy ↦ by
      have hclamp : max (min y (2 * R)) (-2 * R) = y := by
        rw [min_eq_left hy.2, max_eq_left hy.1]
      simp only [hclamp]
    exact (hdom.continuousWithinAt).congr hcongr_eq (hcongr_eq hx)
  have hspace_u_le : (∫ x in (-2 * R)..(2 * R), (∫ t in (0 : ℝ)..T, u t x) * ψ x) ≤
      12 * R * B_T_unif := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -2 * R ≤ 2 * R)
      ((hu_t_cont.mul hψ_cd.continuous.continuousOn).intervalIntegrable_of_Icc (by linarith))
      (intervalIntegrable_const (c := B_T_unif * 3))
      fun x hx ↦ by
        simp only [Pi.mul_apply]
        have hunn : 0 ≤ ∫ t in (0 : ℝ)..T, u t x :=
          intervalIntegral.integral_nonneg hT.le fun t ht ↦
            h.1.nonneg_u hε (fun z ↦ (hu₀_bd z).1.le) t ht.1 x
        have hut_le := h.integral_u_time_le hε1 hAssump hT.le x
        have hB_eq : C₀ + max C₀ ((Real.exp C₀ + μ * C₀ + 2 * C₀ + 1) / μ) = B_T_unif := rfl
        rw [hB_eq] at hut_le
        nlinarith [(hψ_bd x hx).2.1]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    dsimp only [Pi.mul_apply] at hm
    nlinarith
  have heps2_le : ε ^ 2 ≤ ε := by nlinarith
  have h1 : ε * (∫ t in (0 : ℝ)..T, ∫ x in (-2 * R)..(2 * R), u t x * ψ x) ≤
      12 * R * B_T_unif * ε := by
    rw [hfubini]
    nlinarith
  have h2 : T * (ε ^ 2 * (60 * (C₀ + M₁) / R) + 6 * CR * ε) ≤
      (T * (60 * (C₀ + M₁) / R) + 6 * T * CR) * ε := by
    have hcoeff_nn : 0 ≤ 60 * (C₀ + M₁) / R := by positivity
    have hprod : T * (ε ^ 2 * (60 * (C₀ + M₁) / R) + 6 * CR * ε) ≤
        T * (ε * (60 * (C₀ + M₁) / R) + 6 * CR * ε) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hT.le
    linarith
  change (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
      |entropyQTilde μ (Real.log (v₀ x)) - entropyQTilde μ (fullLogV v t x)|) ≤
    (12 * R * B_T_unif + T * (60 * (C₀ + M₁) / R) + 6 * T * CR + 1) * ε
  nlinarith

/-! ### Uniform spatial and temporal $L^1$-shift bounds on $\Phi(x, w_\varepsilon(t, x))$
(`\eqref{BVPhi}`) -/

private lemma abs_phiAux_sub_second_le {μ M₀ M_w : ℝ} (hμ : 0 < μ)
    {w₀ w₁ w₂ : ℝ} (hw₀ : |w₀| ≤ M₀) (hw₁ : |w₁| ≤ M_w) (hw₂ : |w₂| ≤ M_w) :
    |phiAux μ (fun _ ↦ w₀) 0 w₁ - phiAux μ (fun _ ↦ w₀) 0 w₂| ≤
      (Real.exp M₀ + μ * M₀ + Real.exp M_w + μ * M_w + 1) * |w₁ - w₂| := by
  let C_lip : ℝ := Real.exp M₀ + μ * M₀ + Real.exp M_w + μ * M_w + 1
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (C := C_lip)
    (fun z _ ↦ (hasDerivAt_phiAux μ (fun _ ↦ w₀) 0 z).differentiableAt)
    (fun z hz ↦ by
      rw [Real.norm_eq_abs, (hasDerivAt_phiAux μ (fun _ ↦ w₀) 0 z).deriv]
      have hz_le : |z| ≤ M_w := by
        rw [segment_eq_image] at hz
        obtain ⟨θ, hθ, rfl⟩ := hz
        calc |(1 - θ) • w₂ + θ • w₁|
            ≤ |(1 - θ) * w₂| + |θ * w₁| := abs_add_le _ _
          _ = (1 - θ) * |w₂| + θ * |w₁| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ.2), abs_of_nonneg hθ.1]
          _ ≤ (1 - θ) * M_w + θ * M_w := by nlinarith [hθ.1, hθ.2]
          _ = M_w := by ring
      have hQw₀ : |entropyQTilde μ w₀| ≤ Real.exp M₀ + μ * M₀ := by
        rw [entropyQTilde_def]
        calc |Real.exp w₀ - μ * w₀| ≤ |Real.exp w₀| + |μ * w₀| := abs_sub _ _
          _ ≤ Real.exp M₀ + μ * M₀ := by
              rw [abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hμ]
              exact add_le_add (Real.exp_le_exp.mpr (abs_le.mp hw₀).2)
                (mul_le_mul_of_nonneg_left hw₀ hμ.le)
      have hQz : |entropyQTilde μ z| ≤ Real.exp M_w + μ * M_w := by
        rw [entropyQTilde_def]
        calc |Real.exp z - μ * z| ≤ |Real.exp z| + |μ * z| := abs_sub _ _
          _ ≤ Real.exp M_w + μ * M_w := by
              rw [abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hμ]
              exact add_le_add (Real.exp_le_exp.mpr (abs_le.mp hz_le).2)
                (mul_le_mul_of_nonneg_left hz_le hμ.le)
      have habs := abs_sub (entropyQTilde μ w₀) (entropyQTilde μ z)
      rw [abs_abs]
      dsimp only [C_lip]
      linarith)
    (convex_segment w₂ w₁) (left_mem_segment ℝ w₂ w₁) (right_mem_segment ℝ w₂ w₁)
  simpa only [Real.norm_eq_abs, Real.dist_eq] using hmvt

/-- Joint continuity of the auxiliary entropy functional $(t, x) \mapsto
\Phi_\mu(\ln v_0(x), \ln v(t, x))$ on $[0, \infty) \times \mathbb{R}$. -/
lemma IsSmoothHopfColeSol.continuousOn_phiAux_fullLogV {ε μ C₀ : ℝ}
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsSmoothHopfColeSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) :
    ContinuousOn (fun p : ℝ × ℝ ↦ phiAux μ (fun x ↦ Real.log (v₀ x)) p.2 (fullLogV v p.1 p.2))
      (Ici 0 ×ˢ univ) := by
  obtain ⟨_, hμ, _, _, hv₀_c2, _, _, _, hv₀_pos, _, _, _, _, _⟩ := hAssump
  let w₀ : ℝ → ℝ := fun x ↦ Real.log (v₀ x)
  have hw₀_cont : Continuous w₀ := hv₀_c2.continuous.log fun x ↦ (hv₀_pos x).ne'
  have hv_pos_joint : ∀ p ∈ Ici (0 : ℝ) ×ˢ (univ : Set ℝ), 0 < v p.1 p.2 :=
    fun p hp ↦ h.1.1.v_pos hv₀_pos p.1 hp.1 p.2
  have hw_joint : ContinuousOn (fun p : ℝ × ℝ ↦ fullLogV v p.1 p.2) (Ici 0 ×ˢ univ) :=
    h.1.1.continuousOn_v.log fun p hp ↦ (hv_pos_joint p hp).ne'
  intro p hp
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro η hη
  let M_w : ℝ := |fullLogV v p.1 p.2| + 1
  let M₀ : ℝ := |w₀ p.2| + 1
  let C_lip : ℝ := Real.exp M₀ + μ * M₀ + Real.exp M_w + μ * M_w + 1
  have hC_pos : 0 < C_lip := by dsimp only [C_lip, M₀, M_w]; positivity
  have hQ_nhds : ∀ᶠ q in 𝓝[Ici 0 ×ˢ univ] p,
      |entropyQTilde μ (w₀ q.2) - entropyQTilde μ (w₀ p.2)| < η / (2 * (M_w + 1)) ∧
      |fullLogV v q.1 q.2 - fullLogV v p.1 p.2| < min 1 (η / (2 * C_lip)) := by
    have h1 := ((continuous_entropyQTilde μ).comp hw₀_cont).continuousAt.tendsto.comp
      (continuous_snd.continuousWithinAt (s := Ici 0 ×ˢ univ) (x := p))
    have h2 : Tendsto (fun q : ℝ × ℝ ↦ fullLogV v q.1 q.2) (𝓝[Ici 0 ×ˢ univ] p)
        (𝓝 (fullLogV v p.1 p.2)) := hw_joint.continuousWithinAt hp
    rw [Metric.tendsto_nhds] at h1 h2
    have hM_pos : 0 < 2 * (M_w + 1) := by dsimp only [M_w]; positivity
    exact (h1 (η / (2 * (M_w + 1))) (div_pos hη hM_pos)).and
      (h2 (min 1 (η / (2 * C_lip))) (lt_min zero_lt_one (div_pos hη (by positivity))))
  refine hQ_nhds.mono fun q hq ↦ ?_
  obtain ⟨hQ_lt, hw_lt⟩ := hq
  rw [Real.dist_eq]
  have hw_lt1 : |fullLogV v q.1 q.2 - fullLogV v p.1 p.2| < 1 :=
    hw_lt.trans_le (min_le_left _ _)
  have hw_lt2 : |fullLogV v q.1 q.2 - fullLogV v p.1 p.2| < η / (2 * C_lip) :=
    hw_lt.trans_le (min_le_right _ _)
  have hw_p_le : |fullLogV v p.1 p.2| ≤ M_w := by dsimp only [M_w]; linarith
  have hw_q_le : |fullLogV v q.1 q.2| ≤ M_w := by
    have := abs_sub_abs_le_abs_sub (fullLogV v q.1 q.2) (fullLogV v p.1 p.2)
    dsimp only [M_w]; linarith
  have hw₀_p_le : |w₀ p.2| ≤ M₀ := by dsimp only [M₀]; linarith
  have hterm1 : |phiAux μ w₀ q.2 (fullLogV v q.1 q.2) - phiAux μ w₀ p.2 (fullLogV v q.1 q.2)| <
      η / 2 := by
    have h1 := abs_phiAux_sub_x_le μ w₀ q.2 p.2 (fullLogV v q.1 q.2)
    have hM_pos : 0 < M_w + 1 := by dsimp only [M_w]; positivity
    have h2 : |fullLogV v q.1 q.2| * |entropyQTilde μ (w₀ q.2) - entropyQTilde μ (w₀ p.2)| ≤
        (M_w + 1) * |entropyQTilde μ (w₀ q.2) - entropyQTilde μ (w₀ p.2)| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h3 : (M_w + 1) * |entropyQTilde μ (w₀ q.2) - entropyQTilde μ (w₀ p.2)| <
        (M_w + 1) * (η / (2 * (M_w + 1))) :=
      mul_lt_mul_of_pos_left hQ_lt hM_pos
    have h4 : (M_w + 1) * (η / (2 * (M_w + 1))) = η / 2 := by field_simp [hM_pos.ne']
    linarith
  have hterm2 : |phiAux μ w₀ p.2 (fullLogV v q.1 q.2) - phiAux μ w₀ p.2 (fullLogV v p.1 p.2)| <
      η / 2 := by
    have hmvt : |phiAux μ w₀ p.2 (fullLogV v q.1 q.2) - phiAux μ w₀ p.2 (fullLogV v p.1 p.2)| ≤
        C_lip * |fullLogV v q.1 q.2 - fullLogV v p.1 p.2| := by
      simpa [phiAux_def] using abs_phiAux_sub_second_le hμ hw₀_p_le hw_q_le hw_p_le
    have hmul : C_lip * |fullLogV v q.1 q.2 - fullLogV v p.1 p.2| < η / 2 := by
      have h1 := mul_lt_mul_of_pos_left hw_lt2 hC_pos
      have h2 : C_lip * (η / (2 * C_lip)) = η / 2 := by field_simp [hC_pos.ne']
      linarith
    exact hmvt.trans_lt hmul
  have htri := abs_sub_le
    (phiAux μ w₀ q.2 (fullLogV v q.1 q.2))
    (phiAux μ w₀ p.2 (fullLogV v q.1 q.2))
    (phiAux μ w₀ p.2 (fullLogV v p.1 p.2))
  have hsum_lt :
      |phiAux μ w₀ q.2 (fullLogV v q.1 q.2) - phiAux μ w₀ p.2 (fullLogV v q.1 q.2)| +
      |phiAux μ w₀ p.2 (fullLogV v q.1 q.2) - phiAux μ w₀ p.2 (fullLogV v p.1 p.2)| < η := by
    simpa only [add_halves] using add_lt_add hterm1 hterm2
  exact htri.trans_lt hsum_lt

/-- Uniform spatial $L^1$-translation bound on $\Phi_\varepsilon(x, w_\varepsilon(t, x))$
(`\eqref{BVPhi}`, Lemma 5): for all $0 < \varepsilon \le 1$, $T > 0$, $R > 0$, and
$h \in [-1, 1]$,
$\int_0^T \int_{-R}^R |\Phi_\varepsilon(x + h, w_\varepsilon(t, x + h)) -
\Phi_\varepsilon(x, w_\varepsilon(t, x))|\,dx\,dt \le C_{\mathrm{BV}, x}(T, R)\,|h|$. -/
theorem IsSmoothHopfColeSol.integral_abs_phiAux_shift_x_le {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsSmoothHopfColeSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀)
    {T R h_shift : ℝ} (hT : 0 < T) (hR : 0 < R) (hh : |h_shift| ≤ 1) :
    let R₁ : ℝ := R + 1
    let B₀ : ℝ := Real.exp C₀ + μ * C₀ + 2 * C₀
    let M₁ : ℝ := max C₀ ((B₀ + 1) / μ)
    let L_φ : ℝ := Real.sqrt (C₀ + C₀ ^ 2 + Real.exp C₀ + μ)
    let B_T_unif : ℝ := C₀ + max C₀ ((Real.exp C₀ + μ * C₀ + 2 * C₀ + 1) / μ)
    let C_grad : ℝ := C₀ + L_φ * B_T_unif
    let C_x : ℝ := M₁ * (Real.exp C₀ + μ) * C₀
    let CR : ℝ := entropyNegExplicitBound μ C₀ (2 * R₁)
    let K_ent : ℝ := 12 * R₁ * B_T_unif + T * (60 * (C₀ + M₁) / R₁) + 6 * T * CR + 1
    (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
      |phiAux μ (fun y ↦ Real.log (v₀ y)) (x + h_shift) (fullLogV v t (x + h_shift)) -
       phiAux μ (fun y ↦ Real.log (v₀ y)) x (fullLogV v t x)|) ≤
    (2 * R₁ * T * C_x + C_grad * K_ent + 1) * |h_shift| := by
  intro R₁ B₀ M₁ L_φ B_T_unif C_grad C_x CR K_ent
  have hK_ent := h.1.integral_time_space_abs_entropyQTilde_sub_le hε1 hAssump hT
    (by positivity : 0 < R₁)
  have hR₁_def : R₁ = R + 1 := rfl
  clear_value R₁
  obtain ⟨hε, hμ, hC₀, _, hv₀_c2, hu₀_bd, _, _, hv₀_pos, _, _, _, _, hw₀_bd⟩ := id hAssump
  have hM₁_nn : 0 ≤ M₁ := hC₀.le.trans (le_max_left _ _)
  have hL_φ_nn : 0 ≤ L_φ := Real.sqrt_nonneg _
  have hB_T_nn : 0 ≤ B_T_unif := by dsimp only [B_T_unif]; positivity
  have hC_grad_nn : 0 ≤ C_grad := by dsimp only [C_grad]; positivity
  have hC_x_nn : 0 ≤ C_x := by dsimp only [C_x]; positivity
  let C_lin : ℝ := 2 * R₁ * T * C_x + C_grad * K_ent + 1
  let C_quad : ℝ := 2 * R₁ * T * (Real.exp M₁ + μ) * C_grad ^ 2 / ε ^ 2
  let w₀ : ℝ → ℝ := fun x ↦ Real.log (v₀ x)
  let Φ : ℝ → ℝ → ℝ := fun t x ↦ phiAux μ w₀ x (fullLogV v t x)
  have hw_bd : ∀ t ≥ 0, ∀ x, |fullLogV v t x| ≤ M₁ := fun t ht x ↦ by
    have hlo := (h.1.fullLogV_lower_bound hε1 hAssump t ht x).1
    have hhi := (h.1.1.fullLogV_le_branchPosOf hε hμ (fun z ↦ (hu₀_bd z).1.le) hv₀_pos ht x).1
    have hw₀_le : Real.log (v₀ x) ≤ C₀ := (abs_le.mp (by
      linarith [hw₀_bd x, abs_nonneg (deriv (fun y ↦ Real.log (v₀ y)) x)] :
        |Real.log (v₀ x)| ≤ C₀)).2
    have h2 : (B₀ + 1) / μ ≤ M₁ := le_max_right _ _
    dsimp only [B₀] at h2
    rw [abs_le]
    exact ⟨by linarith, hhi.trans (hw₀_le.trans (le_max_left _ _))⟩
  have hΦ_cont : ContinuousOn (Function.uncurry Φ) (Ici 0 ×ˢ univ) :=
    h.continuousOn_phiAux_fullLogV hAssump
  have hQw₀_lip : ∀ y₁ y₂ : ℝ,
      |entropyQTilde μ (w₀ y₁) - entropyQTilde μ (w₀ y₂)| ≤ (Real.exp C₀ + μ) * C₀ * |y₁ - y₂| :=
    fun y₁ y₂ ↦ by
      have hw₀_c2 : ContDiff ℝ 2 w₀ := hv₀_c2.log fun x ↦ (hv₀_pos x).ne'
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (C := (Real.exp C₀ + μ) * C₀)
        (fun z _ ↦ ((hasDerivAt_entropyQTilde μ (w₀ z)).comp z
          ((hw₀_c2.differentiable (by norm_num)).differentiableAt.hasDerivAt)).differentiableAt)
        (fun z _ ↦ by
          have hd := ((hasDerivAt_entropyQTilde μ (w₀ z)).comp z
            ((hw₀_c2.differentiable (by norm_num)).differentiableAt.hasDerivAt)).deriv
          rw [Real.norm_eq_abs, hd, abs_mul]
          have hw₀_a : |w₀ z| ≤ C₀ := by
            linarith [hw₀_bd z, abs_nonneg (deriv (fun y ↦ Real.log (v₀ y)) z)]
          have hdw₀_a : |deriv w₀ z| ≤ C₀ := by
            linarith [hw₀_bd z, abs_nonneg (Real.log (v₀ z))]
          have h1 : |Real.exp (w₀ z) - μ| ≤ Real.exp C₀ + μ := by
            calc |Real.exp (w₀ z) - μ| ≤ |Real.exp (w₀ z)| + |μ| := abs_sub _ _
              _ ≤ Real.exp C₀ + μ := by
                  rw [abs_of_pos (Real.exp_pos _), abs_of_pos hμ]
                  exact add_le_add (Real.exp_le_exp.mpr (abs_le.mp hw₀_a).2) le_rfl
          exact mul_le_mul h1 hdw₀_a (abs_nonneg _) (by positivity))
        (convex_segment y₁ y₂) (left_mem_segment ℝ y₁ y₂) (right_mem_segment ℝ y₁ y₂)
      simpa [Real.norm_eq_abs, dist_eq_norm, abs_sub_comm] using hmvt
  have hw_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ y₁ y₂ : ℝ,
      |fullLogV v t y₁ - fullLogV v t y₂| ≤ (C_grad / ε) * |y₁ - y₂| := fun t ht y₁ y₂ ↦ by
    have hcd := h.1.contDiff_fullLogV_x hv₀_pos hv₀_c2 ht.1
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (C := C_grad / ε)
      (fun z _ ↦ (hcd.differentiable (by norm_num)).differentiableAt)
      (fun z _ ↦ by
        rw [Real.norm_eq_abs]
        exact h.abs_deriv_x_fullLogV_le hε1 hAssump ht z)
      (convex_segment y₁ y₂) (left_mem_segment ℝ y₁ y₂) (right_mem_segment ℝ y₁ y₂)
    simpa [Real.norm_eq_abs, dist_eq_norm, abs_sub_comm] using hmvt
  have hQ_lip : ∀ z₁ z₂ : ℝ, z₁ ∈ Icc (-M₁) M₁ → z₂ ∈ Icc (-M₁) M₁ →
      |entropyQTilde μ z₁ - entropyQTilde μ z₂| ≤ (Real.exp M₁ + μ) * |z₁ - z₂| :=
    fun z₁ z₂ hz₁ hz₂ ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (C := Real.exp M₁ + μ)
        (fun z _ ↦ (hasDerivAt_entropyQTilde μ z).differentiableAt)
        (fun z hz ↦ by
          rw [Real.norm_eq_abs, (hasDerivAt_entropyQTilde μ z).deriv]
          have hz_le : z ≤ M₁ := by
            rw [segment_eq_image] at hz
            obtain ⟨θ, hθ, rfl⟩ := hz
            simp only [smul_eq_mul]
            nlinarith [hθ.1, hθ.2, hz₁.2, hz₂.2]
          calc |Real.exp z - μ| ≤ |Real.exp z| + |μ| := abs_sub _ _
            _ ≤ Real.exp M₁ + μ := by
                rw [abs_of_pos (Real.exp_pos _), abs_of_pos hμ]
                exact add_le_add (Real.exp_le_exp.mpr hz_le) le_rfl)
        (convex_segment z₁ z₂) (left_mem_segment ℝ z₁ z₂) (right_mem_segment ℝ z₁ z₂)
      simpa [Real.norm_eq_abs, dist_eq_norm, abs_sub_comm] using hmvt
  have hpt_step : ∀ t ∈ Icc (0 : ℝ) T, ∀ y s : ℝ,
      |Φ t (y + s) - Φ t y| ≤
        C_x * |s| +
        |entropyQTilde μ (w₀ y) - entropyQTilde μ (fullLogV v t y)| * (C_grad / ε) * |s| +
        (Real.exp M₁ + μ) * (C_grad / ε) ^ 2 * s ^ 2 := fun t ht y s ↦ by
    have htermA : |phiAux μ w₀ (y + s) (fullLogV v t (y + s)) -
        phiAux μ w₀ y (fullLogV v t (y + s))| ≤ C_x * |s| := by
      have h1 := abs_phiAux_sub_x_le μ w₀ (y + s) y (fullLogV v t (y + s))
      have h2 := hQw₀_lip (y + s) y
      rw [add_sub_cancel_left] at h2
      have h3 := hw_bd t ht.1 (y + s)
      dsimp only [C_x]
      exact h1.trans ((mul_le_mul h3 h2 (abs_nonneg _) hM₁_nn).trans_eq (by ring))
    have htermB : |phiAux μ w₀ y (fullLogV v t (y + s)) -
        phiAux μ w₀ y (fullLogV v t y)| ≤
        |entropyQTilde μ (w₀ y) - entropyQTilde μ (fullLogV v t y)| * (C_grad / ε) * |s| +
        (Real.exp M₁ + μ) * (C_grad / ε) ^ 2 * s ^ 2 := by
      set B_d : ℝ := |entropyQTilde μ (w₀ y) - entropyQTilde μ (fullLogV v t y)| +
        (Real.exp M₁ + μ) * (C_grad / ε) * |s|
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (C := B_d)
        (fun z _ ↦ (hasDerivAt_phiAux μ w₀ y z).differentiableAt)
        (fun z hz ↦ by
          rw [Real.norm_eq_abs, (hasDerivAt_phiAux μ w₀ y z).deriv, abs_abs]
          have hz_mem : z ∈ Icc (-M₁) M₁ := by
            rw [segment_eq_image] at hz
            obtain ⟨θ, hθ, rfl⟩ := hz
            simp only [smul_eq_mul]
            have h1 := abs_le.mp (hw_bd t ht.1 (y + s))
            have h2 := abs_le.mp (hw_bd t ht.1 y)
            exact ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩
          have hz_dist : |z - fullLogV v t y| ≤ (C_grad / ε) * |s| := by
            rw [segment_eq_image] at hz
            obtain ⟨θ, hθ, rfl⟩ := hz
            have h1 : (fun θ ↦ (1 - θ) • fullLogV v t y + θ • fullLogV v t (y + s)) θ -
                fullLogV v t y = θ * (fullLogV v t (y + s) - fullLogV v t y) := by
              simp only [smul_eq_mul]; ring
            rw [h1, abs_mul, abs_of_nonneg hθ.1]
            have h2 := hw_lip t ht (y + s) y
            rw [add_sub_cancel_left] at h2
            have hnonneg : 0 ≤ (C_grad / ε) * |s| := by positivity
            nlinarith [hθ.1, hθ.2]
          have hQz := hQ_lip z (fullLogV v t y) hz_mem (abs_le.mp (hw_bd t ht.1 y))
          have htri := abs_sub_le (entropyQTilde μ (w₀ y)) (entropyQTilde μ (fullLogV v t y))
            (entropyQTilde μ z)
          rw [abs_sub_comm (entropyQTilde μ (fullLogV v t y)) (entropyQTilde μ z)] at htri
          dsimp only [B_d]
          nlinarith [show 0 ≤ Real.exp M₁ + μ by positivity])
        (convex_segment (fullLogV v t y) (fullLogV v t (y + s)))
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      simp only [Real.norm_eq_abs] at hmvt
      have hdiff := hw_lip t ht (y + s) y
      rw [add_sub_cancel_left] at hdiff
      have hB_nn : 0 ≤ B_d := by dsimp only [B_d]; positivity
      calc |phiAux μ w₀ y (fullLogV v t (y + s)) - phiAux μ w₀ y (fullLogV v t y)|
          ≤ B_d * |fullLogV v t (y + s) - fullLogV v t y| := hmvt
        _ ≤ B_d * ((C_grad / ε) * |s|) := mul_le_mul_of_nonneg_left hdiff hB_nn
        _ = |entropyQTilde μ (w₀ y) - entropyQTilde μ (fullLogV v t y)| * (C_grad / ε) * |s| +
            (Real.exp M₁ + μ) * (C_grad / ε) ^ 2 * (|s| ^ 2) := by dsimp only [B_d]; ring
        _ = |entropyQTilde μ (w₀ y) - entropyQTilde μ (fullLogV v t y)| * (C_grad / ε) * |s| +
            (Real.exp M₁ + μ) * (C_grad / ε) ^ 2 * s ^ 2 := by rw [sq_abs]
    have htri := abs_sub_le (Φ t (y + s)) (phiAux μ w₀ y (fullLogV v t (y + s))) (Φ t y)
    dsimp only [Φ] at htri ⊢
    linarith
  have hbox_step : ∀ s : ℝ,
      (∫ t in (0 : ℝ)..T, ∫ y in (-R₁)..R₁, |Φ t (y + s) - Φ t y|) ≤
      C_lin * |s| + C_quad * s ^ 2 := fun s ↦ by
    have hΦ_shift_cont : ContinuousOn (fun p : ℝ × ℝ ↦ |Φ p.1 (p.2 + s) - Φ p.1 p.2|)
        (Icc 0 T ×ˢ Icc (-R₁) R₁) := by
      have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 (p.2 + s)) (Icc 0 T ×ˢ Icc (-R₁) R₁) :=
        hΦ_cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
          (s := Icc 0 T ×ˢ Icc (-R₁) R₁) fun p hp ↦ ⟨hp.1.1, mem_univ _⟩
      exact (hc1.sub (hΦ_cont.mono (prod_mono Icc_subset_Ici_self (subset_univ _)))).abs
    have hQ_joint_cont : ContinuousOn
        (fun p : ℝ × ℝ ↦ |entropyQTilde μ (w₀ p.2) - entropyQTilde μ (fullLogV v p.1 p.2)|)
        (Icc 0 T ×ˢ Icc (-R₁) R₁) := by
      have hv_pos_joint : ∀ p ∈ Ici (0 : ℝ) ×ˢ (univ : Set ℝ), 0 < v p.1 p.2 :=
        fun p hp ↦ h.1.1.v_pos hv₀_pos p.1 hp.1 p.2
      have hw_joint : ContinuousOn (fun p : ℝ × ℝ ↦ fullLogV v p.1 p.2) (Ici 0 ×ˢ univ) :=
        h.1.1.continuousOn_v.log fun p hp ↦ (hv_pos_joint p hp).ne'
      have hw₀_cont : Continuous w₀ := hv₀_c2.continuous.log fun x ↦ (hv₀_pos x).ne'
      exact ((((continuous_entropyQTilde μ).comp_continuousOn
        (hw₀_cont.comp continuous_snd).continuousOn).sub
        ((continuous_entropyQTilde μ).comp_continuousOn hw_joint)).abs).mono
        (prod_mono Icc_subset_Ici_self (subset_univ _))
    have hslice_y : ∀ t ∈ Icc (0 : ℝ) T,
        (∫ y in (-R₁)..R₁, |Φ t (y + s) - Φ t y|) ≤
        2 * R₁ * C_x * |s| +
        (∫ y in (-R₁)..R₁, |entropyQTilde μ (w₀ y) - entropyQTilde μ (fullLogV v t y)|) *
          ((C_grad / ε) * |s|) +
        2 * R₁ * ((Real.exp M₁ + μ) * (C_grad / ε) ^ 2 * s ^ 2) := fun t ht ↦ by
      have hc_lhs : IntervalIntegrable (fun y ↦ |Φ t (y + s) - Φ t y|) volume (-R₁) R₁ :=
        (hΦ_shift_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (s := Icc (-R₁) R₁) fun y hy ↦ ⟨ht, hy⟩).intervalIntegrable_of_Icc (by linarith)
      have hc_q : IntervalIntegrable
          (fun y ↦ |entropyQTilde μ (w₀ y) - entropyQTilde μ (fullLogV v t y)|) volume (-R₁) R₁ :=
        (hQ_joint_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (s := Icc (-R₁) R₁) fun y hy ↦ ⟨ht, hy⟩).intervalIntegrable_of_Icc (by linarith)
      have hc_rhs : IntervalIntegrable
          (fun y ↦ C_x * |s| +
            |entropyQTilde μ (w₀ y) - entropyQTilde μ (fullLogV v t y)| * ((C_grad / ε) * |s|) +
            (Real.exp M₁ + μ) * (C_grad / ε) ^ 2 * s ^ 2) volume (-R₁) R₁ :=
        (intervalIntegrable_const.add (hc_q.mul_const _)).add intervalIntegrable_const
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -R₁ ≤ R₁)
        hc_lhs hc_rhs fun y _ ↦ by
          have hp := hpt_step t ht y s
          linarith [show |entropyQTilde μ (w₀ y) - entropyQTilde μ (fullLogV v t y)| *
            (C_grad / ε) * |s| =
            |entropyQTilde μ (w₀ y) - entropyQTilde μ (fullLogV v t y)| * ((C_grad / ε) * |s|)
            by ring]
      rw [intervalIntegral.integral_add (intervalIntegrable_const.add (hc_q.mul_const _))
          intervalIntegrable_const,
        intervalIntegral.integral_add intervalIntegrable_const (hc_q.mul_const _),
        intervalIntegral.integral_mul_const ((C_grad / ε) * |s|),
        intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
        at hm
      linarith [show (R₁ - -R₁) * (C_x * |s|) = 2 * R₁ * C_x * |s| by ring,
        show (R₁ - -R₁) * ((Real.exp M₁ + μ) * (C_grad / ε) ^ 2 * s ^ 2) =
          2 * R₁ * ((Real.exp M₁ + μ) * (C_grad / ε) ^ 2 * s ^ 2) by ring]
    have hint_lhs_t : IntervalIntegrable
        (fun t ↦ ∫ y in (-R₁)..R₁, |Φ t (y + s) - Φ t y|) volume 0 T := by
      have h_int2 : IntegrableOn (fun p : ℝ × ℝ ↦ |Φ p.1 (p.2 + s) - Φ p.1 p.2|)
          (Ioc 0 T ×ˢ Ioc (-R₁) R₁) volume :=
        (hΦ_shift_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h_int2
      have h_on : IntegrableOn
          (fun t ↦ ∫ y in Ioc (-R₁) R₁, |Φ t (y + s) - Φ t y|) (Ioc 0 T) volume :=
        h_int2.integral_prod_left
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact h_on.congr_fun (fun t _ ↦ by
        rw [intervalIntegral.integral_of_le (by linarith : -R₁ ≤ R₁)]) measurableSet_Ioc
    have hint_q_t : IntervalIntegrable
        (fun t ↦ ∫ y in (-R₁)..R₁, |entropyQTilde μ (w₀ y) - entropyQTilde μ (fullLogV v t y)|)
        volume 0 T := by
      have h_int2 : IntegrableOn
          (fun p : ℝ × ℝ ↦ |entropyQTilde μ (w₀ p.2) - entropyQTilde μ (fullLogV v p.1 p.2)|)
          (Ioc 0 T ×ˢ Ioc (-R₁) R₁) volume :=
        (hQ_joint_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h_int2
      have h_on : IntegrableOn
          (fun t ↦ ∫ y in Ioc (-R₁) R₁, |entropyQTilde μ (w₀ y) - entropyQTilde μ (fullLogV v t y)|)
          (Ioc 0 T) volume :=
        h_int2.integral_prod_left
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact h_on.congr_fun (fun t _ ↦ by
        rw [intervalIntegral.integral_of_le (by linarith : -R₁ ≤ R₁)]) measurableSet_Ioc
    have hm_t := intervalIntegral.integral_mono_on (μ := volume) hT.le hint_lhs_t
      ((intervalIntegrable_const.add (hint_q_t.mul_const _)).add intervalIntegrable_const)
      hslice_y
    rw [intervalIntegral.integral_add (intervalIntegrable_const.add (hint_q_t.mul_const _))
        intervalIntegrable_const,
      intervalIntegral.integral_add intervalIntegrable_const (hint_q_t.mul_const _),
      intervalIntegral.integral_mul_const ((C_grad / ε) * |s|),
      intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
      sub_zero] at hm_t
    have hq_prod : (∫ t in (0 : ℝ)..T, ∫ y in (-R₁)..R₁,
        |entropyQTilde μ (w₀ y) - entropyQTilde μ (fullLogV v t y)|) * ((C_grad / ε) * |s|) ≤
        (K_ent * ε) * ((C_grad / ε) * |s|) :=
      mul_le_mul_of_nonneg_right hK_ent (by positivity)
    have hq_simp : (K_ent * ε) * ((C_grad / ε) * |s|) = C_grad * K_ent * |s| := by
      field_simp [hε.ne']
    have hquad_simp : T * (2 * R₁ * ((Real.exp M₁ + μ) * (C_grad / ε) ^ 2 * s ^ 2)) =
        C_quad * s ^ 2 := by
      dsimp only [C_quad]; field_simp [hε.ne']
    have hC_lin_def : C_lin = 2 * R₁ * T * C_x + C_grad * K_ent + 1 := rfl
    clear_value C_lin C_quad K_ent CR C_x C_grad B_T_unif L_φ M₁ B₀
    nlinarith [show 0 ≤ |s| by exact abs_nonneg s,
      show T * (2 * R₁ * C_x * |s|) = 2 * R₁ * T * C_x * |s| by ring]
  have hC_lin_eq : C_lin = 2 * R₁ * T * C_x + C_grad * K_ent + 1 := rfl
  have hΦ_eq : Φ = fun t x ↦ phiAux μ (fun y ↦ Real.log (v₀ y)) x (fullLogV v t x) := rfl
  clear_value C_lin C_quad K_ent CR C_x C_grad B_T_unif L_φ M₁ B₀ Φ
  have hN_bound : ∀ N : ℕ, 0 < N →
      (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, |Φ t (x + h_shift) - Φ t x|) ≤
      C_lin * |h_shift| + C_quad * h_shift ^ 2 / (N : ℝ) := fun N hN ↦ by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let s : ℝ := h_shift / (N : ℝ)
    have hs_abs : |s| = |h_shift| / (N : ℝ) := by
      rw [abs_div, abs_of_pos hN_pos]
    have htele_pt : ∀ t x, |Φ t (x + h_shift) - Φ t x| ≤
        ∑ k ∈ Finset.range N, |Φ t ((x + (k : ℝ) * s) + s) - Φ t (x + (k : ℝ) * s)| :=
      fun t x ↦ by
        have hsum_eq : Φ t (x + h_shift) - Φ t x =
            ∑ k ∈ Finset.range N, (Φ t ((x + (k : ℝ) * s) + s) - Φ t (x + (k : ℝ) * s)) := by
          have h1 : ∀ k : ℕ, Φ t ((x + (k : ℝ) * s) + s) - Φ t (x + (k : ℝ) * s) =
              Φ t (x + ((k + 1 : ℕ) : ℝ) * s) - Φ t (x + (k : ℝ) * s) := fun k ↦ by
            push_cast; ring_nf
          simp_rw [h1]
          rw [Finset.sum_range_sub (fun k ↦ Φ t (x + (k : ℝ) * s)) N]
          have hN_end : (N : ℝ) * s = h_shift := mul_div_cancel₀ h_shift hN_pos.ne'
          simp [hN_end]
        rw [hsum_eq]
        exact Finset.abs_sum_le_sum_abs _ _
    have hΦ_shift_h_cont : ContinuousOn (fun p : ℝ × ℝ ↦ |Φ p.1 (p.2 + h_shift) - Φ p.1 p.2|)
        (Icc 0 T ×ˢ Icc (-R) R) := by
      have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1, p.2 + h_shift)) :=
        continuous_fst.prodMk (continuous_snd.add continuous_const)
      have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 (p.2 + h_shift)) (Icc 0 T ×ˢ Icc (-R) R) :=
        (hΦ_cont.comp hmap.continuousOn (s := Icc 0 T ×ˢ Icc (-R) R)
          fun p hp ↦ ⟨hp.1.1, mem_univ _⟩)
      exact (hc1.sub (hΦ_cont.mono (prod_mono Icc_subset_Ici_self (subset_univ _)))).abs
    have hΦ_shift_k_cont : ∀ k : ℕ,
        ContinuousOn (fun p : ℝ × ℝ ↦ |Φ p.1 ((p.2 + (k : ℝ) * s) + s) - Φ p.1 (p.2 + (k : ℝ) * s)|)
          (Icc 0 T ×ˢ Icc (-R) R) := fun k ↦ by
      have hmap1 : Continuous (fun p : ℝ × ℝ ↦ (p.1, (p.2 + (k : ℝ) * s) + s)) :=
        continuous_fst.prodMk ((continuous_snd.add continuous_const).add continuous_const)
      have hmap2 : Continuous (fun p : ℝ × ℝ ↦ (p.1, p.2 + (k : ℝ) * s)) :=
        continuous_fst.prodMk (continuous_snd.add continuous_const)
      have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 ((p.2 + (k : ℝ) * s) + s))
          (Icc 0 T ×ˢ Icc (-R) R) :=
        (hΦ_cont.comp hmap1.continuousOn (s := Icc 0 T ×ˢ Icc (-R) R)
          fun p hp ↦ ⟨hp.1.1, mem_univ _⟩)
      have hc2 : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 (p.2 + (k : ℝ) * s))
          (Icc 0 T ×ˢ Icc (-R) R) :=
        (hΦ_cont.comp hmap2.continuousOn (s := Icc 0 T ×ˢ Icc (-R) R)
          fun p hp ↦ ⟨hp.1.1, mem_univ _⟩)
      exact (hc1.sub hc2).abs
    have hslice_x : ∀ t ∈ Icc (0 : ℝ) T,
        (∫ x in (-R)..R, |Φ t (x + h_shift) - Φ t x|) ≤
        ∑ k ∈ Finset.range N, (∫ y in (-R₁)..R₁, |Φ t (y + s) - Φ t y|) := fun t ht ↦ by
      have hc_lhs : IntervalIntegrable (fun x ↦ |Φ t (x + h_shift) - Φ t x|) volume (-R) R :=
        (hΦ_shift_h_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (s := Icc (-R) R) fun x hx ↦ ⟨ht, hx⟩).intervalIntegrable_of_Icc (by linarith)
      have hc_term : ∀ k ∈ Finset.range N, IntervalIntegrable
          (fun x ↦ |Φ t ((x + (k : ℝ) * s) + s) - Φ t (x + (k : ℝ) * s)|) volume (-R) R :=
        fun k _ ↦ ((hΦ_shift_k_cont k).comp (continuous_const.prodMk continuous_id).continuousOn
          (s := Icc (-R) R) fun x hx ↦ ⟨ht, hx⟩).intervalIntegrable_of_Icc (by linarith)
      have hsum_int_x : ∀ (s_set : Finset ℕ) (F : ℕ → ℝ → ℝ),
          (∀ k ∈ s_set, IntervalIntegrable (F k) volume (-R) R) →
          (∫ x in (-R)..R, ∑ k ∈ s_set, F k x) = ∑ k ∈ s_set, ∫ x in (-R)..R, F k x := by
        intro s_set F hF
        induction s_set using Finset.induction_on with
        | empty => simp
        | @insert a s_set ha ih =>
          simp_rw [Finset.sum_insert ha]
          have hsum_ii : IntervalIntegrable (fun x ↦ ∑ k ∈ s_set, F k x) volume (-R) R := by
            have hraw := IntervalIntegrable.sum s_set fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
            exact hraw.congr fun x _ ↦ Finset.sum_apply x s_set F
          rw [intervalIntegral.integral_add (hF a (Finset.mem_insert_self a s_set)) hsum_ii,
            ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)]
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -R ≤ R)
        hc_lhs (IntervalIntegrable.sum (Finset.range N) hc_term)
        fun x _ ↦ by simpa only [Finset.sum_apply] using htele_pt t x
      have heq_sum : (∫ u in (-R)..R,
          (∑ i ∈ Finset.range N, fun x ↦ |Φ t (x + (i : ℝ) * s + s) - Φ t (x + (i : ℝ) * s)|) u) =
          ∫ x in (-R)..R,
            ∑ k ∈ Finset.range N, |Φ t (x + (k : ℝ) * s + s) - Φ t (x + (k : ℝ) * s)| :=
        intervalIntegral.integral_congr fun _ _ ↦ Finset.sum_apply _ _ _
      rw [heq_sum, hsum_int_x (Finset.range N) _ hc_term] at hm
      refine hm.trans (Finset.sum_le_sum fun k hk ↦ ?_)
      have hk_lt : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hk)
      have hks_abs : |(k : ℝ) * s| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k), hs_abs]
        have h1 : (k : ℝ) * (|h_shift| / (N : ℝ)) ≤ (N : ℝ) * (|h_shift| / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hk_lt.le (by positivity)
        rw [mul_div_cancel₀ _ hN_pos.ne'] at h1
        linarith
      rw [intervalIntegral.integral_comp_add_right (fun y ↦ |Φ t (y + s) - Φ t y|) ((k : ℝ) * s)]
      have hΦ_s_cont : ContinuousOn (fun y ↦ |Φ t (y + s) - Φ t y|) (Icc (-R₁) R₁) :=
        ((hΦ_cont.comp (continuous_const.prodMk (continuous_id.add continuous_const)).continuousOn
          (s := Icc (-R₁) R₁) fun _ _ ↦ ⟨ht.1, mem_univ _⟩).sub
          (hΦ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (s := Icc (-R₁) R₁) fun _ _ ↦ ⟨ht.1, mem_univ _⟩)).abs
      exact intervalIntegral.integral_mono_interval
        (by rw [hR₁_def]; linarith [(abs_le.mp hks_abs).1]) (by linarith [hR])
        (by rw [hR₁_def]; linarith [(abs_le.mp hks_abs).2])
        (ae_of_all _ fun _ ↦ abs_nonneg _)
        (hΦ_s_cont.intervalIntegrable_of_Icc (by rw [hR₁_def]; linarith))
    have hΦ_s_joint : ContinuousOn (fun p : ℝ × ℝ ↦ |Φ p.1 (p.2 + s) - Φ p.1 p.2|)
        (Icc 0 T ×ˢ Icc (-R₁) R₁) := by
      have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1, p.2 + s)) :=
        continuous_fst.prodMk (continuous_snd.add continuous_const)
      have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 (p.2 + s)) (Icc 0 T ×ˢ Icc (-R₁) R₁) :=
        hΦ_cont.comp hmap.continuousOn (s := Icc 0 T ×ˢ Icc (-R₁) R₁)
          fun _ hp ↦ ⟨hp.1.1, mem_univ _⟩
      exact (hc1.sub (hΦ_cont.mono (prod_mono Icc_subset_Ici_self (subset_univ _)))).abs
    have hint_lhs_t : IntervalIntegrable
        (fun t ↦ ∫ x in (-R)..R, |Φ t (x + h_shift) - Φ t x|) volume 0 T := by
      have h_int2 : IntegrableOn (fun p : ℝ × ℝ ↦ |Φ p.1 (p.2 + h_shift) - Φ p.1 p.2|)
          (Ioc 0 T ×ˢ Ioc (-R) R) volume :=
        (hΦ_shift_h_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h_int2
      have h_on : IntegrableOn
          (fun t ↦ ∫ y in Ioc (-R) R, |Φ t (y + h_shift) - Φ t y|) (Ioc 0 T) volume :=
        h_int2.integral_prod_left
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact h_on.congr_fun (fun t _ ↦ by
        rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]) measurableSet_Ioc
    have hint_s_t : IntervalIntegrable
        (fun t ↦ ∫ y in (-R₁)..R₁, |Φ t (y + s) - Φ t y|) volume 0 T := by
      have h_int2 : IntegrableOn (fun p : ℝ × ℝ ↦ |Φ p.1 (p.2 + s) - Φ p.1 p.2|)
          (Ioc 0 T ×ˢ Ioc (-R₁) R₁) volume :=
        (hΦ_s_joint.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h_int2
      have h_on : IntegrableOn
          (fun t ↦ ∫ y in Ioc (-R₁) R₁, |Φ t (y + s) - Φ t y|) (Ioc 0 T) volume :=
        h_int2.integral_prod_left
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact h_on.congr_fun (fun t _ ↦ by
        rw [intervalIntegral.integral_of_le (by rw [hR₁_def]; linarith : -R₁ ≤ R₁)])
        measurableSet_Ioc
    have hsum_int_t : ∀ (s_set : Finset ℕ) (F : ℕ → ℝ → ℝ),
        (∀ k ∈ s_set, IntervalIntegrable (F k) volume 0 T) →
        (∫ t in (0 : ℝ)..T, ∑ k ∈ s_set, F k t) = ∑ k ∈ s_set, ∫ t in (0 : ℝ)..T, F k t := by
      intro s_set F hF
      induction s_set using Finset.induction_on with
      | empty => simp
      | @insert a s_set ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hsum_ii : IntervalIntegrable (fun t ↦ ∑ k ∈ s_set, F k t) volume 0 T := by
          have hraw := IntervalIntegrable.sum s_set fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
          exact hraw.congr fun t _ ↦ Finset.sum_apply t s_set F
        rw [intervalIntegral.integral_add (hF a (Finset.mem_insert_self a s_set)) hsum_ii,
          ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)]
    have hm_t := intervalIntegral.integral_mono_on (μ := volume) hT.le hint_lhs_t
      (IntervalIntegrable.sum (Finset.range N) fun _ _ ↦ hint_s_t)
      fun t ht ↦ by simpa only [Finset.sum_apply] using hslice_x t ht
    have heq_sum_t : (∫ u in (0 : ℝ)..T,
        (∑ i ∈ Finset.range N, fun t ↦ ∫ y in (-R₁)..R₁, |Φ t (y + s) - Φ t y|) u) =
        ∫ t in (0 : ℝ)..T, ∑ k ∈ Finset.range N, ∫ y in (-R₁)..R₁, |Φ t (y + s) - Φ t y| :=
      intervalIntegral.integral_congr fun _ _ ↦ Finset.sum_apply _ _ _
    rw [heq_sum_t, hsum_int_t (Finset.range N) _ fun _ _ ↦ hint_s_t,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hm_t
    have hbox := hbox_step s
    have hmul : (N : ℝ) * (∫ t in (0 : ℝ)..T, ∫ y in (-R₁)..R₁, |Φ t (y + s) - Φ t y|) ≤
        (N : ℝ) * (C_lin * |s| + C_quad * s ^ 2) :=
      mul_le_mul_of_nonneg_left hbox hN_pos.le
    have hcalc : (N : ℝ) * (C_lin * |s| + C_quad * s ^ 2) =
        C_lin * |h_shift| + C_quad * h_shift ^ 2 / (N : ℝ) := by
      rw [hs_abs]; dsimp only [s]; field_simp [hN_pos.ne']
    linarith
  have hlim : Tendsto (fun N : ℕ ↦ C_lin * |h_shift| + C_quad * h_shift ^ 2 / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 (C_lin * |h_shift|)) := by
    have hnat : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hnat)
  have hlim_le :
      (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, |Φ t (x + h_shift) - Φ t x|) ≤ C_lin * |h_shift| :=
    ge_of_tendsto' hlim fun N ↦ by
      simpa only [Nat.cast_add, Nat.cast_one] using hN_bound (N + 1) (Nat.succ_pos N)
  rw [hΦ_eq, hC_lin_eq] at hlim_le; exact hlim_le

/-- Uniform temporal $L^1$-translation bound on $\Phi_\varepsilon(x, w_\varepsilon(t, x))$
(Lemma 5): since $\partial_t w_\varepsilon = -u_\varepsilon \le 0$ and $\Phi_\varepsilon(x, \cdot)$
is monotone increasing, for all $0 < \varepsilon \le 1$, $T > 0$, $R > 0$, and
$\tau \in [0, 1]$,
$\int_0^T \int_{-R}^R |\Phi_\varepsilon(x, w_\varepsilon(t + \tau, x)) -
\Phi_\varepsilon(x, w_\varepsilon(t, x))|\,dx\,dt \le C_{\mathrm{BV}, t}(R)\,\tau$. -/
theorem IsSmoothHopfColeSol.integral_abs_phiAux_shift_t_le {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsSmoothHopfColeSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀)
    {T R τ : ℝ} (hT : 0 < T) (hR : 0 < R) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    let B₀ : ℝ := Real.exp C₀ + μ * C₀ + 2 * C₀
    let M₁ : ℝ := max C₀ ((B₀ + 1) / μ)
    let M_Φ : ℝ := M₁ * (Real.exp C₀ + μ * C₀ + Real.exp M₁ + μ * M₁)
    (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
      |phiAux μ (fun y ↦ Real.log (v₀ y)) x (fullLogV v (t + τ) x) -
       phiAux μ (fun y ↦ Real.log (v₀ y)) x (fullLogV v t x)|) ≤
    (4 * R * M_Φ + 1) * τ := by
  intro B₀ M₁ M_Φ
  obtain ⟨hε, hμ, hC₀, _, hv₀_c2, hu₀_bd, _, _, hv₀_pos, _, _, _, _, hw₀_bd⟩ := id hAssump
  have hM₁_nn : 0 ≤ M₁ := hC₀.le.trans (le_max_left _ _)
  have hM_Φ_nn : 0 ≤ M_Φ := by dsimp only [M_Φ]; positivity
  let w₀ : ℝ → ℝ := fun x ↦ Real.log (v₀ x)
  let Φ : ℝ → ℝ → ℝ := fun t x ↦ phiAux μ w₀ x (fullLogV v t x)
  have hw_bd : ∀ t ≥ 0, ∀ x, |fullLogV v t x| ≤ M₁ := fun t ht x ↦ by
    have hlo := (h.1.fullLogV_lower_bound hε1 hAssump t ht x).1
    have hhi := (h.1.1.fullLogV_le_branchPosOf hε hμ (fun z ↦ (hu₀_bd z).1.le) hv₀_pos ht x).1
    have hw₀_le : Real.log (v₀ x) ≤ C₀ := (abs_le.mp (by
      linarith [hw₀_bd x, abs_nonneg (deriv (fun y ↦ Real.log (v₀ y)) x)] :
        |Real.log (v₀ x)| ≤ C₀)).2
    have h2 : (B₀ + 1) / μ ≤ M₁ := le_max_right _ _
    dsimp only [B₀] at h2
    rw [abs_le]
    exact ⟨by linarith, hhi.trans (hw₀_le.trans (le_max_left _ _))⟩
  have hΦ_bd : ∀ t ≥ 0, ∀ x, |Φ t x| ≤ M_Φ := fun t ht x ↦ by
    dsimp only [Φ]
    have h0 : phiAux μ w₀ x 0 = 0 := by simp [phiAux_def]
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (C := Real.exp C₀ + μ * C₀ + Real.exp M₁ + μ * M₁)
      (fun z _ ↦ (hasDerivAt_phiAux μ w₀ x z).differentiableAt)
      (fun z hz ↦ by
        rw [Real.norm_eq_abs, (hasDerivAt_phiAux μ w₀ x z).deriv, abs_abs]
        have hz_le : |z| ≤ M₁ := by
          rw [segment_eq_image] at hz
          obtain ⟨θ, hθ, rfl⟩ := hz
          simp only [smul_eq_mul]
          have hw := abs_le.mp (hw_bd t ht x)
          exact abs_le.mpr ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩
        have hw₀_a : |w₀ x| ≤ C₀ := by
          linarith [hw₀_bd x, abs_nonneg (deriv (fun y ↦ Real.log (v₀ y)) x)]
        have hQw₀ : |entropyQTilde μ (w₀ x)| ≤ Real.exp C₀ + μ * C₀ := by
          rw [entropyQTilde_def]
          calc |Real.exp (w₀ x) - μ * w₀ x|
              ≤ |Real.exp (w₀ x)| + |μ * w₀ x| := abs_sub _ _
            _ ≤ Real.exp C₀ + μ * C₀ := by
                rw [abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hμ]
                exact add_le_add (Real.exp_le_exp.mpr (abs_le.mp hw₀_a).2)
                  (mul_le_mul_of_nonneg_left hw₀_a hμ.le)
        have hQz : |entropyQTilde μ z| ≤ Real.exp M₁ + μ * M₁ := by
          rw [entropyQTilde_def]
          calc |Real.exp z - μ * z|
              ≤ |Real.exp z| + |μ * z| := abs_sub _ _
            _ ≤ Real.exp M₁ + μ * M₁ := by
                rw [abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hμ]
                exact add_le_add (Real.exp_le_exp.mpr (abs_le.mp hz_le).2)
                  (mul_le_mul_of_nonneg_left hz_le hμ.le)
        linarith [abs_sub (entropyQTilde μ (w₀ x)) (entropyQTilde μ z)])
      (convex_segment (fullLogV v t x) 0)
      (left_mem_segment ℝ (fullLogV v t x) 0)
      (right_mem_segment ℝ (fullLogV v t x) 0)
    simp only [Real.norm_eq_abs, h0, zero_sub, abs_neg] at hmvt
    have hmul := mul_le_mul_of_nonneg_left (hw_bd t ht x)
      (by positivity : 0 ≤ Real.exp C₀ + μ * C₀ + Real.exp M₁ + μ * M₁)
    dsimp only [M_Φ]
    linarith
  have hΦ_anti_t : ∀ t ≥ 0, ∀ x, Φ (t + τ) x ≤ Φ t x := fun t ht x ↦ by
    apply monotone_phiAux μ w₀ x
    rw [h.1.1.fullLogV_eq_sub_integral hv₀_pos (by linarith [hτ.1] : 0 ≤ t + τ) x,
      h.1.1.fullLogV_eq_sub_integral hv₀_pos ht x]
    have hsplit : (∫ s in (0 : ℝ)..(t + τ), u s x) =
        (∫ s in (0 : ℝ)..t, u s x) + ∫ s in t..(t + τ), u s x :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((h.1.1.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
          (s := Icc 0 t) fun s hs ↦ ⟨hs.1, mem_univ x⟩).intervalIntegrable_of_Icc ht)
        ((h.1.1.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
          (s := Icc t (t + τ)) fun s hs ↦ ⟨ht.trans hs.1, mem_univ x⟩).intervalIntegrable_of_Icc
          (by linarith [hτ.1]))).symm
    have htail_nn : 0 ≤ ∫ s in t..(t + τ), u s x :=
      intervalIntegral.integral_nonneg (by linarith [hτ.1]) fun s hs ↦
        h.1.1.nonneg_u hε (fun z ↦ (hu₀_bd z).1.le) s (ht.trans hs.1) x
    have hmono_int : (∫ s in (0 : ℝ)..t, u s x) ≤ ∫ s in (0 : ℝ)..(t + τ), u s x := by
      linarith
    linarith
  have hΦ_cont : ContinuousOn (Function.uncurry Φ) (Ici 0 ×ˢ univ) :=
    h.continuousOn_phiAux_fullLogV hAssump
  have hΦ_diff_cont : ContinuousOn (fun p : ℝ × ℝ ↦ |Φ (p.1 + τ) p.2 - Φ p.1 p.2|)
      (Icc 0 T ×ˢ Icc (-R) R) := by
    have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1 + τ, p.2)) :=
      (continuous_fst.add continuous_const).prodMk continuous_snd
    have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ Φ (p.1 + τ) p.2) (Icc 0 T ×ˢ Icc (-R) R) :=
      (hΦ_cont.comp hmap.continuousOn (s := Icc 0 T ×ˢ Icc (-R) R)
        fun p hp ↦ ⟨add_nonneg hp.1.1 hτ.1, mem_univ _⟩)
    exact (hc1.sub (hΦ_cont.mono (prod_mono Icc_subset_Ici_self (subset_univ _)))).abs
  have hfubini : (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, |Φ (t + τ) x - Φ t x|) =
      ∫ x in (-R)..R, ∫ t in (0 : ℝ)..T, |Φ (t + τ) x - Φ t x| := by
    have h_int_prod : IntegrableOn
        (Function.uncurry fun t x ↦ |Φ (t + τ) x - Φ t x|)
        (Ioc 0 T ×ˢ Ioc (-R) R) volume :=
      (hΦ_diff_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h_int_prod
    rw [intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    simp_rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      intervalIntegral.integral_of_le hT.le]
    exact MeasureTheory.integral_integral_swap h_int_prod
  have hslice_x : ∀ x ∈ Icc (-R) R,
      (∫ t in (0 : ℝ)..T, |Φ (t + τ) x - Φ t x|) ≤ 2 * M_Φ * τ := fun x _ ↦ by
    have hcongr : (∫ t in (0 : ℝ)..T, |Φ (t + τ) x - Φ t x|) =
        ∫ t in (0 : ℝ)..T, (Φ t x - Φ (t + τ) x) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le hT.le] at ht
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hΦ_anti_t t ht.1 x))]
    rw [hcongr]
    have hc_t : ContinuousOn (fun t ↦ Φ t x) (Icc 0 (T + 1)) :=
      hΦ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (s := Icc 0 (T + 1)) fun t ht ↦ ⟨ht.1, mem_univ x⟩
    have hc_tτ : ContinuousOn (fun t ↦ Φ (t + τ) x) (Icc 0 T) :=
      hΦ_cont.comp ((continuous_id.add continuous_const).prodMk continuous_const).continuousOn
        (s := Icc 0 T) fun t ht ↦ ⟨add_nonneg ht.1 hτ.1, mem_univ x⟩
    rcases le_or_gt τ T with hτT | hTτ
    · have hi0τ := (hc_t.mono (Icc_subset_Icc_right (by linarith [hτ.2]))).intervalIntegrable_of_Icc
        (μ := volume) hτ.1
      have hiτT := (hc_t.mono (Icc_subset_Icc hτ.1 (by linarith))).intervalIntegrable_of_Icc
        (μ := volume) hτT
      have hiTτ := (hc_t.mono (Icc_subset_Icc hT.le (by linarith [hτ.2]))).intervalIntegrable_of_Icc
        (μ := volume) (by linarith [hτ.1] : T ≤ T + τ)
      rw [intervalIntegral.integral_sub ((hc_t.mono (Icc_subset_Icc_right (by linarith)))
            |>.intervalIntegrable_of_Icc hT.le) (hc_tτ.intervalIntegrable_of_Icc hT.le),
        intervalIntegral.integral_comp_add_right (fun s ↦ Φ s x) τ, zero_add,
        ← intervalIntegral.integral_add_adjacent_intervals hi0τ hiτT,
        ← intervalIntegral.integral_add_adjacent_intervals hiτT hiTτ]
      have hb1 : (∫ t in (0 : ℝ)..τ, Φ t x) ≤ M_Φ * τ := by
        have hm := intervalIntegral.integral_mono_on (μ := volume) hτ.1 hi0τ
          intervalIntegrable_const fun t ht ↦ (abs_le.mp (hΦ_bd t ht.1 x)).2
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm; linarith
      have hb2 : -(∫ t in T..(T + τ), Φ t x) ≤ M_Φ * τ := by
        have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith [hτ.1] : T ≤ T + τ)
          intervalIntegrable_const hiTτ fun t ht ↦ (abs_le.mp (hΦ_bd t (hT.le.trans ht.1) x)).1
        rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hm; linarith
      linarith
    · have hm := intervalIntegral.integral_mono_on (μ := volume) hT.le
        (((hc_t.mono (Icc_subset_Icc_right (by linarith))).sub hc_tτ).intervalIntegrable_of_Icc
          hT.le)
        (intervalIntegrable_const (c := 2 * M_Φ)) fun t ht ↦ by
          dsimp only [Pi.sub_apply]
          linarith [(abs_le.mp (hΦ_bd t ht.1 x)).1, (abs_le.mp (hΦ_bd t ht.1 x)).2,
            (abs_le.mp (hΦ_bd (t + τ) (add_nonneg ht.1 hτ.1) x)).1,
            (abs_le.mp (hΦ_bd (t + τ) (add_nonneg ht.1 hτ.1) x)).2]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
      dsimp only [Pi.sub_apply] at hm; nlinarith [hTτ.le]
  have ht_cont_x :
      ContinuousOn (fun x ↦ ∫ t in (0 : ℝ)..T, |Φ (t + τ) x - Φ t x|) (Icc (-R) R) := by
    intro x hx
    obtain ⟨M_d, hM_d⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc 0 T ×ˢ Icc (-R) R)).exists_bound_of_continuousOn hΦ_diff_cont
    have hcl : ∀ y : ℝ, max (min y R) (-R) ∈ Icc (-R) R :=
      fun y ↦ ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩
    have hdom := intervalIntegral.continuousAt_of_dominated_interval (μ := volume) (x₀ := x)
      (F := fun y t ↦ |Φ (t + τ) (max (min y R) (-R)) - Φ t (max (min y R) (-R))|)
      (Eventually.of_forall fun y ↦ (Set.uIoc_of_le hT.le).symm ▸
        ((hΦ_diff_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (s := Icc 0 T) fun t ht ↦ ⟨ht, hcl y⟩).aestronglyMeasurable
          measurableSet_Icc).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (Eventually.of_forall fun y ↦ ae_of_all _ fun t ht ↦
        (mem_Ioc.mp (Set.uIoc_of_le hT.le ▸ ht)).elim fun h1 h2 ↦
          (Real.norm_eq_abs _).trans_le (hM_d (t, max (min y R) (-R)) ⟨⟨h1.le, h2⟩, hcl y⟩))
      intervalIntegrable_const
      (ae_of_all _ fun t ht ↦
        (mem_Ioc.mp (Set.uIoc_of_le hT.le ▸ ht)).elim fun h1 h2 ↦
          (hΦ_diff_cont.comp_continuous
            (continuous_const.prodMk ((continuous_id.min continuous_const).max continuous_const))
            fun y ↦ ⟨⟨h1.le, h2⟩, hcl y⟩).continuousAt)
    have hcongr_eq : EqOn (fun y ↦ ∫ t in (0 : ℝ)..T, |Φ (t + τ) y - Φ t y|)
        (fun y ↦ ∫ t in (0 : ℝ)..T, |Φ (t + τ) (max (min y R) (-R)) - Φ t (max (min y R) (-R))|)
        (Icc (-R) R) := fun y hy ↦ by simp only [min_eq_left hy.2, max_eq_left hy.1]
    exact (hdom.continuousWithinAt).congr hcongr_eq (hcongr_eq hx)
  rw [hfubini]
  have hm_x := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -R ≤ R)
    (ht_cont_x.intervalIntegrable_of_Icc (by linarith)) intervalIntegrable_const hslice_x
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show (R - -R) * (2 * M_Φ * τ) = 4 * R * M_Φ * τ by ring] at hm_x
  nlinarith [hτ.1]
end
end Papers.arxiv_2209_00100
