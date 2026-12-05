module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Niccolò Pilloni and Claudio Saccon, "On an analytical method for the satellite problem revisited",
arXiv:2212.14243 (v1), https://arxiv.org/abs/2212.14243. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2212_14243.SatelliteTorus
public import Papers.arxiv_2212_14243.VonZeipel

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Directional Line-Integral Solver for the Homological Equation

Formalization (under standard Lean axioms) of the directional line-integral homological solver
in Section 3 (lines 548–588) of Niccolò Pilloni and Claudio Saccon, *"On an analytical method for
the satellite problem revisited"*, `arXiv:2212.14243v1`
(`Satellite_revisited.tex`).

## Main declarations

- `paperLineIntegral` and `vonZeipel_lineIntegral_typo_counterexample` (witnessing that the
  printed integrand in lines 560–585 does not solve `\label{condition-B-P1}`).
- `homologicalLineSol`, `hasDerivAt_homologicalLineSol_dir`, `inner_gradient_homologicalLineSol`,
  `homologicalLineSol_periodicPart`, `vonZeipel_order1_of_homologicalLineSol`, and
  `homologicalLineSol_cos_witness` (repaired directional line-integral solver).

## Formalization Notes (`arXiv:2212.14243v1`)

- Lines 560–585 write $q - (1 - t)(\hat{w}(P)\cdot q)\hat{w}(P)$ instead of
  $q - ((\hat{w}(P)\cdot q) - t)\hat{w}(P)$ (`vonZeipel_lineIntegral_typo_counterexample`).
-/

namespace Papers.arxiv_2212_14243

open Set Filter Topology MeasureTheory
open scoped Real InnerProductSpace ContDiff Gradient Interval

@[expose] public section
noncomputable section

local notation "Euc " d:max => EuclideanSpace ℝ (Fin d)

/-! ### Section 3: Line-Integral Homological Solver and Statement Discrepancy -/

section HomologicalSolver

variable {N : ℕ}

/-- Literal line-integral expression written in lines 559–585 of `arXiv:2212.14243v1`:
$-\frac{1}{\|w\|} \int_0^{\langle q, \hat{w} \rangle} f(q - (1 - t)\langle \hat{w}, q \rangle
\hat{w})\,dt$. -/
def paperLineIntegral (w : Euc N) (f : Euc N → ℝ) (q : Euc N) : ℝ :=
  -(‖w‖)⁻¹ * ∫ t in (0 : ℝ)..⟪q, (‖w‖)⁻¹ • w⟫_ℝ,
    f (q - ((1 - t) * ⟪(‖w‖)⁻¹ • w, q⟫_ℝ) • ((‖w‖)⁻¹ • w))

lemma paperLineIntegral_def (w : Euc N) (f : Euc N → ℝ) (q : Euc N) :
    paperLineIntegral w f q = -(‖w‖)⁻¹ * ∫ t in (0 : ℝ)..⟪q, (‖w‖)⁻¹ • w⟫_ℝ,
      f (q - ((1 - t) * ⟪(‖w‖)⁻¹ • w, q⟫_ℝ) • ((‖w‖)⁻¹ • w)) := rfl

/-- **Erratum witness for the line-integral homological formula** (lines 559–585 of
`arXiv:2212.14243v1`): in dimension $N = 1$ with $w = e_0$, $f(q) = \cos(q_0)$, and
$q_0 = \sqrt{\pi / 2} \, e_0$, the directional derivative of `paperLineIntegral w f` along $w$ is
strictly positive ($2 / \pi > 0$) while $-f(q_0) < 0$. -/
theorem vonZeipel_lineIntegral_typo_counterexample :
    let w : Euc 1 := WithLp.toLp 2 ![1]
    let f : Euc 1 → ℝ := fun q ↦ Real.cos (q.ofLp 0)
    let q₀ : Euc 1 := WithLp.toLp 2 ![Real.sqrt (Real.pi / 2)]
    ‖w‖ = 1 ∧ Continuous f ∧ Dynamics.IsTwoPiPeriodic f ∧ Dynamics.torusMeanV f = 0 ∧
      0 < deriv (fun s : ℝ ↦ paperLineIntegral w f (q₀ + s • w)) 0 ∧ -f q₀ < 0 ∧
      deriv (fun s : ℝ ↦ paperLineIntegral w f (q₀ + s • w)) 0 ≠ -f q₀ := by
  intro w f q₀
  have hw_norm : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [w]
    nlinarith [norm_nonneg w]
  have hf_cont : Continuous f :=
    Real.continuous_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hf_per : Dynamics.IsTwoPiPeriodic f := fun θ k ↦ by
    have hcoord : (θ + Dynamics.twoPiLatticeVec k).ofLp 0 =
        θ.ofLp 0 + (k 0 : ℝ) * (2 * Real.pi) := by simp [mul_comm]
    dsimp only [f]; rw [hcoord, Real.cos_add_int_mul_two_pi]
  have hf_mean : Dynamics.torusMeanV f = 0 := by
    rw [torusMeanV_fin_one_eq_intervalIntegral hf_cont hf_per]
    have hint : ∫ q in (0 : ℝ)..(2 * Real.pi), f (WithLp.toLp 2 ![q]) = 0 := by
      simp only [f, Matrix.cons_val_zero]
      have hderiv : ∀ q ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt Real.sin (Real.cos q) q :=
        fun q _ ↦ Real.hasDerivAt_sin q
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Real.continuous_cos.intervalIntegrable _ _),
        Real.sin_two_pi, Real.sin_zero, sub_self]
    rw [hint, smul_zero]
  set x₀ : ℝ := Real.sqrt (Real.pi / 2)
  have hx₀_pos : 0 < x₀ := Real.sqrt_pos.mpr Real.pi_div_two_pos
  have hx₀_sq : x₀ ^ 2 = Real.pi / 2 := Real.sq_sqrt Real.pi_div_two_pos.le
  have hx₀_lt : x₀ < Real.pi / 2 := by
    have h1 : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    nlinarith [hx₀_sq, hx₀_pos]
  have hclosed : ∀ s : ℝ, x₀ + s ≠ 0 →
      paperLineIntegral w f (q₀ + s • w) = -(Real.sin ((x₀ + s) ^ 2) / (x₀ + s)) := fun s hs ↦ by
    rw [paperLineIntegral_def, hw_norm, inv_one, one_smul]
    have hinner : ⟪q₀ + s • w, w⟫_ℝ = x₀ + s := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [q₀, w, x₀]
    have hinner' : ⟪w, q₀ + s • w⟫_ℝ = x₀ + s := by rw [real_inner_comm, hinner]
    rw [hinner, hinner']
    have hint_eq : ∫ t in (0 : ℝ)..(x₀ + s), f ((q₀ + s • w) - ((1 - t) * (x₀ + s)) • w) =
        ∫ t in (0 : ℝ)..(x₀ + s), Real.cos ((x₀ + s) * t) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        simp only [f, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, q₀, w, Matrix.cons_val_zero, x₀]
        congr 1; ring
    rw [hint_eq]
    have hprim : ∀ t ∈ Set.uIcc (0 : ℝ) (x₀ + s),
        HasDerivAt (fun u : ℝ ↦ Real.sin ((x₀ + s) * u) / (x₀ + s))
          (Real.cos ((x₀ + s) * t)) t := fun t _ ↦
      (((Real.hasDerivAt_sin ((x₀ + s) * t)).comp t
        ((hasDerivAt_id' t).const_mul (x₀ + s))).div_const (x₀ + s)).congr_deriv
        (by field_simp [hs])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp only [mul_zero, Real.sin_zero, zero_div, sub_zero, ← sq]; ring
  have hev : (fun s : ℝ ↦ paperLineIntegral w f (q₀ + s • w)) =ᶠ[𝓝 0]
      fun s ↦ -(Real.sin ((x₀ + s) ^ 2) / (x₀ + s)) := by
    filter_upwards [(isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds
      (by simpa using hx₀_pos.ne')] with s hs using hclosed s hs
  have hderiv_closed : HasDerivAt (fun s : ℝ ↦ -(Real.sin ((x₀ + s) ^ 2) / (x₀ + s)))
      (Real.sin (x₀ ^ 2) / x₀ ^ 2 - 2 * Real.cos (x₀ ^ 2)) 0 := by
    have hu : HasDerivAt (fun s : ℝ ↦ x₀ + s) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add x₀
    have hsq : HasDerivAt (fun s : ℝ ↦ (x₀ + s) ^ 2) (2 * x₀) 0 :=
      (hu.pow 2).congr_deriv (by ring)
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin ((x₀ + s) ^ 2))
        (Real.cos (x₀ ^ 2) * (2 * x₀)) 0 := by
      simpa only [Function.comp_def, add_zero] using
        (Real.hasDerivAt_sin ((x₀ + 0) ^ 2)).comp (0 : ℝ) hsq
    refine (hsin.div hu (by simpa using hx₀_pos.ne')).neg.congr_deriv ?_
    simp only [add_zero]; field_simp [hx₀_pos.ne']; ring
  have hderiv_val : deriv (fun s : ℝ ↦ paperLineIntegral w f (q₀ + s • w)) 0 = 2 / Real.pi := by
    rw [hev.deriv_eq, hderiv_closed.deriv, hx₀_sq, Real.sin_pi_div_two, Real.cos_pi_div_two]
    field_simp [Real.pi_pos.ne']; ring
  have hderiv_pos : 0 < deriv (fun s : ℝ ↦ paperLineIntegral w f (q₀ + s • w)) 0 := by
    rw [hderiv_val]; positivity
  have hneg_f : -f q₀ < 0 := by
    have hcos_pos : 0 < Real.cos x₀ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx₀_pos, Real.pi_div_two_pos], hx₀_lt⟩
    simpa [f, q₀, x₀] using neg_lt_zero.mpr hcos_pos
  exact ⟨hw_norm, hf_cont, hf_per, hf_mean, hderiv_pos, hneg_f, by linarith⟩

/-- **Repaired line-integral homological solver** (correcting lines 559–585 of
`arXiv:2212.14243v1`). -/
def homologicalLineSol (w : Euc N) (f : Euc N → ℝ) (q : Euc N) : ℝ :=
  -(‖w‖)⁻¹ * ∫ t in (0 : ℝ)..⟪q, (‖w‖)⁻¹ • w⟫_ℝ,
    f (q - (⟪q, (‖w‖)⁻¹ • w⟫_ℝ - t) • ((‖w‖)⁻¹ • w))

lemma homologicalLineSol_def (w : Euc N) (f : Euc N → ℝ) (q : Euc N) :
    homologicalLineSol w f q = -(‖w‖)⁻¹ * ∫ t in (0 : ℝ)..⟪q, (‖w‖)⁻¹ • w⟫_ℝ,
      f (q - (⟪q, (‖w‖)⁻¹ • w⟫_ℝ - t) • ((‖w‖)⁻¹ • w)) := rfl

/-- Directional derivative of `homologicalLineSol w f` along $w$: for $w \neq 0$ and continuous
$f : \mathbb{R}^N \to \mathbb{R}$, $\left.\frac{d}{ds}\right|_{s=0} S_1(q + s w) = -f(q)$. -/
theorem hasDerivAt_homologicalLineSol_dir {w : Euc N} (hw : w ≠ 0) {f : Euc N → ℝ}
    (hf : Continuous f) (q : Euc N) :
    HasDerivAt (fun s : ℝ ↦ homologicalLineSol w f (q + s • w)) (-f q) 0 := by
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set wHat : Euc N := (‖w‖)⁻¹ • w
  have hwHat_norm : ⟪w, wHat⟫_ℝ = ‖w‖ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hwnorm.ne']
  set qPerp : Euc N := q - ⟪q, wHat⟫_ℝ • wHat
  have hshift : ∀ s : ℝ, ⟪q + s • w, wHat⟫_ℝ = ⟪q, wHat⟫_ℝ + s * ‖w‖ := fun s ↦ by
    rw [inner_add_left, inner_smul_left, hwHat_norm]; simp only [starRingEnd_apply, star_trivial]
  have hbase : ∀ s t : ℝ, (q + s • w) - (⟪q + s • w, wHat⟫_ℝ - t) • wHat =
      qPerp + t • wHat := fun s t ↦ by
    have hsw : s • w = (s * ‖w‖) • wHat := by
      simp only [wHat, smul_smul]; congr 1; field_simp [hwnorm.ne']
    rw [hshift s, hsw]; simp only [qPerp, sub_smul, add_smul]; abel
  have hfun : (fun s : ℝ ↦ homologicalLineSol w f (q + s • w)) =
      fun s ↦ -(‖w‖)⁻¹ * ∫ t in (0 : ℝ)..(⟪q, wHat⟫_ℝ + s * ‖w‖), f (qPerp + t • wHat) := by
    funext s; rw [homologicalLineSol_def]
    simp only [show (‖w‖)⁻¹ • w = wHat from rfl, hshift s]; congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [← hshift s, hbase s t]
  rw [hfun]
  have hcont_g : Continuous (fun t : ℝ ↦ f (qPerp + t • wHat)) :=
    hf.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hftc : HasDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, f (qPerp + t • wHat))
      (f (qPerp + ⟪q, wHat⟫_ℝ • wHat)) (⟪q, wHat⟫_ℝ + 0 * ‖w‖) := by
    rw [zero_mul, add_zero]
    exact intervalIntegral.integral_hasDerivAt_right (hcont_g.intervalIntegrable _ _)
      (hcont_g.stronglyMeasurableAtFilter _ _) hcont_g.continuousAt
  have hlin : HasDerivAt (fun s : ℝ ↦ ⟪q, wHat⟫_ℝ + s * ‖w‖) ‖w‖ 0 :=
    ((hasDerivAt_id' (0 : ℝ)).mul_const ‖w‖).const_add ⟪q, wHat⟫_ℝ |>.congr_deriv (one_mul _)
  have hq : qPerp + ⟪q, wHat⟫_ℝ • wHat = q := sub_add_cancel _ _
  refine ((hftc.comp (0 : ℝ) hlin).const_mul (-(‖w‖)⁻¹)).congr_deriv ?_
  rw [hq]; field_simp [hwnorm.ne']

/-- **Gradient homological identity for `homologicalLineSol`**: if $w \neq 0$ and
$f : \mathbb{R}^N \to \mathbb{R}$ is $C^1$, then `homologicalLineSol w f` is differentiable at
every $q \in \mathbb{R}^N$ and satisfies
$\langle w, \nabla_q (\mathrm{homologicalLineSol}\,w\,f)(q) \rangle = -f(q)$. -/
theorem inner_gradient_homologicalLineSol {w : Euc N} (hw : w ≠ 0) {f : Euc N → ℝ}
    (hf : ContDiff ℝ 1 f) (q : Euc N) :
    DifferentiableAt ℝ (homologicalLineSol w f) q ∧
      ⟪w, gradient (homologicalLineSol w f) q⟫_ℝ = -f q := by
  set wHat : Euc N := (‖w‖)⁻¹ • w
  set F : Euc N × ℝ → ℝ := fun p ↦ f (p.1 - (⟪p.1, wHat⟫_ℝ - p.2) • wHat)
  have hF_cd : ContDiff ℝ 1 F :=
    hf.comp (contDiff_fst.sub (((contDiff_fst.inner ℝ contDiff_const).sub contDiff_snd).smul
      contDiff_const))
  set a : ℝ := ⟪q, wHat⟫_ℝ
  have hpart1 : DifferentiableAt ℝ (fun y : Euc N ↦ ∫ t in (0 : ℝ)..a, F (y, t)) q :=
    (hF_cd.parametric_intervalIntegral (a := 0) (b := a)).differentiable one_ne_zero q
  set G : Euc N × ℝ → ℝ := fun p ↦ (⟪p.1, wHat⟫_ℝ - a) * F (p.1, a + p.2 * (⟪p.1, wHat⟫_ℝ - a))
  have hG_cd : ContDiff ℝ 1 G := by
    have hdiff_cd : ContDiff ℝ 1 (fun p : Euc N × ℝ ↦ ⟪p.1, wHat⟫_ℝ - a) :=
      (contDiff_fst.inner ℝ contDiff_const).sub contDiff_const
    exact hdiff_cd.mul (hF_cd.comp (contDiff_fst.prodMk
      (contDiff_const.add (contDiff_snd.mul hdiff_cd))))
  have hpart2 : DifferentiableAt ℝ (fun y : Euc N ↦ ∫ u in (0 : ℝ)..1, G (y, u)) q :=
    (hG_cd.parametric_intervalIntegral (a := 0) (b := 1)).differentiable one_ne_zero q
  have hsplit : ∀ y : Euc N, homologicalLineSol w f y =
      -(‖w‖)⁻¹ * ((∫ t in (0 : ℝ)..a, F (y, t)) + ∫ u in (0 : ℝ)..1, G (y, u)) := fun y ↦ by
    rw [homologicalLineSol_def]; congr 1
    have hFcont : Continuous (fun t : ℝ ↦ F (y, t)) :=
      hF_cd.continuous.comp (continuous_const.prodMk continuous_id)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hFcont.intervalIntegrable 0 a) (hFcont.intervalIntegrable a ⟪y, wHat⟫_ℝ)]; congr 1
    have hsub := intervalIntegral.smul_integral_comp_mul_right
      (f := fun s : ℝ ↦ F (y, a + s)) (⟪y, wHat⟫_ℝ - a) (a := 0) (b := 1)
    simp only [zero_mul, one_mul, smul_eq_mul] at hsub
    rw [← intervalIntegral.integral_const_mul] at hsub
    have hshift_int := intervalIntegral.integral_comp_add_left
      (f := fun t : ℝ ↦ F (y, t)) a (a := 0) (b := ⟪y, wHat⟫_ℝ - a)
    simp only [add_zero, add_sub_cancel] at hshift_int; rw [← hshift_int, ← hsub]
  have hdiff : DifferentiableAt ℝ (homologicalLineSol w f) q := by
    rw [show homologicalLineSol w f = fun y ↦
      -(‖w‖)⁻¹ * ((∫ t in (0 : ℝ)..a, F (y, t)) + ∫ u in (0 : ℝ)..1, G (y, u)) from funext hsplit]
    exact (hpart1.add hpart2).const_mul _
  refine ⟨hdiff, ?_⟩
  have hline : HasDerivAt (fun s : ℝ ↦ q + s • w) w 0 :=
    ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add q |>.congr_deriv (one_smul ℝ w)
  have hdiff' : DifferentiableAt ℝ (homologicalLineSol w f) (q + (0 : ℝ) • w) := by simp [hdiff]
  have hdir_grad : HasDerivAt (fun s : ℝ ↦ homologicalLineSol w f (q + s • w))
      ⟪gradient (homologicalLineSol w f) q, w⟫_ℝ 0 := by
    simpa only [Function.comp_def, zero_smul, add_zero, InnerProductSpace.toDual_apply_apply]
      using hdiff'.hasGradientAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  rw [real_inner_comm]
  exact hdir_grad.unique (hasDerivAt_homologicalLineSol_dir hw hf.continuous q)

/-- **Secular/periodic split of `homologicalLineSol`** (repaired counterpart of lines 574–584 of
`arXiv:2212.14243v1`). -/
theorem homologicalLineSol_periodicPart {w : Euc N} {f : Euc N → Euc N → ℝ} {P : Euc N}
    (hfc : Continuous (f P)) (q : Euc N) :
    homologicalLineSol w (periodicPart f P) q =
      (secularPart f P / ‖w‖) * ⟪(‖w‖)⁻¹ • w, q⟫_ℝ + homologicalLineSol w (f P) q := by
  set wHat : Euc N := (‖w‖)⁻¹ • w; rw [homologicalLineSol_def, homologicalLineSol_def]
  have hcont : Continuous (fun t : ℝ ↦ f P (q - (⟪q, wHat⟫_ℝ - t) • wHat)) :=
    hfc.comp (continuous_const.sub ((continuous_const.sub continuous_id).smul continuous_const))
  simp_rw [periodicPart_def]
  rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, real_inner_comm wHat q]
  simp only [wHat]; ring

/-- **Solution of the first-order Von Zeipel condition via `homologicalLineSol`** (lines 548–588
of `arXiv:2212.14243v1`): if $w(P) = \nabla_p \mathcal{H}_0(P) \neq 0$,
$\mathcal{H}_{1,k}(P, \cdot)$ is $C^1$, $\mathcal{K}_{1,k}(P) =
[\mathcal{H}_{1,k}]_{\mathrm{sec}}(P)$,
and $S_{1,k}(P, q) = \mathrm{homologicalLineSol}\,w(P)\,(\mathcal{H}_{1,k,\mathrm{per}}(P,
\cdot))\,q$,
then the first-order Von Zeipel matching equation `\label{condition-B}` holds for all $q$. -/
theorem vonZeipel_order1_of_homologicalLineSol {M : ℕ} {H0 : Euc N → ℝ}
    {H1 : Euc N → Euc N → Fin M → ℝ} {K1 : Euc N → Fin M → ℝ} {P : Euc N} (k : Fin M)
    (hw : gradient H0 P ≠ 0)
    (hH1 : ContDiff ℝ 1 (fun q ↦ H1 P q k))
    (hK1 : K1 P k = secularPart (fun p q ↦ H1 p q k) P) :
    let S1 : Euc N → Euc N → Fin M → ℝ := fun p q j ↦
      homologicalLineSol (gradient H0 p) (periodicPart (fun p' q' ↦ H1 p' q' j) p) q
    ∀ q : Euc N, K1 P k =
      (∑ i : Fin N, partialDerivP H0 P i * partialDerivQ (fun p' q' ↦ S1 p' q' k) P q i) +
        H1 P q k := by
  intro S1
  refine vonZeipel_order1_of_homological (H0 := H0) (H1 := H1) (S1 := S1) (K1 := K1) (P := P)
    k hK1 fun q ↦ ?_
  have hper_cd : ContDiff ℝ 1 (periodicPart (fun p' q' ↦ H1 p' q' k) P) :=
    hH1.sub contDiff_const
  have hinner := (inner_gradient_homologicalLineSol hw hper_cd q).2
  have hsum_eq : ∑ i : Fin N, partialDerivP H0 P i *
      partialDerivQ (fun p' q' ↦ S1 p' q' k) P q i =
      ⟪gradient H0 P, gradient (S1 P · k) q⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hg0 : (gradient H0 P).ofLp i = partialDerivP H0 P i := by
      have h1 := EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := Fin N) (gradient H0 P) i
      rw [EuclideanSpace.basisFun_apply, real_inner_comm, inner_gradient_left] at h1
      exact h1.symm
    have hg1 : (gradient (S1 P · k) q).ofLp i = partialDerivQ (fun p' q' ↦ S1 p' q' k) P q i := by
      have h1 := EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := Fin N) (gradient (S1 P · k) q) i
      rw [EuclideanSpace.basisFun_apply, real_inner_comm, inner_gradient_left] at h1
      exact h1.symm
    rw [hg0, hg1, mul_comm]; rfl
  rw [hsum_eq]; exact hinner

/-- **Concrete non-vacuity witness for `homologicalLineSol`**: in dimension $N = 1$ with
$w = e_0$ and $f(q) = \cos(q_0)$, `homologicalLineSol w f q = -Real.sin (q.ofLp 0)` for every
$q \in \mathbb{R}^1$ and satisfies `inner_gradient_homologicalLineSol w f q`. -/
theorem homologicalLineSol_cos_witness :
    let w : Euc 1 := WithLp.toLp 2 ![1]
    let f : Euc 1 → ℝ := fun q ↦ Real.cos (q.ofLp 0)
    (∀ q : Euc 1, homologicalLineSol w f q = -Real.sin (q.ofLp 0)) ∧
    (∀ q : Euc 1, DifferentiableAt ℝ (homologicalLineSol w f) q ∧
      ⟪w, gradient (homologicalLineSol w f) q⟫_ℝ = -f q) := by
  intro w f
  have hw_norm : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [w]
    nlinarith [norm_nonneg w]
  have hw_ne : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw_norm; norm_num at hw_norm
  have hf_cd : ContDiff ℝ 1 f :=
    Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  refine ⟨fun q ↦ ?_, fun q ↦ inner_gradient_homologicalLineSol hw_ne hf_cd q⟩
  rw [homologicalLineSol_def, hw_norm, inv_one, one_smul]
  have hinner : ⟪q, w⟫_ℝ = q.ofLp 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [w]
  rw [hinner]
  have hint_eq : ∫ t in (0 : ℝ)..(q.ofLp 0), f (q - (q.ofLp 0 - t) • w) =
      ∫ t in (0 : ℝ)..(q.ofLp 0), Real.cos t :=
    intervalIntegral.integral_congr fun t _ ↦ by
      simp only [f, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        w, Matrix.cons_val_zero]
      congr 1; ring
  rw [hint_eq]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (q.ofLp 0), HasDerivAt Real.sin (Real.cos t) t :=
    fun t _ ↦ Real.hasDerivAt_sin t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Real.continuous_cos.intervalIntegrable _ _), Real.sin_zero, sub_zero]
  ring

end HomologicalSolver

end

end

end Papers.arxiv_2212_14243
