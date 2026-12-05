module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, Peter Richtárik, "Improved
   Stein Variational Gradient Descent with Importance Weights", arXiv:2210.00462 (v1),
   https://arxiv.org/abs/2210.00462. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00462.Defs
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Matrix Log-Determinant Bounds, SVGD Integration by Parts, and Mirror Descent

Foundational lemmas for *Improved Stein Variational Gradient Descent with Importance Weights*
(`arXiv:2210.00462v1`, Lukang Sun and Peter Richtárik):

1. `l2OpNorm_le_frobeniusNorm`: spectral operator norm bound $\|B\|_{op} \le \|B\|_F$
   (`iclr2023_conference.tex:143`).
2. `integral_fderiv_basisFun_eq_zero`, `integral_gradient_eq_zero`, and
   `kernelizedWassersteinGrad_eq_neg_integral`: integration by parts on $\mathbb{R}^d$ and the
   kernelized Wasserstein gradient identity (`\label{eq:svgdfloww}`,
   `iclr2023_conference.tex:179-182`).
3. `mirrorDescentStep_mem_stdSimplex`, `mirrorDescentStep_pos_of_pos`, and iterates:
   simplex invariance of entropic mirror descent (`\label{eq:mirror}`,
   `iclr2023_conference.tex:334-336`).
4. Lemma 2 (`\label{lem:2}`, `iclr2023_conference.tex:976-1061`): positive definiteness of
   $I + \epsilon(B + B^\top) + \epsilon^2 B B^\top$, the exact and simplified lower bounds on
   $\log |\det(I + \epsilon B)|$, the repaired upper bound
   $\epsilon \mathrm{tr}(B) + \frac{\epsilon^2}{2}\|B\|_F^2$, and compiling counterexamples
   refuting the reversed-sign upper bounds printed in Lemma 2.

## Source correspondence

* `iclr2023_conference.tex:143`: $\|B\|_{op} \le \|B\|_F$.
* `iclr2023_conference.tex:179-182` (`\label{eq:svgdfloww}`): integration by parts for $g_\rho$.
* `iclr2023_conference.tex:322-336` (`\label{eq:optimi}`, `\label{eq:mirror}`): simplex
  invariance of mirror descent.
* `iclr2023_conference.tex:976-1061` (`\label{lem:2}`): Lemma 2 and proof; see
  `README.md#formalization-notes` for discrepancy notes on Lemma 2's upper bounds
  (`iclr2023_conference.tex:976-989`), which omit the positive trace contribution
  $\frac{\epsilon}{2}\mathrm{tr}(\epsilon B B^\top) = +\frac{\epsilon^2}{2}\|B\|_F^2$ and apply
  an inverted norm bound, refuted by `errata_lem2_upper_scalar_counterexample` and
  `errata_lem2_upper_skew_counterexample`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2210_00462

/-! ### 1. Spectral Operator Norm vs. Frobenius Norm -/

section OperatorVsFrobenius

/-- The Euclidean spectral operator norm of a real matrix is bounded above by its Frobenius norm:
$\|B\|_{op} \le \|B\|_F$ (`iclr2023_conference.tex:143`). -/
theorem l2OpNorm_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) :
    l2OpNorm B ≤ frobeniusNorm B := by
  rw [l2OpNorm_eq_norm_toEuclideanLin]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobeniusNorm_nonneg B) fun x ↦ ?_
  have hnorm_lin :
      ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n) B).toContinuousLinearMap x‖ ^ 2 ≤
        (frobeniusNorm B * ‖x‖) ^ 2 := by
    have hsq :
        ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n) B).toContinuousLinearMap x‖ ^ 2 =
          ∑ i : m, (∑ j : n, B i j * x j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        PiLp.toLp_apply, Matrix.mulVec, dotProduct]
    have hxsq : ‖x‖ ^ 2 = ∑ j : n, x j ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x
    rw [hsq, mul_pow, frobeniusNorm_sq, hxsq, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ B i j) (fun j ↦ x j)
  exact le_of_sq_le_sq hnorm_lin (mul_nonneg (frobeniusNorm_nonneg B) (norm_nonneg x))

end OperatorVsFrobenius

/-! ### 2. Integration by Parts on $\mathbb{R}^d$ and SVGD Flow (`\label{eq:svgdfloww}`) -/

section IntegrationByParts

private theorem eq_zero_of_tendsto_of_infinite_measure {g : ℝ → ℝ} {L : ℝ} (hg : Integrable g)
    {l : Filter ℝ} (hl : Tendsto g l (𝓝 L))
    (hs_mem : ∀ c : ℝ, 0 < c → (∀ᶠ x in l, c ≤ ‖g x‖) →
      ∃ s : Set ℝ, MeasurableSet s ∧ volume s = ⊤ ∧ ∀ x ∈ s, c ≤ ‖g x‖) :
    L = 0 := by
  by_contra hne
  have hc : 0 < |L| / 2 := by positivity
  have hev : ∀ᶠ x in l, |L| / 2 ≤ ‖g x‖ := by
    filter_upwards [hl.eventually (Metric.ball_mem_nhds L hc)] with x hx
    rw [Real.dist_eq, abs_lt] at hx
    rw [Real.norm_eq_abs]
    rcases le_total 0 L with hL0 | hL0
    · rw [abs_of_nonneg hL0] at hx ⊢; linarith [le_abs_self (g x)]
    · rw [abs_of_nonpos hL0] at hx ⊢; linarith [neg_le_abs (g x)]
  rcases hs_mem (|L| / 2) hc hev with ⟨s, _, hvol, hbound⟩
  have hint_on : IntegrableOn (fun _ : ℝ ↦ |L| / 2) s volume :=
    Integrable.mono (hg.integrableOn (s := s)) aestronglyMeasurable_const (by
      filter_upwards [ae_restrict_mem ‹_›] with x hx
      rw [Real.norm_of_nonneg hc.le]; exact hbound x hx)
  rw [MeasureTheory.integrableOn_const_iff] at hint_on
  rcases hint_on with h0 | hlt
  · exact hc.ne' (eNorm_eq_zero.1 h0)
  · exact absurd hlt.not_ge (by simp [hvol])

private theorem tendsto_zero_of_integrable_of_integrable_deriv {g : ℝ → ℝ}
    (hg_diff : ContDiff ℝ 1 g) (hg : Integrable g) (hg' : Integrable (deriv g)) :
    Tendsto g atBot (𝓝 0) ∧ Tendsto g atTop (𝓝 0) := by
  have hcont : Continuous (deriv g) := hg_diff.continuous_deriv le_rfl
  have hftc : ∀ a b : ℝ, ∫ t in a..b, deriv g t = g b - g a := fun a b ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hg_diff.differentiable one_ne_zero x).hasDerivAt)
      (hcont.intervalIntegrable a b)
  have htop_lim : Tendsto g atTop (𝓝 (g 0 + ∫ t in Ioi (0 : ℝ), deriv g t)) := by
    have hsum := (tendsto_const_nhds (x := g 0) (f := (atTop : Filter ℝ))).add
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
        hg'.integrableOn tendsto_id)
    exact hsum.congr fun b ↦ by rw [id_eq, hftc 0 b]; ring
  have hbot_lim : Tendsto g atBot (𝓝 (g 0 - ∫ t in Iic (0 : ℝ), deriv g t)) := by
    have hsub := (tendsto_const_nhds (x := g 0) (f := (atBot : Filter ℝ))).sub
      (MeasureTheory.intervalIntegral_tendsto_integral_Iic (b := (0 : ℝ))
        hg'.integrableOn tendsto_id)
    exact hsub.congr fun a ↦ by rw [id_eq, hftc a 0]; ring
  have htop_zero : g 0 + ∫ t in Ioi (0 : ℝ), deriv g t = 0 :=
    eq_zero_of_tendsto_of_infinite_measure hg htop_lim
      (fun c _ hev ↦ let ⟨R, hR⟩ := eventually_atTop.1 hev
        ⟨Ici R, measurableSet_Ici, Real.volume_Ici, hR⟩)
  have hbot_zero : g 0 - ∫ t in Iic (0 : ℝ), deriv g t = 0 :=
    eq_zero_of_tendsto_of_infinite_measure hg hbot_lim
      (fun c _ hev ↦ let ⟨R, hR⟩ := eventually_atBot.1 hev
        ⟨Iic R, measurableSet_Iic, Real.volume_Iic, hR⟩)
  rw [htop_zero] at htop_lim
  rw [hbot_zero] at hbot_lim
  exact ⟨hbot_lim, htop_lim⟩

private theorem insertNth_toLp_eq_add_smul {n : ℕ} (i : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) :
    WithLp.toLp 2 (Fin.insertNth i t y) =
      WithLp.toLp 2 (Fin.insertNth i 0 y) + t • EuclideanSpace.basisFun (Fin (n + 1)) ℝ i := by
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply,
    PiLp.single_apply]
  by_cases hj : j = i
  · subst hj; simp [Fin.insertNth_apply_same]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [Fin.insertNth_apply_succAbove, hj]

/-- Integration by parts along standard basis vector `i` on `EuclideanSpace ℝ (Fin d)`:
$\int_{\mathbb{R}^d} \partial_i h(x)\,dx = 0$ for any $C^1$ integrable function $h$ with
integrable partial derivative. -/
theorem integral_fderiv_basisFun_eq_zero {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 1 h)
    (hint : Integrable h) (i : Fin d)
    (hderiv : Integrable (fun x ↦ fderiv ℝ h x (EuclideanSpace.basisFun (Fin d) ℝ i))) :
    ∫ x, fderiv ℝ h x (EuclideanSpace.basisFun (Fin d) ℝ i) = 0 := by
  rcases d with _ | n
  · exact Fin.elim0 i
  · let e₁ : (Fin (n + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
      MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
    let e₂ : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
    let e : ℝ × (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) := e₂.trans e₁
    have he_mp : MeasurePreserving e volume volume :=
      (PiLp.volume_preserving_toLp (Fin (n + 1))).comp
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
    have h_comp_int : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ h (e p)) volume :=
      he_mp.integrable_comp_of_integrable hint
    have hd_comp_int : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
        fderiv ℝ h (e p) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)) volume :=
      he_mp.integrable_comp_of_integrable hderiv
    have h_ae_h := (MeasureTheory.integrable_prod_iff'
      h_comp_int.aestronglyMeasurable).1 h_comp_int |>.1
    have h_ae_hd := (MeasureTheory.integrable_prod_iff'
      hd_comp_int.aestronglyMeasurable).1 hd_comp_int |>.1
    rw [← he_mp.integral_comp' (fun x ↦ fderiv ℝ h x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)),
      MeasureTheory.Measure.volume_eq_prod ℝ (Fin n → ℝ),
      MeasureTheory.integral_prod_symm _ (by
        rwa [← MeasureTheory.Measure.volume_eq_prod ℝ (Fin n → ℝ)])]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h_ae_h, h_ae_hd] with y hy_h hy_hd
    let g : ℝ → ℝ := fun t ↦ h (e (t, y))
    have hlin : (fun s : ℝ ↦ e (s, y)) = fun s ↦ WithLp.toLp 2 (Fin.insertNth i 0 y) +
        s • EuclideanSpace.basisFun (Fin (n + 1)) ℝ i := by
      ext s j; exact congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v j)
        (insertNth_toLp_eq_add_smul i s y)
    have hg_slice : ∀ t : ℝ, HasDerivAt g
        (fderiv ℝ h (e (t, y)) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)) t := fun t ↦ by
      have hφ : HasDerivAt (fun s ↦ e (s, y)) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) t := by
        rw [hlin]
        simpa using ((hasDerivAt_id t).smul_const
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)).const_add
          (WithLp.toLp 2 (Fin.insertNth i 0 y))
      exact (hh.differentiable one_ne_zero (e (t, y))).hasFDerivAt.comp_hasDerivAt t hφ
    have hg_c1 : ContDiff ℝ 1 g := by
      refine hh.comp ?_
      rw [hlin]
      exact contDiff_const.add (contDiff_id.smul contDiff_const)
    have hy_hd' : Integrable (deriv g) := by
      rw [show deriv g = fun t ↦ fderiv ℝ h (e (t, y))
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) from funext fun t ↦ (hg_slice t).deriv]
      exact hy_hd
    obtain ⟨hbot, htop⟩ := tendsto_zero_of_integrable_of_integrable_deriv hg_c1 hy_h hy_hd'
    simpa using MeasureTheory.integral_of_hasDerivAt_of_tendsto hg_slice hy_hd hbot htop

/-- Divergence / gradient integration by parts on $\mathbb{R}^d$:
$\int_{\mathbb{R}^d} \nabla h(x)\,dx = 0$ for any $C^1$ integrable scalar function $h$ with
integrable gradient. -/
theorem integral_gradient_eq_zero {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 1 h)
    (hint : Integrable h) (hgrad : Integrable (gradient h)) :
    ∫ x, gradient h x = 0 := by
  ext i
  have hinner_id : (fun x ↦ ⟪EuclideanSpace.basisFun (Fin d) ℝ i, gradient h x⟫_ℝ) =
      fun x ↦ fderiv ℝ h x (EuclideanSpace.basisFun (Fin d) ℝ i) := by
    ext x; rw [real_inner_comm, inner_gradient_left]
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.basisFun (Fin d) ℝ i)
  have hderiv_int : Integrable (fun x ↦ fderiv ℝ h x (EuclideanSpace.basisFun (Fin d) ℝ i)) := by
    simpa [L, hinner_id] using L.integrable_comp hgrad
  have h0 : ∫ x, L (gradient h x) = 0 := by
    simpa [L, hinner_id] using integral_fderiv_basisFun_eq_zero hh hint i hderiv_int
  have hcomm : L (∫ x, gradient h x) = 0 := by rw [← L.integral_comp_comm hgrad, h0]
  have hcoord : (∫ x, gradient h x) i = 0 := by
    simpa [L, EuclideanSpace.inner_single_left] using hcomm
  simpa using hcoord

private theorem isSmoothProbDensity_c1 {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSmoothProbDensity p) : ContDiff ℝ 1 p :=
  ((isSmoothProbDensity_def p).1 hp).1

private theorem isSmoothProbDensity_pos {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSmoothProbDensity p) (x : EuclideanSpace ℝ (Fin d)) : 0 < p x :=
  ((isSmoothProbDensity_def p).1 hp).2.1 x

private theorem gradient_mul_of_differentiableAt {d : ℕ}
    {c p : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hc : DifferentiableAt ℝ c y) (hp : DifferentiableAt ℝ p y) :
    gradient (fun z ↦ c z * p z) y = c y • gradient p y + p y • gradient c y := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (hc.hasFDerivAt).mul hp.hasFDerivAt using 1
  simp [map_add, map_smul, toDual_gradient]

private theorem gradient_log_of_pos {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hp : DifferentiableAt ℝ p y) (hp_pos : 0 < p y) :
    gradient (fun z ↦ Real.log (p z)) y = (p y)⁻¹ • gradient p y := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (hp.hasFDerivAt).log hp_pos.ne' using 1
  simp [map_smul, toDual_gradient]

private theorem logRatioGrad_eq_sub {d : ℕ}
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (y : EuclideanSpace ℝ (Fin d)) :
    logRatioGrad ρ π y =
      (ρ y)⁻¹ • gradient ρ y - gradient (fun z ↦ Real.log (π z)) y := by
  rw [logRatioGrad_def]
  have heq : (fun z ↦ Real.log (ρ z / π z)) = fun z ↦ Real.log (ρ z) - Real.log (π z) := by
    ext z; exact Real.log_div (isSmoothProbDensity_pos hρ z).ne' (isSmoothProbDensity_pos hπ z).ne'
  rw [heq]
  have hd1 := (hρ.differentiable y).log (isSmoothProbDensity_pos hρ y).ne'
  have hd2 := (hπ.differentiable y).log (isSmoothProbDensity_pos hπ y).ne'
  have hgrad_sub : gradient (fun z ↦ Real.log (ρ z) - Real.log (π z)) y =
      gradient (fun z ↦ Real.log (ρ z)) y - gradient (fun z ↦ Real.log (π z)) y := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hd1.hasFDerivAt.sub hd2.hasFDerivAt using 1
    simp [map_sub, toDual_gradient]
  rw [hgrad_sub, gradient_log_of_pos (hρ.differentiable y) (isSmoothProbDensity_pos hρ y)]

/-- Integration-by-parts representation of the kernelized Wasserstein gradient of KL divergence
(`\label{eq:svgdfloww}`, `iclr2023_conference.tex:180-182`):
$g_\rho(x) = -\int \left[\nabla\log\pi(y)\, k(x,y) + \nabla_y k(x,y)\right]\,d\rho(y)$. -/
theorem kernelizedWassersteinGrad_eq_neg_integral {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (x : EuclideanSpace ℝ (Fin d))
    (hk_c1 : ContDiff ℝ 1 (k x))
    (hk_int : Integrable (fun y ↦ k x y * ρ y))
    (hk_grad_int : Integrable (fun y ↦ ρ y • gradient (k x) y))
    (hπ_grad_int : Integrable (fun y ↦ (k x y * ρ y) • gradient (fun z ↦ Real.log (π z)) y))
    (hprod_grad_int : Integrable (fun y ↦ gradient (fun z ↦ k x z * ρ z) y)) :
    kernelizedWassersteinGrad k ρ π x =
      -∫ y, (k x y • gradient (fun z ↦ Real.log (π z)) y + gradient (k x) y)
        ∂(densityMeasure ρ) := by
  rw [kernelizedWassersteinGrad_def,
    integral_densityMeasure hρ.measurable (fun y ↦ (isSmoothProbDensity_pos hρ y).le),
    integral_densityMeasure hρ.measurable (fun y ↦ (isSmoothProbDensity_pos hρ y).le)]
  have hpt : (fun y ↦ ρ y • (k x y • logRatioGrad ρ π y)) =
      fun y ↦ gradient (fun z ↦ k x z * ρ z) y -
        (ρ y • (k x y • gradient (fun z ↦ Real.log (π z)) y + gradient (k x) y)) := by
    funext y
    rw [logRatioGrad_eq_sub hρ hπ y, smul_sub, smul_sub,
      gradient_mul_of_differentiableAt (hk_c1.differentiable one_ne_zero y) (hρ.differentiable y)]
    have hr_ne : ρ y ≠ 0 := (isSmoothProbDensity_pos hρ y).ne'
    calc
      ρ y • (k x y • ((ρ y)⁻¹ • gradient ρ y)) -
          ρ y • (k x y • gradient (fun z ↦ Real.log (π z)) y)
          = k x y • gradient ρ y - (k x y * ρ y) • gradient (fun z ↦ Real.log (π z)) y := by
            simp only [smul_smul]
            rw [mul_left_comm (ρ y) (k x y) (ρ y)⁻¹, mul_inv_cancel₀ hr_ne, mul_one,
              mul_comm (ρ y) (k x y)]
      _ = (k x y • gradient ρ y + ρ y • gradient (k x) y) -
            (ρ y • (k x y • gradient (fun z ↦ Real.log (π z)) y + gradient (k x) y)) := by
          rw [smul_add, smul_smul, mul_comm (ρ y) (k x y)]; abel
  have hrhs_int : Integrable
      (fun y ↦ ρ y • (k x y • gradient (fun z ↦ Real.log (π z)) y + gradient (k x) y)) := by
    have hsum : (fun y ↦ ρ y • (k x y • gradient (fun z ↦ Real.log (π z)) y + gradient (k x) y)) =
        fun y ↦ (k x y * ρ y) • gradient (fun z ↦ Real.log (π z)) y + ρ y • gradient (k x) y := by
      funext y; rw [smul_add, smul_smul, mul_comm]
    rw [hsum]; exact hπ_grad_int.add hk_grad_int
  have hzero : ∫ y, gradient (fun z ↦ k x z * ρ z) y = 0 :=
    integral_gradient_eq_zero (hk_c1.mul (isSmoothProbDensity_c1 hρ)) hk_int hprod_grad_int
  rw [hpt, integral_sub hprod_grad_int hrhs_int, hzero, zero_sub]

/-- Potential form of `\label{eq:svgdfloww}` when $\pi(y) = c e^{-V(y)}$ with $c > 0$. -/
theorem kernelizedWassersteinGrad_eq_neg_integral_potential {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ π V : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hc : 0 < c) (hV : ContDiff ℝ 1 V) (hπ_eq : ∀ y, π y = c * Real.exp (-V y))
    (x : EuclideanSpace ℝ (Fin d))
    (hk_c1 : ContDiff ℝ 1 (k x))
    (hk_int : Integrable (fun y ↦ k x y * ρ y))
    (hk_grad_int : Integrable (fun y ↦ ρ y • gradient (k x) y))
    (hV_grad_int : Integrable (fun y ↦ (k x y * ρ y) • gradient V y))
    (hprod_grad_int : Integrable (fun y ↦ gradient (fun z ↦ k x z * ρ z) y)) :
    kernelizedWassersteinGrad k ρ π x =
      -∫ y, (-(k x y • gradient V y) + gradient (k x) y) ∂(densityMeasure ρ) := by
  have hlogπ : ∀ y, gradient (fun z ↦ Real.log (π z)) y = -gradient V y := by
    intro y
    have heq : (fun z ↦ Real.log (π z)) = fun z ↦ Real.log c - V z := by
      ext z; rw [hπ_eq z, Real.log_mul hc.ne' (Real.exp_pos (-V z)).ne', Real.log_exp]; ring
    rw [heq]
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (hV.differentiable one_ne_zero y).hasFDerivAt.const_sub (Real.log c) using 1
    simp [map_neg, toDual_gradient]
  have hπ_grad_int : Integrable (fun y ↦ (k x y * ρ y) • gradient (fun z ↦ Real.log (π z)) y) := by
    rw [show (fun y ↦ (k x y * ρ y) • gradient (fun z ↦ Real.log (π z)) y) =
      fun y ↦ -((k x y * ρ y) • gradient V y) from funext fun y ↦ by rw [hlogπ y, smul_neg]]
    exact hV_grad_int.neg
  rw [kernelizedWassersteinGrad_eq_neg_integral hρ hπ x hk_c1 hk_int hk_grad_int hπ_grad_int
    hprod_grad_int]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [hlogπ y, smul_neg]

end IntegrationByParts

/-! ### 3. Mirror-Descent Simplex Invariance (`\label{eq:mirror}`) -/

section MirrorDescent

/-- One step of entropic mirror descent (`\label{eq:mirror}`, `iclr2023_conference.tex:335`)
maps the probability simplex `Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ ⇑t.weights)`
into itself. -/
theorem mirrorDescentStep_mem_stdSimplex {N : ℕ}
    (Kπ : Matrix (Fin N) (Fin N) ℝ) (r : ℝ)
    {ω : Fin N → ℝ}
    (hω : ω ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ ⇑t.weights)) :
    mirrorDescentStep Kπ r ω ∈
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ ⇑t.weights) := by
  rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff] at hω ⊢
  rcases hω with ⟨hnonneg, hsum⟩
  have hdenom_pos : 0 < ∑ l : Fin N, ω l * Real.exp (-r * (Kπ *ᵥ ω) l) := by
    by_cases hN : N = 0
    · subst hN; simp at hsum
    · have hex : ∃ i : Fin N, 0 < ω i := by
        by_contra hall
        push Not at hall
        have hzero : ∑ i : Fin N, ω i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
        linarith
      rcases hex with ⟨i₀, hi₀⟩
      have hterm_nonneg : ∀ l ∈ (Finset.univ : Finset (Fin N)),
          0 ≤ ω l * Real.exp (-r * (Kπ *ᵥ ω) l) := fun l _ ↦
        mul_nonneg (hnonneg l) (Real.exp_pos _).le
      exact lt_of_lt_of_le (mul_pos hi₀ (Real.exp_pos _))
        (Finset.single_le_sum hterm_nonneg (Finset.mem_univ i₀))
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [mirrorDescentStep_def]
    exact div_nonneg (mul_nonneg (hnonneg i) (Real.exp_pos _).le) hdenom_pos.le
  · rw [mirrorDescentStep_def]; dsimp only
    rw [← Finset.sum_div, div_self hdenom_pos.ne']

/-- Strictly positive simplex weights remain strictly positive after `mirrorDescentStep`. -/
theorem mirrorDescentStep_pos_of_pos {N : ℕ}
    (Kπ : Matrix (Fin N) (Fin N) ℝ) (r : ℝ)
    {ω : Fin N → ℝ}
    (_hω : ω ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ ⇑t.weights))
    (hpos : ∀ i, 0 < ω i) :
    ∀ i, 0 < mirrorDescentStep Kπ r ω i := by
  intro i
  rw [mirrorDescentStep_def]; dsimp only
  have hnum_pos : 0 < ω i * Real.exp (-r * (Kπ *ᵥ ω) i) := mul_pos (hpos i) (Real.exp_pos _)
  have hdenom_pos : 0 < ∑ l : Fin N, ω l * Real.exp (-r * (Kπ *ᵥ ω) l) :=
    lt_of_lt_of_le hnum_pos (Finset.single_le_sum
      (f := fun l ↦ ω l * Real.exp (-r * (Kπ *ᵥ ω) l))
      (fun l _ ↦ mul_nonneg (hpos l).le (Real.exp_pos _).le) (Finset.mem_univ i))
  exact div_pos hnum_pos hdenom_pos

/-- Iterated mirror descent (`(mirrorDescentStep Kπ r)^[m]`) preserves the probability simplex. -/
theorem iterate_mirrorDescentStep_mem_stdSimplex {N : ℕ}
    (Kπ : Matrix (Fin N) (Fin N) ℝ) (r : ℝ) (m : ℕ)
    {ω : Fin N → ℝ}
    (hω : ω ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ ⇑t.weights)) :
    (mirrorDescentStep Kπ r)^[m] ω ∈
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ ⇑t.weights) := by
  induction m generalizing ω with
  | zero => simpa using hω
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact mirrorDescentStep_mem_stdSimplex Kπ r (ih hω)

/-- Iterated mirror descent preserves strict positivity on the probability simplex. -/
theorem iterate_mirrorDescentStep_pos_of_pos {N : ℕ}
    (Kπ : Matrix (Fin N) (Fin N) ℝ) (r : ℝ) (m : ℕ)
    {ω : Fin N → ℝ}
    (hω : ω ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ ⇑t.weights))
    (hpos : ∀ i, 0 < ω i) :
    ∀ i, 0 < (mirrorDescentStep Kπ r)^[m] ω i := by
  induction m generalizing ω with
  | zero => simpa using hpos
  | succ m ih =>
    intro i; rw [Function.iterate_succ_apply']
    exact mirrorDescentStep_pos_of_pos Kπ r
      (iterate_mirrorDescentStep_mem_stdSimplex Kπ r m hω) (ih hω hpos) i

end MirrorDescent

/-! ### 4. Lemma 2 (`\label{lem:2}`): Matrix Log-Determinant Bounds and Errata Counterexamples -/

section LemmaTwo

private noncomputable def symPart {n : Type*} [Fintype n] (ε : ℝ) (B : Matrix n n ℝ) :
    Matrix n n ℝ :=
  B + Bᵀ + ε • (B * Bᵀ)

private theorem symPart_isHermitian {n : Type*} [Fintype n] (ε : ℝ) (B : Matrix n n ℝ) :
    (symPart ε B).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  change (symPart ε B)ᵀ = symPart ε B
  simp only [symPart, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  rw [add_comm Bᵀ B]

private theorem one_add_smul_symPart {n : Type*} [Fintype n] [DecidableEq n]
    (ε : ℝ) (B : Matrix n n ℝ) :
    (1 : Matrix n n ℝ) + ε • symPart ε B =
      (1 : Matrix n n ℝ) + ε • (B + Bᵀ) + (ε ^ 2) • (B * Bᵀ) := by
  ext i j; simp [symPart]; ring

private theorem one_sub_neg_smul_symPart {n : Type*} [Fintype n] [DecidableEq n]
    (ε : ℝ) (B : Matrix n n ℝ) :
    (1 : Matrix n n ℝ) - (-ε) • symPart ε B =
      (1 : Matrix n n ℝ) + ε • (B + Bᵀ) + (ε ^ 2) • (B * Bᵀ) := by
  ext i j; simp [symPart]; ring

private theorem one_add_smul_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (ε : ℝ) (B : Matrix n n ℝ) :
    ((1 : Matrix n n ℝ) + ε • B) * ((1 : Matrix n n ℝ) + ε • B)ᵀ =
      (1 : Matrix n n ℝ) + ε • symPart ε B := by
  simp only [symPart, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_add, smul_smul, ← sq]
  abel

private theorem frobeniusNorm_symPart_le {n : Type*} [Fintype n]
    {ε : ℝ} (hε0 : 0 ≤ ε) (B : Matrix n n ℝ) (hε : 3 * ε * frobeniusNorm B < 1) :
    frobeniusNorm (symPart ε B) ≤ 3 * frobeniusNorm B := by
  have hB : 0 ≤ frobeniusNorm B := frobeniusNorm_nonneg B
  have hεB_le : ε * frobeniusNorm B ≤ 1 := by nlinarith
  have h1 := frobeniusNorm_add_le (B + Bᵀ) (ε • (B * Bᵀ))
  have h2 := frobeniusNorm_add_le B Bᵀ
  have h3 : frobeniusNorm (ε • (B * Bᵀ)) ≤ ε * (frobeniusNorm B * frobeniusNorm B) := by
    rw [frobeniusNorm_smul, abs_of_nonneg hε0]
    refine mul_le_mul_of_nonneg_left ?_ hε0
    simpa [frobeniusNorm_transpose] using frobeniusNorm_mul_le B Bᵀ
  rw [symPart]
  calc
    frobeniusNorm (B + Bᵀ + ε • (B * Bᵀ))
        ≤ frobeniusNorm B + frobeniusNorm B + ε * (frobeniusNorm B * frobeniusNorm B) := by
          linarith [h1, h2, h3, frobeniusNorm_transpose B]
    _ = 2 * frobeniusNorm B + (ε * frobeniusNorm B) * frobeniusNorm B := by ring
    _ ≤ 2 * frobeniusNorm B + 1 * frobeniusNorm B := by gcongr
    _ = 3 * frobeniusNorm B := by ring

private theorem sum_eigenvalues_sq_symPart {n : Type*} [Fintype n] [DecidableEq n]
    (ε : ℝ) (B : Matrix n n ℝ) :
    ∑ i : n, (symPart_isHermitian ε B).eigenvalues i ^ 2 = frobeniusNorm (symPart ε B) ^ 2 := by
  have htr : (symPart ε B ^ 2).trace = ∑ i : n, (symPart_isHermitian ε B).eigenvalues i ^ 2 := by
    simpa using (symPart_isHermitian ε B).trace_pow_eq_sum_eigenvalues_pow 2
  rw [← htr, sq, ← trace_mul_transpose_eq_frobeniusNorm_sq (symPart ε B),
    Matrix.isHermitian_iff_isSymm.mp (symPart_isHermitian ε B)]

private theorem abs_eigenvalue_symPart_le {n : Type*} [Fintype n] [DecidableEq n]
    {ε : ℝ} (hε0 : 0 ≤ ε) (B : Matrix n n ℝ) (hε : 3 * ε * frobeniusNorm B < 1) (i : n) :
    |(symPart_isHermitian ε B).eigenvalues i| ≤ 3 * frobeniusNorm B := by
  have hle : (symPart_isHermitian ε B).eigenvalues i ^ 2 ≤
      ∑ j : n, (symPart_isHermitian ε B).eigenvalues j ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ (symPart_isHermitian ε B).eigenvalues j ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [sum_eigenvalues_sq_symPart] at hle
  have hsq : (symPart_isHermitian ε B).eigenvalues i ^ 2 ≤ (3 * frobeniusNorm B) ^ 2 :=
    hle.trans (pow_le_pow_left₀ (frobeniusNorm_nonneg _) (frobeniusNorm_symPart_le hε0 B hε) 2)
  exact abs_le.2 (abs_le_of_sq_le_sq' hsq (mul_nonneg (by norm_num) (frobeniusNorm_nonneg B)))

private theorem trace_symPart {n : Type*} [Fintype n] (ε : ℝ) (B : Matrix n n ℝ) :
    (symPart ε B).trace = 2 * B.trace + ε * frobeniusNorm B ^ 2 := by
  rw [symPart, Matrix.trace_add, Matrix.trace_add, Matrix.trace_transpose,
    Matrix.trace_smul, smul_eq_mul, trace_mul_transpose_eq_frobeniusNorm_sq]
  ring

private theorem log_one_add_ge_of_neg_le {r u : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hu : -r ≤ u) :
    u - u ^ 2 / (2 * (1 - r)) ≤ Real.log (1 + u) := by
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + x) - x + x ^ 2 / (2 * (1 - r))
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  have hderiv : ∀ x ∈ Ioi (-1 : ℝ),
      HasDerivAt f (x * (x + r) / ((1 - r) * (1 + x))) x := by
    intro x hx
    have hx1 : 0 < 1 + x := by linarith [mem_Ioi.1 hx]
    have hd1 : HasDerivAt (fun t ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log hx1.ne'
    have hd2 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
    have hd3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * (1 - r))) (x / (1 - r)) x := by
      convert (hasDerivAt_pow 2 x).div_const (2 * (1 - r)) using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp [h1r.ne']
    convert (hd1.sub hd2).add hd3 using 1
    field_simp [h1r.ne', hx1.ne']; ring
  have hf_cont : ContinuousOn f (Ici (-r)) := fun x hx ↦
    ((hderiv x (mem_Ioi.2 (by linarith [mem_Ici.1 hx]))).continuousAt).continuousWithinAt
  have hf_diff : DifferentiableOn ℝ f (Ioi (-r)) := fun x hx ↦
    (hderiv x (mem_Ioi.2 (by linarith [mem_Ioi.1 hx]))).differentiableAt.differentiableWithinAt
  have hf_antitone : AntitoneOn f (Icc (-r) 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (-r) 0)
      (hf_cont.mono Icc_subset_Ici_self)
      (hf_diff.mono fun x hx ↦ by simp only [interior_Icc, mem_Ioo, mem_Ioi] at hx ⊢; exact hx.1)
      fun x hx ↦ ?_
    simp only [interior_Icc, mem_Ioo] at hx
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    rw [(hderiv x (mem_Ioi.2 (by linarith [hx.1]))).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hx.2.le (by linarith [hx.1])) (mul_pos h1r hx1).le
  have hf_monotone : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (hf_cont.mono (Ici_subset_Ici.2 (neg_nonpos.2 hr0)))
      (hf_diff.mono fun x hx ↦ by simp only [interior_Ici, mem_Ioi] at hx ⊢; linarith)
      fun x hx ↦ ?_
    simp only [interior_Ici, mem_Ioi] at hx
    have hx1 : 0 < 1 + x := by linarith
    rw [(hderiv x (mem_Ioi.2 (by linarith))).deriv]
    exact div_nonneg (mul_nonneg hx.le (by linarith)) (mul_pos h1r hx1).le
  have hf0 : f 0 = 0 := by simp [f]
  have hf_nonneg : 0 ≤ f u := by
    rcases le_total u 0 with hu0 | hu0
    · rw [← hf0]; exact hf_antitone ⟨hu, hu0⟩ ⟨neg_nonpos.2 hr0, le_rfl⟩ hu0
    · rw [← hf0]; exact hf_monotone (mem_Ici.2 le_rfl) (mem_Ici.2 hu0) hu0
  dsimp only [f] at hf_nonneg; linarith

/-- Positive definiteness in Lemma 2 (`\label{lem:2}`, `iclr2023_conference.tex:977`):
for `0 ≤ ε` and `3 * ε * ‖B‖_F < 1`, the symmetric matrix
$I + \epsilon(B + B^\top) + \epsilon^2 B B^\top$ is positive definite. -/
theorem posDef_one_add_symmetric_part {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 3 * ε * frobeniusNorm B < 1) :
    ((1 : Matrix n n ℝ) + ε • (B + Bᵀ) + (ε ^ 2) • (B * Bᵀ)).PosDef := by
  rw [← one_sub_neg_smul_symPart ε B,
    (symPart_isHermitian ε B).posDef_one_sub_smul_iff (-ε)]
  intro i
  have hle : |ε * (symPart_isHermitian ε B).eigenvalues i| ≤ 3 * ε * frobeniusNorm B := by
    rw [abs_mul, abs_of_nonneg hε0]
    calc
      ε * |(symPart_isHermitian ε B).eigenvalues i| ≤ ε * (3 * frobeniusNorm B) :=
        mul_le_mul_of_nonneg_left (abs_eigenvalue_symPart_le hε0 B hε i) hε0
      _ = 3 * ε * frobeniusNorm B := by ring
  linarith [neg_le_abs (ε * (symPart_isHermitian ε B).eigenvalues i)]

private theorem log_abs_det_one_add_eq {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 3 * ε * frobeniusNorm B < 1) :
    Real.log |((1 : Matrix n n ℝ) + ε • B).det| =
      (1 / 2 : ℝ) * ∑ i : n, Real.log (1 + ε * (symPart_isHermitian ε B).eigenvalues i) := by
  have hpd := posDef_one_add_symmetric_part B hε0 hε
  have hdet_sq : ((1 : Matrix n n ℝ) + ε • B).det ^ 2 =
      ((1 : Matrix n n ℝ) + ε • symPart ε B).det := by
    rw [← one_add_smul_mul_transpose, Matrix.det_mul, Matrix.det_transpose, sq]
  have hlog_sq : 2 * Real.log |((1 : Matrix n n ℝ) + ε • B).det| =
      Real.log ((1 : Matrix n n ℝ) + ε • symPart ε B).det := by
    rw [← hdet_sq, ← sq_abs, Real.log_pow, Nat.cast_ofNat]
  have hdet_prod : ((1 : Matrix n n ℝ) + ε • symPart ε B).det =
      ∏ i : n, (1 + ε * (symPart_isHermitian ε B).eigenvalues i) := by
    have hsub : (1 : Matrix n n ℝ) + ε • symPart ε B =
        (1 : Matrix n n ℝ) - (-ε) • symPart ε B := by simp
    rw [hsub, (symPart_isHermitian ε B).det_one_sub_smul (-ε)]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  have hfac_pos : ∀ i : n, 0 < 1 + ε * (symPart_isHermitian ε B).eigenvalues i := by
    have hpd' : ((1 : Matrix n n ℝ) - (-ε) • symPart ε B).PosDef := by
      rw [one_sub_neg_smul_symPart]; exact hpd
    have hiff := ((symPart_isHermitian ε B).posDef_one_sub_smul_iff (-ε)).1 hpd'
    intro i; linarith [hiff i]
  rw [hdet_prod, Real.log_prod (fun i _ ↦ (hfac_pos i).ne')] at hlog_sq
  linarith

/-- Exact lower bound in Lemma 2 (`\label{lem:2}`, `iclr2023_conference.tex:980-981`):
$\epsilon \mathrm{tr}(B) - \frac{\epsilon^2}{4}\left(\frac{9\|B\|_F^2}{1 - 3\epsilon \|B\|_F}
+ 2\|B\|_F^2\right) \le \log |\det(I + \epsilon B)|$. -/
theorem log_abs_det_one_add_smul_ge {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 3 * ε * frobeniusNorm B < 1) :
    ε * B.trace - (ε ^ 2 / 4) *
        (9 * frobeniusNorm B ^ 2 / (1 - 3 * ε * frobeniusNorm B) + 2 * frobeniusNorm B ^ 2) ≤
      Real.log |((1 : Matrix n n ℝ) + ε • B).det| := by
  rw [log_abs_det_one_add_eq B hε0 hε]
  set r := 3 * ε * frobeniusNorm B
  have hr0 : 0 ≤ r := mul_nonneg (mul_nonneg (by norm_num) hε0) (frobeniusNorm_nonneg B)
  have h1r : 0 < 1 - r := sub_pos.2 hε
  have hsum : ∑ i : n, (ε * (symPart_isHermitian ε B).eigenvalues i -
        (ε * (symPart_isHermitian ε B).eigenvalues i) ^ 2 / (2 * (1 - r))) ≤
      ∑ i : n, Real.log (1 + ε * (symPart_isHermitian ε B).eigenvalues i) := by
    refine Finset.sum_le_sum fun i _ ↦ log_one_add_ge_of_neg_le hr0 hε ?_
    have h1 := mul_le_mul_of_nonneg_left
      (neg_le_of_abs_le (abs_eigenvalue_symPart_le hε0 B hε i)) hε0
    linarith
  have htr_eig : ∑ i : n, (symPart_isHermitian ε B).eigenvalues i = (symPart ε B).trace :=
    ((symPart_isHermitian ε B).trace_eq_sum_eigenvalues).symm
  have hsq_eig :
      ∑ i : n, (symPart_isHermitian ε B).eigenvalues i ^ 2 ≤ 9 * frobeniusNorm B ^ 2 := by
    rw [sum_eigenvalues_sq_symPart]
    calc
      frobeniusNorm (symPart ε B) ^ 2 ≤ (3 * frobeniusNorm B) ^ 2 :=
        pow_le_pow_left₀ (frobeniusNorm_nonneg _) (frobeniusNorm_symPart_le hε0 B hε) 2
      _ = 9 * frobeniusNorm B ^ 2 := by ring
  have hsum_eq : ∑ i : n, (ε * (symPart_isHermitian ε B).eigenvalues i -
        (ε * (symPart_isHermitian ε B).eigenvalues i) ^ 2 / (2 * (1 - r))) =
      ε * (symPart ε B).trace -
        (ε ^ 2 / (2 * (1 - r))) * ∑ i : n, (symPart_isHermitian ε B).eigenvalues i ^ 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htr_eig]
    congr 1; simp only [mul_pow, div_eq_mul_inv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_eq, trace_symPart] at hsum
  have hden_nonneg : 0 ≤ ε ^ 2 / (2 * (1 - r)) := div_nonneg (sq_nonneg ε) (by linarith)
  have hquad := mul_le_mul_of_nonneg_left hsq_eig hden_nonneg
  have hhalf : (1 / 2 : ℝ) * (ε * (2 * B.trace + ε * frobeniusNorm B ^ 2) -
      ε ^ 2 / (2 * (1 - r)) * (9 * frobeniusNorm B ^ 2)) ≤
      (1 / 2 : ℝ) * ∑ i : n, Real.log (1 + ε * (symPart_isHermitian ε B).eigenvalues i) := by
    linarith
  have hnonneg_extra : 0 ≤ ε ^ 2 * frobeniusNorm B ^ 2 := by positivity
  have halg_eq : (1 / 2 : ℝ) * (ε * (2 * B.trace + ε * frobeniusNorm B ^ 2) -
      ε ^ 2 / (2 * (1 - r)) * (9 * frobeniusNorm B ^ 2)) -
      (ε * B.trace - (ε ^ 2 / 4) *
        (9 * frobeniusNorm B ^ 2 / (1 - r) + 2 * frobeniusNorm B ^ 2)) =
      ε ^ 2 * frobeniusNorm B ^ 2 := by field_simp [h1r.ne']; ring
  linarith

/-- Simplified lower bound in Lemma 2 (`\label{lem:2}`, `iclr2023_conference.tex:987`) when
$0 \le \epsilon$ and $6 \epsilon \|B\|_F \le 1$:
$\epsilon \mathrm{tr}(B) - 5 \epsilon^2 \|B\|_F^2 \le \log |\det(I + \epsilon B)|$. -/
theorem log_abs_det_one_add_smul_ge_of_le {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 6 * ε * frobeniusNorm B ≤ 1) :
    ε * B.trace - 5 * ε ^ 2 * frobeniusNorm B ^ 2 ≤
      Real.log |((1 : Matrix n n ℝ) + ε • B).det| := by
  have hε3 : 3 * ε * frobeniusNorm B < 1 := by
    have : 0 ≤ ε * frobeniusNorm B := mul_nonneg hε0 (frobeniusNorm_nonneg B)
    linarith
  have hge := log_abs_det_one_add_smul_ge B hε0 hε3
  have hfrac : 9 * frobeniusNorm B ^ 2 / (1 - 3 * ε * frobeniusNorm B) ≤
      18 * frobeniusNorm B ^ 2 := by
    rw [div_le_iff₀ (sub_pos.2 hε3)]; nlinarith [sq_nonneg (frobeniusNorm B)]
  have hcomb : (ε ^ 2 / 4) *
      (9 * frobeniusNorm B ^ 2 / (1 - 3 * ε * frobeniusNorm B) + 2 * frobeniusNorm B ^ 2) ≤
      5 * ε ^ 2 * frobeniusNorm B ^ 2 := by
    calc
      (ε ^ 2 / 4) *
          (9 * frobeniusNorm B ^ 2 / (1 - 3 * ε * frobeniusNorm B) + 2 * frobeniusNorm B ^ 2)
          ≤ (ε ^ 2 / 4) * (18 * frobeniusNorm B ^ 2 + 2 * frobeniusNorm B ^ 2) := by gcongr
      _ = 5 * ε ^ 2 * frobeniusNorm B ^ 2 := by ring
  linarith

/-- Repaired sharp upper bound for Lemma 2 (`\label{lem:2}`, `iclr2023_conference.tex:982, 987`):
$\log |\det(I + \epsilon B)| \le \epsilon \mathrm{tr}(B) + \frac{\epsilon^2}{2}\|B\|_F^2$
(correcting the reversed sign on $+\frac{\epsilon}{2}\mathrm{tr}(\epsilon B B^\top)$). -/
theorem log_abs_det_one_add_smul_le_repaired {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 3 * ε * frobeniusNorm B < 1) :
    Real.log |((1 : Matrix n n ℝ) + ε • B).det| ≤
      ε * B.trace + (ε ^ 2 / 2) * frobeniusNorm B ^ 2 := by
  rw [log_abs_det_one_add_eq B hε0 hε]
  have hpd' : ((1 : Matrix n n ℝ) - (-ε) • symPart ε B).PosDef := by
    rw [one_sub_neg_smul_symPart]; exact posDef_one_add_symmetric_part B hε0 hε
  have hiff := ((symPart_isHermitian ε B).posDef_one_sub_smul_iff (-ε)).1 hpd'
  have hsum : ∑ i : n, Real.log (1 + ε * (symPart_isHermitian ε B).eigenvalues i) ≤
      ∑ i : n, ε * (symPart_isHermitian ε B).eigenvalues i :=
    Finset.sum_le_sum fun i _ ↦ by
      have hpos : 0 < 1 + ε * (symPart_isHermitian ε B).eigenvalues i := by linarith [hiff i]
      linarith [Real.log_le_sub_one_of_pos hpos]
  have htr_eig : ∑ i : n, (symPart_isHermitian ε B).eigenvalues i = (symPart ε B).trace :=
    ((symPart_isHermitian ε B).trace_eq_sum_eigenvalues).symm
  rw [← Finset.mul_sum, htr_eig, trace_symPart] at hsum
  linarith

/-- Weakened repaired upper bound $\log|\det(I+\epsilon B)| \le \epsilon\mathrm{tr}(B) +
5\epsilon^2 \|B\|_F^2$ matching the symmetric coefficient of the simplified lower bound. -/
theorem log_abs_det_one_add_smul_le_of_le_five {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 6 * ε * frobeniusNorm B ≤ 1) :
    Real.log |((1 : Matrix n n ℝ) + ε • B).det| ≤
      ε * B.trace + 5 * ε ^ 2 * frobeniusNorm B ^ 2 := by
  have hε3 : 3 * ε * frobeniusNorm B < 1 := by
    have : 0 ≤ ε * frobeniusNorm B := mul_nonneg hε0 (frobeniusNorm_nonneg B); linarith
  have hle := log_abs_det_one_add_smul_le_repaired B hε0 hε3
  have hsq : 0 ≤ ε ^ 2 * frobeniusNorm B ^ 2 := by positivity
  linarith

/-- Compiling counterexample (`B = (1) ∈ ℝ^{1×1}`, `ε = 1/6`) refuting both stated upper bounds
of Lemma 2 (`\label{lem:2}`, `iclr2023_conference.tex:982, 987`). -/
theorem errata_lem2_upper_scalar_counterexample :
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let ε : ℝ := 1 / 6
    0 ≤ ε ∧ 6 * ε * frobeniusNorm B ≤ 1 ∧ 3 * ε * frobeniusNorm B < 1 ∧
      ε * B.trace - 2 * ε ^ 2 * frobeniusNorm B ^ 2 <
        Real.log |((1 : Matrix (Fin 1) (Fin 1) ℝ) + ε • B).det| ∧
      ε * B.trace - (ε ^ 2 / 4) *
          (9 * frobeniusNorm B ^ 2 / (1 + 3 * ε * frobeniusNorm B) + 2 * frobeniusNorm B ^ 2) <
        Real.log |((1 : Matrix (Fin 1) (Fin 1) ℝ) + ε • B).det| := by
  intro B ε
  have hfrob : frobeniusNorm B = 1 := by rw [frobeniusNorm_eq_sqrt_sum_sq]; simp [B]
  have htr : B.trace = 1 := by simp [B, Matrix.trace]
  have hdet : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + ε • B).det = 7 / 6 := by
    rw [Matrix.det_fin_one]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, B, ε]
    norm_num
  have hlog : (1 / 7 : ℝ) ≤ Real.log (7 / 6) := by
    have hinv := Real.log_le_sub_one_of_pos (x := (6 / 7 : ℝ)) (by norm_num)
    rw [show (6 / 7 : ℝ) = (7 / 6 : ℝ)⁻¹ by norm_num, Real.log_inv] at hinv; linarith
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [hfrob]; norm_num [ε]
  · rw [hfrob]; norm_num [ε]
  · rw [hfrob, htr, hdet, abs_of_pos (by norm_num)]; linarith [hlog]
  · rw [hfrob, htr, hdet, abs_of_pos (by norm_num)]; norm_num [ε]; linarith [hlog]

/-- Compiling skew-symmetric counterexample (`B = [[0, 1], [-1, 0]]`, `ε = 1/10`) refuting both
stated upper bounds of Lemma 2 (`\label{lem:2}`, `iclr2023_conference.tex:982, 987`). -/
theorem errata_lem2_upper_skew_counterexample :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    let ε : ℝ := 1 / 10
    0 ≤ ε ∧ 6 * ε * frobeniusNorm B ≤ 1 ∧ 3 * ε * frobeniusNorm B < 1 ∧
      ε * B.trace - 2 * ε ^ 2 * frobeniusNorm B ^ 2 <
        Real.log |((1 : Matrix (Fin 2) (Fin 2) ℝ) + ε • B).det| ∧
      ε * B.trace - (ε ^ 2 / 4) *
          (9 * frobeniusNorm B ^ 2 / (1 + 3 * ε * frobeniusNorm B) + 2 * frobeniusNorm B ^ 2) <
        Real.log |((1 : Matrix (Fin 2) (Fin 2) ℝ) + ε • B).det| := by
  intro B ε
  have hfrob_sq : frobeniusNorm B ^ 2 = 2 := by
    rw [frobeniusNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two]; simp [B]; norm_num
  have hfrob_pos : 0 < frobeniusNorm B := by
    by_contra h
    have h0 : frobeniusNorm B = 0 := le_antisymm (not_lt.1 h) (frobeniusNorm_nonneg B)
    rw [h0] at hfrob_sq; norm_num at hfrob_sq
  have h6 : 6 * ε * frobeniusNorm B ≤ 1 := by
    have hsq : (6 * ε * frobeniusNorm B) ^ 2 ≤ 1 ^ 2 := by
      calc
        (6 * ε * frobeniusNorm B) ^ 2 = (6 * ε) ^ 2 * frobeniusNorm B ^ 2 := by ring
        _ = (6 * (1 / 10 : ℝ)) ^ 2 * 2 := by rw [hfrob_sq]
        _ ≤ 1 ^ 2 := by norm_num
    exact le_of_sq_le_sq hsq (by norm_num)
  have h3 : 3 * ε * frobeniusNorm B < 1 := by
    have : 0 < ε * frobeniusNorm B := mul_pos (by norm_num [ε]) hfrob_pos; linarith
  have htr : B.trace = 0 := by rw [Matrix.trace, Fin.sum_univ_two]; simp [B]
  have hdet : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + ε • B).det = 101 / 100 := by
    rw [Matrix.det_fin_two]; simp [B, ε]; norm_num
  have hlog_pos : 0 < Real.log |((1 : Matrix (Fin 2) (Fin 2) ℝ) + ε • B).det| := by
    rw [hdet, abs_of_pos (by norm_num)]; exact Real.log_pos (by norm_num)
  refine ⟨by norm_num, h6, h3, ?_, ?_⟩
  · rw [htr, hfrob_sq, Real.log_abs]; rw [Real.log_abs] at hlog_pos
    exact (by norm_num [ε] : ε * 0 - 2 * ε ^ 2 * 2 < 0).trans hlog_pos
  · rw [htr, hfrob_sq, mul_zero, zero_sub]
    have hden : 0 < 1 + 3 * ε * frobeniusNorm B := by positivity
    have hterm_pos : 0 < (ε ^ 2 / 4) *
        (9 * (2 : ℝ) / (1 + 3 * ε * frobeniusNorm B) + 2 * 2) := by positivity
    linarith [hlog_pos]

end LemmaTwo

end Papers.arxiv_2210_00462
