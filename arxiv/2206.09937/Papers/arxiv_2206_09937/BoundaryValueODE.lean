module

/- Source paper attribution (adapted work):
Author: Thomas Ransford.
Title: "The norm of the resolvent of the Volterra operator",
arXiv:2206.09937 (v2, 25 July 2022), https://arxiv.org/abs/2206.09937
Copyright (c) 2022 Thomas Ransford. Licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties (CC BY 4.0, Section 5 disclaimer of warranties).
Adaptation notice: This Lean 4 formalization is an AI-generated adaptation of the
source preprint; Thomas Ransford does not endorse this adaptation (no endorsement). -/

public import PaperLib.Analysis.IntegralEquation.ClassicalVolterra
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent

/-!
# Boundary-Value ODE Reduction for Volterra Resolvent Singular Values

For $\mu = \alpha + i\beta \in \mathbb{C}$ and $\delta > 0$, this module establishes the complete
equivalence chain connecting eigenvalues $|\mu|^2 - \delta$ of the self-adjoint operator
$(V - \mu I)^* (V - \mu I)$ on $L^2[0, 1]$ (where $V$ is the classical Volterra operator
`MeasureTheory.volterraL2CLM ℂ`) to smooth solutions of a second-order constant-coefficient
boundary-value ODE and, across the three discriminant regimes of its characteristic quadratic, to
explicit real transcendental root equations.

Specifically:
1. Any $f \in L^2[0, 1]$ satisfies $(V - \mu I)^* (V - \mu I) f = (|\mu|^2 - \delta) f$ if and
   only if it satisfies the explicit almost-everywhere integral equation
   $$\delta f(x) - \overline{\mu}\int_0^x f(t)\,dt - \mu\int_x^1 f(t)\,dt
     + \int_x^1 \int_0^t f(u)\,du\,dt = 0.$$
2. For $\delta > 0$, integral-equation bootstrapping upgrades any nontrivial $L^2[0, 1]$
   eigenvector to a smooth (indeed real-analytic) function $g \colon \mathbb{R} \to \mathbb{C}$
   nonzero on $[0, 1]$ satisfying the ODE $\delta g''(x) + 2 i \beta g'(x) - g(x) = 0$ on $[0, 1]$
   together with the two boundary conditions $\delta g'(0) + 2 i \beta g(0) = 0$ and
   $\delta g(1) - \overline{\mu}\int_0^1 g(t)\,dt = 0$, and conversely every such smooth solution
   defines a nonzero $L^2[0, 1]$ eigenvector.
3. Solving the characteristic quadratic $\delta \omega^2 + 2 i \beta \omega - 1 = 0$ on
   $\delta \in (0, |\mu|^2)$ splits into three discriminant regimes:
   * **Case I ($\beta^2 < \delta$)**: a nonzero eigenvector exists if and only if
     $\coth(\sqrt{\delta - \beta^2} / \delta) = \alpha / \sqrt{\delta - \beta^2}$.
   * **Case II ($\delta = \beta^2$)**: a nonzero eigenvector exists if and only if
     $\delta = \alpha$.
   * **Case III ($\delta < \beta^2$)**: a nonzero eigenvector exists if and only if
     $\sin(\sqrt{\beta^2 - \delta} / \delta) \ne 0$ and
     $\cot(\sqrt{\beta^2 - \delta} / \delta) = \alpha / \sqrt{\beta^2 - \delta}$.

## Main declarations

* `Papers.arxiv_2206_09937.volterra_gram_eigenvalue_iff_ae_integral`: equivalence between the
  operator eigenvalue equation $(V - \mu I)^* (V - \mu I) f = (|\mu|^2 - \delta) f$ on $L^2[0, 1]$
  and the almost-everywhere integral equation on $[0, 1]$.
* `Papers.arxiv_2206_09937.exists_volterra_gram_eigenvector_iff_ode`: for $\delta > 0$,
  equivalence between the existence of a nonzero $L^2[0, 1]$ eigenvector of
  $(V - \mu I)^* (V - \mu I)$ at eigenvalue $|\mu|^2 - \delta$ and the existence of a smooth
  function $g \colon \mathbb{R} \to \mathbb{C}$ nonzero on $[0, 1]$ solving the boundary-value ODE
  on $[0, 1]$.
* `Papers.arxiv_2206_09937.exists_eigenvector_sub_iff_coth_of_im_sq_lt`: Case I
  ($\beta^2 < \delta$) characterization via
  $\coth(\sqrt{\delta - \beta^2} / \delta) = \alpha / \sqrt{\delta - \beta^2}$.
* `Papers.arxiv_2206_09937.exists_eigenvector_sub_iff_eq_re_of_eq_im_sq`: Case II
  ($\delta = \beta^2$) characterization via $\delta = \alpha$.
* `Papers.arxiv_2206_09937.exists_eigenvector_sub_iff_cot_of_lt_im_sq`: Case III
  ($\delta < \beta^2$) characterization via $\sin(\sqrt{\beta^2 - \delta} / \delta) \ne 0$ and
  $\cot(\sqrt{\beta^2 - \delta} / \delta) = \alpha / \sqrt{\beta^2 - \delta}$.

## Source correspondence

* `manuscript.tex` (`arXiv:2206.09937v2`), Section 4:
  - Explicit almost-everywhere integral equation:
    `Papers.arxiv_2206_09937.volterra_gram_eigenvalue_iff_ae_integral`.
  - Smooth bootstrap, second-order ODE, and boundary conditions:
    `Papers.arxiv_2206_09937.exists_volterra_gram_eigenvector_iff_ode`.
  - Characteristic quadratic and Case I ($\beta^2 < \delta$):
    `Papers.arxiv_2206_09937.exists_eigenvector_sub_iff_coth_of_im_sq_lt`.
  - Case II ($\delta = \beta^2$):
    `Papers.arxiv_2206_09937.exists_eigenvector_sub_iff_eq_re_of_eq_im_sq`.
  - Case III ($\delta < \beta^2$):
    `Papers.arxiv_2206_09937.exists_eigenvector_sub_iff_cot_of_lt_im_sq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09937

open Filter Set intervalIntegral MeasureTheory
open scoped Topology

/-! ### 1. Explicit almost-everywhere integral equation -/

section IntegralEquation

private lemma ae_mem_unitIcc : ∀ᵐ x ∂unitIccMeasure, x ∈ Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

private lemma intervalIntegral_congr_of_ae_unitIcc {f g : ℝ → ℂ}
    (hfg : f =ᵐ[unitIccMeasure] g) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ∫ t in a..b, f t = ∫ t in a..b, g t := by
  have hae : ∀ᵐ t ∂volume, t ∈ Icc (0 : ℝ) 1 → f t = g t :=
    (ae_restrict_iff' measurableSet_Icc).1 hfg
  refine intervalIntegral.integral_congr_ae (hae.mono fun t ht hmem ↦ ht ?_)
  exact (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)) hmem

private lemma star_mul_self_eq_norm_sq (μ : ℂ) : star μ * μ = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private lemma sub_star_eq_two_mul_I_mul_im (μ : ℂ) :
    μ - star μ = 2 * Complex.I * (μ.im : ℂ) := by
  apply Complex.ext <;> simp
  ring

private lemma volterra_gram_sub_smul_eq (μ : ℂ) (δ : ℝ) (f : Lp ℂ 2 unitIccMeasure) :
    ((volterraL2CLM ℂ -
          μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)).adjoint ∘L
        (volterraL2CLM ℂ -
          μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))) f -
      ((‖μ‖ ^ 2 - δ : ℝ) : ℂ) • f =
      (δ : ℂ) • f - star μ • volterraL2CLM ℂ f - μ • (volterraL2CLM ℂ).adjoint f +
        (volterraL2CLM ℂ).adjoint (volterraL2CLM ℂ f) := by
  let V := volterraL2CLM ℂ
  let I₁ : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure := 1
  have hadj : (V - μ • I₁).adjoint = V.adjoint - star μ • I₁ := by
    rw [map_sub, map_smulₛₗ, ContinuousLinearMap.adjoint_one, ← Complex.star_def]
  have step1 : ((V - μ • I₁).adjoint ∘L (V - μ • I₁)) f =
      V.adjoint (V f) - μ • V.adjoint f - star μ • V f + (star μ * μ) • f := by
    rw [ContinuousLinearMap.comp_apply, hadj]
    change (V.adjoint - star μ • I₁) (V f - μ • f) = _
    rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, map_sub, map_smul]
    change V.adjoint (V f) - μ • V.adjoint f - star μ • (V f - μ • f) = _
    rw [smul_sub, smul_smul]
    abel
  have step2 : (star μ * μ) • f - ((‖μ‖ ^ 2 - δ : ℝ) : ℂ) • f = (δ : ℂ) • f := by
    rw [← sub_smul, star_mul_self_eq_norm_sq, Complex.ofReal_sub, sub_sub_cancel]
  change ((V - μ • I₁).adjoint ∘L (V - μ • I₁)) f - ((‖μ‖ ^ 2 - δ : ℝ) : ℂ) • f =
    (δ : ℂ) • f - star μ • V f - μ • V.adjoint f + V.adjoint (V f)
  rw [step1, ← step2]
  abel

/-- An element $f \in L^2[0, 1]$ satisfies the operator eigenvalue equation
$(V - \mu I)^* (V - \mu I) f = (|\mu|^2 - \delta) f$ if and only if
$\delta f(x) - \overline{\mu}\int_0^x f(t)\,dt - \mu\int_x^1 f(t)\,dt
+ \int_x^1 \int_0^t f(u)\,du\,dt = 0$ holds for almost every $x \in [0, 1]$. -/
theorem volterra_gram_eigenvalue_iff_ae_integral {μ : ℂ} {δ : ℝ} (f : Lp ℂ 2 unitIccMeasure) :
    ((volterraL2CLM ℂ -
          μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)).adjoint ∘L
        (volterraL2CLM ℂ -
          μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))) f =
      ((‖μ‖ ^ 2 - δ : ℝ) : ℂ) • f ↔
    ∀ᵐ x ∂unitIccMeasure,
      (δ : ℂ) * f x - star μ * (∫ t in (0 : ℝ)..x, f t) -
        μ * (∫ t in x..(1 : ℝ), f t) +
        (∫ t in x..(1 : ℝ), ∫ u in (0 : ℝ)..t, f u) = 0 := by
  let V := volterraL2CLM ℂ
  let R : Lp ℂ 2 unitIccMeasure :=
    (δ : ℂ) • f - star μ • V f - μ • V.adjoint f + V.adjoint (V f)
  have hdiff : ((V - μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)).adjoint ∘L
        (V - μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))) f -
      ((‖μ‖ ^ 2 - δ : ℝ) : ℂ) • f = R :=
    volterra_gram_sub_smul_eq μ δ f
  have hR_ae : (R : ℝ → ℂ) =ᵐ[unitIccMeasure] fun x ↦
      (δ : ℂ) * f x - star μ * (∫ t in (0 : ℝ)..x, f t) -
        μ * (∫ t in x..(1 : ℝ), f t) +
        (∫ t in x..(1 : ℝ), ∫ u in (0 : ℝ)..t, f u) := by
    have h1 := Lp.coeFn_add ((δ : ℂ) • f - star μ • V f - μ • V.adjoint f) (V.adjoint (V f))
    have h2 := Lp.coeFn_sub ((δ : ℂ) • f - star μ • V f) (μ • V.adjoint f)
    have h3 := Lp.coeFn_sub ((δ : ℂ) • f) (star μ • V f)
    filter_upwards [h1, h2, h3, Lp.coeFn_smul (δ : ℂ) f, Lp.coeFn_smul (star μ) (V f),
      Lp.coeFn_smul μ (V.adjoint f), coeFn_volterraL2CLM f, coeFn_adjoint_volterraL2CLM f,
      coeFn_adjoint_volterraL2CLM (V f), ae_mem_unitIcc] with
      x hx1 hx2 hx3 hδf hVf' hVsf' hVf hVsf hVVf hx
    have hiter : ∫ t in x..(1 : ℝ), V f t = ∫ t in x..(1 : ℝ), ∫ u in (0 : ℝ)..t, f u :=
      intervalIntegral_congr_of_ae_unitIcc (coeFn_volterraL2CLM f) hx ⟨zero_le_one, le_rfl⟩
    dsimp only [R] at hx1 ⊢
    rw [hx1, Pi.add_apply, hx2, Pi.sub_apply, hx3, Pi.sub_apply, hδf, hVf', hVsf',
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    dsimp only [V] at hVVf ⊢
    rw [hVf, hVsf, hVVf, hiter]
  rw [← sub_eq_zero, hdiff, Lp.ext_iff]
  refine ⟨fun h0 ↦ ?_, fun hae ↦ ?_⟩
  · filter_upwards [hR_ae.symm.trans (h0.trans (Lp.coeFn_zero ℂ 2 unitIccMeasure))] with x hx
    exact hx
  · refine hR_ae.trans ?_
    filter_upwards [hae, Lp.coeFn_zero ℂ 2 unitIccMeasure] with x hx hz
    rw [hz, Pi.zero_apply, hx]

end IntegralEquation

/-! ### 2. Constant-coefficient ODE representation and smooth bootstrap -/

section ODEHelpers

private lemma eqOn_of_hasDerivWithinAt_zero {f : ℝ → ℂ} {s : Set ℝ} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, HasDerivWithinAt f 0 s x) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    f y = f x := by
  have hle := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hf
    (fun _ _ ↦ by simp) hx hy
  rw [zero_mul] at hle
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)

private lemma hasDerivAt_cexp_const_mul (ω : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (ω * t)) (ω * Complex.exp (ω * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ ω * (t : ℂ)) ω x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul ω
  simpa [mul_comm] using hlin.cexp

private lemma contDiff_cexp_const_mul (ω : ℂ) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ Complex.exp (ω * (x : ℂ))) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

private lemma contDiff_top_derivs {g : ℝ → ℂ} (hg : ContDiff ℝ ⊤ g) :
    Differentiable ℝ g ∧ Differentiable ℝ (deriv g) ∧
      Continuous (deriv g) ∧ Continuous (deriv (deriv g)) := by
  have hginf : ContDiff ℝ (⊤ : ℕ∞) g := hg.of_le le_top
  obtain ⟨hg_diff, hg'_inf⟩ := contDiff_infty_iff_deriv.1 hginf
  obtain ⟨hg'_diff, hg''_inf⟩ := contDiff_infty_iff_deriv.1 hg'_inf
  exact ⟨hg_diff, hg'_diff, hg'_inf.continuous, hg''_inf.continuous⟩

private lemma hasDerivWithinAt_ode_of_contDiff {μ : ℂ} {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℂ}
    (hg : ContDiff ℝ ⊤ g)
    (hode : ∀ x ∈ Icc (0 : ℝ) 1,
      (δ : ℂ) * deriv (deriv g) x + 2 * Complex.I * (μ.im : ℂ) * deriv g x - g x = 0) :
    (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (deriv g x) (Icc (0 : ℝ) 1) x) ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (deriv g)
          ((δ : ℂ)⁻¹ * (-2 * Complex.I * (μ.im : ℂ) * deriv g x + g x)) (Icc (0 : ℝ) 1) x := by
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  obtain ⟨hg_diff, hg'_diff, _, _⟩ := contDiff_top_derivs hg
  refine ⟨fun x _ ↦ (hg_diff x).hasDerivAt.hasDerivWithinAt, fun x hx ↦ ?_⟩
  have hd2 : deriv (deriv g) x =
      (δ : ℂ)⁻¹ * (-2 * Complex.I * (μ.im : ℂ) * deriv g x + g x) := by
    apply mul_left_cancel₀ hδC
    rw [mul_inv_cancel_left₀ hδC]
    linear_combination hode x hx
  rw [← hd2]
  exact (hg'_diff x).hasDerivAt.hasDerivWithinAt

/-- Uniqueness and exponential representation on $[0, 1]$ in the distinct-roots case
$c^2 = \delta - \beta^2 \ne 0$. -/
private lemma eq_exp_comb_of_hasDerivWithinAt_ode {δ β : ℝ} (hδ : 0 < δ) {c : ℂ} (hc : c ≠ 0)
    (hc_sq : c ^ 2 = (δ : ℂ) - (β : ℂ) ^ 2) {u u₁ : ℝ → ℂ}
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u₁ x) (Icc (0 : ℝ) 1) x)
    (hu₁ : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt u₁
        ((δ : ℂ)⁻¹ * (-2 * Complex.I * (β : ℂ) * u₁ x + u x)) (Icc (0 : ℝ) 1) x) :
    let ω₁ : ℂ := (-Complex.I * (β : ℂ) + c) / (δ : ℂ)
    let ω₂ : ℂ := (-Complex.I * (β : ℂ) - c) / (δ : ℂ)
    let A₁ : ℂ := (u₁ 0 - ω₂ * u 0) / (ω₁ - ω₂)
    let A₂ : ℂ := -(u₁ 0 - ω₁ * u 0) / (ω₁ - ω₂)
    A₁ + A₂ = u 0 ∧ A₁ * ω₁ + A₂ * ω₂ = u₁ 0 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, u x = A₁ * Complex.exp (ω₁ * x) + A₂ * Complex.exp (ω₂ * x) := by
  intro ω₁ ω₂ A₁ A₂
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  have hdω₁ : (δ : ℂ) * ω₁ = -Complex.I * (β : ℂ) + c := by
    dsimp only [ω₁]; rw [mul_comm, div_mul_cancel₀ _ hδC]
  have hdω₂ : (δ : ℂ) * ω₂ = -Complex.I * (β : ℂ) - c := by
    dsimp only [ω₂]; rw [mul_comm, div_mul_cancel₀ _ hδC]
  have hsum : ω₁ + ω₂ = -2 * Complex.I * (β : ℂ) * (δ : ℂ)⁻¹ := by
    dsimp only [ω₁, ω₂]; field_simp [hδC]; ring
  have hprod : ω₁ * ω₂ = -(δ : ℂ)⁻¹ := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hδC)
    calc (δ : ℂ) ^ 2 * (ω₁ * ω₂)
        = ((δ : ℂ) * ω₁) * ((δ : ℂ) * ω₂) := by ring
      _ = (-Complex.I * (β : ℂ) + c) * (-Complex.I * (β : ℂ) - c) := by rw [hdω₁, hdω₂]
      _ = -(δ : ℂ) := by linear_combination (β : ℂ) ^ 2 * Complex.I_sq - hc_sq
      _ = (δ : ℂ) ^ 2 * -(δ : ℂ)⁻¹ := by field_simp [hδC]
  have hdiff_ne : ω₁ - ω₂ ≠ 0 := by
    have hdiff : ω₁ - ω₂ = 2 * c / (δ : ℂ) := by dsimp only [ω₁, ω₂]; field_simp [hδC]; ring
    rw [hdiff]
    exact div_ne_zero (mul_ne_zero two_ne_zero hc) hδC
  have hA_sum : A₁ + A₂ = u 0 := by
    dsimp only [A₁, A₂]; field_simp [hdiff_ne]; ring
  have hA_deriv : A₁ * ω₁ + A₂ * ω₂ = u₁ 0 := by
    dsimp only [A₁, A₂]; field_simp [hdiff_ne]; ring
  have hwron : ∀ ωa ωb : ℂ, ωa + ωb = -2 * Complex.I * (β : ℂ) * (δ : ℂ)⁻¹ →
      ωa * ωb = -(δ : ℂ)⁻¹ → ∀ x ∈ Icc (0 : ℝ) 1,
      u₁ x - ωb * u x = (u₁ 0 - ωb * u 0) * Complex.exp (ωa * x) := by
    intro ωa ωb h_ab_sum h_ab_prod x hx
    let W : ℝ → ℂ := fun t ↦ Complex.exp (-ωa * t) * (u₁ t - ωb * u t)
    have hW_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W 0 (Icc (0 : ℝ) 1) t := by
      intro t ht
      have hexp := (hasDerivAt_cexp_const_mul (-ωa) t).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
      have hlin := (hu₁ t ht).sub ((hu t ht).const_mul ωb)
      refine (hexp.mul hlin).congr_deriv ?_
      have hcoef1 : (δ : ℂ)⁻¹ * (-2 * Complex.I * (β : ℂ) * u₁ t + u t) =
          (ωa + ωb) * u₁ t - ωa * ωb * u t := by
        calc (δ : ℂ)⁻¹ * (-2 * Complex.I * (β : ℂ) * u₁ t + u t)
            = (-2 * Complex.I * (β : ℂ) * (δ : ℂ)⁻¹) * u₁ t - (-(δ : ℂ)⁻¹) * u t := by ring
          _ = (ωa + ωb) * u₁ t - ωa * ωb * u t := by rw [h_ab_sum, h_ab_prod]
      rw [hcoef1]
      simp only [Pi.sub_apply, neg_mul]
      ring
    have hW_eq := eqOn_of_hasDerivWithinAt_zero (convex_Icc 0 1) hW_deriv
      ⟨le_rfl, zero_le_one⟩ hx
    dsimp only [W] at hW_eq
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hW_eq
    calc u₁ x - ωb * u x
        = Complex.exp (ωa * x) * (Complex.exp (-ωa * x) * (u₁ x - ωb * u x)) := by
          rw [← mul_assoc, ← Complex.exp_add]
          have : ωa * (x : ℂ) + -ωa * (x : ℂ) = 0 := by ring
          rw [this, Complex.exp_zero, one_mul]
      _ = (u₁ 0 - ωb * u 0) * Complex.exp (ωa * x) := by rw [hW_eq, mul_comm]
  refine ⟨hA_sum, hA_deriv, fun x hx ↦ ?_⟩
  have h1 := hwron ω₁ ω₂ hsum hprod x hx
  have h2 := hwron ω₂ ω₁ (by rw [add_comm, hsum]) (by rw [mul_comm, hprod]) x hx
  have hsub : (ω₁ - ω₂) * u x =
      (u₁ 0 - ω₂ * u 0) * Complex.exp (ω₁ * x) - (u₁ 0 - ω₁ * u 0) * Complex.exp (ω₂ * x) := by
    linear_combination h1 - h2
  dsimp only [A₁, A₂]
  apply mul_left_cancel₀ hdiff_ne
  rw [hsub]
  field_simp [hdiff_ne]
  ring

/-- Uniqueness and polynomial-exponential representation on $[0, 1]$ in the double-root case
$\delta = \beta^2$. -/
private lemma eq_poly_exp_of_hasDerivWithinAt_ode {δ β : ℝ} (hδ : 0 < δ) (hcase : δ = β ^ 2)
    {u u₁ : ℝ → ℂ}
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u₁ x) (Icc (0 : ℝ) 1) x)
    (hu₁ : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt u₁
        ((δ : ℂ)⁻¹ * (-2 * Complex.I * (β : ℂ) * u₁ x + u x)) (Icc (0 : ℝ) 1) x) :
    let ω : ℂ := -Complex.I * (β : ℂ) / (δ : ℂ)
    let A : ℂ := u 0
    let B : ℂ := u₁ 0 - ω * u 0
    A = u 0 ∧ B + A * ω = u₁ 0 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, u x = (A + B * x) * Complex.exp (ω * x) := by
  intro ω A B
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  have hdω : (δ : ℂ) * ω = -Complex.I * (β : ℂ) := by
    dsimp only [ω]; rw [mul_comm, div_mul_cancel₀ _ hδC]
  have hcaseC : (δ : ℂ) = (β : ℂ) ^ 2 := by exact_mod_cast hcase
  have hsum : 2 * ω = -2 * Complex.I * (β : ℂ) * (δ : ℂ)⁻¹ := by
    dsimp only [ω]; field_simp [hδC]
  have hprod : ω ^ 2 = -(δ : ℂ)⁻¹ := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hδC)
    calc (δ : ℂ) ^ 2 * ω ^ 2
        = ((δ : ℂ) * ω) ^ 2 := by ring
      _ = (-Complex.I * (β : ℂ)) ^ 2 := by rw [hdω]
      _ = -(δ : ℂ) := by linear_combination (β : ℂ) ^ 2 * Complex.I_sq + hcaseC
      _ = (δ : ℂ) ^ 2 * -(δ : ℂ)⁻¹ := by field_simp [hδC]
  let W : ℝ → ℂ := fun t ↦ Complex.exp (-ω * t) * (u₁ t - ω * u t)
  have hW_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W 0 (Icc (0 : ℝ) 1) t := by
    intro t ht
    have hexp := (hasDerivAt_cexp_const_mul (-ω) t).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    have hlin := (hu₁ t ht).sub ((hu t ht).const_mul ω)
    refine (hexp.mul hlin).congr_deriv ?_
    have hcoef1 : (δ : ℂ)⁻¹ * (-2 * Complex.I * (β : ℂ) * u₁ t + u t) =
        2 * ω * u₁ t - ω ^ 2 * u t := by
      calc (δ : ℂ)⁻¹ * (-2 * Complex.I * (β : ℂ) * u₁ t + u t)
          = (-2 * Complex.I * (β : ℂ) * (δ : ℂ)⁻¹) * u₁ t - (-(δ : ℂ)⁻¹) * u t := by ring
        _ = 2 * ω * u₁ t - ω ^ 2 * u t := by rw [hsum, hprod]
    rw [hcoef1]
    simp only [Pi.sub_apply, neg_mul]
    ring
  have hW_const : ∀ t ∈ Icc (0 : ℝ) 1, W t = B := by
    intro t ht
    have heq := eqOn_of_hasDerivWithinAt_zero (convex_Icc 0 1) hW_deriv ⟨le_rfl, zero_le_one⟩ ht
    simpa [W, B] using heq
  let Q : ℝ → ℂ := fun t ↦ Complex.exp (-ω * t) * u t - B * t
  have hQ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Q 0 (Icc (0 : ℝ) 1) t := by
    intro t ht
    have hexp := (hasDerivAt_cexp_const_mul (-ω) t).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    have hbt : HasDerivWithinAt (fun s : ℝ ↦ B * (s : ℂ)) B (Icc (0 : ℝ) 1) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul B).hasDerivWithinAt
    refine ((hexp.mul (hu t ht)).sub hbt).congr_deriv ?_
    have hWt : Complex.exp (-ω * t) * (u₁ t - ω * u t) = B := hW_const t ht
    simp only [neg_mul] at hWt ⊢
    linear_combination hWt
  refine ⟨rfl, by dsimp only [A, B]; ring, fun x hx ↦ ?_⟩
  have hQ_eq := eqOn_of_hasDerivWithinAt_zero (convex_Icc 0 1) hQ_deriv ⟨le_rfl, zero_le_one⟩ hx
  dsimp only [Q] at hQ_eq
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, sub_zero] at hQ_eq
  have hexp_u : Complex.exp (-ω * x) * u x = A + B * x := by
    dsimp only [A]; linear_combination hQ_eq
  calc u x
      = Complex.exp (ω * x) * (Complex.exp (-ω * x) * u x) := by
        rw [← mul_assoc, ← Complex.exp_add]
        have : ω * (x : ℂ) + -ω * (x : ℂ) = 0 := by ring
        rw [this, Complex.exp_zero, one_mul]
    _ = (A + B * x) * Complex.exp (ω * x) := by rw [hexp_u, mul_comm]

private lemma exp_comb_ode_props {δ β : ℝ} (hδ : 0 < δ) {c : ℂ}
    (hc_sq : c ^ 2 = (δ : ℂ) - (β : ℂ) ^ 2) (A₁ A₂ : ℂ) :
    let ω₁ : ℂ := (-Complex.I * (β : ℂ) + c) / (δ : ℂ)
    let ω₂ : ℂ := (-Complex.I * (β : ℂ) - c) / (δ : ℂ)
    let g : ℝ → ℂ := fun x ↦ A₁ * Complex.exp (ω₁ * x) + A₂ * Complex.exp (ω₂ * x)
    ContDiff ℝ ⊤ g ∧ g 0 = A₁ + A₂ ∧
      deriv g = (fun x : ℝ ↦ A₁ * ω₁ * Complex.exp (ω₁ * x) + A₂ * ω₂ * Complex.exp (ω₂ * x)) ∧
      ∀ x : ℝ, (δ : ℂ) * deriv (deriv g) x + 2 * Complex.I * (β : ℂ) * deriv g x - g x = 0 := by
  intro ω₁ ω₂ g
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  have hdω₁ : (δ : ℂ) * ω₁ = -Complex.I * (β : ℂ) + c := by
    dsimp only [ω₁]; rw [mul_comm, div_mul_cancel₀ _ hδC]
  have hdω₂ : (δ : ℂ) * ω₂ = -Complex.I * (β : ℂ) - c := by
    dsimp only [ω₂]; rw [mul_comm, div_mul_cancel₀ _ hδC]
  have hcd : ContDiff ℝ ⊤ g :=
    (contDiff_const.mul (contDiff_cexp_const_mul ω₁)).add
      (contDiff_const.mul (contDiff_cexp_const_mul ω₂))
  have hg0 : g 0 = A₁ + A₂ := by simp [g]
  have hd1 : ∀ x : ℝ, HasDerivAt g
      (A₁ * ω₁ * Complex.exp (ω₁ * x) + A₂ * ω₂ * Complex.exp (ω₂ * x)) x := fun x ↦ by
    refine (((hasDerivAt_cexp_const_mul ω₁ x).const_mul A₁).add
      ((hasDerivAt_cexp_const_mul ω₂ x).const_mul A₂)).congr_deriv ?_
    ring
  have hderiv1 : deriv g =
      fun x : ℝ ↦ A₁ * ω₁ * Complex.exp (ω₁ * x) + A₂ * ω₂ * Complex.exp (ω₂ * x) :=
    funext fun x ↦ (hd1 x).deriv
  have hd2 : ∀ x : ℝ, deriv (deriv g) x =
      A₁ * ω₁ ^ 2 * Complex.exp (ω₁ * x) + A₂ * ω₂ ^ 2 * Complex.exp (ω₂ * x) := fun x ↦ by
    rw [hderiv1]
    exact ((((hasDerivAt_cexp_const_mul ω₁ x).const_mul (A₁ * ω₁)).add
      ((hasDerivAt_cexp_const_mul ω₂ x).const_mul (A₂ * ω₂))).congr_deriv (by ring)).deriv
  have hquad1 : (δ : ℂ) * ω₁ ^ 2 + 2 * Complex.I * (β : ℂ) * ω₁ - 1 = 0 := by
    apply mul_left_cancel₀ hδC
    rw [mul_zero]
    calc (δ : ℂ) * ((δ : ℂ) * ω₁ ^ 2 + 2 * Complex.I * (β : ℂ) * ω₁ - 1)
        = ((δ : ℂ) * ω₁) ^ 2 + 2 * Complex.I * (β : ℂ) * ((δ : ℂ) * ω₁) - (δ : ℂ) := by ring
      _ = (-Complex.I * (β : ℂ) + c) ^ 2 +
            2 * Complex.I * (β : ℂ) * (-Complex.I * (β : ℂ) + c) - (δ : ℂ) := by rw [hdω₁]
      _ = 0 := by linear_combination -(β : ℂ) ^ 2 * Complex.I_sq + hc_sq
  have hquad2 : (δ : ℂ) * ω₂ ^ 2 + 2 * Complex.I * (β : ℂ) * ω₂ - 1 = 0 := by
    apply mul_left_cancel₀ hδC
    rw [mul_zero]
    calc (δ : ℂ) * ((δ : ℂ) * ω₂ ^ 2 + 2 * Complex.I * (β : ℂ) * ω₂ - 1)
        = ((δ : ℂ) * ω₂) ^ 2 + 2 * Complex.I * (β : ℂ) * ((δ : ℂ) * ω₂) - (δ : ℂ) := by ring
      _ = (-Complex.I * (β : ℂ) - c) ^ 2 +
            2 * Complex.I * (β : ℂ) * (-Complex.I * (β : ℂ) - c) - (δ : ℂ) := by rw [hdω₂]
      _ = 0 := by linear_combination -(β : ℂ) ^ 2 * Complex.I_sq + hc_sq
  refine ⟨hcd, hg0, hderiv1, fun x ↦ ?_⟩
  rw [hd2 x, hderiv1]
  dsimp only [g]
  linear_combination A₁ * Complex.exp (ω₁ * x) * hquad1 + A₂ * Complex.exp (ω₂ * x) * hquad2

private lemma poly_exp_ode_props {δ β : ℝ} (hδ : 0 < δ) (hcase : δ = β ^ 2) (A B : ℂ) :
    let ω : ℂ := -Complex.I * (β : ℂ) / (δ : ℂ)
    let g : ℝ → ℂ := fun x ↦ (A + B * x) * Complex.exp (ω * x)
    ContDiff ℝ ⊤ g ∧ g 0 = A ∧
      deriv g = (fun x : ℝ ↦ (B + (A + B * x) * ω) * Complex.exp (ω * x)) ∧
      ∀ x : ℝ, (δ : ℂ) * deriv (deriv g) x + 2 * Complex.I * (β : ℂ) * deriv g x - g x = 0 := by
  intro ω g
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  have hdω : (δ : ℂ) * ω = -Complex.I * (β : ℂ) := by
    dsimp only [ω]; rw [mul_comm, div_mul_cancel₀ _ hδC]
  have hcaseC : (δ : ℂ) = (β : ℂ) ^ 2 := by exact_mod_cast hcase
  have hcd : ContDiff ℝ ⊤ g :=
    (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)).mul
      (contDiff_cexp_const_mul ω)
  have hg0 : g 0 = A := by simp [g]
  have hlin_d : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ A + B * (t : ℂ)) B x := fun x ↦ by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul B).const_add A
  have hd1 : ∀ x : ℝ, HasDerivAt g ((B + (A + B * x) * ω) * Complex.exp (ω * x)) x := fun x ↦ by
    refine ((hlin_d x).mul (hasDerivAt_cexp_const_mul ω x)).congr_deriv ?_
    ring
  have hderiv1 : deriv g = fun x : ℝ ↦ (B + (A + B * x) * ω) * Complex.exp (ω * x) :=
    funext fun x ↦ (hd1 x).deriv
  have hd2 : ∀ x : ℝ, deriv (deriv g) x =
      (2 * B * ω + (A + B * x) * ω ^ 2) * Complex.exp (ω * x) := fun x ↦ by
    rw [hderiv1]
    have hlin2 : HasDerivAt (fun t : ℝ ↦ B + (A + B * (t : ℂ)) * ω) (B * ω) x := by
      simpa using ((hlin_d x).mul_const ω).const_add B
    exact (((hlin2.mul (hasDerivAt_cexp_const_mul ω x))).congr_deriv (by ring)).deriv
  have hω_lin : (δ : ℂ) * ω + Complex.I * (β : ℂ) = 0 := by
    linear_combination hdω
  have hquad : (δ : ℂ) * ω ^ 2 + 2 * Complex.I * (β : ℂ) * ω - 1 = 0 := by
    apply mul_left_cancel₀ hδC
    rw [mul_zero]
    calc (δ : ℂ) * ((δ : ℂ) * ω ^ 2 + 2 * Complex.I * (β : ℂ) * ω - 1)
        = ((δ : ℂ) * ω) ^ 2 + 2 * Complex.I * (β : ℂ) * ((δ : ℂ) * ω) - (δ : ℂ) := by ring
      _ = (-Complex.I * (β : ℂ)) ^ 2 +
            2 * Complex.I * (β : ℂ) * (-Complex.I * (β : ℂ)) - (δ : ℂ) := by rw [hdω]
      _ = 0 := by linear_combination -(β : ℂ) ^ 2 * Complex.I_sq - hcaseC
  refine ⟨hcd, hg0, hderiv1, fun x ↦ ?_⟩
  rw [hd2 x, hderiv1]
  dsimp only [g]
  linear_combination (A + B * x) * Complex.exp (ω * x) * hquad +
    2 * B * Complex.exp (ω * x) * hω_lin

private lemma not_ae_eq_zero_unitIcc_of_continuous {g : ℝ → ℂ} (hg : Continuous g)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hgnz : g x₀ ≠ 0) :
    ¬ (g =ᵐ[unitIccMeasure] (0 : ℝ → ℂ)) := by
  intro hae
  have hopen : IsOpen {x : ℝ | g x ≠ 0} := isOpen_ne_fun hg continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen x₀ hgnz
  let a : ℝ := max 0 (x₀ - r / 2)
  let b : ℝ := min 1 (x₀ + r / 2)
  have hab : a < b := by
    dsimp only [a, b]
    refine max_lt (lt_min zero_lt_one (by linarith [hx₀.1]))
      (lt_min (by linarith [hx₀.2]) (by linarith))
  have hsub_Icc : Icc a b ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hsub_nz : Icc a b ⊆ {x : ℝ | g x ≠ 0} := fun x hx ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right 0 (x₀ - r / 2), hx.1],
      by linarith [min_le_right 1 (x₀ + r / 2), hx.2]⟩
  have hmeas_zero : unitIccMeasure {x : ℝ | g x ≠ 0} = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hae
    exact hae
  have hpos : 0 < unitIccMeasure {x : ℝ | g x ≠ 0} := by
    calc (0 : ENNReal)
        < ENNReal.ofReal (b - a) := ENNReal.ofReal_pos.2 (sub_pos.2 hab)
      _ = volume (Icc a b) := (Real.volume_Icc (a := a) (b := b)).symm
      _ = unitIccMeasure (Icc a b) := by
          rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.2 hsub_Icc]
      _ ≤ unitIccMeasure {x : ℝ | g x ≠ 0} := measure_mono hsub_nz
  exact hpos.ne' hmeas_zero

private lemma pointwise_integral_eq_of_ode {μ : ℂ} {δ : ℝ} {g : ℝ → ℂ} (hg : ContDiff ℝ ⊤ g)
    (hode : ∀ x ∈ Icc (0 : ℝ) 1,
      (δ : ℂ) * deriv (deriv g) x + 2 * Complex.I * (μ.im : ℂ) * deriv g x - g x = 0)
    (hbc0 : (δ : ℂ) * deriv g 0 + 2 * Complex.I * (μ.im : ℂ) * g 0 = 0)
    (hbc1 : (δ : ℂ) * g 1 - star μ * (∫ t in (0 : ℝ)..1, g t) = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      (δ : ℂ) * g x - star μ * (∫ t in (0 : ℝ)..x, g t) -
        μ * (∫ t in x..(1 : ℝ), g t) +
        (∫ t in x..(1 : ℝ), ∫ u in (0 : ℝ)..t, g u) = 0 := by
  obtain ⟨hg_diff, hg'_diff, hg'_cont, hg''_cont⟩ := contDiff_top_derivs hg
  have hg_cont : Continuous g := hg.continuous
  let H : ℝ → ℂ := fun t ↦ (δ : ℂ) * deriv g t + 2 * Complex.I * (μ.im : ℂ) * g t
  have hH_deriv : ∀ t : ℝ, HasDerivAt H
      ((δ : ℂ) * deriv (deriv g) t + 2 * Complex.I * (μ.im : ℂ) * deriv g t) t := fun t ↦
    ((hg'_diff t).hasDerivAt.const_mul (δ : ℂ)).add
      ((hg_diff t).hasDerivAt.const_mul (2 * Complex.I * (μ.im : ℂ)))
  have hprim : ∀ t ∈ Icc (0 : ℝ) 1, ∫ u in (0 : ℝ)..t, g u = H t := by
    intro t ht
    have hcongr : ∫ u in (0 : ℝ)..t, g u =
        ∫ u in (0 : ℝ)..t,
          ((δ : ℂ) * deriv (deriv g) u + 2 * Complex.I * (μ.im : ℂ) * deriv g u) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      have hu' : u ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ht hu
      exact (sub_eq_zero.1 (hode u hu')).symm
    have hint : IntervalIntegrable
        (fun u ↦ (δ : ℂ) * deriv (deriv g) u + 2 * Complex.I * (μ.im : ℂ) * deriv g u)
        volume 0 t :=
      ((hg''_cont.const_mul _).add (hg'_cont.const_mul _)).intervalIntegrable 0 t
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hH_deriv u) hint]
    dsimp only [H]
    rw [hbc0, sub_zero]
  intro x hx
  have hiter1 : ∫ t in x..(1 : ℝ), (∫ u in (0 : ℝ)..t, g u) = ∫ t in x..(1 : ℝ), H t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    exact hprim t (uIcc_subset_Icc hx ⟨zero_le_one, le_rfl⟩ ht)
  have hH_int : ∫ t in x..(1 : ℝ), H t =
      (δ : ℂ) * (g 1 - g x) + 2 * Complex.I * (μ.im : ℂ) * (∫ t in x..(1 : ℝ), g t) := by
    dsimp only [H]
    rw [intervalIntegral.integral_add ((hg'_cont.const_mul _).intervalIntegrable x 1)
      ((hg_cont.const_mul _).intervalIntegrable x 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hg_diff t).hasDerivAt)
        (hg'_cont.intervalIntegrable x 1)]
  have hadj_int : (∫ t in (0 : ℝ)..x, g t) + (∫ t in x..(1 : ℝ), g t) =
      ∫ t in (0 : ℝ)..1, g t :=
    intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable 0 x)
      (hg_cont.intervalIntegrable x 1)
  rw [hiter1, hH_int, ← sub_star_eq_two_mul_I_mul_im]
  linear_combination hbc1 - star μ * hadj_int

private lemma exists_within_ode_of_ae_integral {μ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    {f : Lp ℂ 2 unitIccMeasure} (hf_ne : f ≠ 0)
    (hae : ∀ᵐ x ∂unitIccMeasure,
      (δ : ℂ) * f x - star μ * (∫ t in (0 : ℝ)..x, f t) -
        μ * (∫ t in x..(1 : ℝ), f t) +
        (∫ t in x..(1 : ℝ), ∫ u in (0 : ℝ)..t, f u) = 0) :
    ∃ G H₁ : ℝ → ℂ,
      (∃ x ∈ Icc (0 : ℝ) 1, G x ≠ 0) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt G (H₁ x) (Icc (0 : ℝ) 1) x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt H₁
          ((δ : ℂ)⁻¹ * (-2 * Complex.I * (μ.im : ℂ) * H₁ x + G x)) (Icc (0 : ℝ) 1) x) ∧
      (δ : ℂ) * H₁ 0 + 2 * Complex.I * (μ.im : ℂ) * G 0 = 0 ∧
      (δ : ℂ) * G 1 - star μ * (∫ t in (0 : ℝ)..1, G t) = 0 := by
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  have hf_int : IntegrableOn f (Icc (0 : ℝ) 1) volume := (Lp.memLp f).integrable one_le_two
  have hf_uIcc : IntegrableOn f (uIcc (0 : ℝ) 1) volume := by rwa [uIcc_of_le zero_le_one]
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ x : ℝ, clamp x ∈ Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_eq : ∀ x ∈ Icc (0 : ℝ) 1, clamp x = x := fun x hx ↦ by
    dsimp only [clamp]; rw [min_eq_right hx.2, max_eq_right hx.1]
  let F₁ : ℝ → ℂ := fun t ↦ ∫ u in (0 : ℝ)..clamp t, f u
  have hF₁_cont : Continuous F₁ := by
    have hc : ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, f u) (Icc (0 : ℝ) 1) := by
      simpa only [uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval hf_uIcc
    exact hc.comp_continuous hclamp_cont hclamp_mem
  have hF₂_cont : Continuous (fun x ↦ ∫ t in clamp x..(1 : ℝ), f t) := by
    have hc : ContinuousOn (fun x ↦ ∫ t in x..(1 : ℝ), f t) (Icc (0 : ℝ) 1) := by
      simpa only [uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval_left hf_uIcc
    exact hc.comp_continuous hclamp_cont hclamp_mem
  have hF₃_cont : Continuous (fun x ↦ ∫ t in clamp x..(1 : ℝ), F₁ t) := by
    have hprim : Continuous (fun x ↦ ∫ t in (1 : ℝ)..x, F₁ t) :=
      Differentiable.continuous fun x ↦
        (hF₁_cont.integral_hasStrictDerivAt 1 x).hasDerivAt.differentiableAt
    have heq : (fun x ↦ ∫ t in clamp x..(1 : ℝ), F₁ t) =
        fun x ↦ -(∫ t in (1 : ℝ)..clamp x, F₁ t) :=
      funext fun x ↦ intervalIntegral.integral_symm 1 (clamp x)
    rw [heq]
    exact (hprim.comp hclamp_cont).neg
  let g₁ : ℝ → ℂ := fun x ↦
    (δ : ℂ)⁻¹ * (star μ * F₁ x + μ * (∫ t in clamp x..(1 : ℝ), f t) -
      ∫ t in clamp x..(1 : ℝ), F₁ t)
  have hg₁_cont : Continuous g₁ :=
    continuous_const.mul
      (((continuous_const.mul hF₁_cont).add (continuous_const.mul hF₂_cont)).sub hF₃_cont)
  have hf_ae_g₁ : (f : ℝ → ℂ) =ᵐ[unitIccMeasure] g₁ := by
    filter_upwards [hae, ae_mem_unitIcc] with x hx_eq hx_mem
    have hiter_eq : ∫ t in x..(1 : ℝ), F₁ t = ∫ t in x..(1 : ℝ), ∫ u in (0 : ℝ)..t, f u := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      dsimp only [F₁]
      rw [hclamp_eq t (uIcc_subset_Icc hx_mem ⟨zero_le_one, le_rfl⟩ ht)]
    dsimp only [g₁, F₁]
    rw [hclamp_eq x hx_mem, hiter_eq]
    apply mul_left_cancel₀ hδC
    rw [mul_inv_cancel_left₀ hδC]
    linear_combination hx_eq
  have hg₁_nz : ∃ x ∈ Icc (0 : ℝ) 1, g₁ x ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hf_ne
    rw [Lp.ext_iff]
    filter_upwards [hf_ae_g₁, ae_mem_unitIcc, Lp.coeFn_zero ℂ 2 unitIccMeasure] with x hfg hx hz
    rw [hfg, hz, Pi.zero_apply, hzero x hx]
  let P : ℝ → ℂ := fun t ↦ ∫ u in (0 : ℝ)..t, g₁ u
  have hP_deriv : ∀ t : ℝ, HasDerivAt P (g₁ t) t := fun t ↦
    (hg₁_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hP_cont : Continuous P := Differentiable.continuous fun t ↦ (hP_deriv t).differentiableAt
  let G : ℝ → ℂ := fun x ↦
    (δ : ℂ)⁻¹ * (star μ * (∫ t in (0 : ℝ)..x, g₁ t) +
      μ * (∫ t in x..(1 : ℝ), g₁ t) - ∫ t in x..(1 : ℝ), P t)
  have hG_eq_g₁ : ∀ x ∈ Icc (0 : ℝ) 1, G x = g₁ x := fun x hx ↦ by
    have hP_eq : ∀ t ∈ Icc (0 : ℝ) 1, P t = F₁ t := fun t ht ↦ by
      dsimp only [P, F₁]; rw [hclamp_eq t ht]
      exact (intervalIntegral_congr_of_ae_unitIcc hf_ae_g₁ ⟨le_rfl, zero_le_one⟩ ht).symm
    have h2 : ∫ t in x..(1 : ℝ), g₁ t = ∫ t in clamp x..(1 : ℝ), f t := by
      rw [hclamp_eq x hx]
      exact (intervalIntegral_congr_of_ae_unitIcc hf_ae_g₁ hx ⟨zero_le_one, le_rfl⟩).symm
    have h3 : ∫ t in x..(1 : ℝ), P t = ∫ t in clamp x..(1 : ℝ), F₁ t := by
      rw [hclamp_eq x hx]
      exact intervalIntegral.integral_congr fun t ht ↦
        hP_eq t (uIcc_subset_Icc hx ⟨zero_le_one, le_rfl⟩ ht)
    have h1 : ∫ t in (0 : ℝ)..x, g₁ t = F₁ x := hP_eq x hx
    dsimp only [G, g₁]
    rw [h1, h2, h3]
  let G₁ : ℝ → ℂ := fun x ↦ (δ : ℂ)⁻¹ * (-2 * Complex.I * (μ.im : ℂ) * g₁ x + P x)
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (G₁ x) x := fun x ↦ by
    have hd1 : HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, g₁ t) (g₁ x) x :=
      (hg₁_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
    have hd2 : HasDerivAt (fun y ↦ ∫ t in y..(1 : ℝ), g₁ t) (-g₁ x) x := by
      rw [funext fun y ↦ intervalIntegral.integral_symm 1 y (f := g₁)]
      exact (hg₁_cont.integral_hasStrictDerivAt 1 x).hasDerivAt.neg
    have hd3 : HasDerivAt (fun y ↦ ∫ t in y..(1 : ℝ), P t) (-P x) x := by
      rw [funext fun y ↦ intervalIntegral.integral_symm 1 y (f := P)]
      exact (hP_cont.integral_hasStrictDerivAt 1 x).hasDerivAt.neg
    refine ((((hd1.const_mul (star μ)).add (hd2.const_mul μ)).sub hd3).const_mul
      (δ : ℂ)⁻¹).congr_deriv ?_
    dsimp only [G₁]
    linear_combination -(δ : ℂ)⁻¹ * g₁ x * sub_star_eq_two_mul_I_mul_im μ
  let H₁ : ℝ → ℂ := fun x ↦ (δ : ℂ)⁻¹ * (-2 * Complex.I * (μ.im : ℂ) * G x + P x)
  have hH₁_eq_G₁ : ∀ x ∈ Icc (0 : ℝ) 1, H₁ x = G₁ x := fun x hx ↦ by
    dsimp only [H₁, G₁]; rw [hG_eq_g₁ x hx]
  obtain ⟨x₀, hx₀, hg₁_x₀⟩ := hg₁_nz
  refine ⟨G, H₁, ⟨x₀, hx₀, by rwa [hG_eq_g₁ x₀ hx₀]⟩,
    fun x hx ↦ by rw [hH₁_eq_G₁ x hx]; exact (hG_deriv x).hasDerivWithinAt,
    fun x hx ↦ ?_, ?_, ?_⟩
  · have hd : HasDerivAt H₁ ((δ : ℂ)⁻¹ * (-2 * Complex.I * (μ.im : ℂ) * G₁ x + g₁ x)) x :=
      (((hG_deriv x).const_mul (-2 * Complex.I * (μ.im : ℂ))).add (hP_deriv x)).const_mul (δ : ℂ)⁻¹
    rw [hH₁_eq_G₁ x hx, hG_eq_g₁ x hx]
    exact hd.hasDerivWithinAt
  · dsimp only [H₁, P]
    rw [intervalIntegral.integral_same, mul_inv_cancel_left₀ hδC]
    ring
  · have hintG : ∫ t in (0 : ℝ)..1, g₁ t = ∫ t in (0 : ℝ)..1, G t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      exact (hG_eq_g₁ t ht).symm
    have hG1 : (δ : ℂ) * G 1 = star μ * ∫ t in (0 : ℝ)..1, g₁ t := by
      dsimp only [G]
      rw [intervalIntegral.integral_same, intervalIntegral.integral_same, mul_inv_cancel_left₀ hδC]
      ring
    rw [hG1, hintG, sub_self]

private lemma exists_smooth_ode_of_within_ode {μ : ℂ} {δ : ℝ} (hδ : 0 < δ) {G H₁ : ℝ → ℂ}
    (hG_nz : ∃ x ∈ Icc (0 : ℝ) 1, G x ≠ 0)
    (hG_within : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt G (H₁ x) (Icc (0 : ℝ) 1) x)
    (hH₁_within : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt H₁
        ((δ : ℂ)⁻¹ * (-2 * Complex.I * (μ.im : ℂ) * H₁ x + G x)) (Icc (0 : ℝ) 1) x)
    (hbc0_G : (δ : ℂ) * H₁ 0 + 2 * Complex.I * (μ.im : ℂ) * G 0 = 0)
    (hbc1_G : (δ : ℂ) * G 1 - star μ * (∫ t in (0 : ℝ)..1, G t) = 0) :
    ∃ g : ℝ → ℂ,
      ContDiff ℝ ⊤ g ∧
      (∃ x ∈ Icc (0 : ℝ) 1, g x ≠ 0) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        (δ : ℂ) * deriv (deriv g) x + 2 * Complex.I * (μ.im : ℂ) * deriv g x - g x = 0) ∧
      (δ : ℂ) * deriv g 0 + 2 * Complex.I * (μ.im : ℂ) * g 0 = 0 ∧
      (δ : ℂ) * g 1 - star μ * (∫ t in (0 : ℝ)..1, g t) = 0 := by
  obtain ⟨x₀, hx₀, hG_x₀⟩ := hG_nz
  by_cases hcase : δ = μ.im ^ 2
  · obtain ⟨_, hB0, hrep⟩ :=
      eq_poly_exp_of_hasDerivWithinAt_ode hδ hcase hG_within hH₁_within
    set ω : ℂ := -Complex.I * (μ.im : ℂ) / (δ : ℂ)
    set A : ℂ := G 0
    set B : ℂ := H₁ 0 - ω * G 0
    let g : ℝ → ℂ := fun x ↦ (A + B * x) * Complex.exp (ω * x)
    obtain ⟨hcd, hg0, hdg, hode⟩ := poly_exp_ode_props hδ hcase A B
    change ContDiff ℝ ⊤ g at hcd
    change g 0 = A at hg0
    change deriv g = fun x : ℝ ↦ (B + (A + B * x) * ω) * Complex.exp (ω * x) at hdg
    change ∀ x : ℝ,
      (δ : ℂ) * deriv (deriv g) x + 2 * Complex.I * (μ.im : ℂ) * deriv g x - g x = 0 at hode
    have hg_eq_G : ∀ x ∈ Icc (0 : ℝ) 1, g x = G x := fun x hx ↦ (hrep x hx).symm
    have hint_eq : ∫ t in (0 : ℝ)..1, g t = ∫ t in (0 : ℝ)..1, G t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      exact hg_eq_G t ht
    refine ⟨g, hcd, ⟨x₀, hx₀, by rwa [hg_eq_G x₀ hx₀]⟩, fun x _ ↦ hode x, ?_, ?_⟩
    · rw [hdg, hg0]
      simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero, mul_one, hB0]
      exact hbc0_G
    · rw [hg_eq_G 1 ⟨zero_le_one, le_rfl⟩, hint_eq]
      exact hbc1_G
  · let c : ℂ :=
      if μ.im ^ 2 < δ then (√(δ - μ.im ^ 2) : ℂ) else Complex.I * (√(μ.im ^ 2 - δ) : ℂ)
    have hc_ne : c ≠ 0 := by
      dsimp only [c]
      split_ifs with hlt
      · exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (sub_pos.2 hlt)).ne'
      · have hgt : δ < μ.im ^ 2 := lt_of_le_of_ne (not_lt.1 hlt) hcase
        exact mul_ne_zero Complex.I_ne_zero
          (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (sub_pos.2 hgt)).ne')
    have hc_sq : c ^ 2 = (δ : ℂ) - (μ.im : ℂ) ^ 2 := by
      dsimp only [c]
      split_ifs with hlt
      · rw [← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.2 hlt.le), Complex.ofReal_sub,
          Complex.ofReal_pow]
      · have hgt : δ < μ.im ^ 2 := lt_of_le_of_ne (not_lt.1 hlt) hcase
        rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.2 hgt.le)]
        push_cast
        ring
    obtain ⟨hA0, hAd0, hrep⟩ :=
      eq_exp_comb_of_hasDerivWithinAt_ode hδ hc_ne hc_sq hG_within hH₁_within
    set ω₁ : ℂ := (-Complex.I * (μ.im : ℂ) + c) / (δ : ℂ)
    set ω₂ : ℂ := (-Complex.I * (μ.im : ℂ) - c) / (δ : ℂ)
    set A₁ : ℂ := (H₁ 0 - ω₂ * G 0) / (ω₁ - ω₂)
    set A₂ : ℂ := -(H₁ 0 - ω₁ * G 0) / (ω₁ - ω₂)
    let g : ℝ → ℂ := fun x ↦ A₁ * Complex.exp (ω₁ * x) + A₂ * Complex.exp (ω₂ * x)
    obtain ⟨hcd, hg0, hdg, hode⟩ := exp_comb_ode_props hδ hc_sq A₁ A₂
    change ContDiff ℝ ⊤ g at hcd
    change g 0 = A₁ + A₂ at hg0
    change deriv g =
      fun x : ℝ ↦ A₁ * ω₁ * Complex.exp (ω₁ * x) + A₂ * ω₂ * Complex.exp (ω₂ * x) at hdg
    change ∀ x : ℝ,
      (δ : ℂ) * deriv (deriv g) x + 2 * Complex.I * (μ.im : ℂ) * deriv g x - g x = 0 at hode
    have hg_eq_G : ∀ x ∈ Icc (0 : ℝ) 1, g x = G x := fun x hx ↦ (hrep x hx).symm
    have hint_eq : ∫ t in (0 : ℝ)..1, g t = ∫ t in (0 : ℝ)..1, G t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      exact hg_eq_G t ht
    refine ⟨g, hcd, ⟨x₀, hx₀, by rwa [hg_eq_G x₀ hx₀]⟩, fun x _ ↦ hode x, ?_, ?_⟩
    · rw [hdg, hg0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hA0, hAd0]
      exact hbc0_G
    · rw [hg_eq_G 1 ⟨zero_le_one, le_rfl⟩, hint_eq]
      exact hbc1_G

/-- For $\delta > 0$, $(V - \mu I)^* (V - \mu I)$ admits a nonzero eigenvector in $L^2[0, 1]$ with
eigenvalue $|\mu|^2 - \delta$ if and only if there exists a smooth function
$g \colon \mathbb{R} \to \mathbb{C}$ not identically zero on $[0, 1]$ satisfying the ODE
$\delta g''(x) + 2 i \mathrm{Im}(\mu) g'(x) - g(x) = 0$ on $[0, 1]$ and the boundary conditions
$\delta g'(0) + 2 i \mathrm{Im}(\mu) g(0) = 0$ and
$\delta g(1) - \overline{\mu}\int_0^1 g(t)\,dt = 0$. -/
theorem exists_volterra_gram_eigenvector_iff_ode {μ : ℂ} {δ : ℝ} (hδ : 0 < δ) :
    (∃ f : Lp ℂ 2 unitIccMeasure,
        f ≠ 0 ∧
        ((volterraL2CLM ℂ -
            μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)).adjoint ∘L
          (volterraL2CLM ℂ -
            μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))) f =
          ((‖μ‖ ^ 2 - δ : ℝ) : ℂ) • f) ↔
    ∃ g : ℝ → ℂ,
      ContDiff ℝ ⊤ g ∧
      (∃ x ∈ Icc (0 : ℝ) 1, g x ≠ 0) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        (δ : ℂ) * deriv (deriv g) x + 2 * Complex.I * (μ.im : ℂ) * deriv g x - g x = 0) ∧
      (δ : ℂ) * deriv g 0 + 2 * Complex.I * (μ.im : ℂ) * g 0 = 0 ∧
      (δ : ℂ) * g 1 - star μ * (∫ t in (0 : ℝ)..1, g t) = 0 := by
  constructor
  · rintro ⟨f, hf_ne, hf_eig⟩
    obtain ⟨G, H₁, hG_nz, hG_w, hH₁_w, hbc0, hbc1⟩ :=
      exists_within_ode_of_ae_integral hδ hf_ne
        ((volterra_gram_eigenvalue_iff_ae_integral f).1 hf_eig)
    exact exists_smooth_ode_of_within_ode hδ hG_nz hG_w hH₁_w hbc0 hbc1
  · rintro ⟨g, hg, ⟨x₀, hx₀, hgnz⟩, hode, hbc0, hbc1⟩
    have hpt := pointwise_integral_eq_of_ode hg hode hbc0 hbc1
    have hmem : MemLp g 2 unitIccMeasure := by
      refine MemLp.of_bound hg.continuous.aestronglyMeasurable
        (sSup ((fun x ↦ ‖g x‖) '' Icc 0 1)) ?_
      have hbdd : BddAbove ((fun x ↦ ‖g x‖) '' Icc (0 : ℝ) 1) :=
        (isCompact_Icc.image hg.continuous.norm).bddAbove
      filter_upwards [ae_mem_unitIcc] with x hx
      exact le_csSup hbdd ⟨x, hx, rfl⟩
    let f : Lp ℂ 2 unitIccMeasure := hmem.toLp g
    have hf_ae : (f : ℝ → ℂ) =ᵐ[unitIccMeasure] g := hmem.coeFn_toLp
    have hf_ne : f ≠ 0 := by
      intro hf0
      apply not_ae_eq_zero_unitIcc_of_continuous hg.continuous hx₀ hgnz
      exact hf_ae.symm.trans (hf0 ▸ Lp.coeFn_zero ℂ 2 unitIccMeasure)
    refine ⟨f, hf_ne, (volterra_gram_eigenvalue_iff_ae_integral f).2 ?_⟩
    filter_upwards [hf_ae, ae_mem_unitIcc] with x hfx hx
    have h1 : ∫ t in (0 : ℝ)..x, f t = ∫ t in (0 : ℝ)..x, g t :=
      intervalIntegral_congr_of_ae_unitIcc hf_ae ⟨le_rfl, zero_le_one⟩ hx
    have h2 : ∫ t in x..(1 : ℝ), f t = ∫ t in x..(1 : ℝ), g t :=
      intervalIntegral_congr_of_ae_unitIcc hf_ae hx ⟨zero_le_one, le_rfl⟩
    have h3 : ∫ t in x..(1 : ℝ), (∫ u in (0 : ℝ)..t, f u) =
        ∫ t in x..(1 : ℝ), (∫ u in (0 : ℝ)..t, g u) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have ht_mem : t ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc hx ⟨zero_le_one, le_rfl⟩ ht
      exact intervalIntegral_congr_of_ae_unitIcc hf_ae ⟨le_rfl, zero_le_one⟩ ht_mem
    rw [hfx, h1, h2, h3]
    exact hpt x hx

end ODEHelpers

/-! ### 3. Characteristic root equations across Cases I, II, and III -/

section CharacteristicCases

private lemma star_eq_re_sub_I_mul_im (μ : ℂ) : star μ = (μ.re : ℂ) - Complex.I * (μ.im : ℂ) := by
  apply Complex.ext <;> simp

/-- Shared boundary-value reduction for distinct characteristic roots
$\omega_{1, 2} = (-i\beta \pm c) / \delta$ with $c \ne 0$ and $c^2 = \delta - \beta^2$. -/
private lemma exists_bvp_solution_iff_exp_eq_of_distinct {μ : ℂ} {δ : ℝ} (hδ : 0 < δ) {c : ℂ}
    (hc : c ≠ 0) (hc_sq : c ^ 2 = (δ : ℂ) - (μ.im : ℂ) ^ 2) :
    (∃ g : ℝ → ℂ,
      ContDiff ℝ ⊤ g ∧
      (∃ x ∈ Icc (0 : ℝ) 1, g x ≠ 0) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        (δ : ℂ) * deriv (deriv g) x + 2 * Complex.I * (μ.im : ℂ) * deriv g x - g x = 0) ∧
      (δ : ℂ) * deriv g 0 + 2 * Complex.I * (μ.im : ℂ) * g 0 = 0 ∧
      (δ : ℂ) * g 1 - star μ * (∫ t in (0 : ℝ)..1, g t) = 0) ↔
    -((μ.re : ℂ) - c) * Complex.exp (2 * c / (δ : ℂ)) + ((μ.re : ℂ) + c) = 0 := by
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  set ω₁ : ℂ := (-Complex.I * (μ.im : ℂ) + c) / (δ : ℂ)
  set ω₂ : ℂ := (-Complex.I * (μ.im : ℂ) - c) / (δ : ℂ)
  have hdω₁ : (δ : ℂ) * ω₁ = -Complex.I * (μ.im : ℂ) + c := by
    dsimp only [ω₁]; rw [mul_comm, div_mul_cancel₀ _ hδC]
  have hdω₂ : (δ : ℂ) * ω₂ = -Complex.I * (μ.im : ℂ) - c := by
    dsimp only [ω₂]; rw [mul_comm, div_mul_cancel₀ _ hδC]
  have hsum : (δ : ℂ) * (ω₁ + ω₂) = -2 * Complex.I * (μ.im : ℂ) := by
    linear_combination hdω₁ + hdω₂
  have hprod : (δ : ℂ) * (ω₁ * ω₂) = -1 := by
    apply mul_left_cancel₀ hδC
    calc (δ : ℂ) * ((δ : ℂ) * (ω₁ * ω₂))
        = ((δ : ℂ) * ω₁) * ((δ : ℂ) * ω₂) := by ring
      _ = (-Complex.I * (μ.im : ℂ) + c) * (-Complex.I * (μ.im : ℂ) - c) := by rw [hdω₁, hdω₂]
      _ = (δ : ℂ) * -1 := by linear_combination (μ.im : ℂ) ^ 2 * Complex.I_sq - hc_sq
  have hω₁_ne : ω₁ ≠ 0 := fun h0 ↦ by simp [h0] at hprod
  have hω₂_ne : ω₂ ≠ 0 := fun h0 ↦ by simp [h0] at hprod
  have hdiff_ne : ω₁ - ω₂ ≠ 0 := by
    have hdiff : ω₁ - ω₂ = 2 * c / (δ : ℂ) := by dsimp only [ω₁, ω₂]; field_simp [hδC]; ring
    rw [hdiff]
    exact div_ne_zero (mul_ne_zero two_ne_zero hc) hδC
  have hmessy_iff :
      (δ : ℂ) * (ω₁ * Complex.exp ω₁ - ω₂ * Complex.exp ω₂) -
          star μ * (Complex.exp ω₁ - Complex.exp ω₂) = 0 ↔
        -((μ.re : ℂ) - c) * Complex.exp (2 * c / (δ : ℂ)) + ((μ.re : ℂ) + c) = 0 := by
    have hω_shift : ω₁ = ω₂ + 2 * c / (δ : ℂ) := by
      dsimp only [ω₁, ω₂]; field_simp [hδC]; ring
    have hexp_shift : Complex.exp ω₁ = Complex.exp ω₂ * Complex.exp (2 * c / (δ : ℂ)) := by
      rw [hω_shift, Complex.exp_add]
    have halg : (δ : ℂ) * (ω₁ * Complex.exp ω₁ - ω₂ * Complex.exp ω₂) -
          star μ * (Complex.exp ω₁ - Complex.exp ω₂) =
        Complex.exp ω₂ *
          (-((μ.re : ℂ) - c) * Complex.exp (2 * c / (δ : ℂ)) + ((μ.re : ℂ) + c)) := by
      calc (δ : ℂ) * (ω₁ * Complex.exp ω₁ - ω₂ * Complex.exp ω₂) -
            star μ * (Complex.exp ω₁ - Complex.exp ω₂)
          = ((δ : ℂ) * ω₁) * Complex.exp ω₁ - ((δ : ℂ) * ω₂) * Complex.exp ω₂ -
              star μ * (Complex.exp ω₁ - Complex.exp ω₂) := by ring
        _ = Complex.exp ω₂ *
              (-((μ.re : ℂ) - c) * Complex.exp (2 * c / (δ : ℂ)) + ((μ.re : ℂ) + c)) := by
              rw [hdω₁, hdω₂, star_eq_re_sub_I_mul_im, hexp_shift]
              ring
    rw [halg, mul_eq_zero, or_iff_right (Complex.exp_ne_zero ω₂)]
  rw [← hmessy_iff]
  constructor
  · rintro ⟨g, hg, ⟨x₀, hx₀, hgnz⟩, hode, hbc0, hbc1⟩
    obtain ⟨hu, hu₁⟩ := hasDerivWithinAt_ode_of_contDiff hδ hg hode
    obtain ⟨hA_sum, hA_deriv, hrep⟩ :=
      eq_exp_comb_of_hasDerivWithinAt_ode hδ hc hc_sq hu hu₁
    set A₁ : ℂ := (deriv g 0 - ω₂ * g 0) / (ω₁ - ω₂)
    set A₂ : ℂ := -(deriv g 0 - ω₁ * g 0) / (ω₁ - ω₂)
    change A₁ + A₂ = g 0 at hA_sum
    change A₁ * ω₁ + A₂ * ω₂ = deriv g 0 at hA_deriv
    change ∀ x ∈ Icc (0 : ℝ) 1,
      g x = A₁ * Complex.exp (ω₁ * x) + A₂ * Complex.exp (ω₂ * x) at hrep
    have hbc0_rel : A₁ * ω₂ + A₂ * ω₁ = 0 := by
      apply mul_left_cancel₀ (a := -(δ : ℂ)) (neg_ne_zero.2 hδC)
      rw [mul_zero]
      calc -(δ : ℂ) * (A₁ * ω₂ + A₂ * ω₁)
          = (δ : ℂ) * (A₁ * ω₁ + A₂ * ω₂) - ((δ : ℂ) * (ω₁ + ω₂)) * (A₁ + A₂) := by ring
        _ = (δ : ℂ) * deriv g 0 + 2 * Complex.I * (μ.im : ℂ) * g 0 := by
            rw [hsum, hA_sum, hA_deriv]; ring
        _ = 0 := hbc0
    let C : ℂ := A₁ / ω₁
    have hA₁_eq : A₁ = C * ω₁ := by dsimp only [C]; rw [div_mul_cancel₀ _ hω₁_ne]
    have hA₂_eq : A₂ = -C * ω₂ := by
      apply mul_right_cancel₀ hω₁_ne
      linear_combination hbc0_rel - ω₂ * hA₁_eq
    have hC_ne : C ≠ 0 := by
      intro hC0
      apply hgnz
      rw [hrep x₀ hx₀, hA₁_eq, hA₂_eq, hC0]
      simp
    have hg_form : ∀ x ∈ Icc (0 : ℝ) 1,
        g x = C * (ω₁ * Complex.exp (ω₁ * x) - ω₂ * Complex.exp (ω₂ * x)) := fun x hx ↦ by
      rw [hrep x hx, hA₁_eq, hA₂_eq]; ring
    let P₀ : ℝ → ℂ := fun t ↦ C * (Complex.exp (ω₁ * t) - Complex.exp (ω₂ * t))
    have hP₀_deriv : ∀ t : ℝ, HasDerivAt P₀
        (C * (ω₁ * Complex.exp (ω₁ * t) - ω₂ * Complex.exp (ω₂ * t))) t := fun t ↦
      (((hasDerivAt_cexp_const_mul ω₁ t).sub
        (hasDerivAt_cexp_const_mul ω₂ t)).const_mul C)
    have hint_g : ∫ t in (0 : ℝ)..1, g t = C * (Complex.exp ω₁ - Complex.exp ω₂) := by
      have hcongr : ∫ t in (0 : ℝ)..1, g t =
          ∫ t in (0 : ℝ)..1,
            C * (ω₁ * Complex.exp (ω₁ * t) - ω₂ * Complex.exp (ω₂ * t)) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht
        exact hg_form t ht
      have hintP : IntervalIntegrable
          (fun t : ℝ ↦ C * (ω₁ * Complex.exp (ω₁ * t) - ω₂ * Complex.exp (ω₂ * t)))
          volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hP₀_deriv t) hintP]
      simp [P₀]
    have hg1_val : g 1 = C * (ω₁ * Complex.exp ω₁ - ω₂ * Complex.exp ω₂) := by
      simpa using hg_form 1 ⟨zero_le_one, le_rfl⟩
    apply mul_left_cancel₀ hC_ne
    rw [mul_zero]
    rw [hg1_val, hint_g] at hbc1
    linear_combination hbc1
  · intro hmessy
    let g : ℝ → ℂ := fun x ↦ ω₁ * Complex.exp (ω₁ * x) - ω₂ * Complex.exp (ω₂ * x)
    have hg_eq : g = fun x : ℝ ↦ ω₁ * Complex.exp (ω₁ * x) + (-ω₂) * Complex.exp (ω₂ * x) := by
      ext x; ring
    obtain ⟨hcd, hg0, hdg, hode⟩ := exp_comb_ode_props hδ hc_sq ω₁ (-ω₂)
    change ContDiff ℝ ⊤ (fun x : ℝ ↦ ω₁ * Complex.exp (ω₁ * x) + (-ω₂) * Complex.exp (ω₂ * x))
      at hcd
    change (fun x : ℝ ↦ ω₁ * Complex.exp (ω₁ * x) + (-ω₂) * Complex.exp (ω₂ * x)) 0 =
      ω₁ + -ω₂ at hg0
    change deriv (fun x : ℝ ↦ ω₁ * Complex.exp (ω₁ * x) + (-ω₂) * Complex.exp (ω₂ * x)) =
      fun x : ℝ ↦ ω₁ * ω₁ * Complex.exp (ω₁ * x) + (-ω₂) * ω₂ * Complex.exp (ω₂ * x) at hdg
    change ∀ x : ℝ,
      (δ : ℂ) * deriv (deriv (fun x : ℝ ↦ ω₁ * Complex.exp (ω₁ * x) +
          (-ω₂) * Complex.exp (ω₂ * x))) x +
        2 * Complex.I * (μ.im : ℂ) * deriv (fun x : ℝ ↦ ω₁ * Complex.exp (ω₁ * x) +
          (-ω₂) * Complex.exp (ω₂ * x)) x -
        (fun x : ℝ ↦ ω₁ * Complex.exp (ω₁ * x) + (-ω₂) * Complex.exp (ω₂ * x)) x = 0 at hode
    rw [← hg_eq] at hcd hg0 hdg hode
    have hgnz : ∃ x ∈ Icc (0 : ℝ) 1, g x ≠ 0 := by
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [hg0, ← sub_eq_add_neg]
      exact hdiff_ne
    let P₀ : ℝ → ℂ := fun t ↦ Complex.exp (ω₁ * t) - Complex.exp (ω₂ * t)
    have hP₀_deriv : ∀ t : ℝ, HasDerivAt P₀ (g t) t := fun t ↦
      (hasDerivAt_cexp_const_mul ω₁ t).sub (hasDerivAt_cexp_const_mul ω₂ t)
    have hint_g : ∫ t in (0 : ℝ)..1, g t = Complex.exp ω₁ - Complex.exp ω₂ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hP₀_deriv t)
        (hcd.continuous.intervalIntegrable 0 1)]
      simp [P₀]
    refine ⟨g, hcd, hgnz, fun x _ ↦ hode x, ?_, ?_⟩
    · rw [hdg, hg0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      linear_combination (ω₁ - ω₂) * hsum
    · have hg1 : g 1 = ω₁ * Complex.exp ω₁ - ω₂ * Complex.exp ω₂ := by simp [g]
      rw [hg1, hint_g]
      exact hmessy

/-- **Case I ($\mathrm{Im}(\mu)^2 < \delta$)**: for $\delta \in (0, |\mu|^2)$ with
$\mathrm{Im}(\mu)^2 < \delta$, $(V - \mu I)^* (V - \mu I)$ has a nonzero eigenvector in $L^2[0, 1]$
with eigenvalue $|\mu|^2 - \delta$ if and only if
$\coth(\sqrt{\delta - \mathrm{Im}(\mu)^2} / \delta) =
\mathrm{Re}(\mu) / \sqrt{\delta - \mathrm{Im}(\mu)^2}$. -/
theorem exists_eigenvector_sub_iff_coth_of_im_sq_lt {μ : ℂ} {δ : ℝ}
    (hδ : δ ∈ Ioo 0 (‖μ‖ ^ 2)) (hcase : μ.im ^ 2 < δ) :
    (∃ f : Lp ℂ 2 unitIccMeasure,
        f ≠ 0 ∧
        ((volterraL2CLM ℂ -
            μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)).adjoint ∘L
          (volterraL2CLM ℂ -
            μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))) f =
          ((‖μ‖ ^ 2 - δ : ℝ) : ℂ) • f) ↔
      Real.coth (√(δ - μ.im ^ 2) / δ) = μ.re / √(δ - μ.im ^ 2) := by
  set γ : ℝ := √(δ - μ.im ^ 2)
  have hγ_pos : 0 < γ := Real.sqrt_pos.2 (sub_pos.2 hcase)
  have hc_ne : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ_pos.ne'
  have hc_sq : (γ : ℂ) ^ 2 = (δ : ℂ) - (μ.im : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.2 hcase.le), Complex.ofReal_sub,
      Complex.ofReal_pow]
  rw [exists_volterra_gram_eigenvector_iff_ode hδ.1,
    exists_bvp_solution_iff_exp_eq_of_distinct hδ.1 hc_ne hc_sq]
  set u : ℝ := γ / δ
  have hu_pos : 0 < u := div_pos hγ_pos hδ.1
  have hsh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.2 hu_pos
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hcast : -((μ.re : ℂ) - (γ : ℂ)) * Complex.exp (2 * (γ : ℂ) / (δ : ℂ)) +
        ((μ.re : ℂ) + (γ : ℂ)) =
      ((-(μ.re - γ) * Real.exp (2 * u) + (μ.re + γ) : ℝ) : ℂ) := by
    have h2u : 2 * (γ : ℂ) / (δ : ℂ) = ((2 * u : ℝ) : ℂ) := by
      dsimp only [u]; push_cast; ring
    rw [h2u, ← Complex.ofReal_exp]
    push_cast
    ring
  rw [hcast, Complex.ofReal_eq_zero, Real.coth_def, div_eq_div_iff hsh_pos.ne' hγ_pos.ne']
  have hcosh_id : 2 * Real.exp u * Real.cosh u = Real.exp (2 * u) + 1 := by
    rw [Real.cosh_eq]
    have h1 : Real.exp u * Real.exp u = Real.exp (2 * u) := by rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  have hsinh_id : 2 * Real.exp u * Real.sinh u = Real.exp (2 * u) - 1 := by
    rw [Real.sinh_eq]
    have h1 : Real.exp u * Real.exp u = Real.exp (2 * u) := by rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  constructor
  · intro hrel
    apply mul_left_cancel₀ (mul_pos two_pos hexp_pos).ne'
    calc 2 * Real.exp u * (Real.cosh u * γ)
        = (2 * Real.exp u * Real.cosh u) * γ := by ring
      _ = (Real.exp (2 * u) + 1) * γ := by rw [hcosh_id]
      _ = μ.re * (Real.exp (2 * u) - 1) := by linarith
      _ = μ.re * (2 * Real.exp u * Real.sinh u) := by rw [hsinh_id]
      _ = 2 * Real.exp u * (μ.re * Real.sinh u) := by ring
  · intro hrel
    have hmul : 2 * Real.exp u * (Real.cosh u * γ) = 2 * Real.exp u * (μ.re * Real.sinh u) := by
      rw [hrel]
    have hlin : (Real.exp (2 * u) + 1) * γ = μ.re * (Real.exp (2 * u) - 1) := by
      calc (Real.exp (2 * u) + 1) * γ
          = (2 * Real.exp u * Real.cosh u) * γ := by rw [hcosh_id]
        _ = 2 * Real.exp u * (Real.cosh u * γ) := by ring
        _ = 2 * Real.exp u * (μ.re * Real.sinh u) := hmul
        _ = μ.re * (2 * Real.exp u * Real.sinh u) := by ring
        _ = μ.re * (Real.exp (2 * u) - 1) := by rw [hsinh_id]
    linarith

/-- **Case II ($\delta = \mathrm{Im}(\mu)^2$)**: for $\delta \in (0, |\mu|^2)$ with
$\delta = \mathrm{Im}(\mu)^2$, $(V - \mu I)^* (V - \mu I)$ has a nonzero eigenvector in $L^2[0, 1]$
with eigenvalue $|\mu|^2 - \delta$ if and only if $\delta = \mathrm{Re}(\mu)$. -/
theorem exists_eigenvector_sub_iff_eq_re_of_eq_im_sq {μ : ℂ} {δ : ℝ}
    (hδ : δ ∈ Ioo 0 (‖μ‖ ^ 2)) (hcase : δ = μ.im ^ 2) :
    (∃ f : Lp ℂ 2 unitIccMeasure,
        f ≠ 0 ∧
        ((volterraL2CLM ℂ -
            μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)).adjoint ∘L
          (volterraL2CLM ℂ -
            μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))) f =
          ((‖μ‖ ^ 2 - δ : ℝ) : ℂ) • f) ↔
      δ = μ.re := by
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.1.ne'
  set ω : ℂ := -Complex.I * (μ.im : ℂ) / (δ : ℂ)
  have hdω : (δ : ℂ) * ω = -Complex.I * (μ.im : ℂ) := by
    dsimp only [ω]; field_simp [hδC]
  rw [exists_volterra_gram_eigenvector_iff_ode hδ.1]
  constructor
  · rintro ⟨g, hg, ⟨x₀, hx₀, hgnz⟩, hode, hbc0, hbc1⟩
    obtain ⟨hu, hu₁⟩ := hasDerivWithinAt_ode_of_contDiff hδ.1 hg hode
    obtain ⟨_, hB0, hrep⟩ := eq_poly_exp_of_hasDerivWithinAt_ode hδ.1 hcase hu hu₁
    set A : ℂ := g 0
    set B : ℂ := deriv g 0 - ω * g 0
    change B + A * ω = deriv g 0 at hB0
    change ∀ x ∈ Icc (0 : ℝ) 1, g x = (A + B * x) * Complex.exp (ω * x) at hrep
    have hB_eq : B = ω * A := by
      apply mul_left_cancel₀ hδC
      calc (δ : ℂ) * B
          = (δ : ℂ) * (B + A * ω) - 2 * ((δ : ℂ) * ω) * A + (δ : ℂ) * (ω * A) := by ring
        _ = (δ : ℂ) * deriv g 0 + 2 * Complex.I * (μ.im : ℂ) * g 0 + (δ : ℂ) * (ω * A) := by
            rw [hB0, hdω]; dsimp only [A]; ring
        _ = (δ : ℂ) * (ω * A) := by rw [hbc0, zero_add]
    have hA_ne : A ≠ 0 := by
      intro hA_zero
      apply hgnz
      rw [hrep x₀ hx₀, hB_eq, hA_zero]
      simp
    have hg_form : ∀ x ∈ Icc (0 : ℝ) 1, g x = A * (1 + ω * x) * Complex.exp (ω * x) :=
      fun x hx ↦ by rw [hrep x hx, hB_eq]; ring
    let P₀ : ℝ → ℂ := fun t ↦ A * (t : ℂ) * Complex.exp (ω * t)
    have hP₀_deriv : ∀ t : ℝ, HasDerivAt P₀ (A * (1 + ω * t) * Complex.exp (ω * t)) t := fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ A * (s : ℂ)) A t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul A
      refine (hlin.mul (hasDerivAt_cexp_const_mul ω t)).congr_deriv ?_
      ring
    have hint_g : ∫ t in (0 : ℝ)..1, g t = A * Complex.exp ω := by
      have hcongr : ∫ t in (0 : ℝ)..1, g t =
          ∫ t in (0 : ℝ)..1, A * (1 + ω * t) * Complex.exp (ω * t) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht
        exact hg_form t ht
      have hintP : IntervalIntegrable
          (fun t : ℝ ↦ A * (1 + ω * t) * Complex.exp (ω * t)) volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hP₀_deriv t) hintP]
      simp [P₀]
    have hg1_val : g 1 = A * (1 + ω) * Complex.exp ω := by
      simpa using hg_form 1 ⟨zero_le_one, le_rfl⟩
    have hrelC : ((δ : ℂ) * (1 + ω) - star μ) * (A * Complex.exp ω) = 0 := by
      rw [hg1_val, hint_g] at hbc1
      linear_combination hbc1
    have hfac_zero : (δ : ℂ) * (1 + ω) - star μ = 0 :=
      (mul_eq_zero.1 hrelC).resolve_right (mul_ne_zero hA_ne (Complex.exp_ne_zero ω))
    have hδ_re : (δ : ℂ) - (μ.re : ℂ) = 0 := by
      calc (δ : ℂ) - (μ.re : ℂ)
          = (δ : ℂ) + (-Complex.I * (μ.im : ℂ)) - ((μ.re : ℂ) - Complex.I * (μ.im : ℂ)) := by ring
        _ = (δ : ℂ) * (1 + ω) - star μ := by rw [← hdω, ← star_eq_re_sub_I_mul_im]; ring
        _ = 0 := hfac_zero
    exact Complex.ofReal_inj.1 (sub_eq_zero.1 hδ_re)
  · intro hδ_re
    let g : ℝ → ℂ := fun x ↦ (1 + ω * x) * Complex.exp (ω * x)
    obtain ⟨hcd, hg0, hdg, hode⟩ := poly_exp_ode_props hδ.1 hcase 1 ω
    change ContDiff ℝ ⊤ g at hcd
    change g 0 = 1 at hg0
    change deriv g = fun x : ℝ ↦ (ω + (1 + ω * x) * ω) * Complex.exp (ω * x) at hdg
    change ∀ x : ℝ,
      (δ : ℂ) * deriv (deriv g) x + 2 * Complex.I * (μ.im : ℂ) * deriv g x - g x = 0 at hode
    have hgnz : ∃ x ∈ Icc (0 : ℝ) 1, g x ≠ 0 :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [g]⟩
    let P₀ : ℝ → ℂ := fun t ↦ (t : ℂ) * Complex.exp (ω * t)
    have hP₀_deriv : ∀ t : ℝ, HasDerivAt P₀ (g t) t := fun t ↦ by
      refine ((Complex.ofRealCLM.hasDerivAt (x := t)).mul
        (hasDerivAt_cexp_const_mul ω t)).congr_deriv ?_
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, g]
      ring
    have hint_g : ∫ t in (0 : ℝ)..1, g t = Complex.exp ω := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hP₀_deriv t)
        (hcd.continuous.intervalIntegrable 0 1)]
      simp [P₀]
    refine ⟨g, hcd, hgnz, fun x _ ↦ hode x, ?_, ?_⟩
    · rw [hdg, hg0]
      simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero, mul_one, one_mul]
      linear_combination 2 * hdω
    · have hg1 : g 1 = (1 + ω) * Complex.exp ω := by simp [g]
      rw [hg1, hint_g, star_eq_re_sub_I_mul_im, ← hδ_re]
      linear_combination Complex.exp ω * hdω

/-- **Case III ($\delta < \mathrm{Im}(\mu)^2$)**: for $\delta \in (0, |\mu|^2)$ with
$\delta < \mathrm{Im}(\mu)^2$, $(V - \mu I)^* (V - \mu I)$ has a nonzero eigenvector in $L^2[0, 1]$
with eigenvalue $|\mu|^2 - \delta$ if and only if
$\sin(\sqrt{\mathrm{Im}(\mu)^2 - \delta} / \delta) \ne 0$ and
$\cot(\sqrt{\mathrm{Im}(\mu)^2 - \delta} / \delta) =
\mathrm{Re}(\mu) / \sqrt{\mathrm{Im}(\mu)^2 - \delta}$. -/
theorem exists_eigenvector_sub_iff_cot_of_lt_im_sq {μ : ℂ} {δ : ℝ}
    (hδ : δ ∈ Ioo 0 (‖μ‖ ^ 2)) (hcase : δ < μ.im ^ 2) :
    (∃ f : Lp ℂ 2 unitIccMeasure,
        f ≠ 0 ∧
        ((volterraL2CLM ℂ -
            μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)).adjoint ∘L
          (volterraL2CLM ℂ -
            μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))) f =
          ((‖μ‖ ^ 2 - δ : ℝ) : ℂ) • f) ↔
      Real.sin (√(μ.im ^ 2 - δ) / δ) ≠ 0 ∧
        Real.cot (√(μ.im ^ 2 - δ) / δ) = μ.re / √(μ.im ^ 2 - δ) := by
  set γ : ℝ := √(μ.im ^ 2 - δ)
  have hγ_pos : 0 < γ := Real.sqrt_pos.2 (sub_pos.2 hcase)
  let c : ℂ := Complex.I * (γ : ℂ)
  have hc_ne : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hγ_pos.ne')
  have hc_sq : c ^ 2 = (δ : ℂ) - (μ.im : ℂ) ^ 2 := by
    dsimp only [c]
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.2 hcase.le)]
    push_cast
    ring
  rw [exists_volterra_gram_eigenvector_iff_ode hδ.1,
    exists_bvp_solution_iff_exp_eq_of_distinct hδ.1 hc_ne hc_sq]
  set v : ℝ := γ / δ
  have hexp_iff :
      -((μ.re : ℂ) - c) * Complex.exp (2 * c / (δ : ℂ)) + ((μ.re : ℂ) + c) = 0 ↔
        γ * Real.cos v = μ.re * Real.sin v := by
    have h2v : 2 * c / (δ : ℂ) = 2 * (v : ℂ) * Complex.I := by
      dsimp only [c, v]; push_cast; ring
    have hexp_mul :
        Complex.exp (-(v : ℂ) * Complex.I) *
          (-((μ.re : ℂ) - c) * Complex.exp (2 * c / (δ : ℂ)) + ((μ.re : ℂ) + c)) =
          2 * Complex.I * (((γ * Real.cos v - μ.re * Real.sin v : ℝ)) : ℂ) := by
      have he1 : Complex.exp (-(v : ℂ) * Complex.I) * Complex.exp (2 * (v : ℂ) * Complex.I) =
          Complex.exp ((v : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; ring
      have he_pos : Complex.exp ((v : ℂ) * Complex.I) =
          (Real.cos v : ℂ) + (Real.sin v : ℂ) * Complex.I := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have he_neg : Complex.exp (-(v : ℂ) * Complex.I) =
          (Real.cos v : ℂ) - (Real.sin v : ℂ) * Complex.I := by
        have hnv : -(v : ℂ) * Complex.I = ((-v : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hnv, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
          Real.sin_neg, Complex.ofReal_neg]
        ring
      calc Complex.exp (-(v : ℂ) * Complex.I) *
            (-((μ.re : ℂ) - c) * Complex.exp (2 * c / (δ : ℂ)) + ((μ.re : ℂ) + c))
          = -((μ.re : ℂ) - c) *
              (Complex.exp (-(v : ℂ) * Complex.I) * Complex.exp (2 * (v : ℂ) * Complex.I)) +
            ((μ.re : ℂ) + c) * Complex.exp (-(v : ℂ) * Complex.I) := by rw [h2v]; ring
        _ = 2 * Complex.I * (((γ * Real.cos v - μ.re * Real.sin v : ℝ)) : ℂ) := by
            rw [he1, he_pos, he_neg]
            dsimp only [c]
            push_cast
            ring
    have hne1 : Complex.exp (-(v : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hne2 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    constructor
    · intro h0
      have hz : (2 : ℂ) * Complex.I * (((γ * Real.cos v - μ.re * Real.sin v : ℝ)) : ℂ) = 0 := by
        rw [← hexp_mul, h0, mul_zero]
      have hr : γ * Real.cos v - μ.re * Real.sin v = 0 :=
        Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 hz).resolve_left hne2)
      linarith
    · intro hr
      apply mul_left_cancel₀ hne1
      rw [hexp_mul, mul_zero, show γ * Real.cos v - μ.re * Real.sin v = 0 by linarith,
        Complex.ofReal_zero, mul_zero]
  rw [hexp_iff]
  constructor
  · intro hrel
    have hsin_ne : Real.sin v ≠ 0 := by
      intro hsin0
      have hcos0 : Real.cos v = 0 := by
        apply mul_left_cancel₀ hγ_pos.ne'
        rw [hrel, hsin0, mul_zero, mul_zero]
      have hpyth := Real.sin_sq_add_cos_sq v
      rw [hsin0, hcos0] at hpyth
      norm_num at hpyth
    refine ⟨hsin_ne, ?_⟩
    rw [Real.cot_eq_cos_div_sin, div_eq_div_iff hsin_ne hγ_pos.ne']
    linarith
  · rintro ⟨hsin_ne, hcot⟩
    rw [Real.cot_eq_cos_div_sin, div_eq_div_iff hsin_ne hγ_pos.ne'] at hcot
    linarith

end CharacteristicCases

end Papers.arxiv_2206_09937
