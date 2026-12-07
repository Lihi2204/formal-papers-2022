module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Towards the Generalized
   Riemann Hypothesis using only zeros of the Riemann zeta function", arXiv:2205.04576,
   https://arxiv.org/abs/2205.04576, DOI: https://doi.org/10.1007/s40993-023-00426-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.MellinTransform
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
public import Papers.arxiv_2205_04576.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserZetaLog
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel
import Papers.arxiv_2205_04576.ExplicitFormulaAux
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Smooth Explicit Formula and Test-Function Constructors

This module establishes the smooth explicit formula for compactly supported test functions
$\varphi \in C_c^\infty((1, \infty))$ together with smooth test-function rescaling and additive
Fourier-twist constructors and the unweighted Riemann Hypothesis asymptotic for smoothed von
Mangoldt sums.

## Main declarations

- `Papers.arxiv_2205_04576.testFunctionRescale`, `testFunctionRescale_apply`,
  `tsupport_testFunctionRescale_subset_Ioi_one`, `mellin_testFunctionRescale_eq`: rescaling
  $u \mapsto B(u / X)$ on $C_c^\infty(\mathbb{R}^+)$.
- `Papers.arxiv_2205_04576.testFunctionTwist`, `testFunctionTwist_apply`,
  `tsupport_testFunctionTwist_subset_Ioi_one`: additive Fourier twist
  $u \mapsto \mathrm{e}(-u \xi) B(u / X)$ on $C_c^\infty(\mathbb{R}^+)$.
- `Papers.arxiv_2205_04576.smooth_explicit_formula`,
  `Papers.arxiv_2205_04576.smooth_explicit_formula_twist`: the smooth explicit formula
  $\sum_{n \ge 1} \Lambda(n) \varphi(n) = \int_0^\infty (1 - (u^3 - u)^{-1}) \varphi(u) \, du -
  \sum_\rho \hat\varphi(\rho)$ for $\varphi \in C_c^\infty((1, \infty))$.
- `Papers.arxiv_2205_04576.exists_norm_vonMangoldt_testFunction_sub_main_le_of_RH`:
  unweighted RH asymptotic $\sum_{n \ge 1} \Lambda(n) B(n / X) = X \int_0^\infty B(u) \, du +
  O_B(X^{1 / 2})$ for $X > X_B$.

## Source correspondence

- `RH_versus_GRH_v02-uncommented.tex` (`arXiv:2205.04576`),
  Section 4 (eq. `(4.1)`, lines 653–665):
  `testFunctionTwist`, `smooth_explicit_formula`, `smooth_explicit_formula_twist`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2205_04576

open Complex Filter MeasureTheory Real Set Topology
open scoped Distributions ContDiff ArithmeticFunction

/-! ### 1. Smooth Test-Function Rescaling and Additive Fourier Twist -/

/-- Rescaling a smooth test function $B \in C_c^\infty(\mathbb{R}^+)$ by $X > 0$ via
$u \mapsto B(u / X)$. -/
noncomputable def testFunctionRescale (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ))
    {X : ℝ} (hX : 0 < X) : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ) where
  toFun u := B (u / X)
  contDiff' := B.contDiff.comp (contDiff_id.div_const X)
  hasCompactSupport' := hasCompactSupport_comp_div B hX
  tsupport_subset' := by
    obtain ⟨a, b, ha, _, hab⟩ := exists_Icc_tsupport_subset B
    refine (closure_minimal (s := Function.support (fun u : ℝ ↦ B (u / X)))
      (t := Set.Icc (X * a) (X * b)) ?_ isClosed_Icc).trans ?_
    · intro u hu
      have hmem : u / X ∈ Set.Icc a b := hab (subset_tsupport (B : ℝ → ℂ) hu)
      exact ⟨(le_div_iff₀' hX).mp hmem.1, (div_le_iff₀' hX).mp hmem.2⟩
    · intro u hu
      simp only [TopologicalSpace.Opens.coe_mk, Set.mem_Ioi]
      exact (mul_pos hX ha).trans_le hu.1

@[simp, grind =]
theorem testFunctionRescale_apply (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ))
    {X : ℝ} (hX : 0 < X) (u : ℝ) :
    testFunctionRescale B hX u = B (u / X) := by
  rfl

/-- Whenever $X > X_B$, the topological support of `testFunctionRescale B hX` lies in
$(1, \infty)$. -/
theorem tsupport_testFunctionRescale_subset_Ioi_one
    (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) {X : ℝ} (hX : cutoffX B < X) :
    tsupport (testFunctionRescale B ((cutoffX_pos B).trans hX) : ℝ → ℂ) ⊆ Set.Ioi (1 : ℝ) := by
  refine (tsupport_comp_div_subset_Ici_two hX).trans fun u hu ↦ ?_
  simp only [Set.mem_Ioi]
  linarith [Set.mem_Ici.mp hu]

/-- Scaling identity for the Mellin transform of `testFunctionRescale B hX`:
$\widehat{B(\cdot / X)}(s) = X^s \hat B(s)$. -/
theorem mellin_testFunctionRescale_eq (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ))
    {X : ℝ} (hX : 0 < X) (s : ℂ) :
    mellin (testFunctionRescale B hX : ℝ → ℂ) s = (X : ℂ) ^ s * mellin (B : ℝ → ℂ) s := by
  have hfn : (testFunctionRescale B hX : ℝ → ℂ) = fun u : ℝ ↦ B (X⁻¹ * u) := by
    ext u
    simp [div_eq_inv_mul]
  rw [hfn, mellin_comp_mul_left (B : ℝ → ℂ) s (inv_pos.mpr hX), smul_eq_mul]
  congr 1
  rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite]
  have harg : (X : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hX.le]
    exact Real.pi_ne_zero.symm
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h harg), Complex.cpow_neg, inv_inv]

/-- Additive Fourier twist $u \mapsto \mathrm{e}(-u \xi) B(u / X)$ of a rescaled test function
$B \in C_c^\infty(\mathbb{R}^+)$. -/
noncomputable def testFunctionTwist (ξ : ℝ) (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ))
    {X : ℝ} (hX : 0 < X) : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ) where
  toFun u := (Real.fourierChar (-u * ξ) : ℂ) * B (u / X)
  contDiff' := by
    have hexp : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ (Real.fourierChar (-u * ξ) : ℂ)) := by
      have hfun : (fun u : ℝ ↦ (Real.fourierChar (-u * ξ) : ℂ)) =
          fun u : ℝ ↦ Complex.exp ((((2 * Real.pi * (-u * ξ) : ℝ) : ℂ)) * I) := by
        ext u
        exact Real.fourierChar_apply (-u * ξ)
      rw [hfun]
      exact ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
        ((Complex.ofRealCLM.contDiff.comp
          (contDiff_const.mul (contDiff_id.neg.mul contDiff_const))).mul contDiff_const)
    exact hexp.mul (testFunctionRescale B hX).contDiff
  hasCompactSupport' := (testFunctionRescale B hX).hasCompactSupport.mul_left
  tsupport_subset' :=
    (tsupport_mul_subset_right (f := fun u : ℝ ↦ (Real.fourierChar (-u * ξ) : ℂ))
      (g := (testFunctionRescale B hX : ℝ → ℂ))).trans (testFunctionRescale B hX).tsupport_subset

@[simp, grind =]
theorem testFunctionTwist_apply (ξ : ℝ) (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ))
    {X : ℝ} (hX : 0 < X) (u : ℝ) :
    testFunctionTwist ξ B hX u = (Real.fourierChar (-u * ξ) : ℂ) * B (u / X) := by
  rfl

/-- Whenever $X > X_B$, the topological support of `testFunctionTwist ξ B hX` lies in
$(1, \infty)$. -/
theorem tsupport_testFunctionTwist_subset_Ioi_one
    (ξ : ℝ) (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) {X : ℝ} (hX : cutoffX B < X) :
    tsupport (testFunctionTwist ξ B ((cutoffX_pos B).trans hX) : ℝ → ℂ) ⊆ Set.Ioi (1 : ℝ) :=
  (tsupport_mul_subset_right (f := fun u : ℝ ↦ (Real.fourierChar (-u * ξ) : ℂ))
    (g := (testFunctionRescale B ((cutoffX_pos B).trans hX) : ℝ → ℂ))).trans
    (tsupport_testFunctionRescale_subset_Ioi_one B hX)

/-! ### 2. Left Half-Plane Properties of `riemannZeta` and `logDeriv riemannZeta` -/

private lemma riemannZeta_eq_zero_iff_of_re_lt_zero {s : ℂ} (hs : s.re < 0) :
    riemannZeta s = 0 ↔ ∃ k : ℕ, s = -((2 * (k + 1) : ℕ) : ℂ) := by
  constructor
  · intro hζ
    set w : ℂ := 1 - s
    have hw_re : 1 < w.re := by simp only [w, sub_re, one_re]; linarith
    have hw_not_neg : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n h ↦ by
      have := congrArg Complex.re h
      simp only [neg_re, natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_ne1 : w ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp only [one_re] at this; linarith
    have hfe := riemannZeta_one_sub hw_not_neg hw_ne1
    rw [show 1 - w = s by simp [w]] at hfe
    rw [hfe] at hζ
    have hζw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re hw_re.le
    have hΓw : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    have hpow : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero
        (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))]
      exact Complex.exp_ne_zero _
    have hcos : Complex.cos ((Real.pi : ℂ) * w / 2) = 0 := by
      by_contra hne
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow) hΓw) hne) hζw hζ
    rw [Complex.cos_eq_zero_iff] at hcos
    rcases hcos with ⟨m, hm⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hw_eq : w = (2 * (m : ℂ) + 1) := by
      have hmul : (Real.pi : ℂ) * w = (Real.pi : ℂ) * (2 * (m : ℂ) + 1) := by
        linear_combination 2 * hm
      exact mul_left_cancel₀ hpi hmul
    have hs_eq : s = -(2 * (m : ℂ)) := by
      have hw_def : w = 1 - s := rfl
      linear_combination hw_def - hw_eq
    have hm_pos : 0 < m := by
      have hre := congrArg Complex.re hs_eq
      simp only [neg_re, mul_re, re_ofNat, intCast_re, im_ofNat, intCast_im, mul_zero,
        sub_zero] at hre
      have hm_r : (0 : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast hm_r
    obtain ⟨k, hk⟩ : ∃ k : ℕ, m = ((k + 1 : ℕ) : ℤ) :=
      ⟨(m - 1).toNat, by omega⟩
    refine ⟨k, ?_⟩
    rw [hs_eq, hk]
    push_cast
    ring
  · rintro ⟨k, rfl⟩
    have heq : (-((2 * (k + 1) : ℕ) : ℂ)) = -2 * ((k : ℂ) + 1) := by push_cast; ring
    rw [heq]
    exact riemannZeta_neg_two_mul_nat_add_one k

private lemma meromorphicOrderAt_riemannZeta_neg_two_mul_succ (k : ℕ) :
    meromorphicOrderAt riemannZeta (-((2 * (k + 1) : ℕ) : ℂ)) = ((1 : ℤ) : WithTop ℤ) := by
  set z₀ : ℂ := -((2 * (k + 1) : ℕ) : ℂ)
  set f : ℂ → ℂ := fun z ↦
    2 * (2 * (Real.pi : ℂ)) ^ (-(1 - z)) * Complex.Gamma (1 - z) * riemannZeta (1 - z)
  set g : ℂ → ℂ := fun z ↦ Complex.cos ((Real.pi : ℂ) * (1 - z) / 2)
  have hz₀_re : z₀.re = -(2 * ((k : ℝ) + 1)) := by
    simp only [z₀, neg_re, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
      mul_re, re_ofNat, add_re, natCast_re, one_re, im_ofNat, add_im, natCast_im, one_im,
      add_zero, mul_zero, sub_zero]
  have h1z₀_re : (1 - z₀).re = 2 * (k : ℝ) + 3 := by
    simp only [sub_re, one_re, hz₀_re]; ring
  have hU_open : IsOpen {z : ℂ | z.re < 0} := isOpen_lt Complex.continuous_re continuous_const
  have hz₀_mem : z₀ ∈ {z : ℂ | z.re < 0} := by
    change z₀.re < 0
    rw [hz₀_re]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hgerm : riemannZeta =ᶠ[𝓝[≠] z₀] f * g := by
    filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hz₀_mem)] with z (hz : z.re < 0)
    have hw_re : 1 < (1 - z).re := by simp only [sub_re, one_re]; linarith
    have hw_not_neg : ∀ n : ℕ, 1 - z ≠ -(n : ℂ) := fun n h ↦ by
      have := congrArg Complex.re h
      simp only [neg_re, natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_ne1 : 1 - z ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp only [one_re] at this; linarith
    have hfe := riemannZeta_one_sub hw_not_neg hw_ne1
    rw [show 1 - (1 - z) = z by ring] at hfe
    simp only [Pi.mul_apply, f, g]
    rw [hfe]; ring
  have hf_an : AnalyticAt ℂ f z₀ := by
    have h1sub : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z) z₀ := analyticAt_const.sub analyticAt_id
    have h2π : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hpow_an : AnalyticAt ℂ (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (-(1 - z))) z₀ := by
      have heq : (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (-(1 - z))) =
          fun z : ℂ ↦ Complex.exp (Complex.log (2 * (Real.pi : ℂ)) * (-(1 - z))) := by
        ext z; exact Complex.cpow_def_of_ne_zero h2π _
      rw [heq]
      exact (analyticAt_const.mul h1sub.neg).cexp
    have hΓ_an : AnalyticAt ℂ (fun z : ℂ ↦ Complex.Gamma (1 - z)) z₀ := by
      have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      have hdiff_on : DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} := fun w hw ↦
        (Complex.differentiableAt_Gamma w (fun m h ↦ by
          have := congrArg Complex.re h; simp only [neg_re, natCast_re] at this
          have hw' : 0 < w.re := hw
          linarith [Nat.cast_nonneg (α := ℝ) m])).differentiableWithinAt
      have hΓ_at : AnalyticAt ℂ Complex.Gamma (1 - z₀) :=
        hdiff_on.analyticAt (hopen.mem_nhds (by
          change 0 < (1 - z₀).re
          linarith [Nat.cast_nonneg (α := ℝ) k]))
      exact hΓ_at.comp h1sub
    have hζ_an : AnalyticAt ℂ (fun z : ℂ ↦ riemannZeta (1 - z)) z₀ := by
      have hne1 : 1 - z₀ ≠ 1 := fun h ↦ by
        have := congrArg Complex.re h
        rw [h1z₀_re, one_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) k]
      exact (analyticOn_riemannZeta _ hne1).comp h1sub
    exact ((analyticAt_const.mul hpow_an).mul hΓ_an).mul hζ_an
  have hf_ne : f z₀ ≠ 0 := by
    dsimp only [f]
    have h2π : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hpow : (2 * (Real.pi : ℂ)) ^ (-(1 - z₀)) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero h2π]; exact Complex.exp_ne_zero _
    have hΓ : Complex.Gamma (1 - z₀) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hζ : riemannZeta (1 - z₀) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow) hΓ) hζ
  have hg_an : AnalyticAt ℂ g z₀ := by
    have hdiff : Differentiable ℂ g := fun z ↦
      ((differentiableAt_const _).mul ((differentiableAt_const _).sub differentiableAt_id)
        |>.div_const 2).ccos
    exact hdiff.analyticAt z₀
  have hg_zero : g z₀ = 0 := by
    dsimp only [g, z₀]
    rw [Complex.cos_eq_zero_iff]
    refine ⟨(k : ℤ) + 1, ?_⟩
    push_cast
    ring
  have hg_deriv : HasDerivAt g ((Real.pi : ℂ) / 2 * Complex.sin ((Real.pi : ℂ) * (1 - z₀) / 2))
      z₀ := by
    have harg : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) * (1 - z) / 2) (-(Real.pi : ℂ) / 2) z₀ := by
      have h1 : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1 : ℂ) z₀ := by
        simpa using (hasDerivAt_id z₀).const_sub (1 : ℂ)
      simpa [mul_neg, neg_div] using (h1.const_mul (Real.pi : ℂ)).div_const 2
    have hcos_d := harg.ccos
    refine hcos_d.congr_deriv ?_
    ring
  have hg_deriv_ne : deriv g z₀ ≠ 0 := by
    rw [hg_deriv.deriv]
    have hpi : (Real.pi : ℂ) / 2 ≠ 0 :=
      div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero
    have hsin : Complex.sin ((Real.pi : ℂ) * (1 - z₀) / 2) ≠ 0 := by
      have hsq := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * (1 - z₀) / 2)
      rw [show Complex.cos ((Real.pi : ℂ) * (1 - z₀) / 2) = 0 from hg_zero] at hsq
      intro h0
      rw [h0] at hsq
      norm_num at hsq
    exact mul_ne_zero hpi hsin
  have hg_ord : meromorphicOrderAt g z₀ = ((1 : ℤ) : WithTop ℤ) := by
    rw [hg_an.meromorphicOrderAt_eq, hg_an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hg_zero
      hg_deriv_ne]
    rfl
  rw [meromorphicOrderAt_congr hgerm, meromorphicOrderAt_mul_of_ne_zero hf_an hf_ne, hg_ord]

private lemma residue_mellinZetaIntegrand_neg_two_mul_succ
    (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (k : ℕ) :
    TauCeti.Contour.residue (mellinZetaIntegrand φ) (-((2 * (k + 1) : ℕ) : ℂ)) =
      -mellin (φ : ℝ → ℂ) (-((2 * (k + 1) : ℕ) : ℂ)) := by
  have h := residue_neg_logDeriv_mul_of_order
    (TauCeti.meromorphic_riemannZeta (-((2 * (k + 1) : ℕ) : ℂ)))
    (meromorphicOrderAt_riemannZeta_neg_two_mul_succ k)
    ((differentiable_mellin_testFunction φ).analyticAt _)
  have hfun : mellinZetaIntegrand φ =
      fun z ↦ (-logDeriv riemannZeta z) * mellin (φ : ℝ → ℂ) z := by
    ext z; exact mellinZetaIntegrand_apply φ z
  rw [hfun, h]
  simp

private lemma norm_tan_mul_pi_div_two_le_of_dist (w : ℂ)
    (hdist : ∀ m : ℤ, (1 / 2 : ℝ) ≤ |w.re - (2 * (m : ℝ) + 1)| ∨ 1 ≤ |w.im|) :
    ‖Complex.tan ((Real.pi : ℂ) * w / 2)‖ ≤ 3 := by
  set a : ℝ := Real.pi * w.re / 2
  set b : ℝ := Real.pi * w.im / 2
  have harg : (Real.pi : ℂ) * w / 2 = (a : ℂ) + (b : ℂ) * I := by
    apply Complex.ext <;> simp [a, b]
  have hsin_le : ‖Complex.sin ((a : ℂ) + (b : ℂ) * I)‖ ≤ Real.cosh b := by
    have hsq := ExplicitPrimeAbundancy.sq_norm_sin_add_mul_I a b
    have hle : Real.sin a ^ 2 + Real.sinh b ^ 2 ≤ Real.cosh b ^ 2 := by
      have h1 : Real.sin a ^ 2 ≤ 1 := by
        nlinarith [Real.sin_sq_add_cos_sq a, sq_nonneg (Real.cos a)]
      have h2 : Real.cosh b ^ 2 - Real.sinh b ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq b
      linarith
    have hsq_le : ‖Complex.sin ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 ≤ Real.cosh b ^ 2 := by linarith
    nlinarith [norm_nonneg (Complex.sin ((a : ℂ) + (b : ℂ) * I)), Real.cosh_pos b]
  have hcos_sq :
      ‖Complex.cos ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 = Real.cos a ^ 2 + Real.sinh b ^ 2 := by
    have hcos_eq : Complex.cos ((a : ℂ) + (b : ℂ) * I) =
        Complex.sin (((a + Real.pi / 2 : ℝ) : ℂ) + (b : ℂ) * I) := by
      have h1 : ((a + Real.pi / 2 : ℝ) : ℂ) + (b : ℂ) * I =
          ((a : ℂ) + (b : ℂ) * I) + (Real.pi : ℂ) / 2 := by push_cast; ring
      rw [h1, Complex.sin_add_pi_div_two]
    rw [hcos_eq, ExplicitPrimeAbundancy.sq_norm_sin_add_mul_I, Real.sin_add_pi_div_two]
  rw [harg, Complex.tan_eq_sin_div_cos, norm_div]
  rcases le_or_gt 1 |w.im| with him | him
  · have hb_ge : Real.pi / 2 ≤ |b| := by
      dsimp only [b]
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
      nlinarith [Real.pi_pos]
    have h1_le : (1 : ℝ) ≤ |b| := by linarith [Real.two_le_pi]
    have hsinh_ge : Real.cosh b / 2 ≤ |Real.sinh b| := by
      rw [ExplicitPrimeAbundancy.abs_sinh_eq_sinh_abs, ← Real.cosh_abs]
      set y : ℝ := |b|
      have hy : 1 ≤ y := h1_le
      rw [Real.cosh_eq, Real.sinh_eq]
      have hexp : 3 * Real.exp (-y) ≤ Real.exp y := by
        have h3 : (3 : ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (2 : ℝ)
          linarith
        calc 3 * Real.exp (-y) ≤ Real.exp 2 * Real.exp (-y) := by gcongr
          _ = Real.exp (2 - y) := by rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp y := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hcos_ge : Real.cosh b / 2 ≤ ‖Complex.cos ((a : ℂ) + (b : ℂ) * I)‖ := by
      have h1 : |Real.sinh b| ≤ ‖Complex.cos ((a : ℂ) + (b : ℂ) * I)‖ := by
        have hsq : |Real.sinh b| ^ 2 ≤ ‖Complex.cos ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 := by
          rw [sq_abs, hcos_sq]; nlinarith [sq_nonneg (Real.cos a)]
        nlinarith [abs_nonneg (Real.sinh b), norm_nonneg (Complex.cos ((a : ℂ) + (b : ℂ) * I))]
      exact hsinh_ge.trans h1
    have hpos : 0 < Real.cosh b / 2 := half_pos (Real.cosh_pos b)
    calc ‖Complex.sin ((a : ℂ) + (b : ℂ) * I)‖ / ‖Complex.cos ((a : ℂ) + (b : ℂ) * I)‖
        ≤ Real.cosh b / (Real.cosh b / 2) :=
          div_le_div₀ (Real.cosh_pos b).le hsin_le hpos hcos_ge
      _ = 2 := by field_simp [(Real.cosh_pos b).ne']
      _ ≤ 3 := by norm_num
  · have hre_dist : ∀ m : ℤ, (1 / 2 : ℝ) ≤ |w.re - (2 * (m : ℝ) + 1)| := fun m ↦
      (hdist m).resolve_right (not_le.mpr him)
    have hcos_a : (1 / 2 : ℝ) ≤ |Real.cos a| := by
      set m : ℤ := round (w.re / 2)
      have hm_le : |w.re / 2 - (m : ℝ)| ≤ 1 / 2 := abs_sub_round (w.re / 2)
      have hdiff_le : |w.re - 2 * (m : ℝ)| ≤ 1 / 2 := by
        rcases le_total (2 * (m : ℝ)) w.re with hge | hle
        · have h1 := hre_dist m
          rw [abs_of_nonneg (by linarith)]
          rw [abs_sub_le_iff] at hm_le
          have hlt : w.re ≤ 2 * (m : ℝ) + 1 := by linarith
          rw [abs_of_nonpos (by linarith)] at h1
          linarith
        · have h1 := hre_dist (m - 1)
          rw [abs_of_nonpos (by linarith)]
          rw [abs_sub_le_iff] at hm_le
          push_cast at h1
          have hgt : 2 * (m : ℝ) - 1 ≤ w.re := by linarith
          rw [abs_of_nonneg (by linarith)] at h1
          linarith
      set θ : ℝ := Real.pi * (w.re - 2 * (m : ℝ)) / 2
      have ha_eq : a = θ + (m : ℝ) * Real.pi := by dsimp only [a, θ]; ring
      have habs_cos : |Real.cos a| = |Real.cos θ| := by
        rw [ha_eq, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      rw [habs_cos]
      have hθ_le : |θ| ≤ Real.pi / 4 := by
        dsimp only [θ]
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
        nlinarith [Real.pi_pos]
      have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos θ := by
        rw [← Real.cos_abs θ]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg θ, hθ_le.trans (by linarith [Real.pi_pos])⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_le
      have hhalf_le : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / 4) := by
        rw [Real.cos_pi_div_four]
        have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
        linarith
      exact (hhalf_le.trans hcos_ge).trans (le_abs_self _)
    have hcos_ge_sq :
        (1 / 4 : ℝ) + Real.sinh b ^ 2 ≤ ‖Complex.cos ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 := by
      rw [hcos_sq]
      have : (1 / 4 : ℝ) ≤ Real.cos a ^ 2 := by
        have h := sq_le_sq₀ (by norm_num) (abs_nonneg (Real.cos a)) |>.mpr hcos_a
        rw [sq_abs] at h; norm_num at h; exact h
      linarith
    have hcosh_le : Real.cosh b ^ 2 ≤ 4 * ((1 / 4 : ℝ) + Real.sinh b ^ 2) := by
      have h2 : Real.cosh b ^ 2 = 1 + Real.sinh b ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq b]
      nlinarith [sq_nonneg (Real.sinh b)]
    have hcos_ge : Real.cosh b / 2 ≤ ‖Complex.cos ((a : ℂ) + (b : ℂ) * I)‖ := by
      have hsq : (Real.cosh b / 2) ^ 2 ≤ ‖Complex.cos ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 := by
        nlinarith
      nlinarith [Real.cosh_pos b, norm_nonneg (Complex.cos ((a : ℂ) + (b : ℂ) * I))]
    have hpos : 0 < Real.cosh b / 2 := half_pos (Real.cosh_pos b)
    calc ‖Complex.sin ((a : ℂ) + (b : ℂ) * I)‖ / ‖Complex.cos ((a : ℂ) + (b : ℂ) * I)‖
        ≤ Real.cosh b / (Real.cosh b / 2) :=
          div_le_div₀ (Real.cosh_pos b).le hsin_le hpos hcos_ge
      _ = 2 := by field_simp [(Real.cosh_pos b).ne']
      _ ≤ 3 := by norm_num

private lemma logDeriv_riemannZeta_eq_one_sub_of_re_lt_zero {s : ℂ} (hs : s.re < 0)
    (hζs : riemannZeta s ≠ 0) :
    logDeriv riemannZeta s =
      -logDeriv riemannZeta (1 - s) + Complex.log (2 * (Real.pi : ℂ)) -
        Complex.digamma (1 - s) +
        (Real.pi : ℂ) / 2 * Complex.tan ((Real.pi : ℂ) * (1 - s) / 2) := by
  set w : ℂ := 1 - s
  have hw_re : 1 < w.re := by simp only [w, sub_re, one_re]; linarith
  have hw_not_neg : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n h ↦ by
    have := congrArg Complex.re h
    simp only [neg_re, natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw_ne1 : w ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp only [one_re] at this; linarith
  have hζw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re hw_re.le
  have hcos : Complex.cos ((Real.pi : ℂ) * w / 2) ≠ 0 := by
    intro h0
    have hfe := riemannZeta_one_sub hw_not_neg hw_ne1
    rw [show 1 - w = s by simp [w], h0, mul_zero, zero_mul] at hfe
    exact hζs hfe
  have hU_open : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hfe_nhds : (riemannZeta ∘ (1 - ·)) =ᶠ[𝓝 w]
      fun z : ℂ ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z *
        Complex.cos ((Real.pi : ℂ) * z / 2) * riemannZeta z := by
    filter_upwards [hU_open.mem_nhds hw_re] with z (hz : 1 < z.re)
    have hz_nn : ∀ n : ℕ, z ≠ -(n : ℂ) := fun n h ↦ by
      have := congrArg Complex.re h; simp only [neg_re, natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hz1 : z ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp only [one_re] at this; linarith
    exact riemannZeta_one_sub hz_nn hz1
  have h2π : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpow_ne : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h2π]; exact Complex.exp_ne_zero _
  have hΓ_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hpow_diff : DifferentiableAt ℂ (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (-z)) w :=
    (hasDerivAt_neg' w).differentiableAt.const_cpow (Or.inl h2π)
  have hΓ_diff : DifferentiableAt ℂ Complex.Gamma w :=
    Complex.differentiableAt_Gamma w (fun m ↦ hw_not_neg m)
  have hcos_arg : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) * z / 2) ((Real.pi : ℂ) / 2) w := by
    simpa using ((hasDerivAt_id w).const_mul (Real.pi : ℂ)).div_const 2
  have hcos_diff : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.cos ((Real.pi : ℂ) * z / 2)) w :=
    hcos_arg.ccos.differentiableAt
  have hζ_diff : DifferentiableAt ℂ riemannZeta w := differentiableAt_riemannZeta hw_ne1
  have hld_eq := (logDeriv_congr_nhds hfe_nhds).eq_of_nhds
  have hld_lhs : logDeriv (riemannZeta ∘ (1 - ·)) w = -logDeriv riemannZeta s := by
    have h1w : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1 : ℂ) w := by
      simpa using (hasDerivAt_id w).const_sub (1 : ℂ)
    have hs1 : s ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; rw [one_re] at this; linarith
    have hdiff_s : DifferentiableAt ℂ riemannZeta (1 - w) := by
      rw [show 1 - w = s by simp [w]]; exact differentiableAt_riemannZeta hs1
    rw [logDeriv_comp hdiff_s h1w.differentiableAt, h1w.deriv, show 1 - w = s by simp [w]]
    ring
  rw [hld_lhs] at hld_eq
  rw [logDeriv_fun_mul (f := fun z ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z *
        Complex.cos ((Real.pi : ℂ) * z / 2)) (g := riemannZeta) w
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow_ne) hΓ_ne) hcos) hζw
      (((differentiableAt_const _).mul hpow_diff).mul hΓ_diff |>.mul hcos_diff) hζ_diff,
    logDeriv_fun_mul (f := fun z ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z)
      (g := fun z ↦ Complex.cos ((Real.pi : ℂ) * z / 2)) w
      (mul_ne_zero (mul_ne_zero two_ne_zero hpow_ne) hΓ_ne) hcos
      (((differentiableAt_const _).mul hpow_diff).mul hΓ_diff) hcos_diff,
    logDeriv_fun_mul (f := fun z ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-z)) (g := Complex.Gamma) w
      (mul_ne_zero two_ne_zero hpow_ne) hΓ_ne
      ((differentiableAt_const _).mul hpow_diff) hΓ_diff,
    logDeriv_fun_mul (f := fun _ : ℂ ↦ (2 : ℂ)) (g := fun z ↦ (2 * (Real.pi : ℂ)) ^ (-z)) w
      two_ne_zero hpow_ne (differentiableAt_const _) hpow_diff] at hld_eq
  have hld_two : logDeriv (fun _ : ℂ ↦ (2 : ℂ)) w = 0 := by simp [logDeriv_apply]
  have hld_pow : logDeriv (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (-z)) w =
      -Complex.log (2 * (Real.pi : ℂ)) := by
    have hd : HasDerivAt (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (-z))
        ((2 * (Real.pi : ℂ)) ^ (-w) * Complex.log (2 * (Real.pi : ℂ)) * (-1)) w := by
      simpa using (hasDerivAt_neg' w).const_cpow (c := 2 * (Real.pi : ℂ)) (Or.inl h2π)
    rw [logDeriv_apply, hd.deriv]
    field_simp [hpow_ne]
  have hld_Γ : logDeriv Complex.Gamma w = Complex.digamma w :=
    (congrFun Complex.digamma_def w).symm
  have hld_cos : logDeriv (fun z : ℂ ↦ Complex.cos ((Real.pi : ℂ) * z / 2)) w =
      -((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * w / 2) := by
    rw [logDeriv_apply, hcos_arg.ccos.deriv, Complex.tan_eq_sin_div_cos]
    field_simp [hcos]
  rw [hld_two, hld_pow, hld_Γ, hld_cos, zero_add] at hld_eq
  linear_combination -hld_eq

/-- Uniform logarithmic bound on `‖logDeriv riemannZeta s‖` in the left half-plane `Re s ≤ -1/2`
away from the trivial zeros (specifically when either `|s.im| ≥ 1` or `dist((1-s).re, 2ℤ+1) ≥ 1/2`).
-/
private lemma norm_logDeriv_riemannZeta_le_of_re_le_neg_half :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re ≤ -1 / 2 →
      (∀ m : ℤ, (1 / 2 : ℝ) ≤ |(1 - s).re - (2 * (m : ℝ) + 1)| ∨ 1 ≤ |s.im|) →
      ‖logDeriv riemannZeta s‖ ≤ C * Real.log (‖s‖ + 3) := by
  set M_ld : ℝ := ‖-logDeriv riemannZeta (3 / 2 : ℂ)‖
  set C₀ : ℝ := M_ld + ‖Complex.log (2 * (Real.pi : ℂ))‖ + 5 + Real.pi + 3 * Real.pi / 2 + 1
  have hlog3 : 1 ≤ Real.log 3 := by
    have h3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr h3
  refine ⟨C₀, by positivity, fun s hs_re hdist ↦ ?_⟩
  set w : ℂ := 1 - s
  have hw_re : 3 / 2 ≤ w.re := by simp only [w, sub_re, one_re]; linarith
  have hw_im : |w.im| = |s.im| := by simp only [w, sub_im, one_im, zero_sub, abs_neg]
  have hw_norm_ge : 3 / 2 ≤ ‖w‖ := by
    have h := Complex.abs_re_le_norm w
    rw [abs_of_pos (by linarith)] at h; exact hw_re.trans h
  have hw_norm_le : ‖w‖ ≤ ‖s‖ + 3 := by
    calc ‖1 - s‖ ≤ ‖(1 : ℂ)‖ + ‖s‖ := norm_sub_le 1 s
      _ = ‖s‖ + 1 := by rw [norm_one]; ring
      _ ≤ ‖s‖ + 3 := by linarith
  have hζs : riemannZeta s ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := (riemannZeta_eq_zero_iff_of_re_lt_zero (by linarith)).mp h0
    have h1 := hdist ((k : ℤ) + 1)
    have hre_eq : (1 - s).re = 2 * (((k : ℤ) + 1 : ℤ) : ℝ) + 1 := by
      rw [hk]; simp; ring
    have him_eq : s.im = 0 := by rw [hk]; simp
    rcases h1 with hre_ge | him_ge
    · rw [hre_eq, sub_self, abs_zero] at hre_ge; norm_num at hre_ge
    · rw [him_eq, abs_zero] at him_ge; norm_num at him_ge
  rw [logDeriv_riemannZeta_eq_one_sub_of_re_lt_zero (by linarith) hζs]
  have hld_w : ‖logDeriv riemannZeta w‖ ≤ M_ld := by
    have hw1 : 1 < w.re := by linarith
    have h32 : (1 : ℝ) < (3 / 2 : ℂ).re := by norm_num
    have hLw : -logDeriv riemannZeta w = LSeries (fun n ↦ (Λ n : ℂ)) w := by
      rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw1, logDeriv_apply,
        neg_div]
    have hL32 : -logDeriv riemannZeta (3 / 2 : ℂ) =
        LSeries (fun n ↦ (Λ n : ℂ)) (3 / 2 : ℂ) := by
      rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h32, logDeriv_apply,
        neg_div]
    have hsum_w := (ArithmeticFunction.LSeriesSummable_vonMangoldt hw1).norm
    have hsum_32 := (ArithmeticFunction.LSeriesSummable_vonMangoldt h32).norm
    have hle_term : ∀ n : ℕ, ‖LSeries.term (fun k ↦ (Λ k : ℂ)) w n‖ ≤
        ‖LSeries.term (fun k ↦ (Λ k : ℂ)) (3 / 2 : ℂ) n‖ := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term]
      · rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
        simp only [hn, ↓reduceIte]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        have hpow_le : (n : ℝ) ^ ((3 / 2 : ℂ).re) ≤ (n : ℝ) ^ w.re :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num; exact hw_re)
        exact div_le_div_of_nonneg_left (norm_nonneg _)
          (Real.rpow_pos_of_pos (by linarith) _) hpow_le
    have hre32 : (∑' n : ℕ, ‖LSeries.term (fun k ↦ (Λ k : ℂ)) (3 / 2 : ℂ) n‖) =
        (-logDeriv riemannZeta (3 / 2 : ℂ)).re := by
      have hreal : LSeries (fun k ↦ (Λ k : ℂ)) (3 / 2 : ℂ) =
          ((∑' n : ℕ,
            ‖LSeries.term (fun k ↦ (Λ k : ℂ)) (3 / 2 : ℂ) n‖ : ℝ) : ℂ) := by
        rw [LSeries, Complex.ofReal_tsum]
        refine tsum_congr fun n ↦ ?_
        rcases eq_or_ne n 0 with rfl | hn
        · simp [LSeries.term]
        · rw [LSeries.norm_term_eq]
          simp only [LSeries.term, hn, ↓reduceIte, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.ofReal_div,
            Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
          congr 2; norm_num
      rw [hL32, hreal, Complex.ofReal_re]
    rw [← norm_neg, hLw, LSeries]
    calc ‖∑' n : ℕ, LSeries.term (fun k ↦ (Λ k : ℂ)) w n‖
        ≤ ∑' n : ℕ, ‖LSeries.term (fun k ↦ (Λ k : ℂ)) w n‖ :=
          norm_tsum_le_tsum_norm hsum_w
      _ ≤ ∑' n : ℕ, ‖LSeries.term (fun k ↦ (Λ k : ℂ)) (3 / 2 : ℂ) n‖ :=
          hsum_w.tsum_le_tsum hle_term hsum_32
      _ = (-logDeriv riemannZeta (3 / 2 : ℂ)).re := hre32
      _ ≤ M_ld := Complex.re_le_norm _
  have hdig_w : ‖Complex.digamma w‖ ≤ 5 + Real.log (‖s‖ + 3) + Real.pi := by
    have harg : |w.arg| ≤ Real.pi - Real.pi / 2 := by
      rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Complex.abs_arg_le_pi_div_two_iff]
      linarith
    have hsec := Complex.norm_digamma_sub_log_le_of_abs_arg_le (s := w) (δ := Real.pi / 2)
      (by positivity) (by linarith [Real.pi_pos]) harg
    rw [Real.cos_pi_div_two] at hsec
    have hsec' : ‖Complex.digamma w - Complex.log w‖ ≤ 5 := by
      refine hsec.trans ?_
      have : (1 + 4 / (1 - (0 : ℝ)) ^ 2) / ‖w‖ = 5 / ‖w‖ := by norm_num
      rw [this, div_le_iff₀ (by linarith)]
      linarith
    have hlogw : ‖Complex.log w‖ ≤ Real.log (‖s‖ + 3) + Real.pi := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log w)
      rw [Complex.log_re, Complex.log_im,
        abs_of_nonneg (Real.log_nonneg (by linarith))] at h1
      have h2 : Real.log ‖w‖ ≤ Real.log (‖s‖ + 3) := Real.log_le_log (by linarith) hw_norm_le
      linarith [Complex.abs_arg_le_pi w]
    calc ‖Complex.digamma w‖ = ‖(Complex.digamma w - Complex.log w) + Complex.log w‖ := by ring_nf
      _ ≤ ‖Complex.digamma w - Complex.log w‖ + ‖Complex.log w‖ := norm_add_le _ _
      _ ≤ 5 + Real.log (‖s‖ + 3) + Real.pi := by linarith
  have htan_w : ‖(Real.pi : ℂ) / 2 * Complex.tan ((Real.pi : ℂ) * w / 2)‖ ≤ 3 * Real.pi / 2 := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_ofNat]
    have htan := norm_tan_mul_pi_div_two_le_of_dist w (fun m ↦ by
      simpa only [hw_im] using hdist m)
    have := mul_le_mul_of_nonneg_left htan (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    linarith
  have hlog_ge1 : 1 ≤ Real.log (‖s‖ + 3) :=
    hlog3.trans (Real.log_le_log (by norm_num) (by linarith [norm_nonneg s]))
  have htri1 := norm_add_le (-logDeriv riemannZeta w + Complex.log (2 * (Real.pi : ℂ)) -
      Complex.digamma w) ((Real.pi : ℂ) / 2 * Complex.tan ((Real.pi : ℂ) * w / 2))
  have htri2 := norm_sub_le (-logDeriv riemannZeta w + Complex.log (2 * (Real.pi : ℂ)))
    (Complex.digamma w)
  have htri3 := norm_add_le (-logDeriv riemannZeta w) (Complex.log (2 * (Real.pi : ℂ)))
  rw [norm_neg] at htri3
  have hsum_le : ‖-logDeriv riemannZeta w + Complex.log (2 * (Real.pi : ℂ)) -
      Complex.digamma w + (Real.pi : ℂ) / 2 * Complex.tan ((Real.pi : ℂ) * w / 2)‖ ≤
      (M_ld + ‖Complex.log (2 * (Real.pi : ℂ))‖ + 5 + Real.pi + 3 * Real.pi / 2) +
        Real.log (‖s‖ + 3) := by linarith
  have hC₀_sub : M_ld + ‖Complex.log (2 * (Real.pi : ℂ))‖ + 5 + Real.pi + 3 * Real.pi / 2 =
      C₀ - 1 := by dsimp only [C₀]; ring
  have hC₀_ge1 : 0 ≤ C₀ - 1 := by
    rw [← hC₀_sub]; positivity
  nlinarith

/-! ### 3. Leftward Contour Shift Across Trivial Zeros and Explicit Formula -/

private lemma integrable_mellinZetaIntegrand_neg_odd
    (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (N : ℕ) :
    Integrable (fun t : ℝ ↦
      mellinZetaIntegrand φ ((-((2 * N + 1 : ℕ) : ℂ)) + (t : ℂ) * I)) := by
  obtain ⟨a, b, ha, _, hab⟩ := exists_Icc_tsupport_subset φ
  obtain ⟨C_φ, hC_φ, hdec⟩ := mellin_testFunction_decay φ ha hab 3
  obtain ⟨C_ζ, hC_ζ, hld⟩ := norm_logDeriv_riemannZeta_le_of_re_le_neg_half
  set σ : ℝ := -((2 * N + 1 : ℕ) : ℝ)
  set K : ℝ := C_ζ * C_φ * max (a ^ σ) (b ^ σ) * ((2 * (N : ℝ) + 4) + 1)
  have hline : Continuous (fun t : ℝ ↦ ((σ : ℂ) + (t : ℂ) * I)) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcont : Continuous (fun t : ℝ ↦ mellinZetaIntegrand φ ((σ : ℂ) + (t : ℂ) * I)) := by
    have hfun : (fun t : ℝ ↦ mellinZetaIntegrand φ ((σ : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ ↦ (-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)) *
          mellin (φ : ℝ → ℂ) ((σ : ℂ) + (t : ℂ) * I) := by
      ext t; exact mellinZetaIntegrand_apply φ _
    rw [hfun]
    refine Continuous.mul ?_ ((differentiable_mellin_testFunction φ).continuous.comp hline)
    refine Continuous.neg (continuous_iff_continuousAt.mpr fun t ↦ ?_)
    have hre : (((σ : ℂ) + (t : ℂ) * I)).re = σ := by simp
    have hs1 : ((σ : ℂ) + (t : ℂ) * I) ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; rw [hre, one_re] at this
      dsimp only [σ] at this; push_cast at this; linarith [Nat.cast_nonneg (α := ℝ) N]
    have hζne : riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := by
      intro h0
      have hre_neg : (((σ : ℂ) + (t : ℂ) * I)).re < 0 := by
        rw [hre]; dsimp only [σ]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]
      obtain ⟨k, hk⟩ := (riemannZeta_eq_zero_iff_of_re_lt_zero hre_neg).mp h0
      have hrek := congrArg Complex.re hk
      rw [hre] at hrek
      dsimp only [σ] at hrek
      have hnat : 2 * N + 1 = 2 * (k + 1) := by
        have : ((2 * N + 1 : ℕ) : ℝ) = ((2 * (k + 1) : ℕ) : ℝ) := by
          simpa using congrArg Neg.neg hrek
        exact_mod_cast this
      omega
    exact ContinuousAt.comp (g := logDeriv riemannZeta)
      (f := fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * I)
      (AnalyticAt.logDeriv
        (analyticOn_riemannZeta _ hs1) hζne).continuousAt hline.continuousAt
  have hfn : (fun t : ℝ ↦ mellinZetaIntegrand φ ((-((2 * N + 1 : ℕ) : ℂ)) + (t : ℂ) * I)) =
      fun t : ℝ ↦ mellinZetaIntegrand φ ((σ : ℂ) + (t : ℂ) * I) := by
    ext t; simp [σ]
  rw [hfn]
  refine (integrable_inv_one_add_sq.const_mul K).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have h1s_re : (1 - s).re = 2 * ((N : ℝ) + 1) := by
    simp only [sub_re, one_re, hs_re, σ]; push_cast; ring
  have hdist : ∀ m : ℤ, (1 / 2 : ℝ) ≤ |(1 - s).re - (2 * (m : ℝ) + 1)| ∨ 1 ≤ |s.im| := by
    intro m
    left
    rw [h1s_re]
    have hdiff : 2 * ((N : ℝ) + 1) - (2 * (m : ℝ) + 1) =
        (((2 * ((N : ℤ) + 1 - m) - 1 : ℤ) : ℝ)) := by push_cast; ring
    rw [hdiff, ← Int.cast_abs]
    have hne0 : (2 * ((N : ℤ) + 1 - m) - 1 : ℤ) ≠ 0 := by omega
    have hge1 : (1 : ℤ) ≤ |2 * ((N : ℤ) + 1 - m) - 1| := Int.one_le_abs hne0
    have hge1' : (1 : ℝ) ≤ ((|2 * ((N : ℤ) + 1 - m) - 1| : ℤ) : ℝ) := by exact_mod_cast hge1
    linarith
  have h1 := hld s
    (by rw [hs_re]; dsimp only [σ]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]) hdist
  have h2 := hdec s
  rw [hs_re, hs_im] at h2
  have hnorm_s : ‖s‖ + 3 ≤ ((2 * (N : ℝ) + 4) + 1) * (1 + |t|) := by
    have htri := Complex.norm_le_abs_re_add_abs_im s
    rw [hs_re, hs_im] at htri
    have habs_σ : |σ| = 2 * (N : ℝ) + 1 := by
      dsimp only [σ]; rw [abs_neg, abs_of_nonneg (by positivity)]; push_cast; ring
    rw [habs_σ] at htri
    nlinarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) N]
  have hlog_nn : 0 ≤ Real.log (‖s‖ + 3) := Real.log_nonneg (by linarith [norm_nonneg s])
  have hlog_le : Real.log (‖s‖ + 3) ≤ ((2 * (N : ℝ) + 4) + 1) * (1 + |t|) := by
    have hpos : 0 < ‖s‖ + 3 := by positivity
    linarith [Real.log_le_sub_one_of_pos hpos, hnorm_s]
  have hmax_pos : 0 < max (a ^ σ) (b ^ σ) := lt_max_of_lt_left (Real.rpow_pos_of_pos ha _)
  have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
  rw [mellinZetaIntegrand_apply, norm_mul, norm_neg]
  calc ‖logDeriv riemannZeta s‖ * ‖mellin (φ : ℝ → ℂ) s‖
      ≤ (C_ζ * Real.log (‖s‖ + 3)) * (C_φ * max (a ^ σ) (b ^ σ) / (1 + |t|) ^ 3) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ ≤ (C_ζ * (((2 * (N : ℝ) + 4) + 1) * (1 + |t|))) *
          (C_φ * max (a ^ σ) (b ^ σ) / (1 + |t|) ^ 3) := by gcongr
    _ = K / (1 + |t|) ^ 2 := by
        dsimp only [K]; field_simp [show (1 + |t|) ≠ 0 by positivity]
    _ ≤ K / (1 + t ^ 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    _ = K * (1 + t ^ 2)⁻¹ := div_eq_mul_inv _ _

private lemma vertical_neg_half_eq_neg_sum_trivial_add_neg_odd
    (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (N : ℕ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, mellinZetaIntegrand φ ((-1 / 2 : ℂ) + (t : ℂ) * I)) =
      -(∑ k ∈ Finset.range N, mellin (φ : ℝ → ℂ) (-((2 * (k + 1) : ℕ) : ℂ))) +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t : ℝ, mellinZetaIntegrand φ ((-((2 * N + 1 : ℕ) : ℂ)) + (t : ℂ) * I)) := by
  classical
  obtain ⟨a, b, ha, hab_lt, hab⟩ := exists_Icc_tsupport_subset φ
  have hb : 0 < b := ha.trans hab_lt
  obtain ⟨C_φ, hC_φ, hdec⟩ := mellin_testFunction_decay φ ha hab 3
  obtain ⟨C_ζ, hC_ζ, hld⟩ := norm_logDeriv_riemannZeta_le_of_re_le_neg_half
  set σ₀ : ℝ := -((2 * N + 1 : ℕ) : ℝ)
  have hσ₀_lt : σ₀ < -1 / 2 := by dsimp only [σ₀]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hrect_T : ∀ T : ℝ, 1 ≤ T →
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ y in (-T)..T, mellinZetaIntegrand φ ((-1 / 2 : ℂ) + (y : ℂ) * I)) -
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ y in (-T)..T, mellinZetaIntegrand φ ((σ₀ : ℂ) + (y : ℂ) * I)) +
        (2 * (Real.pi : ℂ) * I)⁻¹ *
          ((∫ σ in σ₀..(-1 / 2 : ℝ), mellinZetaIntegrand φ ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
            (∫ σ in σ₀..(-1 / 2 : ℝ), mellinZetaIntegrand φ ((σ : ℂ) + (T : ℂ) * I))) =
      -(∑ k ∈ Finset.range N, mellin (φ : ℝ → ℂ) (-((2 * (k + 1) : ℕ) : ℂ))) := by
    intro T hT1
    have hT_pos : 0 < T := by linarith
    set z₀ : ℂ := (σ₀ : ℂ) - (T : ℂ) * I
    set w₀ : ℂ := (-1 / 2 : ℂ) + (T : ℂ) * I
    have hz₀_re : z₀.re = σ₀ := by simp [z₀]
    have hz₀_im : z₀.im = -T := by simp [z₀]
    have hw₀_re : w₀.re = -1 / 2 := by simp [w₀]
    have hw₀_im : w₀.im = T := by simp [w₀]
    set U : Set ℂ := Set.Ioo (σ₀ - 1 / 2) (-1 / 4 : ℝ) ×ℂ Set.Ioo (-(T + 1)) (T + 1)
    have hU : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
    have hRU : Complex.Rectangle z₀ w₀ ⊆ U := by
      intro s hs
      rw [Complex.Rectangle, Complex.mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im,
        Set.uIcc_of_le hσ₀_lt.le, Set.uIcc_of_le (by linarith)] at hs
      exact ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
        ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
    set S : Finset ℂ := (Finset.range N).image fun k ↦ (-((2 * (k + 1) : ℕ) : ℂ))
    have hS_avoid : ∀ s ∈ S, s ∉ frontier (Complex.Rectangle z₀ w₀) := by
      intro s hs hfr
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
      rw [Finset.mem_range] at hk
      rw [Complex.frontier_rectangle, hz₀_re, hw₀_re, hz₀_im, hw₀_im,
        Set.uIcc_of_le hσ₀_lt.le, Set.uIcc_of_le (by linarith)] at hfr
      have hre_k : (-((2 * (k + 1) : ℕ) : ℂ)).re = -((2 * (k + 1) : ℕ) : ℝ) := by simp
      have him_k : (-((2 * (k + 1) : ℕ) : ℂ)).im = 0 := by simp
      have hσ₀_lt_k : σ₀ < -((2 * (k + 1) : ℕ) : ℝ) := by
        dsimp only [σ₀]
        have : (2 * (k + 1) : ℕ) < 2 * N + 1 := by omega
        have : ((2 * (k + 1) : ℕ) : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hk_lt_half : -((2 * (k + 1) : ℕ) : ℝ) < -1 / 2 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      rcases hfr with ⟨_, h | h⟩ | ⟨h | h, _⟩
      · rw [him_k] at h; linarith
      · simp only [Set.mem_singleton_iff, him_k] at h; linarith
      · rw [hre_k] at h; linarith
      · simp only [Set.mem_singleton_iff, hre_k] at h; linarith
    have hdiff : DifferentiableOn ℂ (mellinZetaIntegrand φ) (U \ (S : Set ℂ)) := by
      intro s ⟨hsU, hsS⟩
      have hs_re_neg : s.re < 0 := by linarith [hsU.1.2]
      have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs_re_neg; norm_num at hs_re_neg
      have hζ_ne : riemannZeta s ≠ 0 := by
        intro h0
        obtain ⟨k, rfl⟩ := (riemannZeta_eq_zero_iff_of_re_lt_zero hs_re_neg).mp h0
        have hk_lt : k < N := by
          have hlo : σ₀ - 1 / 2 < (-((2 * (k + 1) : ℕ) : ℂ)).re := hsU.1.1
          simp only [neg_re, natCast_re, σ₀] at hlo
          have h1 : ((2 * (k + 1) : ℕ) : ℝ) < ((2 * N + 1 : ℕ) : ℝ) + 1 / 2 := by linarith
          have h2 : (2 * (k + 1) : ℕ) < 2 * N + 2 := by
            have : ((2 * (k + 1) : ℕ) : ℝ) < ((2 * N + 2 : ℕ) : ℝ) := by push_cast at h1 ⊢; linarith
            exact_mod_cast this
          omega
        exact hsS (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, rfl⟩))
      have hld_s : DifferentiableAt ℂ (logDeriv riemannZeta) s :=
        (AnalyticAt.logDeriv
          (analyticOn_riemannZeta s hs1) hζ_ne).differentiableAt
      have hda : DifferentiableAt ℂ (mellinZetaIntegrand φ) s := by
        have hfun : mellinZetaIntegrand φ =
            fun z ↦ (-logDeriv riemannZeta z) * mellin (φ : ℝ → ℂ) z := by
          ext z; exact mellinZetaIntegrand_apply φ z
        rw [hfun]
        exact hld_s.neg.mul (differentiable_mellin_testFunction φ s)
      exact hda.differentiableWithinAt
    have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU hdiff
      (fun s _ _ ↦ meromorphicAt_mellinZetaIntegrand φ s)
      (Complex.isPiecewiseC1On_rectBoundary z₀ w₀)
      (fun t _ ↦ hRU (Complex.rectBoundary_mem_rectangle t))
      (by simp)
      (fun t _ hmem ↦ hS_avoid _ (Finset.mem_coe.mp hmem) (Complex.rectBoundary_mem_frontier t))
      (TauCeti.Contour.isNullHomologous_rectBoundary hRU)
    have hcont_fr : ContinuousOn (mellinZetaIntegrand φ) (frontier (Complex.Rectangle z₀ w₀)) :=
      (hdiff.mono fun s hs ↦ ⟨hRU ((Complex.isClosed_rectangle z₀ w₀).frontier_subset hs),
        fun hsS ↦ hS_avoid s (Finset.mem_coe.mp hsS) hs⟩).continuousOn
    rw [Complex.integral_rectBoundary hcont_fr, hz₀_re, hw₀_re, hz₀_im, hw₀_im] at hres
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
    have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hpi) I_ne_zero
    set I_bot : ℂ := ∫ σ in σ₀..(-1 / 2 : ℝ), mellinZetaIntegrand φ ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)
    set I_top : ℂ := ∫ σ in σ₀..(-1 / 2 : ℝ), mellinZetaIntegrand φ ((σ : ℂ) + (T : ℂ) * I)
    set I_right : ℂ := ∫ y in (-T)..T, mellinZetaIntegrand φ ((-1 / 2 : ℂ) + (y : ℂ) * I)
    set I_left : ℂ := ∫ y in (-T)..T, mellinZetaIntegrand φ ((σ₀ : ℂ) + (y : ℂ) * I)
    have hres' : I_bot - I_top + I * I_right - I * I_left =
        2 * (Real.pi : ℂ) * I *
          ∑ s ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 s *
            TauCeti.Contour.residue (mellinZetaIntegrand φ) s := by
      simpa only [I_bot, I_top, I_right, I_left, smul_eq_mul, Complex.ofReal_neg,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hres
    have hLHS :
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_right - ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_left +
          (2 * (Real.pi : ℂ) * I)⁻¹ * (I_bot - I_top) =
        (I_bot - I_top + I * I_right - I * I_left) / (2 * (Real.pi : ℂ) * I) := by
      push_cast; field_simp [hpi, I_ne_zero]; ring
    change ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_right - ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_left +
        (2 * (Real.pi : ℂ) * I)⁻¹ * (I_bot - I_top) = _
    rw [hLHS, hres', mul_div_cancel_left₀ _ h2piI]
    have hinj : Set.InjOn (fun k : ℕ ↦ (-((2 * (k + 1) : ℕ) : ℂ))) (Finset.range N : Set ℕ) := by
      intro k₁ _ k₂ _ heq
      have hre := congrArg Complex.re heq
      simp only [neg_re, natCast_re] at hre
      have hnat : 2 * (k₁ + 1) = 2 * (k₂ + 1) := by
        have : ((2 * (k₁ + 1) : ℕ) : ℝ) = ((2 * (k₂ + 1) : ℕ) : ℝ) := by linarith
        exact_mod_cast this
      omega
    rw [Finset.sum_image (fun k₁ hk₁ k₂ hk₂ heq ↦ hinj hk₁ hk₂ heq), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hw_k : TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4
        (-((2 * (k + 1) : ℕ) : ℂ)) = 1 := by
      refine TauCeti.Contour.windingNumber_rectBoundary_eq_one ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [hz₀_re]; dsimp only [σ₀]
        have hlt_nat : (2 * (k + 1) : ℕ) < 2 * N + 1 := by omega
        have hlt_real : ((2 * (k + 1) : ℕ) : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by exact_mod_cast hlt_nat
        push_cast at hlt_real
        simp; linarith
      · rw [hw₀_re]; simp; linarith [Nat.cast_nonneg (α := ℝ) k]
      · rw [hz₀_im]; simp; linarith
      · rw [hw₀_im]; simp; linarith
    rw [hw_k, one_mul, residue_mellinZetaIntegrand_neg_two_mul_succ φ k]
  -- Pass to `T → ∞` along `T_m = (m : ℝ) + 1`:
  have hT_top : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hT_bot : Tendsto (fun m : ℕ ↦ -((m : ℝ) + 1)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hT_top
  have hR_tend := (MeasureTheory.intervalIntegral_tendsto_integral
    (integrable_mellinZetaIntegrand_neg_half φ) hT_bot hT_top).const_mul ((2 * Real.pi : ℝ) : ℂ)⁻¹
  have hL_int : Integrable (fun t : ℝ ↦ mellinZetaIntegrand φ ((σ₀ : ℂ) + (t : ℂ) * I)) := by
    have h := integrable_mellinZetaIntegrand_neg_odd φ N
    convert h using 2 with t; simp [σ₀]
  have hL_tend := (MeasureTheory.intervalIntegral_tendsto_integral hL_int hT_bot hT_top).const_mul
    ((2 * Real.pi : ℝ) : ℂ)⁻¹
  set M_hor : ℝ := max (max (a ^ σ₀) (a ^ (-1 / 2 : ℝ))) (max (b ^ σ₀) (b ^ (-1 / 2 : ℝ)))
  have hM_hor_pos : 0 < M_hor := lt_max_of_lt_left (lt_max_of_lt_left (Real.rpow_pos_of_pos ha _))
  have hmax_hor : ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ -1 / 2 → max (a ^ σ) (b ^ σ) ≤ M_hor := by
    intro σ hlo hhi
    have ha_s : a ^ σ ≤ M_hor := by
      rcases le_or_gt 1 a with ha1 | ha1
      · exact (Real.rpow_le_rpow_of_exponent_le ha1 hhi).trans
          ((le_max_right _ _).trans (le_max_left _ _))
      · exact (Real.rpow_le_rpow_of_exponent_ge ha ha1.le hlo).trans
          ((le_max_left _ _).trans (le_max_left _ _))
    have hb_s : b ^ σ ≤ M_hor := by
      rcases le_or_gt 1 b with hb1 | hb1
      · exact (Real.rpow_le_rpow_of_exponent_le hb1 hhi).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      · exact (Real.rpow_le_rpow_of_exponent_ge hb hb1.le hlo).trans
          ((le_max_left _ _).trans (le_max_right _ _))
    exact max_le ha_s hb_s
  have hH_tend : Tendsto (fun m : ℕ ↦ (2 * (Real.pi : ℂ) * I)⁻¹ *
      ((∫ σ in σ₀..(-1 / 2 : ℝ),
          mellinZetaIntegrand φ ((σ : ℂ) + ((-((m : ℝ) + 1) : ℝ) : ℂ) * I)) -
        (∫ σ in σ₀..(-1 / 2 : ℝ),
          mellinZetaIntegrand φ ((σ : ℂ) + (((m : ℝ) + 1 : ℝ) : ℂ) * I)))) atTop (𝓝 0) := by
    set L : ℝ := |-1 / 2 - σ₀|
    set B_N : ℝ := 2 * (N : ℝ) + 5
    set K_H : ℝ := (2 * Real.pi)⁻¹ * (2 * L * C_ζ * B_N * C_φ * M_hor)
    have hdom : Tendsto (fun m : ℕ ↦ K_H / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hT_top
    refine squeeze_zero_norm (fun m ↦ ?_) hdom
    set T : ℝ := (m : ℝ) + 1
    have hT1 : 1 ≤ T := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hT_pos : 0 < T := by linarith
    have hedge : ∀ y : ℝ, |y| = T →
        ‖∫ σ in σ₀..(-1 / 2 : ℝ), mellinZetaIntegrand φ ((σ : ℂ) + (y : ℂ) * I)‖ ≤
          L * C_ζ * B_N * C_φ * M_hor / T := by
      intro y hy
      have hpt : ∀ σ ∈ Set.uIoc σ₀ (-1 / 2 : ℝ),
          ‖mellinZetaIntegrand φ ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C_ζ * B_N * C_φ * M_hor / T := by
        intro σ hσ
        rw [Set.uIoc_of_le hσ₀_lt.le] at hσ
        set s : ℂ := (σ : ℂ) + (y : ℂ) * I
        have hs_re : s.re = σ := by simp [s]
        have hs_im : s.im = y := by simp [s]
        have h1 := hld s (by rw [hs_re]; exact hσ.2) (fun _ ↦ Or.inr (by rw [hs_im, hy]; exact hT1))
        have h2 := hdec s
        rw [hs_re, hs_im, hy] at h2
        have habs_σ : |σ| ≤ 2 * (N : ℝ) + 1 := by
          rw [abs_le]
          have hσ1 : -(2 * (N : ℝ) + 1) < σ := by
            have := hσ.1; dsimp only [σ₀] at this; push_cast at this; exact this
          constructor <;> linarith [hσ.2, Nat.cast_nonneg (α := ℝ) N]
        have hnorm_le : ‖s‖ + 3 ≤ B_N * (1 + T) := by
          have htri := Complex.norm_le_abs_re_add_abs_im s
          rw [hs_re, hs_im, hy] at htri
          dsimp only [B_N]
          nlinarith [Nat.cast_nonneg (α := ℝ) N]
        have hlog_nn : 0 ≤ Real.log (‖s‖ + 3) := Real.log_nonneg (by linarith [norm_nonneg s])
        have hlog_le : Real.log (‖s‖ + 3) ≤ B_N * (1 + T) := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ‖s‖ + 3), hnorm_le]
        have hms := hmax_hor σ hσ.1.le hσ.2
        have hB_pos : 0 < B_N := by dsimp only [B_N]; positivity
        rw [mellinZetaIntegrand_apply, norm_mul, norm_neg]
        calc ‖logDeriv riemannZeta s‖ * ‖mellin (φ : ℝ → ℂ) s‖
            ≤ (C_ζ * Real.log (‖s‖ + 3)) * (C_φ * max (a ^ σ) (b ^ σ) / (1 + T) ^ 3) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ ≤ (C_ζ * (B_N * (1 + T))) * (C_φ * M_hor / (1 + T) ^ 3) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlog_le hC_ζ.le)
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hms hC_φ.le) (by positivity))
                (by positivity) (by positivity)
          _ = C_ζ * B_N * C_φ * M_hor / (1 + T) ^ 2 := by
              field_simp [show (1 + T) ≠ 0 by positivity]
          _ ≤ C_ζ * B_N * C_φ * M_hor / T := by
              refine div_le_div_of_nonneg_left (by positivity) hT_pos ?_
              nlinarith
      exact (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_eq (by
        dsimp only [L]; ring)
    have hbot := hedge (-T) (by rw [abs_neg, abs_of_pos hT_pos])
    have htop := hedge T (abs_of_pos hT_pos)
    have hnorm_2piI : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    rw [norm_mul, hnorm_2piI]
    calc (2 * Real.pi)⁻¹ * ‖(∫ σ in σ₀..(-1 / 2 : ℝ),
            mellinZetaIntegrand φ ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
          (∫ σ in σ₀..(-1 / 2 : ℝ), mellinZetaIntegrand φ ((σ : ℂ) + (T : ℂ) * I))‖
        ≤ (2 * Real.pi)⁻¹ * (‖∫ σ in σ₀..(-1 / 2 : ℝ),
            mellinZetaIntegrand φ ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ +
          ‖∫ σ in σ₀..(-1 / 2 : ℝ), mellinZetaIntegrand φ ((σ : ℂ) + (T : ℂ) * I)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ (2 * Real.pi)⁻¹ * (L * C_ζ * B_N * C_φ * M_hor / T +
            L * C_ζ * B_N * C_φ * M_hor / T) :=
          mul_le_mul_of_nonneg_left (add_le_add hbot htop) (by positivity)
      _ = K_H / T := by dsimp only [K_H]; ring
  have hlhs_tend := (hR_tend.sub hL_tend).add hH_tend
  have hrhs_tend : Tendsto (fun _ : ℕ ↦
      -(∑ k ∈ Finset.range N, mellin (φ : ℝ → ℂ) (-((2 * (k + 1) : ℕ) : ℂ)))) atTop
      (𝓝 (-(∑ k ∈ Finset.range N, mellin (φ : ℝ → ℂ) (-((2 * (k + 1) : ℕ) : ℂ))))) :=
    tendsto_const_nhds
  have hlim := tendsto_nhds_unique
    (hrhs_tend.congr fun (m : ℕ) ↦
      (hrect_T ((m : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) m])).symm)
    hlhs_tend
  have heq_int : (∫ t : ℝ, mellinZetaIntegrand φ ((σ₀ : ℂ) + (t : ℂ) * I)) =
      ∫ t : ℝ, mellinZetaIntegrand φ ((-((2 * N + 1 : ℕ) : ℂ)) + (t : ℂ) * I) := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); simp [σ₀]
  rw [heq_int] at hlim
  linear_combination -hlim

private lemma tendsto_vertical_neg_odd_zero
    (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ))
    (hsupp : tsupport (φ : ℝ → ℂ) ⊆ Set.Ioi (1 : ℝ)) :
    Tendsto (fun N : ℕ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, mellinZetaIntegrand φ ((-((2 * N + 1 : ℕ) : ℂ)) + (t : ℂ) * I))
      atTop (𝓝 0) := by
  by_cases hne : (tsupport (φ : ℝ → ℂ)).Nonempty
  · obtain ⟨a, ha_mem, ha_min⟩ := φ.hasCompactSupport.isCompact.exists_isLeast hne
    obtain ⟨b, _, hb_max⟩ := φ.hasCompactSupport.isCompact.exists_isGreatest hne
    have ha1 : 1 < a := hsupp ha_mem
    have ha_pos : 0 < a := by linarith
    have hab_le : a ≤ b := hb_max ha_mem
    have hIcc : tsupport (φ : ℝ → ℂ) ⊆ Set.Icc a b := fun u hu ↦ ⟨ha_min hu, hb_max hu⟩
    obtain ⟨C_φ, hC_φ, hdec⟩ := mellin_testFunction_decay φ ha_pos hIcc 3
    obtain ⟨C_ζ, hC_ζ, hld⟩ := norm_logDeriv_riemannZeta_le_of_re_le_neg_half
    set J : ℝ := ∫ t : ℝ, (1 + t ^ 2)⁻¹
    have hJ_nn : 0 ≤ J := integral_nonneg fun _ ↦ by positivity
    set K : ℝ := (2 * Real.pi)⁻¹ * (C_ζ * C_φ * J)
    have hr_lt : (a⁻¹) ^ 2 < 1 := by
      have h1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha1
      nlinarith [inv_pos.mpr ha_pos]
    have hdom_tend : Tendsto (fun N : ℕ ↦
        K * a⁻¹ * ((2 * (N : ℝ) + 5) * ((a⁻¹) ^ 2) ^ N)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) * ((a⁻¹) ^ 2) ^ N) atTop (𝓝 0) := by
        simpa using tendsto_self_mul_const_pow_of_lt_one (by positivity : (0 : ℝ) ≤ (a⁻¹) ^ 2) hr_lt
      have h2 : Tendsto (fun N : ℕ ↦ ((a⁻¹) ^ 2) ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr_lt
      have h3 : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) + 5) * ((a⁻¹) ^ 2) ^ N) atTop (𝓝 0) := by
        have h := (h1.const_mul 2).add (h2.const_mul 5)
        rw [mul_zero, mul_zero, add_zero] at h
        refine h.congr fun N ↦ by ring
      simpa using h3.const_mul (K * a⁻¹)
    refine squeeze_zero_norm (fun N ↦ ?_) hdom_tend
    set σ : ℝ := -((2 * N + 1 : ℕ) : ℝ)
    have hmax_eq : max (a ^ σ) (b ^ σ) = a ^ σ := by
      refine max_eq_left ?_
      have hσ_le : σ ≤ 0 := by dsimp only [σ]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]
      exact Real.rpow_le_rpow_of_nonpos ha_pos hab_le hσ_le
    have ha_pow : a ^ σ = a⁻¹ * ((a⁻¹) ^ 2) ^ N := by
      dsimp only [σ]
      rw [Real.rpow_neg ha_pos.le, Real.rpow_natCast, ← inv_pow, pow_add, pow_one, mul_comm,
        pow_mul]
    have hpt : ∀ t : ℝ,
        ‖mellinZetaIntegrand φ ((-((2 * N + 1 : ℕ) : ℂ)) + (t : ℂ) * I)‖ ≤
          (C_ζ * C_φ * (2 * (N : ℝ) + 5) * a ^ σ) * (1 + t ^ 2)⁻¹ := by
      intro t
      set s : ℂ := (-((2 * N + 1 : ℕ) : ℂ)) + (t : ℂ) * I
      have hs_re : s.re = σ := by simp [s, σ]
      have hs_im : s.im = t := by simp [s]
      have h1s_re : (1 - s).re = 2 * ((N : ℝ) + 1) := by
        simp only [sub_re, one_re, hs_re, σ]; push_cast; ring
      have hdist : ∀ m : ℤ, (1 / 2 : ℝ) ≤ |(1 - s).re - (2 * (m : ℝ) + 1)| ∨ 1 ≤ |s.im| := by
        intro m; left; rw [h1s_re]
        have hdiff : 2 * ((N : ℝ) + 1) - (2 * (m : ℝ) + 1) =
            (((2 * ((N : ℤ) + 1 - m) - 1 : ℤ) : ℝ)) := by push_cast; ring
        rw [hdiff, ← Int.cast_abs]
        have hge1 : (1 : ℤ) ≤ |2 * ((N : ℤ) + 1 - m) - 1| := Int.one_le_abs (by omega)
        have hge1' : (1 : ℝ) ≤ ((|2 * ((N : ℤ) + 1 - m) - 1| : ℤ) : ℝ) := by exact_mod_cast hge1
        linarith
      have h1 := hld s
        (by rw [hs_re]; dsimp only [σ]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]) hdist
      have h2 := hdec s
      rw [hs_re, hs_im, hmax_eq] at h2
      have habs_σ : |σ| = 2 * (N : ℝ) + 1 := by
        dsimp only [σ]; rw [abs_neg, abs_of_nonneg (by positivity)]; push_cast; ring
      have hnorm_le : ‖s‖ + 3 ≤ (2 * (N : ℝ) + 5) * (1 + |t|) := by
        have htri := Complex.norm_le_abs_re_add_abs_im s
        rw [hs_re, hs_im, habs_σ] at htri
        nlinarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) N]
      have hlog_nn : 0 ≤ Real.log (‖s‖ + 3) := Real.log_nonneg (by linarith [norm_nonneg s])
      have hlog_le : Real.log (‖s‖ + 3) ≤ (2 * (N : ℝ) + 5) * (1 + |t|) := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ‖s‖ + 3), hnorm_le]
      have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
      rw [mellinZetaIntegrand_apply, norm_mul, norm_neg]
      calc ‖logDeriv riemannZeta s‖ * ‖mellin (φ : ℝ → ℂ) s‖
          ≤ (C_ζ * Real.log (‖s‖ + 3)) * (C_φ * a ^ σ / (1 + |t|) ^ 3) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ ≤ (C_ζ * ((2 * (N : ℝ) + 5) * (1 + |t|))) * (C_φ * a ^ σ / (1 + |t|) ^ 3) := by gcongr
        _ = (C_ζ * C_φ * (2 * (N : ℝ) + 5) * a ^ σ) / (1 + |t|) ^ 2 := by
            field_simp [show (1 + |t|) ≠ 0 by positivity]
        _ ≤ (C_ζ * C_φ * (2 * (N : ℝ) + 5) * a ^ σ) / (1 + t ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
        _ = (C_ζ * C_φ * (2 * (N : ℝ) + 5) * a ^ σ) * (1 + t ^ 2)⁻¹ := div_eq_mul_inv _ _
    have hint_le : ‖∫ t : ℝ, mellinZetaIntegrand φ ((-((2 * N + 1 : ℕ) : ℂ)) + (t : ℂ) * I)‖ ≤
        (C_ζ * C_φ * (2 * (N : ℝ) + 5) * a ^ σ) * J := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      exact integral_mono (integrable_mellinZetaIntegrand_neg_odd φ N).norm
        (integrable_inv_one_add_sq.const_mul _) hpt
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (2 * Real.pi)⁻¹ *
          ‖∫ t : ℝ, mellinZetaIntegrand φ ((-((2 * N + 1 : ℕ) : ℂ)) + (t : ℂ) * I)‖
        ≤ (2 * Real.pi)⁻¹ * ((C_ζ * C_φ * (2 * (N : ℝ) + 5) * a ^ σ) * J) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = K * a⁻¹ * ((2 * (N : ℝ) + 5) * ((a⁻¹) ^ 2) ^ N) := by
          rw [ha_pow]; dsimp only [K]; ring
  · have hφ0 : (φ : ℝ → ℂ) = 0 := by
      ext u; exact image_eq_zero_of_notMem_tsupport fun hm ↦ hne ⟨u, hm⟩
    have hzero : ∀ N : ℕ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, mellinZetaIntegrand φ ((-((2 * N + 1 : ℕ) : ℂ)) + (t : ℂ) * I) = 0 := by
      intro N
      have hm : ∀ s : ℂ, mellin (φ : ℝ → ℂ) s = 0 := fun s ↦ by simp [hφ0, mellin]
      simp [mellinZetaIntegrand_apply, hm]
    simp_rw [hzero]
    exact tendsto_const_nhds

private lemma ofReal_cube_sub_self_ne_zero {u : ℝ} (hu : 1 < u) :
    (u : ℂ) ^ 3 - (u : ℂ) ≠ 0 := by
  have hreal : (u : ℂ) ^ 3 - (u : ℂ) = ((u ^ 3 - u : ℝ) : ℂ) := by push_cast; ring
  rw [hreal, Complex.ofReal_ne_zero]
  have hpos : 0 < u * (u - 1) * (u + 1) := by positivity
  linarith [show u ^ 3 - u = u * (u - 1) * (u + 1) by ring]

private lemma tsum_mellin_neg_two_mul_succ_eq_integral
    (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ))
    (hsupp : tsupport (φ : ℝ → ℂ) ⊆ Set.Ioi (1 : ℝ)) :
    (∑' k : ℕ, mellin (φ : ℝ → ℂ) (-((2 * (k + 1) : ℕ) : ℂ))) =
      ∫ u in Set.Ioi (0 : ℝ), (((u : ℂ) ^ 3 - (u : ℂ))⁻¹) * φ u := by
  by_cases hne : (tsupport (φ : ℝ → ℂ)).Nonempty
  · obtain ⟨a, ha_mem, ha_min⟩ := φ.hasCompactSupport.isCompact.exists_isLeast hne
    obtain ⟨b, _, hb_max⟩ := φ.hasCompactSupport.isCompact.exists_isGreatest hne
    have ha1 : 1 < a := hsupp ha_mem
    have ha_pos : 0 < a := by linarith
    have hIcc : tsupport (φ : ℝ → ℂ) ⊆ Set.Icc a b := fun u hu ↦ ⟨ha_min hu, hb_max hu⟩
    set F : ℕ → ℝ → ℂ := fun k u ↦ (u : ℂ) ^ (-((2 * (k + 1) : ℕ) : ℂ) - 1) * φ u
    have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Set.Ioi (0 : ℝ)) := fun k ↦ by
      have hcont : Continuous (F k) := by
        rw [continuous_iff_continuousAt]
        intro u
        by_cases hu : 0 < u
        · exact (Complex.continuousAt_ofReal_cpow_const u _ (Or.inr hu.ne')).mul
            φ.continuous.continuousAt
        · have hnot : u ∉ Set.Icc a b := fun hm ↦ hu (ha_pos.trans_le hm.1)
          have hev : F k =ᶠ[𝓝 u] 0 := by
            filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hnot] with x hx
            have hx_not : x ∉ tsupport (φ : ℝ → ℂ) := fun hm ↦ hx (hIcc hm)
            simp [F, image_eq_zero_of_notMem_tsupport hx_not]
          exact continuousAt_const.congr hev.symm
      have hcs : HasCompactSupport (F k) := φ.hasCompactSupport.mul_left
      exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn
    have hφ_int : IntegrableOn (fun u : ℝ ↦ ‖φ u‖) (Set.Ioi (0 : ℝ)) :=
      (integrableOn_testFunction_Ioi φ).norm
    set Jφ : ℝ := ∫ u in Set.Ioi (0 : ℝ), ‖φ u‖
    have hF_sum : Summable (fun k : ℕ ↦ ∫ u in Set.Ioi (0 : ℝ), ‖F k u‖) := by
      have hgeom : Summable (fun k : ℕ ↦ ((a⁻¹) ^ 3 * Jφ) * ((a⁻¹) ^ 2) ^ k) :=
        (summable_geometric_of_lt_one (by positivity)
          (by have := inv_lt_one_of_one_lt₀ ha1; nlinarith [inv_pos.mpr ha_pos])).mul_left _
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) hgeom
      have hle_pt : ∀ u : ℝ, u ∈ Set.Ioi (0 : ℝ) →
          ‖F k u‖ ≤ ((a⁻¹) ^ 3 * ((a⁻¹) ^ 2) ^ k) * ‖φ u‖ := by
        intro u hu
        by_cases hmem : u ∈ tsupport (φ : ℝ → ℂ)
        · have hau : a ≤ u := (hIcc hmem).1
          have hnorm_u : ‖(u : ℂ) ^ (-((2 * (k + 1) : ℕ) : ℂ) - 1)‖ =
              (u⁻¹) ^ 3 * ((u⁻¹) ^ 2) ^ k := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]
            have hre : (-((2 * (k + 1) : ℕ) : ℂ) - 1).re = -((2 * k + 3 : ℕ) : ℝ) := by
              simp; ring
            rw [hre, Real.rpow_neg hu.le, Real.rpow_natCast, ← inv_pow, pow_add, pow_mul, mul_comm]
          rw [show F k u = (u : ℂ) ^ (-((2 * (k + 1) : ℕ) : ℂ) - 1) * φ u from rfl,
            norm_mul, hnorm_u]
          have hinv_nn : 0 ≤ u⁻¹ := inv_nonneg.mpr (Set.mem_Ioi.mp hu).le
          have hinv_le : u⁻¹ ≤ a⁻¹ := inv_anti₀ ha_pos hau
          have hpow_le : (u⁻¹) ^ 3 * ((u⁻¹) ^ 2) ^ k ≤ (a⁻¹) ^ 3 * ((a⁻¹) ^ 2) ^ k := by
            gcongr
          exact mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
        · simp [F, image_eq_zero_of_notMem_tsupport hmem]
      calc ∫ u in Set.Ioi (0 : ℝ), ‖F k u‖
          ≤ ∫ u in Set.Ioi (0 : ℝ), ((a⁻¹) ^ 3 * ((a⁻¹) ^ 2) ^ k) * ‖φ u‖ :=
            setIntegral_mono_on (hF_int k).norm (hφ_int.const_mul _) measurableSet_Ioi hle_pt
        _ = ((a⁻¹) ^ 3 * ((a⁻¹) ^ 2) ^ k) * Jφ := integral_const_mul _ _
        _ = ((a⁻¹) ^ 3 * Jφ) * ((a⁻¹) ^ 2) ^ k := by ring
    have hfub := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
    have hm_eq : ∀ k : ℕ, mellin (φ : ℝ → ℂ) (-((2 * (k + 1) : ℕ) : ℂ)) =
        ∫ u in Set.Ioi (0 : ℝ), F k u := fun k ↦ by
      simp [mellin, F]
    simp_rw [hm_eq]
    rw [hfub]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    by_cases hmem : u ∈ tsupport (φ : ℝ → ℂ)
    · have hu1 : 1 < u := ha1.trans_le (hIcc hmem).1
      have hu_ne : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
      have hterm_eq : ∀ k : ℕ, F k u =
          ((u : ℂ) ^ 3)⁻¹ * (((u : ℂ) ^ 2)⁻¹) ^ k * φ u := fun k ↦ by
        dsimp only [F]
        congr 1
        have hexp : -((2 * (k + 1) : ℕ) : ℂ) - 1 = -((2 * k + 3 : ℕ) : ℂ) := by
          push_cast; ring
        rw [hexp, Complex.cpow_neg, Complex.cpow_natCast, pow_add, mul_inv, pow_mul,
          ← inv_pow, mul_comm]
      simp_rw [hterm_eq]
      rw [tsum_mul_right, tsum_mul_left]
      have hnorm_lt : ‖((u : ℂ) ^ 2)⁻¹‖ < 1 := by
        rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.le]
        exact inv_lt_one_of_one_lt₀ (by nlinarith)
      rw [tsum_geometric_of_norm_lt_one hnorm_lt]
      congr 1
      have hu3 : (u : ℂ) ^ 3 - (u : ℂ) ≠ 0 := ofReal_cube_sub_self_ne_zero hu1
      have hden : (1 : ℂ) - ((u : ℂ) ^ 2)⁻¹ ≠ 0 := by
        intro h0
        have h1 : ((u : ℂ) ^ 2)⁻¹ = 1 := by linear_combination -h0
        have hnorm1 := congrArg norm h1
        rw [norm_one] at hnorm1
        linarith
      field_simp [hu_ne, hu3, hden]
    · have h0 : φ u = 0 := image_eq_zero_of_notMem_tsupport hmem
      simp [F, h0]
  · have hφ0 : (φ : ℝ → ℂ) = 0 := by
      ext u; exact image_eq_zero_of_notMem_tsupport fun hm ↦ hne ⟨u, hm⟩
    simp [hφ0, mellin]

/-- **Smooth explicit formula**: for any smooth compactly supported test function
$\varphi \in C_c^\infty(\mathbb{R}^+)$ with topological support contained in $(1, \infty)$,
$$\sum_{n \ge 1} \Lambda(n) \varphi(n) =
  \int_0^\infty \Bigl(1 - \frac{1}{u^3 - u}\Bigr) \varphi(u) \, du -
  \sum_\rho \hat\varphi(\rho).$$ -/
theorem smooth_explicit_formula
    (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ))
    (hsupp : tsupport (φ : ℝ → ℂ) ⊆ Set.Ioi (1 : ℝ)) :
    (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * φ n) =
      (∫ u in Set.Ioi (0 : ℝ), (1 - ((u : ℂ) ^ 3 - (u : ℂ))⁻¹) * φ u) -
        ∑' i : Complex.ZetaZeroIdx, mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i) := by
  have h1 := tsum_vonMangoldt_testFunction_eq_vertical_two φ
  have h2 := vertical_two_eq_mellin_one_sub_zeros_add_neg_half φ
  have hneg_half :
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t : ℝ, mellinZetaIntegrand φ ((-1 / 2 : ℂ) + (t : ℂ) * I)) =
        -(∑' k : ℕ, mellin (φ : ℝ → ℂ) (-((2 * (k + 1) : ℕ) : ℂ))) := by
    have hsum_triv : Summable (fun k : ℕ ↦ mellin (φ : ℝ → ℂ) (-((2 * (k + 1) : ℕ) : ℂ))) := by
      by_cases hne : (tsupport (φ : ℝ → ℂ)).Nonempty
      · obtain ⟨a, ha_mem, ha_min⟩ := φ.hasCompactSupport.isCompact.exists_isLeast hne
        obtain ⟨b, _, hb_max⟩ := φ.hasCompactSupport.isCompact.exists_isGreatest hne
        have ha1 : 1 < a := hsupp ha_mem
        have ha_pos : 0 < a := by linarith
        have hab_le : a ≤ b := hb_max ha_mem
        obtain ⟨C, hC, hdec⟩ := mellin_testFunction_decay φ ha_pos
          (fun u hu ↦ ⟨ha_min hu, hb_max hu⟩) 0
        have hr_lt : (a⁻¹) ^ 2 < 1 := by
          have := inv_lt_one_of_one_lt₀ ha1; nlinarith [inv_pos.mpr ha_pos]
        refine Summable.of_norm_bounded (g := fun k : ℕ ↦ (C * (a⁻¹) ^ 2) * ((a⁻¹) ^ 2) ^ k)
          ((summable_geometric_of_lt_one (by positivity) hr_lt).mul_left _) fun k ↦ ?_
        have hbd := hdec (-((2 * (k + 1) : ℕ) : ℂ))
        have hre : (-((2 * (k + 1) : ℕ) : ℂ)).re = -((2 * (k + 1) : ℕ) : ℝ) := by simp
        have him : (-((2 * (k + 1) : ℕ) : ℂ)).im = 0 := by simp
        rw [hre, him, pow_zero, div_one] at hbd
        have hmax : max (a ^ (-((2 * (k + 1) : ℕ) : ℝ))) (b ^ (-((2 * (k + 1) : ℕ) : ℝ))) =
            a ^ (-((2 * (k + 1) : ℕ) : ℝ)) :=
          max_eq_left (Real.rpow_le_rpow_of_nonpos ha_pos hab_le (by
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]))
        rw [hmax, Real.rpow_neg ha_pos.le, Real.rpow_natCast, ← inv_pow, mul_add, mul_one,
          pow_add, pow_mul] at hbd
        exact hbd.trans_eq (by ring)
      · have hφ0 : (φ : ℝ → ℂ) = 0 := by
          ext u; exact image_eq_zero_of_notMem_tsupport fun hm ↦ hne ⟨u, hm⟩
        have hzero : (fun k : ℕ ↦ mellin (φ : ℝ → ℂ) (-((2 * (k + 1) : ℕ) : ℂ))) = 0 := by
          ext k; simp [hφ0, mellin]
        rw [hzero]; exact summable_zero
    have hlim_sum : Tendsto (fun N : ℕ ↦
        -(∑ k ∈ Finset.range N, mellin (φ : ℝ → ℂ) (-((2 * (k + 1) : ℕ) : ℂ))) +
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t : ℝ, mellinZetaIntegrand φ ((-((2 * N + 1 : ℕ) : ℂ)) + (t : ℂ) * I))
        atTop (𝓝 (-(∑' k : ℕ, mellin (φ : ℝ → ℂ) (-((2 * (k + 1) : ℕ) : ℂ))) + 0)) :=
      hsum_triv.hasSum.tendsto_sum_nat.neg.add (tendsto_vertical_neg_odd_zero φ hsupp)
    rw [add_zero] at hlim_sum
    have hconst : Tendsto (fun _ : ℕ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, mellinZetaIntegrand φ ((-1 / 2 : ℂ) + (t : ℂ) * I)) atTop
        (𝓝 (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t : ℝ, mellinZetaIntegrand φ ((-1 / 2 : ℂ) + (t : ℂ) * I))) :=
      tendsto_const_nhds
    exact tendsto_nhds_unique
      (hconst.congr fun N ↦ vertical_neg_half_eq_neg_sum_trivial_add_neg_odd φ N) hlim_sum
  have hm1 : mellin (φ : ℝ → ℂ) 1 = ∫ u in Set.Ioi (0 : ℝ), (φ u : ℂ) := by
    simp [mellin]
  have hint_sub : (∫ u in Set.Ioi (0 : ℝ), (φ u : ℂ)) -
      (∫ u in Set.Ioi (0 : ℝ), (((u : ℂ) ^ 3 - (u : ℂ))⁻¹) * φ u) =
      ∫ u in Set.Ioi (0 : ℝ), (1 - ((u : ℂ) ^ 3 - (u : ℂ))⁻¹) * φ u := by
    have hint1 : IntegrableOn (φ : ℝ → ℂ) (Set.Ioi (0 : ℝ)) := integrableOn_testFunction_Ioi φ
    have hint2 :
        IntegrableOn (fun u : ℝ ↦ (((u : ℂ) ^ 3 - (u : ℂ))⁻¹) * φ u) (Set.Ioi (0 : ℝ)) := by
      by_cases hne : (tsupport (φ : ℝ → ℂ)).Nonempty
      · obtain ⟨a, ha_mem, ha_min⟩ := φ.hasCompactSupport.isCompact.exists_isLeast hne
        have ha1 : 1 < a := hsupp ha_mem
        have hcont : Continuous (fun u : ℝ ↦ (((u : ℂ) ^ 3 - (u : ℂ))⁻¹) * φ u) := by
          rw [continuous_iff_continuousAt]
          intro u
          by_cases hu : 1 < u
          · exact (((Complex.continuous_ofReal.pow 3).sub
              Complex.continuous_ofReal).continuousAt.inv₀
              (ofReal_cube_sub_self_ne_zero hu)).mul φ.continuous.continuousAt
          · have hnot : u ∉ tsupport (φ : ℝ → ℂ) := fun hm ↦ hu (ha1.trans_le (ha_min hm))
            have hopen : IsOpen (tsupport (φ : ℝ → ℂ))ᶜ := (isClosed_tsupport _).isOpen_compl
            have hev : (fun x : ℝ ↦ (((x : ℂ) ^ 3 - (x : ℂ))⁻¹) * φ x) =ᶠ[𝓝 u] 0 := by
              filter_upwards [hopen.mem_nhds hnot] with x hx
              simp [image_eq_zero_of_notMem_tsupport hx]
            exact continuousAt_const.congr hev.symm
        exact (hcont.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left).integrableOn
      · have hφ0 : (φ : ℝ → ℂ) = 0 := by
          ext u; exact image_eq_zero_of_notMem_tsupport fun hm ↦ hne ⟨u, hm⟩
        simp [hφ0]
    rw [← integral_sub hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    ring
  have h1' : (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * φ n) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, mellinZetaIntegrand φ ((2 : ℂ) + (t : ℂ) * I) := by
    simpa only [mellinZetaIntegrand_apply] using h1
  rw [h1', h2, hneg_half, tsum_mellin_neg_two_mul_succ_eq_integral φ hsupp, hm1]
  linear_combination hint_sub

/-- Specialization of the smooth explicit formula to the additive Fourier twist
$\varphi(u) = \mathrm{e}(-u \xi) B(u / X)$ for $X > X_B$. -/
theorem smooth_explicit_formula_twist
    (ξ : ℝ) (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) {X : ℝ} (hX : cutoffX B < X) :
    (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
        (Real.fourierChar (-(n : ℝ) * ξ) : ℂ) * B ((n : ℝ) / X)) =
      (∫ u in Set.Ioi (0 : ℝ),
          (1 - ((u : ℂ) ^ 3 - (u : ℂ))⁻¹) * (Real.fourierChar (-u * ξ) : ℂ) * B (u / X)) -
        ∑' i : Complex.ZetaZeroIdx,
          mellin (testFunctionTwist ξ B ((cutoffX_pos B).trans hX) : ℝ → ℂ)
            (Complex.zetaZeroVal i) := by
  have h := smooth_explicit_formula (testFunctionTwist ξ B ((cutoffX_pos B).trans hX))
    (tsupport_testFunctionTwist_subset_Ioi_one ξ B hX)
  simpa only [testFunctionTwist_apply, mul_assoc] using h

/-! ### 4. Unweighted RH Asymptotic for Smoothed von Mangoldt Sums -/

/-- **Unweighted smoothed von Mangoldt asymptotic under the Riemann Hypothesis**: for any
$B \in C_c^\infty(\mathbb{R}^+)$, under `RiemannHypothesis`,
$$\sum_{n \ge 1} \Lambda(n) B(n / X) = X \int_0^\infty B(u) \, du + O_B(X^{1 / 2})$$
for all $X > X_B$. -/
theorem exists_norm_vonMangoldt_testFunction_sub_main_le_of_RH
    (hRH : RiemannHypothesis) (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, cutoffX B < X →
      ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X)) -
          (X : ℂ) * ∫ u in Set.Ioi (0 : ℝ), (B u : ℂ)‖ ≤
        C * X ^ (1 / 2 : ℝ) := by
  obtain ⟨a, b, ha, _, hab⟩ := exists_Icc_tsupport_subset B
  set Z : ℝ := ∑' i : Complex.ZetaZeroIdx, ‖mellin (B : ℝ → ℂ) (Complex.zetaZeroVal i)‖
  set I_B : ℝ := ∫ u in Set.Ioi (0 : ℝ), ‖B u‖
  have hZ_nn : 0 ≤ Z := tsum_nonneg fun _ ↦ norm_nonneg _
  have hIB_nn : 0 ≤ I_B := integral_nonneg fun _ ↦ norm_nonneg _
  set C_triv : ℝ := (4 / 3 : ℝ) * (a⁻¹) ^ 3 * I_B
  have hCtriv_nn : 0 ≤ C_triv := by positivity
  refine ⟨Z + C_triv + 1, by positivity, fun X hX ↦ ?_⟩
  have hX_pos : 0 < X := (cutoffX_pos B).trans hX
  have hX10 : 10 < X := (ten_le_cutoffX B).trans_lt hX
  have hX1 : 1 ≤ X := by linarith
  set φ := testFunctionRescale B hX_pos
  have hexpl := smooth_explicit_formula φ (tsupport_testFunctionRescale_subset_Ioi_one B hX)
  have hm1 : ∫ u in Set.Ioi (0 : ℝ), (φ u : ℂ) =
      (X : ℂ) * ∫ u in Set.Ioi (0 : ℝ), (B u : ℂ) := by
    have h1 := mellin_testFunctionRescale_eq B hX_pos 1
    simpa [φ, mellin] using h1
  have hint_triv :
      IntegrableOn (fun u : ℝ ↦ (((u : ℂ) ^ 3 - (u : ℂ))⁻¹) * φ u) (Set.Ioi (0 : ℝ)) := by
    have hcont : Continuous (fun u : ℝ ↦ (((u : ℂ) ^ 3 - (u : ℂ))⁻¹) * φ u) := by
      rw [continuous_iff_continuousAt]
      intro u
      by_cases hu : 1 < u
      · exact (((Complex.continuous_ofReal.pow 3).sub Complex.continuous_ofReal).continuousAt.inv₀
          (ofReal_cube_sub_self_ne_zero hu)).mul φ.continuous.continuousAt
      · have hnot : u ∉ tsupport (φ : ℝ → ℂ) := fun hm ↦
          hu (tsupport_testFunctionRescale_subset_Ioi_one B hX hm)
        have hopen : IsOpen (tsupport (φ : ℝ → ℂ))ᶜ := (isClosed_tsupport _).isOpen_compl
        have hev : (fun x : ℝ ↦ (((x : ℂ) ^ 3 - (x : ℂ))⁻¹) * φ x) =ᶠ[𝓝 u] 0 := by
          filter_upwards [hopen.mem_nhds hnot] with x hx
          simp [image_eq_zero_of_notMem_tsupport hx]
        exact continuousAt_const.congr hev.symm
    exact (hcont.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left).integrableOn
  have hsplit : (∫ u in Set.Ioi (0 : ℝ), (1 - ((u : ℂ) ^ 3 - (u : ℂ))⁻¹) * φ u) =
      (∫ u in Set.Ioi (0 : ℝ), (φ u : ℂ)) -
        ∫ u in Set.Ioi (0 : ℝ), (((u : ℂ) ^ 3 - (u : ℂ))⁻¹) * φ u := by
    rw [← integral_sub (integrableOn_testFunction_Ioi φ) hint_triv]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    ring
  have hdiff_eq :
      (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X)) -
          (X : ℂ) * ∫ u in Set.Ioi (0 : ℝ), (B u : ℂ) =
        -(∫ u in Set.Ioi (0 : ℝ), (((u : ℂ) ^ 3 - (u : ℂ))⁻¹) * φ u) -
          ∑' i : Complex.ZetaZeroIdx, mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i) := by
    have hsum_eq : (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X)) =
        ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * φ n := rfl
    rw [hsum_eq, hexpl, hsplit, hm1]
    ring
  have htriv_bd : ‖∫ u in Set.Ioi (0 : ℝ), (((u : ℂ) ^ 3 - (u : ℂ))⁻¹) * φ u‖ ≤
      C_triv * X ^ (1 / 2 : ℝ) := by
    have hpt : ∀ u : ℝ, u ∈ Set.Ioi (0 : ℝ) →
        ‖(((u : ℂ) ^ 3 - (u : ℂ))⁻¹) * φ u‖ ≤ ((4 / 3 : ℝ) * (X * a)⁻¹ ^ 3) * ‖φ u‖ := by
      intro u _
      by_cases hmem : u / X ∈ tsupport (B : ℝ → ℂ)
      · have hu2 : 2 ≤ u := two_le_of_div_mem_tsupport_of_cutoffX_lt hX hmem
        have hau : X * a ≤ u := (le_div_iff₀' hX_pos).mp (hab hmem).1
        have hXa_pos : 0 < X * a := mul_pos hX_pos ha
        have hden : (3 / 4 : ℝ) * (X * a) ^ 3 ≤ ‖(u : ℂ) ^ 3 - (u : ℂ)‖ := by
          have hreal : (u : ℂ) ^ 3 - (u : ℂ) = ((u ^ 3 - u : ℝ) : ℂ) := by push_cast; ring
          have hu_sq : 4 ≤ u ^ 2 := by nlinarith
          have hu_sub_nn : 0 ≤ u ^ 3 - u := by
            have : u ^ 3 - u = u * (u ^ 2 - 1) := by ring
            nlinarith
          rw [hreal, Complex.norm_real, Real.norm_of_nonneg hu_sub_nn]
          have h1 : (3 / 4 : ℝ) * u ^ 3 ≤ u ^ 3 - u := by
            have : u ^ 3 - u - (3 / 4 : ℝ) * u ^ 3 = (u / 4) * (u ^ 2 - 4) := by ring
            nlinarith
          have h2 : (X * a) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hXa_pos.le hau 3
          linarith
        rw [norm_mul, norm_inv]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (3 / 4 : ℝ) * (X * a) ^ 3) hden
        refine hinv.trans_eq ?_
        field_simp [hXa_pos.ne']
      · have h0 : φ u = 0 := by
          change B (u / X) = 0
          exact image_eq_zero_of_notMem_tsupport hmem
        simp [h0]
    have hint_norm_φ : ∫ u in Set.Ioi (0 : ℝ), ‖φ u‖ = X * I_B := by
      have h1 := MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ ↦ ‖B u‖) 0 (inv_pos.mpr hX_pos)
      simp only [mul_zero, inv_inv, smul_eq_mul] at h1
      have hfn : (fun u : ℝ ↦ ‖φ u‖) = fun u : ℝ ↦ ‖B (X⁻¹ * u)‖ := by
        ext u; simp [φ, div_eq_inv_mul]
      rw [hfn, h1]
    have hX_inv2_le : X⁻¹ ^ 2 ≤ X ^ (1 / 2 : ℝ) := by
      have hle1 : X⁻¹ ^ 2 ≤ 1 := by
        have h1 : X⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hX1
        nlinarith [inv_nonneg.mpr hX_pos.le]
      have hge1 : (1 : ℝ) ≤ X ^ (1 / 2 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
      exact hle1.trans hge1
    calc ‖∫ u in Set.Ioi (0 : ℝ), (((u : ℂ) ^ 3 - (u : ℂ))⁻¹) * φ u‖
        ≤ ∫ u in Set.Ioi (0 : ℝ), ‖(((u : ℂ) ^ 3 - (u : ℂ))⁻¹) * φ u‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi (0 : ℝ), ((4 / 3 : ℝ) * (X * a)⁻¹ ^ 3) * ‖φ u‖ :=
          setIntegral_mono_on hint_triv.norm ((integrableOn_testFunction_Ioi φ).norm.const_mul _)
            measurableSet_Ioi hpt
      _ = ((4 / 3 : ℝ) * (X * a)⁻¹ ^ 3) * (∫ u in Set.Ioi (0 : ℝ), ‖φ u‖) := integral_const_mul _ _
      _ = ((4 / 3 : ℝ) * (X * a)⁻¹ ^ 3) * (X * I_B) := by rw [hint_norm_φ]
      _ = C_triv * X⁻¹ ^ 2 := by
          dsimp only [C_triv]; rw [mul_inv, mul_pow]; field_simp [hX_pos.ne']
      _ ≤ C_triv * X ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hX_inv2_le hCtriv_nn
  have hzeros_bd :
      ‖∑' i : Complex.ZetaZeroIdx, mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i)‖ ≤
        Z * X ^ (1 / 2 : ℝ) := by
    have hterm_norm : ∀ i : Complex.ZetaZeroIdx,
        ‖mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i)‖ =
          X ^ (1 / 2 : ℝ) * ‖mellin (B : ℝ → ℂ) (Complex.zetaZeroVal i)‖ := fun i ↦ by
      rw [mellin_testFunctionRescale_eq B hX_pos, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hX_pos,
        Complex.zetaZeroVal_re_eq_half_of_rh hRH i]
    have hsum_norm : Summable (fun i : Complex.ZetaZeroIdx ↦
        ‖mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i)‖) := by
      simp_rw [hterm_norm]
      exact (summable_mellin_zetaZeroVal B).norm.mul_left _
    calc ‖∑' i : Complex.ZetaZeroIdx, mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i)‖
        ≤ ∑' i : Complex.ZetaZeroIdx, ‖mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i)‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ = ∑' i : Complex.ZetaZeroIdx,
            X ^ (1 / 2 : ℝ) * ‖mellin (B : ℝ → ℂ) (Complex.zetaZeroVal i)‖ :=
          tsum_congr hterm_norm
      _ = X ^ (1 / 2 : ℝ) * Z := tsum_mul_left
      _ = Z * X ^ (1 / 2 : ℝ) := mul_comm _ _
  rw [hdiff_eq]
  have htri := norm_sub_le (-(∫ u in Set.Ioi (0 : ℝ), (((u : ℂ) ^ 3 - (u : ℂ))⁻¹) * φ u))
    (∑' i : Complex.ZetaZeroIdx, mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i))
  rw [norm_neg] at htri
  have hXhalf_pos : 0 < X ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hX_pos _
  linarith

end Papers.arxiv_2205_04576
