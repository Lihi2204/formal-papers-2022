module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuo Kuniba, Grégoire Misguich, Vincent
   Pasquier, "Current correlations, Drude weights and large deviations in a box-ball system",
   arXiv:2201.13126, https://arxiv.org/abs/2201.13126, DOI:
   https://doi.org/10.1088/1751-8121/ac6d8c. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2201_13126.TBADressing

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Two-Temperature GGE TBA Densities, Velocities, and Currents

Formalizes the parameterization, densities, effective velocities, and currents from Appendix C
(`sec:2TGGE`) of `arXiv:2201.13126`: the $(a, z)$ parameterization of the two-temperature GGE
with weight $e^{-\beta_1 E_1 - \beta_\infty E_\infty}$, chain-rule temperature derivatives,
closed-form TBA densities $\sigma_k, \rho_k$, effective velocities $v_k, v^{(l)}_k$, generalized
currents $\eta^{(l)}_j$, ball and soliton currents $j^{(l)}_\infty, j^{(l)}_1$, and TBA sum
rules. The finite Drude sum $A_l$, Drude weights $D^{(1)}, D^{(l)}$, second cumulant
$c^{(l)}_2$, tail sum (`sum9`), and $D^{(1)} \ne p(1 - p)$ are in
`Papers.arxiv_2201_13126.TwoTempDrude`.

## Main declarations

- `BoxBallSystem.beta1OfAZ`, `BoxBallSystem.betaInfOfAZ`, `BoxBallSystem.aOfBeta`,
  `BoxBallSystem.exp_half_beta1OfAZ`, `BoxBallSystem.exp_neg_betaInfOfAZ`: 2TGGE parameterization
  and explicit inverse (`qlim`), with derivatives `BoxBallSystem.hasDerivAt_along_beta1`,
  `BoxBallSystem.hasDerivAt_along_betaInf`, `BoxBallSystem.hasDerivAt_aOfBeta_left`,
  `BoxBallSystem.hasDerivAt_aOfBeta_right` (`ee1`, `ee2`).
- `BoxBallSystem.sigma2T`, `BoxBallSystem.rho2T`, `BoxBallSystem.velInf2T`, `BoxBallSystem.vel2T`,
  `BoxBallSystem.ballCurrent2T`, `BoxBallSystem.solitonCurrent2T`, `BoxBallSystem.eta2T`: 2TGGE
  TBA densities, velocities, currents (`roaz`, `vaz`, `bj`, `sj`, `eta5`), and sum rules
  (`hasSum_eta2T`, `hasSum_ballCurrent2T`, `hasSum_solitonCurrent2T`, `sigma2T_eq_one_sub_tsum`,
  `hasSum_velocities_tba_2T`).

## Source correspondence

From `bbs_current_fluctuations.tex` (`arXiv:2201.13126`):
- Appendix C (, lines 1542--1620): , ,
  , , , , , , and
  infinite-sum TBA identities.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_13126
namespace BoxBallSystem

open Filter Finset
open scoped Topology

/-! ### 1. Two-Temperature Parameterization and Chain-Rule Operators -/

private lemma one_sub_mul_pow_pos {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z)
    (hz1 : z < 1) (n : ℕ) : 0 < 1 - a * z ^ n := by
  linarith [mul_le_of_le_one_right ha0 (pow_le_one₀ hz0 hz1.le : z ^ n ≤ 1)]

private lemma one_add_mul_pow_pos {a z : ℝ} (ha0 : 0 ≤ a) (hz0 : 0 ≤ z) (n : ℕ) :
    0 < 1 + a * z ^ n := by linarith [mul_nonneg ha0 (pow_nonneg hz0 n)]

private lemma one_sub_pow_succ_pos {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (n : ℕ) :
    0 < 1 - z ^ (n + 1) := sub_pos.2 (pow_lt_one₀ hz0 hz1 (Nat.succ_ne_zero n))

/-- Inverse soliton-number temperature
$\beta_1(a, z) = 2 \ln\frac{(1 - a)\sqrt{z}}{(1 - z)\sqrt{a}}$ (`qlim`). -/
noncomputable def beta1OfAZ (a z : ℝ) : ℝ :=
  2 * Real.log ((1 - a) * Real.sqrt z / ((1 - z) * Real.sqrt a))
/-- Definitional equality for `BoxBallSystem.beta1OfAZ`. -/
lemma beta1OfAZ_def (a z : ℝ) :
    beta1OfAZ a z = 2 * Real.log ((1 - a) * Real.sqrt z / ((1 - z) * Real.sqrt a)) := by rfl
/-- Single-temperature reduction $\beta_1(z, z) = 0$ for $z \in (0, 1)$. -/
theorem beta1OfAZ_self {z : ℝ} (hz : z ∈ Set.Ioo 0 1) : beta1OfAZ z z = 0 := by
  rw [beta1OfAZ_def, div_self (mul_ne_zero (sub_ne_zero.2 hz.2.ne') (Real.sqrt_ne_zero'.2 hz.1)),
    Real.log_one, mul_zero]

/-- Inverse ball-number temperature $\beta_\infty(a, z) = -\ln z$ (`qlim`). -/
noncomputable def betaInfOfAZ (_a z : ℝ) : ℝ := -Real.log z
/-- Definitional equality for `BoxBallSystem.betaInfOfAZ`. -/
lemma betaInfOfAZ_def (a z : ℝ) : betaInfOfAZ a z = -Real.log z := by rfl
/-- Exponential relation $e^{-\beta_\infty(a, z)} = z$ for $z > 0$ (`qlim`). -/
theorem exp_neg_betaInfOfAZ {a z : ℝ} (hz : 0 < z) : Real.exp (-betaInfOfAZ a z) = z := by
  rw [betaInfOfAZ_def, neg_neg, Real.exp_log hz]

/-- Algebraic rewrite $\frac{a^{1/2} - a^{-1/2}}{z^{1/2} - z^{-1/2}} =
\frac{(1 - a)\sqrt{z}}{(1 - z)\sqrt{a}}$ for $a, z > 0$ with $z \ne 1$. -/
theorem rpow_half_sub_div_eq {a z : ℝ} (ha0 : 0 < a) (hz0 : 0 < z) (hz1 : z ≠ 1) :
    (a ^ (1 / 2 : ℝ) - a ^ (-(1 / 2 : ℝ))) / (z ^ (1 / 2 : ℝ) - z ^ (-(1 / 2 : ℝ))) =
      (1 - a) * Real.sqrt z / ((1 - z) * Real.sqrt a) := by
  rw [Real.rpow_neg ha0.le, Real.rpow_neg hz0.le, ← Real.sqrt_eq_rpow a, ← Real.sqrt_eq_rpow z]
  have hsa := Real.sqrt_ne_zero'.2 ha0; have hsz := Real.sqrt_ne_zero'.2 hz0
  have := Real.mul_self_sqrt ha0.le; have := Real.mul_self_sqrt hz0.le
  have : 1 - z ≠ 0 := sub_ne_zero.2 hz1.symm
  have ha' : Real.sqrt a - (Real.sqrt a)⁻¹ = -(1 - a) / Real.sqrt a := by field_simp; linarith
  have hz' : Real.sqrt z - (Real.sqrt z)⁻¹ = -(1 - z) / Real.sqrt z := by field_simp; linarith
  rw [ha', hz']; field_simp

/-- Exponential relation $e^{\beta_1(a, z)/2} = \frac{a^{1/2} - a^{-1/2}}{z^{1/2} - z^{-1/2}} =
\frac{(1 - a)\sqrt{z}}{(1 - z)\sqrt{a}} > 0$ for $a, z \in (0, 1)$ (`qlim`). -/
theorem exp_half_beta1OfAZ {a z : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) :
    Real.exp (beta1OfAZ a z / 2) =
        (a ^ (1 / 2 : ℝ) - a ^ (-(1 / 2 : ℝ))) / (z ^ (1 / 2 : ℝ) - z ^ (-(1 / 2 : ℝ))) ∧
      Real.exp (beta1OfAZ a z / 2) = (1 - a) * Real.sqrt z / ((1 - z) * Real.sqrt a) ∧
      0 < Real.exp (beta1OfAZ a z / 2) := by
  have hpos : 0 < (1 - a) * Real.sqrt z / ((1 - z) * Real.sqrt a) := by
    have := sub_pos.2 ha.2; have := sub_pos.2 hz.2
    have := Real.sqrt_pos.2 ha.1; have := Real.sqrt_pos.2 hz.1; positivity
  have hexp : Real.exp (beta1OfAZ a z / 2) = (1 - a) * Real.sqrt z / ((1 - z) * Real.sqrt a) := by
    rw [beta1OfAZ_def, mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log hpos]
  exact ⟨hexp.trans (rpow_half_sub_div_eq ha.1 hz.1 hz.2.ne).symm, hexp, hexp ▸ hpos⟩

private lemma hasDerivAt_log_one_sub_div_sqrt {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt (fun y ↦ Real.log ((1 - y) / Real.sqrt y)) (-(1 + x) / (2 * x * (1 - x))) x := by
  have h1 := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log (sub_pos.2 hx.2).ne').sub
    ((Real.hasDerivAt_log hx.1.ne').div_const 2)
  have hev : (fun y ↦ Real.log ((1 - y) / Real.sqrt y)) =ᶠ[𝓝 x]
      fun y ↦ Real.log (1 - y) - Real.log y / 2 :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ by
      dsimp only; rw [Real.log_div (sub_pos.2 hy.2).ne' (Real.sqrt_pos.2 hy.1).ne',
        Real.sqrt_eq_rpow, Real.log_rpow hy.1]; ring
  refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [Pi.sub_apply, id_eq]
  have := (sub_pos.2 hx.2).ne'; have := hx.1.ne'; field_simp; ring

private lemma beta1OfAZ_eq_two_mul_sub {a z : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) :
    beta1OfAZ a z =
      2 * (Real.log ((1 - a) / Real.sqrt a) - Real.log ((1 - z) / Real.sqrt z)) := by
  have ha_pos := div_pos (sub_pos.2 ha.2) (Real.sqrt_pos.2 ha.1)
  have hz_pos := div_pos (sub_pos.2 hz.2) (Real.sqrt_pos.2 hz.1)
  rw [beta1OfAZ_def, ← Real.log_div ha_pos.ne' hz_pos.ne']; congr 2; field_simp

private lemma hasDerivAt_beta1OfAZ_left {a z : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) :
    HasDerivAt (fun x ↦ beta1OfAZ x z) (-(1 + a) / (a * (1 - a))) a := by
  have h := ((hasDerivAt_log_one_sub_div_sqrt ha).sub_const
    (Real.log ((1 - z) / Real.sqrt z))).const_mul 2
  have hev := Filter.eventually_of_mem (Ioo_mem_nhds ha.1 ha.2) fun x hx ↦
    beta1OfAZ_eq_two_mul_sub hx hz
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  have := ha.1.ne'; have := (sub_pos.2 ha.2).ne'; field_simp

/-- Implicit derivative $\partial a / \partial \beta_1 = -\frac{a(1 - a)}{1 + a}$ along a curve
$a(\beta_1)$ satisfying $\beta_1(a(t), z) = t$ at $t = \beta_1(a, z)$ (`ee1`). -/
theorem hasDerivAt_a_along_beta1 {a z : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1)
    {aPath : ℝ → ℝ} {a' : ℝ} (ha0 : aPath (beta1OfAZ a z) = a)
    (hda : HasDerivAt aPath a' (beta1OfAZ a z))
    (hbeta1 : ∀ᶠ t in 𝓝 (beta1OfAZ a z), beta1OfAZ (aPath t) z = t) :
    a' = -a * (1 - a) / (1 + a) := by
  have hb0 : HasDerivAt (fun x ↦ beta1OfAZ x z) (-(1 + a) / (a * (1 - a)))
      (aPath (beta1OfAZ a z)) := ha0.symm ▸ hasDerivAt_beta1OfAZ_left ha hz
  have heq : -(1 + a) / (a * (1 - a)) * a' = 1 :=
    (hb0.comp (beta1OfAZ a z) hda).unique
      ((hasDerivAt_id (beta1OfAZ a z)).congr_of_eventuallyEq hbeta1)
  have := (add_pos one_pos ha.1).ne'; have := (sub_pos.2 ha.2).ne'
  have := ha.1.ne'; field_simp at heq ⊢; linarith

/-- Chain-rule differential operator $\partial_{\beta_1} = -\frac{a(1 - a)}{1 + a} \partial_a$
applied to any differentiable function $f(a, z)$ along a constant-$\beta_\infty$ curve (`ee1`). -/
theorem hasDerivAt_along_beta1 {a z : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1)
    {f : ℝ → ℝ → ℝ} {fa fz : ℝ}
    (hf : HasFDerivAt (Function.uncurry f)
      (fa • ContinuousLinearMap.fst ℝ ℝ ℝ + fz • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, z))
    {aPath : ℝ → ℝ} {a' : ℝ} (ha0 : aPath (beta1OfAZ a z) = a)
    (hda : HasDerivAt aPath a' (beta1OfAZ a z))
    (hbeta1 : ∀ᶠ t in 𝓝 (beta1OfAZ a z), beta1OfAZ (aPath t) z = t) :
    HasDerivAt (fun t ↦ f (aPath t) z) (-(a * (1 - a) / (1 + a)) * fa) (beta1OfAZ a z) := by
  have ha' := hasDerivAt_a_along_beta1 ha hz ha0 hda hbeta1
  have hp := hda.prodMk (hasDerivAt_const (beta1OfAZ a z) z)
  have hf' : HasFDerivAt (Function.uncurry f)
      (fa • ContinuousLinearMap.fst ℝ ℝ ℝ + fz • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((fun t ↦ (aPath t, z)) (beta1OfAZ a z)) := by
    dsimp only; rwa [ha0]
  refine ((hf'.comp (beta1OfAZ a z) hp).hasDerivAt).congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, add_zero, ha']; ring

/-- Implicit derivative
$\partial a / \partial \beta_\infty = -\frac{a(1 - a)(1 + z)}{(1 + a)(1 - z)}$ along a curve
$(a(\beta_\infty), e^{-\beta_\infty})$ with constant $\beta_1$ (`ee2`). -/
theorem hasDerivAt_a_along_betaInf {a z : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1)
    {aPath : ℝ → ℝ} {a' : ℝ} (ha0 : aPath (betaInfOfAZ a z) = a)
    (hda : HasDerivAt aPath a' (betaInfOfAZ a z))
    (hbeta1 : ∀ᶠ t in 𝓝 (betaInfOfAZ a z), beta1OfAZ (aPath t) (Real.exp (-t)) = beta1OfAZ a z) :
    a' = -(a * (1 - a) * (1 + z) / ((1 + a) * (1 - z))) := by
  have hz_eq : Real.exp (-betaInfOfAZ a z) = z := exp_neg_betaInfOfAZ hz.1
  have hdz : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-z) (betaInfOfAZ a z) := by
    simpa [hz_eq] using (hasDerivAt_id (betaInfOfAZ a z)).fun_neg.exp
  have hd_a0 : HasDerivAt (fun y ↦ Real.log ((1 - y) / Real.sqrt y)) _ (aPath (betaInfOfAZ a z)) :=
    ha0.symm ▸ hasDerivAt_log_one_sub_div_sqrt ha
  have hd_z0 : HasDerivAt (fun y ↦ Real.log ((1 - y) / Real.sqrt y)) _
      (Real.exp (-betaInfOfAZ a z)) := hz_eq.symm ▸ hasDerivAt_log_one_sub_div_sqrt hz
  have hsub := ((hd_a0.comp (betaInfOfAZ a z) hda).sub
    (hd_z0.comp (betaInfOfAZ a z) hdz)).const_mul 2
  have ha_nhds : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 (aPath (betaInfOfAZ a z)) :=
    ha0.symm ▸ Ioo_mem_nhds ha.1 ha.2
  have hz_nhds : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 (Real.exp (-betaInfOfAZ a z)) :=
    hz_eq.symm ▸ Ioo_mem_nhds hz.1 hz.2
  have hev := ((hda.continuousAt.eventually ha_nhds).and
    (hdz.continuousAt.eventually hz_nhds)).mono fun _ ⟨h1, h2⟩ ↦ beta1OfAZ_eq_two_mul_sub h1 h2
  have heq : 2 * (-(1 + a) / (2 * a * (1 - a)) * a' - -(1 + z) / (2 * z * (1 - z)) * -z) = 0 := by
    have heq' := (hsub.congr_of_eventuallyEq hev).unique
      ((hasDerivAt_const (betaInfOfAZ a z) (beta1OfAZ a z)).congr_of_eventuallyEq hbeta1)
    rwa [ha0, hz_eq] at heq'
  have := (add_pos one_pos ha.1).ne'; have := (sub_pos.2 ha.2).ne'
  have := (sub_pos.2 hz.2).ne'; have := ha.1.ne'; have := hz.1.ne'; field_simp at heq ⊢; linarith

/-- Chain-rule differential operator
$\partial_{\beta_\infty} = -\frac{a(1 - a)(1 + z)}{(1 + a)(1 - z)} \partial_a - z \partial_z$
applied to any differentiable function $f(a, z)$ along a constant-$\beta_1$ curve (`ee2`). -/
theorem hasDerivAt_along_betaInf {a z : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1)
    {f : ℝ → ℝ → ℝ} {fa fz : ℝ}
    (hf : HasFDerivAt (Function.uncurry f)
      (fa • ContinuousLinearMap.fst ℝ ℝ ℝ + fz • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, z))
    {aPath : ℝ → ℝ} {a' : ℝ} (ha0 : aPath (betaInfOfAZ a z) = a)
    (hda : HasDerivAt aPath a' (betaInfOfAZ a z))
    (hbeta1 : ∀ᶠ t in 𝓝 (betaInfOfAZ a z), beta1OfAZ (aPath t) (Real.exp (-t)) = beta1OfAZ a z) :
    HasDerivAt (fun t ↦ f (aPath t) (Real.exp (-t)))
      (-(a * (1 - a) * (1 + z) / ((1 + a) * (1 - z))) * fa - z * fz) (betaInfOfAZ a z) := by
  have ha' := hasDerivAt_a_along_betaInf ha hz ha0 hda hbeta1
  have hz_eq : Real.exp (-betaInfOfAZ a z) = z := exp_neg_betaInfOfAZ hz.1
  have hdz : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-z) (betaInfOfAZ a z) := by
    simpa [hz_eq] using (hasDerivAt_id (betaInfOfAZ a z)).fun_neg.exp
  have hf' : HasFDerivAt (Function.uncurry f)
      (fa • ContinuousLinearMap.fst ℝ ℝ ℝ + fz • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((fun t ↦ (aPath t, Real.exp (-t))) (betaInfOfAZ a z)) := by
    dsimp only; rwa [ha0, hz_eq]
  refine ((hf'.comp (betaInfOfAZ a z) (hda.prodMk hdz)).hasDerivAt).congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, ha']; ring

private noncomputable def twoTempRatio (b1 bInf : ℝ) : ℝ :=
  Real.exp (b1 / 2) * (Real.exp (bInf / 2) - Real.exp (-bInf / 2))
private lemma sqrt_sq_add_four_add_pos (c : ℝ) : 0 < Real.sqrt (c ^ 2 + 4) + c := by
  have hlt : |c| < Real.sqrt (c ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith)
  linarith [neg_le_abs c]

/-- Explicit parameter $a(\beta_1, \beta_\infty) \in (0, 1)$ inverting (`qlim`) for
$\beta_\infty > 0$, via $\sqrt{a} = \frac{2}{\sqrt{c^2 + 4} + c}$ with
$c = e^{\beta_1 / 2}(e^{\beta_\infty / 2} - e^{-\beta_\infty / 2})$. -/
noncomputable def aOfBeta (b1 bInf : ℝ) : ℝ :=
  let c := Real.exp (b1 / 2) * (Real.exp (bInf / 2) - Real.exp (-bInf / 2))
  (2 / (Real.sqrt (c ^ 2 + 4) + c)) ^ 2
/-- Definitional equality for `BoxBallSystem.aOfBeta`. -/
lemma aOfBeta_def (b1 bInf : ℝ) :
    aOfBeta b1 bInf =
      let c := Real.exp (b1 / 2) * (Real.exp (bInf / 2) - Real.exp (-bInf / 2))
      (2 / (Real.sqrt (c ^ 2 + 4) + c)) ^ 2 := by rfl
private lemma aOfBeta_eq_ratio (b1 bInf : ℝ) :
    aOfBeta b1 bInf =
      (2 / (Real.sqrt (twoTempRatio b1 bInf ^ 2 + 4) + twoTempRatio b1 bInf)) ^ 2 := rfl

private lemma one_sub_aOfBeta_div_sqrt (b1 bInf : ℝ) :
    (1 - aOfBeta b1 bInf) / Real.sqrt (aOfBeta b1 bInf) = twoTempRatio b1 bInf := by
  set c := twoTempRatio b1 bInf
  have hd : Real.sqrt (c ^ 2 + 4) + c ≠ 0 := (sqrt_sq_add_four_add_pos c).ne'
  have hsq : Real.sqrt (c ^ 2 + 4) ^ 2 = c ^ 2 + 4 := Real.sq_sqrt (by positivity)
  rw [aOfBeta_eq_ratio, Real.sqrt_sq (div_pos two_pos (sqrt_sq_add_four_add_pos c)).le, div_pow,
    div_eq_iff (div_ne_zero two_ne_zero hd)]
  apply mul_right_cancel₀ (pow_ne_zero 2 hd)
  have t1 : (1 - 2 ^ 2 / (Real.sqrt (c ^ 2 + 4) + c) ^ 2) * (Real.sqrt (c ^ 2 + 4) + c) ^ 2 =
      (Real.sqrt (c ^ 2 + 4) + c) ^ 2 - 4 := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hd)]; ring
  have t2 : c * (2 / (Real.sqrt (c ^ 2 + 4) + c)) * (Real.sqrt (c ^ 2 + 4) + c) ^ 2 =
      2 * c * (Real.sqrt (c ^ 2 + 4) + c) := by
    rw [sq (Real.sqrt (c ^ 2 + 4) + c), ← mul_assoc (c * _),
      mul_assoc c (2 / (Real.sqrt (c ^ 2 + 4) + c)), div_mul_cancel₀ _ hd]; ring
  rw [t1, t2]; linear_combination hsq

private lemma one_sub_exp_neg_div_sqrt (bInf : ℝ) :
    (1 - Real.exp (-bInf)) / Real.sqrt (Real.exp (-bInf)) =
      Real.exp (bInf / 2) - Real.exp (-bInf / 2) := by
  have hexp : Real.exp (-bInf) = Real.exp (-bInf / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have h1 : Real.exp (bInf / 2) * Real.exp (-bInf / 2) = 1 := by
    rw [← Real.exp_add, show bInf / 2 + -bInf / 2 = 0 by ring, Real.exp_zero]
  rw [hexp, Real.sqrt_sq (Real.exp_pos _).le, div_eq_iff (Real.exp_pos _).ne', sub_mul, h1, sq]

/-- Unit-interval membership $a(\beta_1, \beta_\infty) \in (0, 1)$ whenever $\beta_\infty > 0$. -/
theorem aOfBeta_mem_Ioo (b1 : ℝ) {bInf : ℝ} (hbInf : 0 < bInf) :
    aOfBeta b1 bInf ∈ Set.Ioo 0 1 := by
  rw [aOfBeta_eq_ratio]; set c := twoTempRatio b1 bInf
  have hc : 0 < c := mul_pos (Real.exp_pos _) (sub_pos.2 (Real.exp_lt_exp.2 (by linarith)))
  have h2 : 2 ≤ Real.sqrt (c ^ 2 + 4) := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq two_pos.le).symm]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
  have hu0 : 0 < 2 / (Real.sqrt (c ^ 2 + 4) + c) := div_pos two_pos (by linarith)
  have hu1 : 2 / (Real.sqrt (c ^ 2 + 4) + c) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  exact ⟨pow_pos hu0 2, pow_lt_one₀ hu0.le hu1 (by decide)⟩

/-- Right-inversion $\beta_1(a(\beta_1, \beta_\infty), e^{-\beta_\infty}) = \beta_1$ for
$\beta_\infty > 0$ (`qlim`). -/
theorem beta1OfAZ_aOfBeta (b1 : ℝ) {bInf : ℝ} (hbInf : 0 < bInf) :
    beta1OfAZ (aOfBeta b1 bInf) (Real.exp (-bInf)) = b1 := by
  have hs_pos : 0 < Real.exp (bInf / 2) - Real.exp (-bInf / 2) :=
    sub_pos.2 (Real.exp_lt_exp.2 (by linarith))
  have h1z := (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith : -bInf < 0))).ne'
  have hsz := (Real.sqrt_pos.2 (Real.exp_pos (-bInf))).ne'
  have hsa := (Real.sqrt_pos.2 (aOfBeta_mem_Ioo b1 hbInf).1).ne'
  have hquot : (1 - aOfBeta b1 bInf) * Real.sqrt (Real.exp (-bInf)) /
      ((1 - Real.exp (-bInf)) * Real.sqrt (aOfBeta b1 bInf)) =
      ((1 - aOfBeta b1 bInf) / Real.sqrt (aOfBeta b1 bInf)) /
        ((1 - Real.exp (-bInf)) / Real.sqrt (Real.exp (-bInf))) := by field_simp
  rw [beta1OfAZ_def, hquot, one_sub_aOfBeta_div_sqrt, one_sub_exp_neg_div_sqrt, twoTempRatio,
    mul_div_cancel_right₀ _ hs_pos.ne', Real.log_exp]; ring

/-- Left-inversion $a(\beta_1(a, z), \beta_\infty(a, z)) = a$ for $a, z \in (0, 1)$ (`qlim`). -/
theorem aOfBeta_betaOfAZ {a z : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) :
    aOfBeta (beta1OfAZ a z) (betaInfOfAZ a z) = a := by
  have hs := one_sub_exp_neg_div_sqrt (betaInfOfAZ a z); rw [exp_neg_betaInfOfAZ hz.1] at hs
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha.1
  have hc : twoTempRatio (beta1OfAZ a z) (betaInfOfAZ a z) = (1 - a) / Real.sqrt a := by
    rw [twoTempRatio, (exp_half_beta1OfAZ ha hz).2.1, ← hs]
    have := (sub_pos.2 hz.2).ne'; have := (Real.sqrt_pos.2 hz.1).ne'; have := hsa.ne'; field_simp
  have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.1.le
  have hcsq : ((1 - a) / Real.sqrt a) ^ 2 + 4 = ((1 + a) / Real.sqrt a) ^ 2 := by
    rw [div_pow, div_pow, hsqa, div_add' _ _ _ ha.1.ne']; congr 1; ring
  rw [aOfBeta_eq_ratio, hc, hcsq, Real.sqrt_sq (div_pos (by linarith [ha.1]) hsa).le, ← add_div,
    show (1 + a) + (1 - a) = 2 by ring, div_div_eq_mul_div, mul_div_cancel_left₀ _ two_ne_zero,
    hsqa]

private lemma differentiableAt_aOfBeta_aux {g : ℝ → ℝ} {t : ℝ} (hg : DifferentiableAt ℝ g t) :
    DifferentiableAt ℝ (fun s ↦ (2 / (Real.sqrt (g s ^ 2 + 4) + g s)) ^ 2) t :=
  (((differentiableAt_const 2).div ((((hg.pow 2).add_const 4).sqrt
    (by intro h; change g t ^ 2 + 4 = 0 at h; linarith [sq_nonneg (g t)])).add hg)
    (sqrt_sq_add_four_add_pos (g t)).ne')).pow 2

/-- Unconditional derivative $\frac{\partial a(\beta_1, \beta_\infty)}{\partial \beta_1} =
-\frac{a(1 - a)}{1 + a}$ for $a, z \in (0, 1)$ (`ee1`). -/
theorem hasDerivAt_aOfBeta_left {a z : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) :
    HasDerivAt (fun b1 ↦ aOfBeta b1 (betaInfOfAZ a z))
      (-a * (1 - a) / (1 + a)) (beta1OfAZ a z) := by
  have hg : DifferentiableAt ℝ (fun b1 ↦ twoTempRatio b1 (betaInfOfAZ a z)) (beta1OfAZ a z) :=
    ((differentiableAt_id.div_const 2).exp).mul (differentiableAt_const _)
  have hda := (differentiableAt_aOfBeta_aux hg).hasDerivAt
  have hbInf_pos : 0 < betaInfOfAZ a z := neg_pos.2 (Real.log_neg hz.1 hz.2)
  have hbeta1 : ∀ᶠ t in 𝓝 (beta1OfAZ a z), beta1OfAZ (aOfBeta t (betaInfOfAZ a z)) z = t :=
    Filter.Eventually.of_forall fun t ↦ by
      have h := beta1OfAZ_aOfBeta t hbInf_pos
      rwa [exp_neg_betaInfOfAZ hz.1] at h
  exact (hasDerivAt_a_along_beta1 ha hz (aOfBeta_betaOfAZ ha hz) hda hbeta1) ▸ hda

/-- Unconditional derivative $\frac{\partial a(\beta_1, \beta_\infty)}{\partial \beta_\infty} =
-\frac{a(1 - a)(1 + z)}{(1 + a)(1 - z)}$ for $a, z \in (0, 1)$ (`ee2`). -/
theorem hasDerivAt_aOfBeta_right {a z : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) :
    HasDerivAt (fun bInf ↦ aOfBeta (beta1OfAZ a z) bInf)
      (-(a * (1 - a) * (1 + z) / ((1 + a) * (1 - z)))) (betaInfOfAZ a z) := by
  have hg : DifferentiableAt ℝ (fun bInf ↦ twoTempRatio (beta1OfAZ a z) bInf) (betaInfOfAZ a z) :=
    (differentiableAt_const _).mul
      (((differentiableAt_id.div_const 2).exp).sub ((differentiableAt_id.neg.div_const 2).exp))
  have hda := (differentiableAt_aOfBeta_aux hg).hasDerivAt
  have hbInf_pos : 0 < betaInfOfAZ a z := neg_pos.2 (Real.log_neg hz.1 hz.2)
  exact (hasDerivAt_a_along_betaInf ha hz (aOfBeta_betaOfAZ ha hz) hda
    (Filter.eventually_of_mem (Ioi_mem_nhds hbInf_pos) fun _ ht ↦ beta1OfAZ_aOfBeta _ ht)) ▸ hda

/-! ### 2. Closed-Form 2TGGE Densities, Velocities, and Currents -/

/-- Two-temperature GGE hole density
$\sigma_k(a, z) = \frac{(1 - a)(1 + a z^k)}{(1 + a)(1 - a z^k)}$ (`roaz`). -/
noncomputable def sigma2T (a z : ℝ) (k : ℕ) : ℝ :=
  (1 - a) * (1 + a * z ^ k) / ((1 + a) * (1 - a * z ^ k))
/-- Definitional equality for `BoxBallSystem.sigma2T`. -/
lemma sigma2T_def (a z : ℝ) (k : ℕ) :
    sigma2T a z k = (1 - a) * (1 + a * z ^ k) / ((1 + a) * (1 - a * z ^ k)) := by rfl
/-- Boundary value $\sigma_0(a, z) = 1$ whenever $a \ne \pm 1$. -/
theorem sigma2T_zero {a z : ℝ} (ha1 : a ≠ 1) (ha2 : a ≠ -1) : sigma2T a z 0 = 1 := by
  rw [sigma2T_def, pow_zero, mul_one]
  have := sub_ne_zero.2 ha1.symm; have : 1 + a ≠ 0 := fun h ↦ ha2 (by linarith); field_simp
/-- Single-temperature reduction $\sigma_k(z, z) = \sigma_k(z)$. -/
theorem sigma2T_self (z : ℝ) (k : ℕ) : sigma2T z z k = sigma1T z k := by
  rw [sigma2T_def, sigma1T_def, pow_succ']
/-- Strict positivity $\sigma_k(a, z) > 0$ for $a, z \in [0, 1)$. -/
theorem sigma2T_pos {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z) (hz1 : z < 1) (k : ℕ) :
    0 < sigma2T a z k := by
  rw [sigma2T_def]; have := sub_pos.2 ha1; have := add_pos_of_pos_of_nonneg one_pos ha0
  have := one_add_mul_pow_pos ha0 hz0 k; have := one_sub_mul_pow_pos ha0 ha1 hz0 hz1 k; positivity
/-- Adjacent difference $\sigma_k - \sigma_{k+1} =
\frac{2 a (1 - a) (1 - z) z^k}{(1 + a)(1 - a z^k)(1 - a z^{k+1})}$. -/
theorem sigma2T_sub_sigma2T_succ {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (k : ℕ) : sigma2T a z k - sigma2T a z (k + 1) =
      2 * a * (1 - a) * (1 - z) * z ^ k /
        ((1 + a) * (1 - a * z ^ k) * (1 - a * z ^ (k + 1))) := by
  rw [sigma2T_def, sigma2T_def]; have := (add_pos_of_pos_of_nonneg one_pos ha0).ne'
  have := (one_sub_mul_pow_pos ha0 ha1 hz0 hz1 k).ne'
  have := (one_sub_mul_pow_pos ha0 ha1 hz0 hz1 (k + 1)).ne'; field_simp; ring
/-- Limit $\lim_{k \to \infty} \sigma_k(a, z) = (1 - a) / (1 + a)$ for $a, z \in [0, 1)$. -/
theorem tendsto_sigma2T_atTop {a z : ℝ} (ha0 : 0 ≤ a) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Tendsto (sigma2T a z) atTop (𝓝 ((1 - a) / (1 + a))) := by
  have hp : Tendsto (fun k : ℕ ↦ a * z ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := a)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hz0 hz1)
  have hnum := (tendsto_const_nhds (x := 1 - a)).mul (tendsto_const_nhds (x := (1 : ℝ)).add hp)
  have hden := (tendsto_const_nhds (x := 1 + a)).mul (tendsto_const_nhds (x := (1 : ℝ)).sub hp)
  have hne : (1 + a) * (1 - (0 : ℝ)) ≠ 0 := by simp [(add_pos_of_pos_of_nonneg one_pos ha0).ne']
  simpa only [add_zero, sub_zero, mul_one] using
    (hnum.div hden hne).congr fun k ↦ (sigma2T_def a z k).symm

/-- Two-temperature GGE soliton density $\rho_k(a, z)$ for $k \ge 1$ (`roaz`, with $\rho_0 = 0$). -/
noncomputable def rho2T (a z : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => a * z ^ k * (1 - a) * (1 - z) ^ 2 * (1 + a * z ^ (k + 1)) /
      ((1 + a) * (1 - a * z ^ k) * (1 - a * z ^ (k + 1)) * (1 - a * z ^ (k + 2)))
/-- Definitional equality for `BoxBallSystem.rho2T` at positive index $k + 1$. -/
lemma rho2T_succ_def (a z : ℝ) (k : ℕ) :
    rho2T a z (k + 1) = a * z ^ k * (1 - a) * (1 - z) ^ 2 * (1 + a * z ^ (k + 1)) /
      ((1 + a) * (1 - a * z ^ k) * (1 - a * z ^ (k + 1)) * (1 - a * z ^ (k + 2))) := by rfl
@[simp, grind =] lemma rho2T_zero (a z : ℝ) : rho2T a z 0 = 0 := by rfl
/-- Explicit formula (`roaz`) for $\rho_k(a, z)$ at $k \ge 1$. -/
theorem rho2T_eq_of_pos (a z : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    rho2T a z k = a * z ^ (k - 1) * (1 - a) * (1 - z) ^ 2 * (1 + a * z ^ k) /
      ((1 + a) * (1 - a * z ^ (k - 1)) * (1 - a * z ^ k) * (1 - a * z ^ (k + 1))) := by
  cases k with | zero => omega | succ m => rfl
/-- Single-temperature reduction $\rho_k(z, z) = \rho_k(z)$. -/
theorem rho2T_self (z : ℝ) (k : ℕ) : rho2T z z k = rho1T z k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [rho2T_succ_def, rho1T_def, ← pow_succ' z k, ← pow_succ' z (k + 1), ← pow_succ' z (k + 2)]
    ring
/-- Nonnegativity $\rho_k(a, z) \ge 0$ for $a, z \in [0, 1)$. -/
theorem rho2T_nonneg {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z) (hz1 : z < 1) (k : ℕ) :
    0 ≤ rho2T a z k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [rho2T_succ_def]; have := sub_pos.2 ha1; have := add_pos_of_pos_of_nonneg one_pos ha0
    have := sub_pos.2 hz1; have := one_add_mul_pow_pos ha0 hz0 (k + 1)
    have := one_sub_mul_pow_pos ha0 ha1 hz0 hz1 k
    have := one_sub_mul_pow_pos ha0 ha1 hz0 hz1 (k + 1)
    have := one_sub_mul_pow_pos ha0 ha1 hz0 hz1 (k + 2); positivity
/-- Discrete second-difference identity $2 \rho_{k + 1} = (\sigma_k - \sigma_{k + 1}) -
(\sigma_{k + 1} - \sigma_{k + 2})$ in the 2TGGE. -/
theorem two_mul_rho2T_succ_eq {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (k : ℕ) : 2 * rho2T a z (k + 1) =
      (sigma2T a z k - sigma2T a z (k + 1)) - (sigma2T a z (k + 1) - sigma2T a z (k + 2)) := by
  rw [rho2T_succ_def, sigma2T_sub_sigma2T_succ ha0 ha1 hz0 hz1 k,
    sigma2T_sub_sigma2T_succ ha0 ha1 hz0 hz1 (k + 1)]
  have := (add_pos_of_pos_of_nonneg one_pos ha0).ne'
  have := (one_sub_mul_pow_pos ha0 ha1 hz0 hz1 k).ne'
  have := (one_sub_mul_pow_pos ha0 ha1 hz0 hz1 (k + 1)).ne'
  have := (one_sub_mul_pow_pos ha0 ha1 hz0 hz1 (k + 2)).ne'; field_simp; ring

/-- Infinite-capacity effective velocity $v_k(a, z)$ in the 2TGGE (`vaz`). -/
noncomputable def velInf2T (a z : ℝ) (k : ℕ) : ℝ :=
  (1 + a) / (1 - a) * (k : ℝ) -
    2 * a * (1 + z) * (1 - z ^ k) / ((1 - a) * (1 - z) * (1 + a * z ^ k))
/-- Definitional equality for `BoxBallSystem.velInf2T`. -/
lemma velInf2T_def (a z : ℝ) (k : ℕ) :
    velInf2T a z k = (1 + a) / (1 - a) * (k : ℝ) -
      2 * a * (1 + z) * (1 - z ^ k) / ((1 - a) * (1 - z) * (1 + a * z ^ k)) := by rfl
@[simp, grind =] lemma velInf2T_zero (a z : ℝ) : velInf2T a z 0 = 0 := by simp [velInf2T_def]
/-- Single-temperature reduction $v_k(z, z) = v_k(z)$. -/
theorem velInf2T_self (z : ℝ) (k : ℕ) : velInf2T z z k = velInf1T z k := by
  rw [velInf2T_def, velInf1T_def, pow_succ']; ring
/-- Exact value $v_1(a, z) = (1 - a z) / (1 + a z)$ whenever $a, z \ne 1$ and $1 + a z \ne 0$. -/
theorem velInf2T_one {a z : ℝ} (ha1 : a ≠ 1) (hz1 : z ≠ 1) (haz : 1 + a * z ≠ 0) :
    velInf2T a z 1 = (1 - a * z) / (1 + a * z) := by
  rw [velInf2T_def]; have := sub_ne_zero.2 ha1.symm; have := sub_ne_zero.2 hz1.symm
  simp only [Nat.cast_one, mul_one, pow_one]; field_simp; ring
/-- Step increment $v_{k + 1} - v_k = \frac{1 - a}{1 + a} \frac{1}{\sigma_k \sigma_{k + 1}}$
in the 2TGGE for $a, z \in [0, 1)$. -/
theorem velInf2T_succ_sub {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (k : ℕ) : velInf2T a z (k + 1) - velInf2T a z k =
      (1 - a) / (1 + a) / (sigma2T a z k * sigma2T a z (k + 1)) := by
  rw [velInf2T_def, velInf2T_def, sigma2T_def, sigma2T_def]
  have := (sub_pos.2 ha1).ne'; have := (add_pos_of_pos_of_nonneg one_pos ha0).ne'
  have := (sub_pos.2 hz1).ne'; have := (one_add_mul_pow_pos ha0 hz0 k).ne'
  have := (one_add_mul_pow_pos ha0 hz0 (k + 1)).ne'
  have := (one_sub_mul_pow_pos ha0 ha1 hz0 hz1 k).ne'
  have := (one_sub_mul_pow_pos ha0 ha1 hz0 hz1 (k + 1)).ne'; push_cast; field_simp; ring
/-- Strict monotonicity of $v_k(a, z)$ in $k$ for $a, z \in [0, 1)$. -/
theorem velInf2T_strictMono {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    StrictMono (velInf2T a z) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [← sub_pos, velInf2T_succ_sub ha0 ha1 hz0 hz1 k]; have := sub_pos.2 ha1
  have := add_pos_of_pos_of_nonneg one_pos ha0
  have := sigma2T_pos ha0 ha1 hz0 hz1 k; have := sigma2T_pos ha0 ha1 hz0 hz1 (k + 1); positivity
/-- Positivity $v_k(a, z) > 0$ for $a, z \in [0, 1)$ and $k \ge 1$. -/
theorem velInf2T_pos {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z) (hz1 : z < 1)
    {k : ℕ} (hk : 1 ≤ k) : 0 < velInf2T a z k :=
  velInf2T_zero a z ▸ velInf2T_strictMono ha0 ha1 hz0 hz1 hk

/-- Capacity-$l$ effective velocity
$v^{(l)}_k(a, z) = \frac{1 + a z^l}{1 - a z^l} v_{\min(k, l)}(a, z)$ in the 2TGGE (`vaz`). -/
noncomputable def vel2T (l : ℕ) (a z : ℝ) (k : ℕ) : ℝ :=
  (1 + a * z ^ l) / (1 - a * z ^ l) * velInf2T a z (min k l)
/-- Definitional equality for `BoxBallSystem.vel2T`. -/
lemma vel2T_def (l : ℕ) (a z : ℝ) (k : ℕ) :
    vel2T l a z k = (1 + a * z ^ l) / (1 - a * z ^ l) * velInf2T a z (min k l) := by rfl
@[simp, grind =] lemma vel2T_zero_left (a z : ℝ) (k : ℕ) : vel2T 0 a z k = 0 := by simp [vel2T_def]
@[simp, grind =] lemma vel2T_zero_right (l : ℕ) (a z : ℝ) : vel2T l a z 0 = 0 := by simp [vel2T_def]
/-- Single-temperature reduction $v^{(l)}_k(z, z) = v^{(l)}_k(z)$. -/
theorem vel2T_self (l : ℕ) (z : ℝ) (k : ℕ) : vel2T l z z k = vel1T l z k := by
  rw [vel2T_def, vel1T_def, velInf2T_self, pow_succ']
/-- Identity $v^{(1)}_k(a, z) = 1$ for $k \ge 1$ and $a, z \in [0, 1)$. -/
theorem vel2T_one {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z) (hz1 : z < 1)
    {k : ℕ} (hk : 1 ≤ k) : vel2T 1 a z k = 1 := by
  rw [vel2T_def, min_eq_right hk, pow_one]
  have h1 : 1 + a * z ≠ 0 := by nlinarith
  have : 1 - a * z ≠ 0 := by nlinarith
  rw [velInf2T_one ha1.ne hz1.ne h1]; field_simp
/-- Saturation $v^{(l)}_k(a, z) = v^{(l)}_l(a, z)$ whenever $l \le k$. -/
theorem vel2T_eq_of_le {l k : ℕ} (hlk : l ≤ k) (a z : ℝ) : vel2T l a z k = vel2T l a z l := by
  rw [vel2T_def, vel2T_def, min_eq_right hlk, min_self]
/-- Nonnegativity $v^{(l)}_k(a, z) \ge 0$ for $a, z \in [0, 1)$. -/
theorem vel2T_nonneg (l : ℕ) {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (k : ℕ) : 0 ≤ vel2T l a z k := by
  cases l with
  | zero => simp
  | succ l =>
    cases k with
    | zero => simp
    | succ k =>
      rw [vel2T_def]; have := one_add_mul_pow_pos ha0 hz0 (l + 1)
      have := one_sub_mul_pow_pos ha0 ha1 hz0 hz1 (l + 1)
      have := velInf2T_pos ha0 ha1 hz0 hz1 (le_min k.succ_pos l.succ_pos); positivity
/-- Hole-density sum formula $v^{(l)}_i(a, z) = \sum_{k=1}^{\min(l, i)}
\frac{\sigma_l}{\sigma_{k-1}\sigma_k}$ for $a, z \in [0, 1)$. -/
theorem vel2T_eq_sum_sigma (l : ℕ) {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z)
    (hz1 : z < 1) (i : ℕ) : vel2T l a z i =
      ∑ k ∈ Finset.Icc 1 (min l i), sigma2T a z l / (sigma2T a z (k - 1) * sigma2T a z k) := by
  rw [vel2T_def, min_comm i l]
  have htel : ∀ m : ℕ, velInf2T a z m =
      (1 - a) / (1 + a) * ∑ k ∈ Finset.Icc 1 m, 1 / (sigma2T a z (k - 1) * sigma2T a z k) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) from by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), Nat.add_sub_cancel, mul_add, ← ih]
      have := velInf2T_succ_sub ha0 ha1 hz0 hz1 m
      linarith [show (1 - a) / (1 + a) * (1 / (sigma2T a z m * sigma2T a z (m + 1))) =
        (1 - a) / (1 + a) / (sigma2T a z m * sigma2T a z (m + 1)) by ring]
  rw [htel (min l i), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [sigma2T_def a z l]
  have := (add_pos_of_pos_of_nonneg one_pos ha0).ne'; have := (sub_pos.2 ha1).ne'
  have := (one_add_mul_pow_pos ha0 hz0 l).ne'; have := (one_sub_mul_pow_pos ha0 ha1 hz0 hz1 l).ne'
  have := (sigma2T_pos ha0 ha1 hz0 hz1 (k - 1)).ne'; have := (sigma2T_pos ha0 ha1 hz0 hz1 k).ne'
  field_simp

/-- Two-temperature GGE mean ball current
$j^{(l)}_\infty(a, z) = \frac{a(1 + z)(1 - z^l)}{(1 + a)(1 - z)(1 - a z^l)} -
\frac{l a z^l}{1 - a z^l}$ (`bj`). -/
noncomputable def ballCurrent2T (l : ℕ) (a z : ℝ) : ℝ :=
  a * (1 + z) * (1 - z ^ l) / ((1 + a) * (1 - z) * (1 - a * z ^ l)) -
    (l : ℝ) * a * z ^ l / (1 - a * z ^ l)
/-- Definitional equality for `BoxBallSystem.ballCurrent2T`. -/
lemma ballCurrent2T_def (l : ℕ) (a z : ℝ) :
    ballCurrent2T l a z = a * (1 + z) * (1 - z ^ l) / ((1 + a) * (1 - z) * (1 - a * z ^ l)) -
      (l : ℝ) * a * z ^ l / (1 - a * z ^ l) := by rfl
@[simp, grind =] lemma ballCurrent2T_zero (a z : ℝ) : ballCurrent2T 0 a z = 0 := by
  simp [ballCurrent2T_def]
/-- Single-temperature reduction $j^{(l)}_\infty(z, z) = j^{(l)}(z)$. -/
theorem ballCurrent2T_self (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    ballCurrent2T l z z = ballCurrent1T l z := by
  rw [ballCurrent2T_def, ballCurrent1T_def, ← pow_succ' z l]
  have := (sub_pos.2 hz1).ne'; have := (add_pos_of_pos_of_nonneg one_pos hz0).ne'
  have := (one_sub_pow_succ_pos hz0 hz1 l).ne'; field_simp; ring
/-- Capacity-$1$ ball current equals $p = a / (1 + a)$ for $a \in [0, 1)$ and $z < 1$. -/
theorem ballCurrent2T_one {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz1 : z < 1) :
    ballCurrent2T 1 a z = a / (1 + a) := by
  rw [ballCurrent2T_def, pow_one, Nat.cast_one]
  have := (add_pos_of_pos_of_nonneg one_pos ha0).ne'; have := (sub_pos.2 hz1).ne'
  have := (sub_pos.2 ((mul_le_of_le_one_right ha0 hz1.le).trans_lt ha1)).ne'; field_simp; ring
/-- Expression
$j^{(l)}_\infty(a, z) = \frac{1}{2}\bigl(l - \frac{1 - a}{1 + a} v^{(l)}_l(a, z)\bigr)$
for $a, z \in [0, 1)$. -/
theorem ballCurrent2T_eq_half_sub (l : ℕ) {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z)
    (hz1 : z < 1) :
    ballCurrent2T l a z = ((l : ℝ) - (1 - a) / (1 + a) * vel2T l a z l) / 2 := by
  rw [ballCurrent2T_def, vel2T_def, velInf2T_def, min_self]
  have := (add_pos_of_pos_of_nonneg one_pos ha0).ne'; have := (sub_pos.2 ha1).ne'
  have := (sub_pos.2 hz1).ne'; have := (one_sub_mul_pow_pos ha0 ha1 hz0 hz1 l).ne'
  have := (one_add_mul_pow_pos ha0 hz0 l).ne'; field_simp; ring

/-- Two-temperature GGE soliton current $j^{(l)}_1(a, z) = \frac{a(1 - z^l)}{(1 + a)(1 - a z^l)}$
(`sj`). -/
noncomputable def solitonCurrent2T (l : ℕ) (a z : ℝ) : ℝ :=
  a * (1 - z ^ l) / ((1 + a) * (1 - a * z ^ l))
/-- Definitional equality for `BoxBallSystem.solitonCurrent2T`. -/
lemma solitonCurrent2T_def (l : ℕ) (a z : ℝ) :
    solitonCurrent2T l a z = a * (1 - z ^ l) / ((1 + a) * (1 - a * z ^ l)) := by rfl
@[simp, grind =] lemma solitonCurrent2T_zero (a z : ℝ) : solitonCurrent2T 0 a z = 0 := by
  simp [solitonCurrent2T_def]

/-- Two-temperature GGE generalized current observable $\eta^{(l)}_j(a, z)$ (line 1607). -/
noncomputable def eta2T (l j : ℕ) (a z : ℝ) : ℝ :=
  a * (1 + z) * (1 - z ^ min j l) * (1 + a * z ^ max j l) /
      ((1 + a) * (1 - z) * (1 - a * z ^ j) * (1 - a * z ^ l)) -
    ((min j l : ℕ) : ℝ) * a * (z ^ j + z ^ l) / ((1 - a * z ^ j) * (1 - a * z ^ l))
/-- Definitional equality for `BoxBallSystem.eta2T`. -/
lemma eta2T_def (l j : ℕ) (a z : ℝ) :
    eta2T l j a z = a * (1 + z) * (1 - z ^ min j l) * (1 + a * z ^ max j l) /
        ((1 + a) * (1 - z) * (1 - a * z ^ j) * (1 - a * z ^ l)) -
      ((min j l : ℕ) : ℝ) * a * (z ^ j + z ^ l) / ((1 - a * z ^ j) * (1 - a * z ^ l)) := by rfl
@[simp, grind =] lemma eta2T_zero_left (j : ℕ) (a z : ℝ) : eta2T 0 j a z = 0 := by simp [eta2T_def]
@[simp, grind =] lemma eta2T_zero_right (l : ℕ) (a z : ℝ) : eta2T l 0 a z = 0 := by simp [eta2T_def]
/-- Symmetry $\eta^{(l)}_j(a, z) = \eta^{(j)}_l(a, z)$. -/
theorem eta2T_comm (l j : ℕ) (a z : ℝ) : eta2T l j a z = eta2T j l a z := by
  rw [eta2T_def, eta2T_def, min_comm j l, max_comm j l]; ring
/-- Closed-form identity $\eta^{(l)}_j(a, z) = \frac{1}{2}(\kappa^{(l)}_j - \sigma_j v^{(l)}_j)$
for $a, z \in [0, 1)$. -/
theorem eta2T_eq_half_sub (l j : ℕ) {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z)
    (hz1 : z < 1) : eta2T l j a z = (kappaBare l j - sigma2T a z j * vel2T l a z j) / 2 := by
  rw [eta2T_def, kappaBare_def, sigma2T_def, vel2T_def, velInf2T_def]
  have := (add_pos_of_pos_of_nonneg one_pos ha0).ne'; have := (sub_pos.2 ha1).ne'
  have := (sub_pos.2 hz1).ne'; have := (one_sub_mul_pow_pos ha0 ha1 hz0 hz1 j).ne'
  have := (one_sub_mul_pow_pos ha0 ha1 hz0 hz1 l).ne'
  rcases le_total j l with hjl | hlj
  · rw [min_eq_left hjl, max_eq_right hjl]; have := (one_add_mul_pow_pos ha0 hz0 j).ne'
    field_simp; ring
  · rw [min_eq_right hlj, max_eq_left hlj]; have := (one_add_mul_pow_pos ha0 hz0 l).ne'
    field_simp; ring
/-- Single-temperature reduction $\eta^{(l)}_j(z, z) = \eta^{(l)}_j(z)$ for $0 \le z < 1$. -/
theorem eta2T_self (l j : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    eta2T l j z z = eta1T l j z := by
  rw [eta2T_eq_half_sub l j hz0 hz1 hz0 hz1, eta1T_eq l j hz0 hz1, holeCurrent1T_def,
    sigma2T_self, vel2T_self]
/-- Soliton-current specialization $\eta^{(l)}_1(a, z) = j^{(l)}_1(a, z)$ for $a, z \in [0, 1)$
(`sj`). -/
theorem eta2T_one_right (l : ℕ) {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    eta2T l 1 a z = solitonCurrent2T l a z := by
  cases l with
  | zero => simp
  | succ l =>
    rw [eta2T_def, solitonCurrent2T_def, min_eq_left (Nat.succ_pos l),
      max_eq_right (Nat.succ_pos l), pow_one, Nat.cast_one]
    have := (add_pos_of_pos_of_nonneg one_pos ha0).ne'; have := (sub_pos.2 hz1).ne'
    have := (one_sub_mul_pow_pos ha0 ha1 hz0 hz1 1).ne'
    have := (one_sub_mul_pow_pos ha0 ha1 hz0 hz1 (l + 1)).ne'
    rw [pow_one] at *; field_simp; ring
/-- Single-temperature reduction $j^{(l)}_1(z, z) = \eta^{(l)}_1(z)$ for $0 \le z < 1$. -/
theorem solitonCurrent2T_self (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    solitonCurrent2T l z z = eta1T l 1 z := by
  rw [← eta2T_one_right l hz0 hz1 hz0 hz1, eta2T_self l 1 hz0 hz1]
/-- Ball-current limit $\lim_{j \to \infty} \eta^{(l)}_j(a, z) = j^{(l)}_\infty(a, z)$ for
$a, z \in [0, 1)$ (`bj`). -/
theorem tendsto_eta2T_atTop (l : ℕ) {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z)
    (hz1 : z < 1) : Tendsto (fun j ↦ eta2T l j a z) atTop (𝓝 (ballCurrent2T l a z)) := by
  have hlim : Tendsto (fun j : ℕ ↦ ((l : ℝ) - sigma2T a z j * vel2T l a z l) / 2)
      atTop (𝓝 (ballCurrent2T l a z)) := by
    rw [ballCurrent2T_eq_half_sub l ha0 ha1 hz0 hz1]
    exact (tendsto_const_nhds.sub
      ((tendsto_sigma2T_atTop ha0 hz0 hz1).mul tendsto_const_nhds)).div_const 2
  exact hlim.congr' ((eventually_ge_atTop l).mono fun j hlj ↦ by
    dsimp only; rw [eta2T_eq_half_sub l j ha0 ha1 hz0 hz1, kappaBare_def, min_eq_right hlj,
      vel2T_eq_of_le hlj a z])

/-! ### 3. Infinite-Sum 2TGGE TBA Identities -/

private lemma sum_range_mul_diff_sub_diff_2T {f : ℕ → ℝ} (hf0 : f 0 = 0) (Δ : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, f (k + 1) * (Δ k - Δ (k + 1)) =
      (∑ k ∈ Finset.range N, (f (k + 1) - f k) * Δ k) - f N * Δ N := by
  induction N with | zero => simp [hf0] | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

private lemma sum_Icc_min_div_sigma2T (l j : ℕ) (a z : ℝ) :
    ∑ m ∈ Finset.Icc 1 l,
      (((min m j : ℕ) : ℝ) / sigma2T a z m - ((min (m - 1) j : ℕ) : ℝ) / sigma2T a z (m - 1)) =
      ((min l j : ℕ) : ℝ) / sigma2T a z l := by
  induction l with | zero => simp | succ l ih =>
    rw [show Finset.Icc 1 (l + 1) = insert (l + 1) (Finset.Icc 1 l) from by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Nat.add_sub_cancel, ih]; ring

private lemma sum_range_shifted_min_diff_2T {a z : ℝ} (m j N : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (hjN : j ≤ N) :
    ∑ k ∈ Finset.range N, (if m ≤ k + 1 then ((min j (k + 1) : ℕ) : ℝ) else 0) *
        ((sigma2T a z k - sigma2T a z (k + 1)) - (sigma2T a z (k + 1) - sigma2T a z (k + 2))) =
      ((min j m : ℕ) : ℝ) * (sigma2T a z (m - 1) - sigma2T a z m) +
        (if m ≤ j then sigma2T a z m - sigma2T a z j else 0) -
        (j : ℝ) * (sigma2T a z N - sigma2T a z (N + 1)) := by
  let Δ : ℕ → ℝ := fun k ↦ sigma2T a z k - sigma2T a z (k + 1)
  let g : ℕ → ℝ := fun n ↦ if m ≤ n then ((min j n : ℕ) : ℝ) else 0
  rw [show ∑ k ∈ Finset.range N, _ = ∑ k ∈ Finset.range N, g (k + 1) * (Δ k - Δ (k + 1)) from rfl,
    sum_range_mul_diff_sub_diff_2T (by simp [g, show ¬ m ≤ 0 by omega]) Δ N,
    show g N = j from by simp [g, hmN, hjN]]; congr 1
  have hpoint : ∀ k, (g (k + 1) - g k) * Δ k =
      (if k = m - 1 then ((min j m : ℕ) : ℝ) * Δ (m - 1) else 0) +
        (if k ∈ Finset.Ico m j then Δ k else 0) := by
    intro k; dsimp only [g]; simp only [Finset.mem_Ico]; by_cases hk : k = m - 1
    · subst hk; simp [show ¬ m ≤ m - 1 by omega, show m - 1 + 1 = m by omega]
    · by_cases hkI : m ≤ k ∧ k < j
      · simp only [hk, ↓reduceIte, show m ≤ k + 1 by omega, hkI, and_self, min_eq_right hkI.2.le,
          min_eq_right (Nat.add_one_le_of_lt hkI.2), Nat.cast_add, Nat.cast_one]; ring
      · have h0 : (if m ≤ k + 1 then ((min j (k + 1) : ℕ) : ℝ) else 0) -
            (if m ≤ k then ((min j k : ℕ) : ℝ) else 0) = 0 := by
          split_ifs with ha hb <;> first | omega | exact sub_self 0 |
            simp [min_eq_left (by omega : j ≤ k), min_eq_left (by omega : j ≤ k + 1)]
        rw [h0, zero_mul, ite_eq_right_iff.mpr fun h ↦ (hk h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hkI h).elim, add_zero]
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_range.2 (by omega : m - 1 < N), ↓reduceIte,
    show Δ (m - 1) = sigma2T a z (m - 1) - sigma2T a z m from by
      simp [Δ, show m - 1 + 1 = m by omega]]; congr 1; rw [Finset.sum_ite_mem]; split_ifs with hmj
  · rw [Finset.inter_eq_right.2 fun k hk ↦
      Finset.mem_range.2 ((Finset.mem_Ico.1 hk).2.trans_le hjN), Finset.sum_Ico_eq_sum_range]
    have h := Finset.sum_range_sub' (fun t ↦ sigma2T a z (m + t)) (j - m)
    simp only [add_zero, Nat.add_sub_cancel' hmj] at h; simpa only [Δ, Nat.add_assoc] using h
  · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.inter_empty, Finset.sum_empty]

private lemma sum_range_min_mul_rho2T_mul_vel2T (l j N : ℕ) (hjN : j ≤ N) (hlN : l ≤ N)
    {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    ∑ k ∈ Finset.range N, ((min j (k + 1) : ℕ) : ℝ) * rho2T a z (k + 1) * vel2T l a z (k + 1) =
      eta2T l j a z - (j : ℝ) * vel2T l a z l * (sigma2T a z N - sigma2T a z (N + 1)) / 2 := by
  let Δ : ℕ → ℝ := fun k ↦ sigma2T a z k - sigma2T a z (k + 1)
  have hspos : ∀ n, sigma2T a z n ≠ 0 := fun n ↦ (sigma2T_pos ha0 ha1 hz0 hz1 n).ne'
  have hvel : ∀ k : ℕ, vel2T l a z (k + 1) = ∑ m ∈ Finset.Icc 1 l,
      (if m ≤ k + 1 then sigma2T a z l / (sigma2T a z (m - 1) * sigma2T a z m) else 0) := by
    intro k; rw [vel2T_eq_sum_sigma l ha0 ha1 hz0 hz1 (k + 1), ← Finset.sum_filter]
    congr 1; ext m; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  have hterm : ∀ k : ℕ, 2 * (((min j (k + 1) : ℕ) : ℝ) * rho2T a z (k + 1) * vel2T l a z (k + 1)) =
      ∑ m ∈ Finset.Icc 1 l, sigma2T a z l / (sigma2T a z (m - 1) * sigma2T a z m) *
        ((if m ≤ k + 1 then ((min j (k + 1) : ℕ) : ℝ) else 0) * (Δ k - Δ (k + 1))) := by
    intro k; rw [show 2 * (((min j (k + 1) : ℕ) : ℝ) * rho2T a z (k + 1) * vel2T l a z (k + 1)) =
        ((min j (k + 1) : ℕ) : ℝ) * (2 * rho2T a z (k + 1)) * vel2T l a z (k + 1) from by ring,
      two_mul_rho2T_succ_eq ha0 ha1 hz0 hz1 k, hvel k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring
  rw [eta2T_eq_half_sub l j ha0 ha1 hz0 hz1]
  suffices 2 * ∑ k ∈ Finset.range N,
      ((min j (k + 1) : ℕ) : ℝ) * rho2T a z (k + 1) * vel2T l a z (k + 1) =
        (kappaBare l j - sigma2T a z j * vel2T l a z j) - (j : ℝ) * vel2T l a z l * Δ N by linarith
  rw [Finset.mul_sum]; simp_rw [hterm]; rw [Finset.sum_comm]
  have hsplit : ∀ m ∈ Finset.Icc 1 l, ∑ k ∈ Finset.range N,
      sigma2T a z l / (sigma2T a z (m - 1) * sigma2T a z m) *
        ((if m ≤ k + 1 then ((min j (k + 1) : ℕ) : ℝ) else 0) * (Δ k - Δ (k + 1))) =
      sigma2T a z l * (((min m j : ℕ) : ℝ) / sigma2T a z m -
          ((min (m - 1) j : ℕ) : ℝ) / sigma2T a z (m - 1)) -
        (if m ≤ j then sigma2T a z j * sigma2T a z l / (sigma2T a z (m - 1) * sigma2T a z m)
          else 0) -
        (j : ℝ) * Δ N * (sigma2T a z l / (sigma2T a z (m - 1) * sigma2T a z m)) := by
    intro m hm; rcases Finset.mem_Icc.1 hm with ⟨hm1, hml⟩
    rw [← Finset.mul_sum, sum_range_shifted_min_diff_2T m j N hm1 (hml.trans hlN) hjN]
    have := hspos m; have := hspos (m - 1); split_ifs with hmj
    · rw [min_eq_right hmj, min_eq_left hmj, min_eq_left (by omega : m - 1 ≤ j),
        Nat.cast_sub hm1, Nat.cast_one]; field_simp; ring
    · rw [min_eq_left (by omega : j ≤ m), min_eq_right (by omega : j ≤ m),
        min_eq_right (by omega : j ≤ m - 1)]; field_simp; ring
  rw [Finset.sum_congr rfl hsplit]; simp_rw [Finset.sum_sub_distrib]; congr 1
  · congr 1
    · rw [← Finset.mul_sum, sum_Icc_min_div_sigma2T, mul_div_cancel₀ _ (hspos l), kappaBare_def,
        min_comm l j]
    · rw [vel2T_eq_sum_sigma l ha0 ha1 hz0 hz1 j, Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun m _ ↦ by ring
      ext m; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  · rw [← Finset.mul_sum, vel2T_eq_sum_sigma l ha0 ha1 hz0 hz1 l, min_self]; ring

/-- Infinite-sum evaluation $\sum_{k=1}^\infty \min(j, k) \rho_k v^{(l)}_k = \eta^{(l)}_j(a, z)$
in the 2TGGE for $a, z \in [0, 1)$. -/
theorem hasSum_eta2T (l j : ℕ) {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun k ↦ ((min j (k + 1) : ℕ) : ℝ) * rho2T a z (k + 1) * vel2T l a z (k + 1))
      (eta2T l j a z) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by
    rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (rho2T_nonneg ha0 ha1 hz0 hz1 (k + 1)) (vel2T_nonneg l ha0 ha1 hz0 hz1 (k + 1)))]
  have hΔ : Tendsto (fun k : ℕ ↦ sigma2T a z k - sigma2T a z (k + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_sigma2T_atTop ha0 hz0 hz1).sub
      ((tendsto_sigma2T_atTop ha0 hz0 hz1).comp (tendsto_add_atTop_nat 1))
  have hlim : Tendsto (fun N : ℕ ↦ eta2T l j a z -
        (j : ℝ) * vel2T l a z l * (sigma2T a z N - sigma2T a z (N + 1)) / 2)
      atTop (𝓝 (eta2T l j a z)) := by
    simpa using (tendsto_const_nhds (x := eta2T l j a z)).sub
      (((tendsto_const_nhds (x := (j : ℝ) * vel2T l a z l)).mul hΔ).div_const 2)
  exact hlim.congr' ((eventually_ge_atTop (max j l)).mono fun N hN ↦
    (sum_range_min_mul_rho2T_mul_vel2T l j N (le_of_max_le_left hN)
      (le_of_max_le_right hN) ha0 ha1 hz0 hz1).symm)

/-- Ball current sum rule $j^{(l)}_\infty(a, z) = \sum_{k=1}^\infty k \rho_k v^{(l)}_k$ (`bj`). -/
theorem hasSum_ballCurrent2T (l : ℕ) {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z)
    (hz1 : z < 1) :
    HasSum (fun k ↦ ((k + 1 : ℕ) : ℝ) * rho2T a z (k + 1) * vel2T l a z (k + 1))
      (ballCurrent2T l a z) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by
    rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (rho2T_nonneg ha0 ha1 hz0 hz1 (k + 1)) (vel2T_nonneg l ha0 ha1 hz0 hz1 (k + 1)))]
  have h1 : Tendsto (fun N : ℕ ↦ ((l : ℝ) - sigma2T a z N * vel2T l a z l) / 2)
      atTop (𝓝 (ballCurrent2T l a z)) := by
    rw [ballCurrent2T_eq_half_sub l ha0 ha1 hz0 hz1]
    exact (tendsto_const_nhds.sub
      ((tendsto_sigma2T_atTop ha0 hz0 hz1).mul tendsto_const_nhds)).div_const 2
  have hp0 : Tendsto (fun k : ℕ ↦ a * z ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := a)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hz0 hz1)
  have hnd : Tendsto (fun k : ℕ ↦ (k : ℝ) * (sigma2T a z k - sigma2T a z (k + 1))) atTop (𝓝 0) := by
    have hnum := (tendsto_const_nhds (x := 2 * a * (1 - a) * (1 - z))).mul
      (tendsto_self_mul_const_pow_of_lt_one hz0 hz1)
    have hden := ((tendsto_const_nhds (x := 1 + a)).mul
      (tendsto_const_nhds (x := (1 : ℝ)).sub hp0)).mul
      (tendsto_const_nhds (x := (1 : ℝ)).sub (hp0.comp (tendsto_add_atTop_nat 1)))
    have hne : (1 + a) * (1 - (0 : ℝ)) * (1 - 0) ≠ 0 := by simp [show 1 + a ≠ 0 by linarith]
    exact (by simpa [Pi.div_def] using hnum.div hden hne :
        Tendsto (fun k : ℕ ↦ 2 * a * (1 - a) * (1 - z) * ((k : ℝ) * z ^ k) /
          ((1 + a) * (1 - a * z ^ k) * (1 - a * z ^ (k + 1)))) atTop (𝓝 0)).congr fun k ↦ by
      rw [sigma2T_sub_sigma2T_succ ha0 ha1 hz0 hz1 k]; ring
  have hlim : Tendsto (fun N : ℕ ↦ ((l : ℝ) - sigma2T a z N * vel2T l a z l) / 2 -
        (N : ℝ) * (sigma2T a z N - sigma2T a z (N + 1)) * (vel2T l a z l / 2))
      atTop (𝓝 (ballCurrent2T l a z)) := by
    simpa using h1.sub (hnd.mul (tendsto_const_nhds (x := vel2T l a z l / 2)))
  refine hlim.congr' ((eventually_ge_atTop l).mono fun N hlN ↦ ?_)
  dsimp only; have hfin := sum_range_min_mul_rho2T_mul_vel2T l N N le_rfl hlN ha0 ha1 hz0 hz1
  rw [Finset.sum_congr rfl
      (g := fun k ↦ ((k + 1 : ℕ) : ℝ) * rho2T a z (k + 1) * vel2T l a z (k + 1)) fun k hk ↦ by
    rw [min_eq_right (Nat.succ_le_of_lt (Finset.mem_range.1 hk))]] at hfin
  rw [hfin, eta2T_eq_half_sub l N ha0 ha1 hz0 hz1, kappaBare_def, min_eq_right hlN,
    vel2T_eq_of_le hlN a z]; ring

/-- Soliton current sum rule $j^{(l)}_1(a, z) = \sum_{k=1}^\infty \rho_k v^{(l)}_k$ (`sj`). -/
theorem hasSum_solitonCurrent2T (l : ℕ) {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z)
    (hz1 : z < 1) :
    HasSum (fun k ↦ rho2T a z (k + 1) * vel2T l a z (k + 1)) (solitonCurrent2T l a z) :=
  (eta2T_one_right l ha0 ha1 hz0 hz1 ▸ hasSum_eta2T l 1 ha0 ha1 hz0 hz1).congr_fun fun k ↦ by
    rw [min_eq_left (Nat.succ_pos k), Nat.cast_one, one_mul]

/-- Conserved energy density sum rule
$\sum_{j=1}^\infty \min(j, k) \rho_j(a, z) = \eta^{(1)}_k(a, z)$ (line 1545). -/
theorem hasSum_conservedEnergy2T (k : ℕ) {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z)
    (hz1 : z < 1) :
    HasSum (fun j ↦ ((min (j + 1) k : ℕ) : ℝ) * rho2T a z (j + 1)) (eta2T 1 k a z) :=
  (hasSum_eta2T 1 k ha0 ha1 hz0 hz1).congr_fun fun j ↦ by
    rw [min_comm, vel2T_one ha0 ha1 hz0 hz1 (Nat.succ_pos j), mul_one]

/-- TBA hole-density relation $\sum_{k=1}^\infty M_{i,k} \rho_k = 1 - \sigma_i$ in the 2TGGE. -/
theorem hasSum_mul_rho2T_eq_sigma2T (i : ℕ) {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z)
    (hz1 : z < 1) :
    HasSum (fun k ↦ kernelM i (k + 1) * rho2T a z (k + 1)) (1 - sigma2T a z i) := by
  have h := (hasSum_eta2T 1 i ha0 ha1 hz0 hz1).mul_left 2
  have hval : 2 * eta2T 1 i a z = 1 - sigma2T a z i := by
    rw [eta2T_eq_half_sub 1 i ha0 ha1 hz0 hz1]
    cases i with
    | zero => simp [sigma2T_zero ha1.ne (by linarith)]
    | succ i =>
      rw [show kappaBare 1 (i + 1) = 1 from by simp [kappaBare_def],
        vel2T_one ha0 ha1 hz0 hz1 (Nat.succ_pos i)]; ring
  exact (hval ▸ h).congr_fun fun k ↦ by
    rw [kernelM_def, vel2T_one ha0 ha1 hz0 hz1 (Nat.succ_pos k)]; ring

/-- Hole density in terms of the soliton-density sum:
$\sigma_i(a, z) = 1 - \sum_{k=1}^\infty M_{i,k} \rho_k(a, z)$. -/
theorem sigma2T_eq_one_sub_tsum (i : ℕ) {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z)
    (hz1 : z < 1) :
    sigma2T a z i = 1 - ∑' k, kernelM i (k + 1) * rho2T a z (k + 1) := by
  rw [(hasSum_mul_rho2T_eq_sigma2T i ha0 ha1 hz0 hz1).tsum_eq]; ring

/-- TBA velocity equation $\sum_{k=1}^\infty M_{i,k}(v^{(l)}_i - v^{(l)}_k)\rho_k =
v^{(l)}_i - \kappa^{(l)}_i$ in the 2TGGE. -/
theorem hasSum_velocities_tba_2T (l i : ℕ) {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z)
    (hz1 : z < 1) :
    HasSum (fun k ↦ kernelM i (k + 1) * (vel2T l a z i - vel2T l a z (k + 1)) * rho2T a z (k + 1))
      (vel2T l a z i - kappaBare l i) := by
  have hsub := ((hasSum_mul_rho2T_eq_sigma2T i ha0 ha1 hz0 hz1).mul_left (vel2T l a z i)).sub
    ((hasSum_eta2T l i ha0 ha1 hz0 hz1).mul_left 2)
  rw [eta2T_eq_half_sub l i ha0 ha1 hz0 hz1, show vel2T l a z i * (1 - sigma2T a z i) -
      2 * ((kappaBare l i - sigma2T a z i * vel2T l a z i) / 2) =
    vel2T l a z i - kappaBare l i from by ring] at hsub
  exact hsub.congr_fun fun k ↦ by rw [kernelM_def]; ring


end BoxBallSystem

end Papers.arxiv_2201_13126
