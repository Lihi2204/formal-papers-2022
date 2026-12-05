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
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2201_13126.LargeDeviations
public import Papers.arxiv_2201_13126.TwoTempDrude
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Two-Temperature GGE Joint Large Deviations and Source Discrepancy Witnesses

Formalizes Appendix C of `arXiv:2201.13126` under standard Lean axioms:
tilted parameters $(\zeta, \alpha)$, chain-rule operators, joint SCGF $F(\lambda, \mu)$, Maxwell
consistency, second cumulants, $l = \infty$ SCGF $F^{(\infty)}$, `TauCeti.fenchelConjugate`
duality, rate function $G^{(\infty)}$, $\mathscr{J}_1 \to (1/2)^-$ limit, $a = z$ reduction, and
compiled source discrepancy witnesses.

## Main declarations

In `namespace BoxBallSystem`:
- Tilts (`qlim2`) & operators (`ee3`): `zeta2T`, `alpha2T`, `alpha2T_pos`, `alpha2T_mem_Ioo`,
  `alpha2T_zero`, `alpha2T_self_zero`, `alpha2T_spec`, `hasDerivAt_zeta2T_lam`,
  `hasDerivAt_alpha2T_lam`, `hasDerivAt_alpha2T_mu`, `hasDerivAt_twoTemp_lam`,
  `hasDerivAt_twoTemp_mu`.
- Joint SCGF (`F2`, `Fj`), Maxwell, cumulants: `scgf2T`, `scgf2T_zero_left`, `scgf2T_zero_tilt`,
  `scgf2T_self_zero`, `hasDerivAt_scgf2T_lam`, `hasDerivAt_scgf2T_mu`,
  `deriv_ballCurrent2T_mu_eq_deriv_solitonCurrent2T_lam`, `mixedCumulant2_2T`,
  `solitonCumulant2_2T`, `iteratedDeriv_two_scgf2T_lam_zero`, `deriv_lam_deriv_mu_scgf2T_zero`,
  `iteratedDeriv_two_scgf2T_mu_zero`.
- $l = \infty$ (`eq:Finf_2TGGE`), duality, $G^{(\infty)}$ (`G2re`), errata: `scgfInf2T`,
  `tendsto_scgf2T_atTop`, `scgfInf2T_self_zero`, `hasDerivAt_scgfInf2T_lam`,
  `hasDerivAt_scgfInf2T_mu`, `alphaStar2T`, `zetaStar2T`, `lambdaStar2T`, `muStar2T`,
  `scgfInf2T_saddlePoint_spec`, `rateFunInf2T`, `rateFunInf2T_eq_legendre_at_star`,
  `twoTempPairing`, `fenchelConjugate_scgfInf2T_eq_rateFunInf2T`,
  `tendsto_rateFunInf2T_nhdsLT_half`, `rateFunInf2T_self`, `rateFun1T_counterexample_not_max_zero`,
  `scgfInf2T_solitonCurrent_lt_half_and_counterexample`.

## Source correspondence

From `bbs_current_fluctuations.tex` (`arXiv:2201.13126`):
- Sec. 3.2 (line 1299): extremum claim for $G^{(l)}(j)$ at $j = (F^{(l)})'(0)$.
- Appendix C (, lines 1661--1802): -- and limits.

## Formalization Notes

See `README.md#formalization-notes` for compiled source discrepancies witnessed here:
- Sec. 3.2 (line 1299): $0$ at $j = (F^{(l)})'(0)$ is the global minimum, not a maximum
  (`rateFun1T_counterexample_not_max_zero`).
- Appendix C (lines 1756--1792): $\partial_\mu F^{(\infty)} < 1/2$ and `solitonCurrent2T` $< 1/2$,
  so $\mathscr{J}_1 < 1$ overstates the domain
  (`scgfInf2T_solitonCurrent_lt_half_and_counterexample`).
-/

public section

namespace Papers.arxiv_2201_13126
namespace BoxBallSystem

open Filter Set
open scoped Topology

private lemma one_sub_mul_pow_pos {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hz0 : 0 ≤ z)
    (hz1 : z < 1) (n : ℕ) : 0 < 1 - a * z ^ n := by
  linarith [mul_le_of_le_one_right ha0 (pow_le_one₀ hz0 hz1.le : z ^ n ≤ 1)]

private lemma isOpen_tiltDomain (z : ℝ) : IsOpen {s : ℝ | z * Real.exp s < 1} :=
  isOpen_Iio.preimage (continuous_const.mul Real.continuous_exp)

/-! ### 1. Tilted Parameters $(\zeta, \alpha)$ and `qlim2` -/

/-- Tilted fugacity $\zeta(z, \lambda) = z e^\lambda$ (`qlim2`). -/
noncomputable def zeta2T (z lam : ℝ) : ℝ := z * Real.exp lam
/-- Definitional equality for `BoxBallSystem.zeta2T`. -/
lemma zeta2T_def (z lam : ℝ) : zeta2T z lam = z * Real.exp lam := by rfl
/-- Zero-tilt evaluation $\zeta(z, 0) = z$. -/
@[simp, grind =] lemma zeta2T_zero (z : ℝ) : zeta2T z 0 = z := by simp [zeta2T_def]

/-- Tilted fugacity $\alpha(a, z, \lambda, \mu) = a(\beta_1 - \mu, \beta_\infty - \lambda)$
(`qlim2`). -/
noncomputable def alpha2T (a z lam mu : ℝ) : ℝ :=
  aOfBeta (beta1OfAZ a z - mu) (betaInfOfAZ a z - lam)
/-- Definitional equality for `BoxBallSystem.alpha2T`. -/
lemma alpha2T_def (a z lam mu : ℝ) :
    alpha2T a z lam mu = aOfBeta (beta1OfAZ a z - mu) (betaInfOfAZ a z - lam) := by rfl

private lemma zeta2T_mem_Ioo {z lam : ℝ} (hz0 : 0 < z) (hze : z * Real.exp lam < 1) :
    zeta2T z lam ∈ Set.Ioo 0 1 := ⟨mul_pos hz0 (Real.exp_pos lam), hze⟩

private lemma betaInfOfAZ_sub_pos {a z lam : ℝ} (hz0 : 0 < z) (hze : z * Real.exp lam < 1) :
    0 < betaInfOfAZ a z - lam := by
  rw [betaInfOfAZ_def, show -Real.log z - lam = -Real.log (z * Real.exp lam) by
    rw [Real.log_mul hz0.ne' (Real.exp_pos lam).ne', Real.log_exp]; ring]
  exact neg_pos.2 (Real.log_neg (mul_pos hz0 (Real.exp_pos lam)) hze)

private lemma betaInfOfAZ_zeta2T (a a' : ℝ) {z : ℝ} (hz : 0 < z) (lam : ℝ) :
    betaInfOfAZ a' (zeta2T z lam) = betaInfOfAZ a z - lam := by
  simp [betaInfOfAZ_def, zeta2T_def, Real.log_mul hz.ne' (Real.exp_pos lam).ne']; ring

private lemma exp_neg_betaInfOfAZ_sub {a z lam : ℝ} (hz0 : 0 < z) :
    Real.exp (-(betaInfOfAZ a z - lam)) = zeta2T z lam := by
  rw [betaInfOfAZ_def, zeta2T_def, neg_sub, sub_eq_add_neg, neg_neg, Real.exp_add,
    Real.exp_log hz0, mul_comm]

/-- Strict positivity $\alpha(a, z, \lambda, \mu) > 0$ for all real parameters (`qlim2`). -/
theorem alpha2T_pos (a z lam mu : ℝ) : 0 < alpha2T a z lam mu := by
  rw [alpha2T_def, aOfBeta_def]
  set c := Real.exp ((beta1OfAZ a z - mu) / 2) *
    (Real.exp ((betaInfOfAZ a z - lam) / 2) - Real.exp (-(betaInfOfAZ a z - lam) / 2))
  have hlt : |c| < Real.sqrt (c ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith)
  exact sq_pos_of_pos (div_pos two_pos (by linarith [neg_le_abs c]))

/-- Unit-interval membership $\alpha(a, z, \lambda, \mu) \in (0, 1)$ for $a, z \in (0, 1)$ and
$z e^\lambda < 1$. -/
theorem alpha2T_mem_Ioo {a z lam : ℝ} (_ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1)
    (hze : z * Real.exp lam < 1) (mu : ℝ) : alpha2T a z lam mu ∈ Set.Ioo 0 1 := by
  rw [alpha2T_def]; exact aOfBeta_mem_Ioo _ (betaInfOfAZ_sub_pos hz.1 hze)

private lemma beta1OfAZ_alpha2T_zeta2T {a z lam : ℝ} (hz : z ∈ Set.Ioo 0 1)
    (hze : z * Real.exp lam < 1) (mu : ℝ) :
    beta1OfAZ (alpha2T a z lam mu) (zeta2T z lam) = beta1OfAZ a z - mu := by
  have h := beta1OfAZ_aOfBeta (beta1OfAZ a z - mu) (betaInfOfAZ_sub_pos (a := a) hz.1 hze)
  rwa [exp_neg_betaInfOfAZ_sub hz.1] at h

/-- Zero-tilt evaluation $\alpha(a, z, 0, 0) = a$ for $a, z \in (0, 1)$. -/
theorem alpha2T_zero {a z : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) :
    alpha2T a z 0 0 = a := by rw [alpha2T_def, sub_zero, sub_zero, aOfBeta_betaOfAZ ha hz]

/-- Single-temperature reduction $\alpha(z, z, \lambda, 0) = \zeta(z, \lambda)$ (`line 1724`). -/
theorem alpha2T_self_zero {z lam : ℝ} (hz : z ∈ Set.Ioo 0 1) (hze : z * Real.exp lam < 1) :
    alpha2T z z lam 0 = zeta2T z lam := by
  have hζ := zeta2T_mem_Ioo hz.1 hze
  rw [alpha2T_def, beta1OfAZ_self hz, sub_zero, ← beta1OfAZ_self hζ,
    ← betaInfOfAZ_zeta2T z (zeta2T z lam) hz.1 lam, aOfBeta_betaOfAZ hζ hζ]

/-- Implicit relation and uniqueness (`qlim2`) characterizing $\alpha(a, z, \lambda, \mu) > 0$. -/
theorem alpha2T_spec {a z lam : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1)
    (hze : z * Real.exp lam < 1) (mu : ℝ) :
    ((alpha2T a z lam mu ^ (1 / 2 : ℝ) - alpha2T a z lam mu ^ (-(1 / 2 : ℝ))) /
        (zeta2T z lam ^ (1 / 2 : ℝ) - zeta2T z lam ^ (-(1 / 2 : ℝ))) =
      Real.exp ((beta1OfAZ a z - mu) / 2)) ∧
    ((alpha2T a z lam mu ^ (1 / 2 : ℝ) - alpha2T a z lam mu ^ (-(1 / 2 : ℝ))) /
        (zeta2T z lam ^ (1 / 2 : ℝ) - zeta2T z lam ^ (-(1 / 2 : ℝ))) =
      (a ^ (1 / 2 : ℝ) - a ^ (-(1 / 2 : ℝ))) / (z ^ (1 / 2 : ℝ) - z ^ (-(1 / 2 : ℝ))) *
        Real.exp (-mu / 2)) ∧
    (∀ {α : ℝ}, 0 < α →
      (α ^ (1 / 2 : ℝ) - α ^ (-(1 / 2 : ℝ))) /
          (zeta2T z lam ^ (1 / 2 : ℝ) - zeta2T z lam ^ (-(1 / 2 : ℝ))) =
        Real.exp ((beta1OfAZ a z - mu) / 2) → α = alpha2T a z lam mu) := by
  have hα := alpha2T_mem_Ioo ha hz hze mu; have hζ := zeta2T_mem_Ioo hz.1 hze
  have h1 : (alpha2T a z lam mu ^ (1 / 2 : ℝ) - alpha2T a z lam mu ^ (-(1 / 2 : ℝ))) /
      (zeta2T z lam ^ (1 / 2 : ℝ) - zeta2T z lam ^ (-(1 / 2 : ℝ))) =
      Real.exp ((beta1OfAZ a z - mu) / 2) := by
    rw [← (exp_half_beta1OfAZ hα hζ).1, beta1OfAZ_alpha2T_zeta2T hz hze mu]
  refine ⟨h1, h1.trans ?_, fun {α} hα0 hαeq ↦ ?_⟩
  · rw [sub_div, sub_eq_add_neg, Real.exp_add, (exp_half_beta1OfAZ ha hz).1, neg_div]
  · rw [rpow_half_sub_div_eq hα0 hζ.1 hζ.2.ne] at hαeq
    have h1m := pos_of_mul_pos_left ((div_pos_iff_of_pos_right
      (mul_pos (sub_pos.2 hζ.2) (Real.sqrt_pos.2 hα0))).1 (hαeq ▸ Real.exp_pos _))
      (Real.sqrt_pos.2 hζ.1).le
    have hαm : α ∈ Set.Ioo 0 1 := ⟨hα0, sub_pos.1 h1m⟩
    have hb1 : beta1OfAZ α (zeta2T z lam) = beta1OfAZ a z - mu := by
      linarith [Real.exp_injective ((exp_half_beta1OfAZ hαm hζ).2.1.trans hαeq)]
    rw [alpha2T_def, ← hb1, ← betaInfOfAZ_zeta2T a α hz.1 lam, aOfBeta_betaOfAZ hαm hζ]

/-! ### 2. Derivative Relations `ee3` -/

/-- Derivative $\partial_\lambda \zeta(z, \lambda) = \zeta(z, \lambda)$ (`ee3`). -/
theorem hasDerivAt_zeta2T_lam (z lam : ℝ) :
    HasDerivAt (fun s ↦ zeta2T z s) (zeta2T z lam) lam := by
  simpa [zeta2T_def] using (Real.hasDerivAt_exp lam).const_mul z

/-- Derivative $\partial_\lambda \alpha = \frac{\alpha(1-\alpha)(1+\zeta)}{(1+\alpha)(1-\zeta)}$
(`ee3`). -/
theorem hasDerivAt_alpha2T_lam {a z lam : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1)
    (hze : z * Real.exp lam < 1) (mu : ℝ) :
    HasDerivAt (fun s ↦ alpha2T a z s mu)
      (alpha2T a z lam mu * (1 - alpha2T a z lam mu) * (1 + zeta2T z lam) /
        ((1 + alpha2T a z lam mu) * (1 - zeta2T z lam))) lam := by
  have hd := hasDerivAt_aOfBeta_right (alpha2T_mem_Ioo ha hz hze mu) (zeta2T_mem_Ioo hz.1 hze)
  rw [beta1OfAZ_alpha2T_zeta2T hz hze mu, betaInfOfAZ_zeta2T a _ hz.1 lam] at hd
  refine (hd.comp lam (by simpa using (hasDerivAt_id lam).const_sub (betaInfOfAZ a z))).congr_deriv
    (by ring)

/-- Derivative $\partial_\mu \alpha = \frac{\alpha(1-\alpha)}{1+\alpha}$ (`ee3`). -/
theorem hasDerivAt_alpha2T_mu {a z lam : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1)
    (hze : z * Real.exp lam < 1) (mu : ℝ) :
    HasDerivAt (fun s ↦ alpha2T a z lam s)
      (alpha2T a z lam mu * (1 - alpha2T a z lam mu) / (1 + alpha2T a z lam mu)) mu := by
  have hd := hasDerivAt_aOfBeta_left (alpha2T_mem_Ioo ha hz hze mu) (zeta2T_mem_Ioo hz.1 hze)
  rw [beta1OfAZ_alpha2T_zeta2T hz hze mu, betaInfOfAZ_zeta2T a _ hz.1 lam] at hd
  refine (hd.comp mu (by simpa using (hasDerivAt_id mu).const_sub (beta1OfAZ a z))).congr_deriv
    (by ring)

/-- Chain-rule differential operator $\partial_\lambda$ (`ee3`). -/
theorem hasDerivAt_twoTemp_lam {a z lam : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1)
    (hze : z * Real.exp lam < 1) (mu : ℝ) {f : ℝ → ℝ → ℝ} {fa fz : ℝ}
    (hf : HasFDerivAt (Function.uncurry f)
      (fa • ContinuousLinearMap.fst ℝ ℝ ℝ + fz • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (alpha2T a z lam mu, zeta2T z lam)) :
    HasDerivAt (fun s ↦ f (alpha2T a z s mu) (zeta2T z s))
      (alpha2T a z lam mu * (1 - alpha2T a z lam mu) * (1 + zeta2T z lam) /
          ((1 + alpha2T a z lam mu) * (1 - zeta2T z lam)) * fa +
        zeta2T z lam * fz) lam := by
  refine (hf.comp lam ((hasDerivAt_alpha2T_lam ha hz hze mu).prodMk
    (hasDerivAt_zeta2T_lam z lam))).hasDerivAt.congr_deriv ?_; simp [smul_eq_mul]; ring

/-- Chain-rule differential operator $\partial_\mu$ (`ee3`). -/
theorem hasDerivAt_twoTemp_mu {a z lam : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1)
    (hze : z * Real.exp lam < 1) (mu : ℝ) {f : ℝ → ℝ → ℝ} {fa fz : ℝ}
    (hf : HasFDerivAt (Function.uncurry f)
      (fa • ContinuousLinearMap.fst ℝ ℝ ℝ + fz • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (alpha2T a z lam mu, zeta2T z lam)) :
    HasDerivAt (fun s ↦ f (alpha2T a z lam s) (zeta2T z lam))
      (alpha2T a z lam mu * (1 - alpha2T a z lam mu) / (1 + alpha2T a z lam mu) * fa) mu := by
  refine (hf.comp mu ((hasDerivAt_alpha2T_mu ha hz hze mu).prodMk
    (hasDerivAt_const mu (zeta2T z lam)))).hasDerivAt.congr_deriv ?_; simp [smul_eq_mul]; ring

/-! ### 3. Joint SCGF $F(\lambda, \mu)$, Flow Equations, and Maxwell Consistency -/

/-- Joint 2TGGE SCGF $F(\lambda, \mu)$ (`F2`). -/
noncomputable def scgf2T (l : ℕ) (a z lam mu : ℝ) : ℝ :=
  Real.log ((1 - alpha2T a z lam mu * zeta2T z lam ^ l) / (1 - alpha2T a z lam mu)) -
    Real.log ((1 - a * z ^ l) / (1 - a))
/-- Definitional equality for `BoxBallSystem.scgf2T`. -/
lemma scgf2T_def (l : ℕ) (a z lam mu : ℝ) : scgf2T l a z lam mu =
    Real.log ((1 - alpha2T a z lam mu * zeta2T z lam ^ l) / (1 - alpha2T a z lam mu)) -
      Real.log ((1 - a * z ^ l) / (1 - a)) := by rfl

/-- Vanishing $F(\lambda, \mu) = 0$ at zero capacity $l = 0$. -/
@[simp, grind =] theorem scgf2T_zero_left (a z lam mu : ℝ) : scgf2T 0 a z lam mu = 0 := by
  simp [scgf2T_def]

/-- Vanishing $F(0, 0) = 0$ at zero tilt for $a, z \in (0, 1)$. -/
theorem scgf2T_zero_tilt {a z : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) (l : ℕ) :
    scgf2T l a z 0 0 = 0 := by rw [scgf2T_def, alpha2T_zero ha hz, zeta2T_zero, sub_self]

/-- Single-temperature reduction $F(\lambda, 0)|_{a = z} = F^{(l)}(\lambda)$ (`line 1727`). -/
theorem scgf2T_self_zero (l : ℕ) {z lam : ℝ} (hz : z ∈ Set.Ioo 0 1) (hze : z * Real.exp lam < 1) :
    scgf2T l z z lam 0 = scgf1T l z lam := by
  rw [scgf2T_def, alpha2T_self_zero hz hze, zeta2T_def, scgf1T_eq_log_sub l hz.2.ne hze.ne,
    ← pow_succ' (z * Real.exp lam) l, ← pow_succ' z l]

private lemma scgf2T_succ_eq (m : ℕ) {a z lam mu : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hz : z ∈ Set.Ioo 0 1) (hze : z * Real.exp lam < 1) :
    scgf2T (m + 1) a z lam mu = Real.log (1 - alpha2T a z lam mu * zeta2T z lam ^ (m + 1)) -
      Real.log (1 - alpha2T a z lam mu) - Real.log ((1 - a * z ^ (m + 1)) / (1 - a)) := by
  have hα := alpha2T_mem_Ioo ha hz hze mu; have hζ := zeta2T_mem_Ioo hz.1 hze
  rw [scgf2T_def, Real.log_div (one_sub_mul_pow_pos hα.1.le hα.2 hζ.1.le hζ.2 (m + 1)).ne'
    (sub_pos.2 hα.2).ne']

private lemma hasDerivAt_zeta2T_pow {z lam : ℝ} (m : ℕ) :
    HasDerivAt (fun s ↦ zeta2T z s ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * zeta2T z lam ^ (m + 1)) lam :=
  ((hasDerivAt_zeta2T_lam z lam).fun_pow (m + 1)).congr_deriv (by
    rw [mul_assoc, ← pow_succ]; rfl)

/-- Flow equation $\partial_\lambda F(\lambda, \mu) = j^{(l)}_\infty(\alpha, \zeta)$ (`Fj`,
`bj2`). -/
theorem hasDerivAt_scgf2T_lam (l : ℕ) {a z lam : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hz : z ∈ Set.Ioo 0 1) (hze : z * Real.exp lam < 1) (mu : ℝ) :
    HasDerivAt (fun s ↦ scgf2T l a z s mu)
      (ballCurrent2T l (alpha2T a z lam mu) (zeta2T z lam)) lam := by
  cases l with
  | zero => simpa using hasDerivAt_const lam (0 : ℝ)
  | succ m =>
    have hα := alpha2T_mem_Ioo ha hz hze mu; have hζ := zeta2T_mem_Ioo hz.1 hze
    have hda := hasDerivAt_alpha2T_lam ha hz hze mu
    have hden1 := (one_sub_mul_pow_pos hα.1.le hα.2 hζ.1.le hζ.2 (m + 1)).ne'
    have hden2 := (sub_pos.2 hα.2).ne'; have h1a := (add_pos one_pos hα.1).ne'
    have h1z := (sub_pos.2 hζ.2).ne'
    have hd1 := ((hasDerivAt_const lam (1 : ℝ)).fun_sub
      (hda.fun_mul (hasDerivAt_zeta2T_pow m))).log hden1
    have hd2 := ((hasDerivAt_const lam (1 : ℝ)).fun_sub hda).log hden2
    refine (((hd1.fun_sub hd2).sub_const _).congr_of_eventuallyEq
      (Eventually.mono ((isOpen_tiltDomain z).mem_nhds hze) fun s hs ↦
        scgf2T_succ_eq (mu := mu) m ha hz hs)).congr_deriv ?_
    rw [ballCurrent2T_def]; push_cast; field_simp; ring

/-- Flow equation $\partial_\mu F(\lambda, \mu) = j^{(l)}_1(\alpha, \zeta)$ (`Fj`, `sj2`). -/
theorem hasDerivAt_scgf2T_mu (l : ℕ) {a z lam : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hz : z ∈ Set.Ioo 0 1) (hze : z * Real.exp lam < 1) (mu : ℝ) :
    HasDerivAt (fun s ↦ scgf2T l a z lam s)
      (solitonCurrent2T l (alpha2T a z lam mu) (zeta2T z lam)) mu := by
  cases l with
  | zero => simpa using hasDerivAt_const mu (0 : ℝ)
  | succ m =>
    have hα := alpha2T_mem_Ioo ha hz hze mu; have hζ := zeta2T_mem_Ioo hz.1 hze
    have hda := hasDerivAt_alpha2T_mu ha hz hze mu
    have hden1 := (one_sub_mul_pow_pos hα.1.le hα.2 hζ.1.le hζ.2 (m + 1)).ne'
    have hden2 := (sub_pos.2 hα.2).ne'; have h1a := (add_pos one_pos hα.1).ne'
    have hd1 := ((hasDerivAt_const mu (1 : ℝ)).fun_sub
      (hda.mul_const (zeta2T z lam ^ (m + 1)))).log hden1
    have hd2 := ((hasDerivAt_const mu (1 : ℝ)).fun_sub hda).log hden2
    refine (((hd1.fun_sub hd2).sub_const _).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ scgf2T_succ_eq m ha hz hze)).congr_deriv ?_
    rw [solitonCurrent2T_def]; field_simp; ring

/-- Cross second cumulant $\partial_\lambda \partial_\mu F(0, 0)$ (line 1736). -/
noncomputable def mixedCumulant2_2T (l : ℕ) (a z : ℝ) : ℝ :=
  a * (1 - a) * ((1 + z) * (1 - z ^ l) * (1 + a ^ 2 * z ^ l) -
    (1 + a) ^ 2 * (1 - z) * (l : ℝ) * z ^ l) / ((1 + a) ^ 3 * (1 - z) * (1 - a * z ^ l) ^ 2)
/-- Definitional equality for `BoxBallSystem.mixedCumulant2_2T`. -/
lemma mixedCumulant2_2T_def (l : ℕ) (a z : ℝ) : mixedCumulant2_2T l a z =
    a * (1 - a) * ((1 + z) * (1 - z ^ l) * (1 + a ^ 2 * z ^ l) -
      (1 + a) ^ 2 * (1 - z) * (l : ℝ) * z ^ l) / ((1 + a) ^ 3 * (1 - z) * (1 - a * z ^ l) ^ 2) :=
  by rfl
/-- Vanishing of `BoxBallSystem.mixedCumulant2_2T` at $l = 0$. -/
@[simp, grind =] lemma mixedCumulant2_2T_zero (a z : ℝ) : mixedCumulant2_2T 0 a z = 0 := by
  simp [mixedCumulant2_2T_def]

/-- Soliton-number second cumulant $\partial_\mu^2 F(0, 0)$ (line 1742). -/
noncomputable def solitonCumulant2_2T (l : ℕ) (a z : ℝ) : ℝ :=
  a * (1 - a) * (1 - z ^ l) * (1 + a ^ 2 * z ^ l) / ((1 + a) ^ 3 * (1 - a * z ^ l) ^ 2)
/-- Definitional equality for `BoxBallSystem.solitonCumulant2_2T`. -/
lemma solitonCumulant2_2T_def (l : ℕ) (a z : ℝ) : solitonCumulant2_2T l a z =
    a * (1 - a) * (1 - z ^ l) * (1 + a ^ 2 * z ^ l) / ((1 + a) ^ 3 * (1 - a * z ^ l) ^ 2) := by
  rfl
/-- Vanishing of `BoxBallSystem.solitonCumulant2_2T` at $l = 0$. -/
@[simp, grind =] lemma solitonCumulant2_2T_zero (a z : ℝ) : solitonCumulant2_2T 0 a z = 0 := by
  simp [solitonCumulant2_2T_def]

private lemma hasDerivAt_ballCurrent2T_mu (l : ℕ) {a z lam : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hz : z ∈ Set.Ioo 0 1) (hze : z * Real.exp lam < 1) (mu : ℝ) :
    HasDerivAt (fun s ↦ ballCurrent2T l (alpha2T a z lam s) (zeta2T z lam))
      (mixedCumulant2_2T l (alpha2T a z lam mu) (zeta2T z lam)) mu := by
  cases l with
  | zero => simpa using hasDerivAt_const mu (0 : ℝ)
  | succ m =>
    have hα := alpha2T_mem_Ioo ha hz hze mu; have hζ := zeta2T_mem_Ioo hz.1 hze
    have hda := hasDerivAt_alpha2T_mu ha hz hze mu; have h1a := (add_pos one_pos hα.1).ne'
    have h1z := (sub_pos.2 hζ.2).ne'
    have h1az := (one_sub_mul_pow_pos hα.1.le hα.2 hζ.1.le hζ.2 (m + 1)).ne'
    have hden := (hasDerivAt_const mu (1 : ℝ)).fun_sub (hda.mul_const (zeta2T z lam ^ (m + 1)))
    have h1 := (hda.mul_const ((1 + zeta2T z lam) * (1 - zeta2T z lam ^ (m + 1)))).fun_div
      ((((hasDerivAt_const mu (1 : ℝ)).fun_add hda).mul_const (1 - zeta2T z lam)).fun_mul hden)
      (mul_ne_zero (mul_ne_zero h1a h1z) h1az)
    have h2 := (hda.mul_const (((m + 1 : ℕ) : ℝ) * zeta2T z lam ^ (m + 1))).fun_div hden h1az
    refine ((h1.fun_sub h2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      rw [ballCurrent2T_def]; ring)).congr_deriv ?_
    rw [mixedCumulant2_2T_def]; push_cast; field_simp; ring

private lemma hasDerivAt_solitonCurrent2T_lam (l : ℕ) {a z lam : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hz : z ∈ Set.Ioo 0 1) (hze : z * Real.exp lam < 1) (mu : ℝ) :
    HasDerivAt (fun s ↦ solitonCurrent2T l (alpha2T a z s mu) (zeta2T z s))
      (mixedCumulant2_2T l (alpha2T a z lam mu) (zeta2T z lam)) lam := by
  cases l with
  | zero => simpa using hasDerivAt_const lam (0 : ℝ)
  | succ m =>
    have hα := alpha2T_mem_Ioo ha hz hze mu; have hζ := zeta2T_mem_Ioo hz.1 hze
    have hda := hasDerivAt_alpha2T_lam ha hz hze mu
    have hdzl := hasDerivAt_zeta2T_pow (z := z) (lam := lam) m
    have h1a := (add_pos one_pos hα.1).ne'; have h1z := (sub_pos.2 hζ.2).ne'
    have h1az := (one_sub_mul_pow_pos hα.1.le hα.2 hζ.1.le hζ.2 (m + 1)).ne'
    have hd := (hda.fun_mul ((hasDerivAt_const lam (1 : ℝ)).fun_sub hdzl)).fun_div
      (((hasDerivAt_const lam (1 : ℝ)).fun_add hda).fun_mul
        ((hasDerivAt_const lam (1 : ℝ)).fun_sub (hda.fun_mul hdzl))) (mul_ne_zero h1a h1az)
    refine (hd.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ solitonCurrent2T_def (m + 1) _ _)).congr_deriv ?_
    rw [mixedCumulant2_2T_def]; push_cast; field_simp; ring

private lemma hasDerivAt_solitonCurrent2T_mu (l : ℕ) {a z lam : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hz : z ∈ Set.Ioo 0 1) (hze : z * Real.exp lam < 1) (mu : ℝ) :
    HasDerivAt (fun s ↦ solitonCurrent2T l (alpha2T a z lam s) (zeta2T z lam))
      (solitonCumulant2_2T l (alpha2T a z lam mu) (zeta2T z lam)) mu := by
  cases l with
  | zero => simpa using hasDerivAt_const mu (0 : ℝ)
  | succ m =>
    have hα := alpha2T_mem_Ioo ha hz hze mu; have hζ := zeta2T_mem_Ioo hz.1 hze
    have hda := hasDerivAt_alpha2T_mu ha hz hze mu; have h1a := (add_pos one_pos hα.1).ne'
    have h1az := (one_sub_mul_pow_pos hα.1.le hα.2 hζ.1.le hζ.2 (m + 1)).ne'
    have hd := (hda.mul_const (1 - zeta2T z lam ^ (m + 1))).fun_div
      (((hasDerivAt_const mu (1 : ℝ)).fun_add hda).fun_mul
        ((hasDerivAt_const mu (1 : ℝ)).fun_sub (hda.mul_const (zeta2T z lam ^ (m + 1)))))
      (mul_ne_zero h1a h1az)
    refine (hd.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ solitonCurrent2T_def (m + 1) _ _)).congr_deriv ?_
    rw [solitonCumulant2_2T_def]; field_simp; ring

/-- Maxwell consistency $\partial_\mu j^{(l)}_\infty = \partial_\lambda j^{(l)}_1$ (line 1712). -/
theorem deriv_ballCurrent2T_mu_eq_deriv_solitonCurrent2T_lam (l : ℕ) {a z lam : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) (hze : z * Real.exp lam < 1) (mu : ℝ) :
    deriv (fun s ↦ ballCurrent2T l (alpha2T a z lam s) (zeta2T z lam)) mu =
      deriv (fun s ↦ solitonCurrent2T l (alpha2T a z s mu) (zeta2T z s)) lam :=
  (hasDerivAt_ballCurrent2T_mu l ha hz hze mu).deriv.trans
    (hasDerivAt_solitonCurrent2T_lam l ha hz hze mu).deriv.symm

/-! ### 4. Second-Order Scaled Cumulants -/

/-- Second cumulant $\left.\partial_\lambda^2 F\right|_0 = c^{(l)}_2(a, z)$ (line 1729). -/
theorem iteratedDeriv_two_scgf2T_lam_zero (l : ℕ) {a z : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hz : z ∈ Set.Ioo 0 1) : iteratedDeriv 2 (fun s ↦ scgf2T l a z s 0) 0 = cumulant2_2T l a z := by
  have hev : deriv (fun s ↦ scgf2T l a z s 0) =ᶠ[𝓝 0]
      fun s ↦ ballCurrent2T l (alpha2T a z s 0) (zeta2T z s) :=
    Eventually.mono ((isOpen_tiltDomain z).mem_nhds (by simpa using hz.2)) fun s hs ↦
      (hasDerivAt_scgf2T_lam l ha hz hs 0).deriv
  have hd_beta := (sub_zero (betaInfOfAZ a z)).symm ▸ hasDerivAt_ballCurrent2T_betaInf l ha hz
  have hs : HasDerivAt (fun s : ℝ ↦ betaInfOfAZ a z - s) (-1) 0 := by
    simpa using (hasDerivAt_id 0).const_sub (betaInfOfAZ a z)
  have hd_ball : HasDerivAt (fun s ↦ ballCurrent2T l (alpha2T a z s 0) (zeta2T z s))
      (cumulant2_2T l a z) 0 := by
    refine ((hd_beta.comp (0 : ℝ) hs).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ?_)
    dsimp only [Function.comp_apply]; rw [alpha2T_def, sub_zero, exp_neg_betaInfOfAZ_sub hz.1]
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd_ball.deriv]

/-- Mixed second cumulant $\left.\partial_\lambda\partial_\mu F\right|_0 =
\left.\partial_\mu\partial_\lambda F\right|_0$ (line 1734). -/
theorem deriv_lam_deriv_mu_scgf2T_zero (l : ℕ) {a z : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hz : z ∈ Set.Ioo 0 1) :
    deriv (fun lam ↦ deriv (fun mu ↦ scgf2T l a z lam mu) 0) 0 = mixedCumulant2_2T l a z ∧
      deriv (fun mu ↦ deriv (fun lam ↦ scgf2T l a z lam mu) 0) 0 = mixedCumulant2_2T l a z := by
  have hz0 : z * Real.exp 0 < 1 := by simpa using hz.2
  have hev1 : (fun lam ↦ deriv (fun mu ↦ scgf2T l a z lam mu) 0) =ᶠ[𝓝 0]
      fun lam ↦ solitonCurrent2T l (alpha2T a z lam 0) (zeta2T z lam) :=
    Eventually.mono ((isOpen_tiltDomain z).mem_nhds hz0) fun lam hlam ↦
      (hasDerivAt_scgf2T_mu l ha hz hlam 0).deriv
  have heq2 : (fun mu ↦ deriv (fun lam ↦ scgf2T l a z lam mu) 0) =
      fun mu ↦ ballCurrent2T l (alpha2T a z 0 mu) (zeta2T z 0) :=
    funext fun mu ↦ (hasDerivAt_scgf2T_lam l ha hz hz0 mu).deriv
  have h1 := hev1.deriv_eq.trans (hasDerivAt_solitonCurrent2T_lam l ha hz hz0 0).deriv
  have h2 := (congrArg (fun f ↦ deriv f 0) heq2).trans
    (hasDerivAt_ballCurrent2T_mu l ha hz hz0 0).deriv
  rw [alpha2T_zero ha hz, zeta2T_zero] at h1 h2; exact ⟨h1, h2⟩

/-- Soliton-number second cumulant $\left.\partial_\mu^2 F\right|_0$ (line 1741). -/
theorem iteratedDeriv_two_scgf2T_mu_zero (l : ℕ) {a z : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hz : z ∈ Set.Ioo 0 1) :
    iteratedDeriv 2 (fun s ↦ scgf2T l a z 0 s) 0 = solitonCumulant2_2T l a z := by
  have hz0 : z * Real.exp 0 < 1 := by simpa using hz.2
  have heq : deriv (fun s ↦ scgf2T l a z 0 s) =
      fun s ↦ solitonCurrent2T l (alpha2T a z 0 s) (zeta2T z 0) :=
    funext fun s ↦ (hasDerivAt_scgf2T_mu (lam := 0) l ha hz hz0 s).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, heq]
  simpa only [alpha2T_zero ha hz, zeta2T_zero] using
    (hasDerivAt_solitonCurrent2T_mu (lam := 0) l ha hz hz0 0).deriv

/-! ### 5. Infinite-Capacity Limit $l = \infty$, Legendre Duality, and $G^{(\infty)}$ -/

/-- Infinite-capacity 2TGGE SCGF $F^{(\infty)}(\lambda, \mu)$ (`eq:Finf_2TGGE`). -/
noncomputable def scgfInf2T (a z lam mu : ℝ) : ℝ :=
  Real.log ((1 - a) / (1 - alpha2T a z lam mu))
/-- Definitional equality for `BoxBallSystem.scgfInf2T`. -/
lemma scgfInf2T_def (a z lam mu : ℝ) :
    scgfInf2T a z lam mu = Real.log ((1 - a) / (1 - alpha2T a z lam mu)) := by rfl

/-- Infinite-capacity limit $\lim_{l \to \infty} F(\lambda, \mu) = F^{(\infty)}(\lambda, \mu)$. -/
theorem tendsto_scgf2T_atTop {a z lam : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1)
    (hze : z * Real.exp lam < 1) (mu : ℝ) :
    Tendsto (fun l : ℕ ↦ scgf2T l a z lam mu) atTop (𝓝 (scgfInf2T a z lam mu)) := by
  have hα := alpha2T_mem_Ioo ha hz hze mu; have hζ := zeta2T_mem_Ioo hz.1 hze
  have hlim1 := (Real.continuousAt_log (one_div_pos.2 (sub_pos.2 hα.2)).ne').tendsto.comp
    (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds
      (x := alpha2T a z lam mu)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hζ.1.le
      hζ.2))).div_const (1 - alpha2T a z lam mu))
  have hlim2 := (Real.continuousAt_log (one_div_pos.2 (sub_pos.2 ha.2)).ne').tendsto.comp
    (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds
      (x := a)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hz.1.le hz.2))).div_const (1 - a))
  have hsub : Real.log (1 / (1 - alpha2T a z lam mu)) - Real.log (1 / (1 - a)) =
      scgfInf2T a z lam mu := by
    rw [scgfInf2T_def, one_div, one_div, Real.log_inv, Real.log_inv,
      Real.log_div (sub_pos.2 ha.2).ne' (sub_pos.2 hα.2).ne']; ring
  exact (hsub ▸ hlim1.sub hlim2).congr fun l ↦ (scgf2T_def l a z lam mu).symm

/-- Single-temperature reduction $F^{(\infty)}(\lambda, 0)|_{a = z} = F^{(\infty)}(\lambda)$. -/
theorem scgfInf2T_self_zero {z lam : ℝ} (hz : z ∈ Set.Ioo 0 1) (hze : z * Real.exp lam < 1) :
    scgfInf2T z z lam 0 = scgfInf1T z lam := by
  rw [scgfInf2T_def, alpha2T_self_zero hz hze, zeta2T_def, scgfInf1T_def]

/-- Gradient component $\partial_\lambda F^{(\infty)}$ (`lines 1756--1759`). -/
theorem hasDerivAt_scgfInf2T_lam {a z lam : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1)
    (hze : z * Real.exp lam < 1) (mu : ℝ) :
    HasDerivAt (fun s ↦ scgfInf2T a z s mu)
      (alpha2T a z lam mu * (1 + zeta2T z lam) /
        ((1 + alpha2T a z lam mu) * (1 - zeta2T z lam))) lam := by
  have hα := alpha2T_mem_Ioo ha hz hze mu; have hζ := zeta2T_mem_Ioo hz.1 hze
  have hd := (hasDerivAt_const lam (Real.log (1 - a))).fun_sub
    (((hasDerivAt_const lam (1 : ℝ)).fun_sub (hasDerivAt_alpha2T_lam ha hz hze mu)).log
      (sub_pos.2 hα.2).ne')
  refine (hd.congr_of_eventuallyEq (Eventually.mono ((isOpen_tiltDomain z).mem_nhds hze)
    fun s hs ↦ by dsimp only; rw [scgfInf2T_def, Real.log_div (sub_pos.2 ha.2).ne'
      (sub_pos.2 (alpha2T_mem_Ioo ha hz hs mu).2).ne'])).congr_deriv ?_
  have := (sub_pos.2 hα.2).ne'; have := (add_pos one_pos hα.1).ne'
  have := (sub_pos.2 hζ.2).ne'; field_simp; ring

/-- Gradient component $\partial_\mu F^{(\infty)} = \frac{\alpha}{1 + \alpha}$ (`lines
1756--1759`). -/
theorem hasDerivAt_scgfInf2T_mu {a z lam : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1)
    (hze : z * Real.exp lam < 1) (mu : ℝ) :
    HasDerivAt (fun s ↦ scgfInf2T a z lam s)
      (alpha2T a z lam mu / (1 + alpha2T a z lam mu)) mu := by
  have hα := alpha2T_mem_Ioo ha hz hze mu
  have hd := (hasDerivAt_const mu (Real.log (1 - a))).fun_sub
    (((hasDerivAt_const mu (1 : ℝ)).fun_sub (hasDerivAt_alpha2T_mu ha hz hze mu)).log
      (sub_pos.2 hα.2).ne')
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    dsimp only; rw [scgfInf2T_def, Real.log_div (sub_pos.2 ha.2).ne'
      (sub_pos.2 (alpha2T_mem_Ioo ha hz hze s).2).ne'])).congr_deriv ?_
  have := (sub_pos.2 hα.2).ne'; have := (add_pos one_pos hα.1).ne'; field_simp; ring

/-- Saddle-point fugacity $\alpha_\ast(\mathscr{J}_1) = \mathscr{J}_1 / (1 - \mathscr{J}_1)$. -/
noncomputable def alphaStar2T (J1 : ℝ) : ℝ := J1 / (1 - J1)
/-- Definitional equality for `BoxBallSystem.alphaStar2T`. -/
lemma alphaStar2T_def (J1 : ℝ) : alphaStar2T J1 = J1 / (1 - J1) := by rfl

/-- Saddle-point fugacity $\zeta_\ast(\mathscr{J}_\infty, \mathscr{J}_1)$. -/
noncomputable def zetaStar2T (Jinf J1 : ℝ) : ℝ := (Jinf - J1) / (Jinf + J1)
/-- Definitional equality for `BoxBallSystem.zetaStar2T`. -/
lemma zetaStar2T_def (Jinf J1 : ℝ) : zetaStar2T Jinf J1 = (Jinf - J1) / (Jinf + J1) := by rfl

/-- Saddle-point tilt $\lambda_\ast(z, \mathscr{J}_\infty, \mathscr{J}_1)$ (`lines 1762--1763`). -/
noncomputable def lambdaStar2T (z Jinf J1 : ℝ) : ℝ := Real.log ((Jinf - J1) / (z * (Jinf + J1)))
/-- Definitional equality for `BoxBallSystem.lambdaStar2T`. -/
lemma lambdaStar2T_def (z Jinf J1 : ℝ) :
    lambdaStar2T z Jinf J1 = Real.log ((Jinf - J1) / (z * (Jinf + J1))) := by rfl

/-- Saddle-point tilt $\mu_\ast(a, z, \mathscr{J}_\infty, \mathscr{J}_1)$ (`lines 1765--1766`). -/
noncomputable def muStar2T (a z Jinf J1 : ℝ) : ℝ :=
  Real.log (4 * (1 - J1) * J1 ^ 3 * (a + a⁻¹ - 2) /
    ((Jinf ^ 2 - J1 ^ 2) * (1 - 2 * J1) ^ 2 * (z + z⁻¹ - 2)))
/-- Definitional equality for `BoxBallSystem.muStar2T`. -/
lemma muStar2T_def (a z Jinf J1 : ℝ) : muStar2T a z Jinf J1 = Real.log (4 * (1 - J1) * J1 ^ 3 *
    (a + a⁻¹ - 2) / ((Jinf ^ 2 - J1 ^ 2) * (1 - 2 * J1) ^ 2 * (z + z⁻¹ - 2))) := by rfl

private lemma add_inv_sub_two_eq {x : ℝ} (hx : x ≠ 0) : x + x⁻¹ - 2 = (1 - x) ^ 2 / x := by
  field_simp; ring

private lemma add_inv_sub_two_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : 0 < x + x⁻¹ - 2 := by
  rw [add_inv_sub_two_eq hx.1.ne']; exact div_pos (sq_pos_of_ne_zero (sub_pos.2 hx.2).ne') hx.1

private lemma alphaStar2T_mem_Ioo {J1 : ℝ} (h0 : 0 < J1) (h1 : J1 < 1 / 2) :
    alphaStar2T J1 ∈ Set.Ioo 0 1 := by
  rw [alphaStar2T_def]; exact ⟨div_pos h0 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

private lemma zetaStar2T_mem_Ioo {Jinf J1 : ℝ} (h0 : 0 < J1) (hlt : J1 < Jinf) :
    zetaStar2T Jinf J1 ∈ Set.Ioo 0 1 := by
  rw [zetaStar2T_def]
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

private lemma zeta2T_lambdaStar2T {z Jinf J1 : ℝ} (hz : z ∈ Set.Ioo 0 1) (h0 : 0 < J1)
    (hlt : J1 < Jinf) :
    zeta2T z (lambdaStar2T z Jinf J1) = zetaStar2T Jinf J1 ∧
      z * Real.exp (lambdaStar2T z Jinf J1) < 1 := by
  have hzeq : zeta2T z (lambdaStar2T z Jinf J1) = zetaStar2T Jinf J1 := by
    rw [zeta2T_def, lambdaStar2T_def, Real.exp_log (div_pos (by linarith)
      (mul_pos hz.1 (by linarith))), zetaStar2T_def]
    field_simp [hz.1.ne', (show Jinf + J1 ≠ 0 by linarith)]
  exact ⟨hzeq, (zeta2T_def z _ ▸ hzeq) ▸ (zetaStar2T_mem_Ioo h0 hlt).2⟩

private lemma alpha2T_saddleStar {a z Jinf J1 : ℝ} (ha : a ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1)
    (h0 : 0 < J1) (h1 : J1 < 1 / 2) (hlt : J1 < Jinf) :
    alpha2T a z (lambdaStar2T z Jinf J1) (muStar2T a z Jinf J1) = alphaStar2T J1 := by
  set lamS := lambdaStar2T z Jinf J1; set muS := muStar2T a z Jinf J1
  set αS := alphaStar2T J1; set ζS := zetaStar2T Jinf J1
  obtain ⟨hzeq, hze⟩ := zeta2T_lambdaStar2T hz h0 hlt
  have hαS := alphaStar2T_mem_Ioo h0 h1; have hζS := zetaStar2T_mem_Ioo h0 hlt
  have ha_inv := add_inv_sub_two_pos ha; have hz_inv := add_inv_sub_two_pos hz
  have hJ2 : 0 < Jinf ^ 2 - J1 ^ 2 := by nlinarith
  have h11 : 0 < 1 - J1 := by linarith
  have h12 : 0 < 1 - 2 * J1 := by linarith
  have hmu_arg : 0 < 4 * (1 - J1) * J1 ^ 3 * (a + a⁻¹ - 2) /
      ((Jinf ^ 2 - J1 ^ 2) * (1 - 2 * J1) ^ 2 * (z + z⁻¹ - 2)) := by positivity
  have hlhs_pos : 0 < (αS ^ (1 / 2 : ℝ) - αS ^ (-(1 / 2 : ℝ))) /
      (zeta2T z lamS ^ (1 / 2 : ℝ) - zeta2T z lamS ^ (-(1 / 2 : ℝ))) := by
    rw [hzeq, rpow_half_sub_div_eq hαS.1 hζS.1 hζS.2.ne]
    exact div_pos (mul_pos (sub_pos.2 hαS.2) (Real.sqrt_pos.2 hζS.1))
      (mul_pos (sub_pos.2 hζS.2) (Real.sqrt_pos.2 hαS.1))
  have hsq : ((αS ^ (1 / 2 : ℝ) - αS ^ (-(1 / 2 : ℝ))) /
        (zeta2T z lamS ^ (1 / 2 : ℝ) - zeta2T z lamS ^ (-(1 / 2 : ℝ)))) ^ 2 =
      (Real.exp ((beta1OfAZ a z - muS) / 2)) ^ 2 := by
    rw [hzeq, rpow_half_sub_div_eq hαS.1 hζS.1 hζS.2.ne, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt hαS.1.le, Real.sq_sqrt hζS.1.le,
      show (beta1OfAZ a z - muS) / 2 = beta1OfAZ a z / 2 + -(muS / 2) by ring,
      Real.exp_add, mul_pow, (exp_half_beta1OfAZ ha hz).2.1, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt ha.1.le, Real.sq_sqrt hz.1.le, ← Real.exp_nat_mul,
      show (2 : ℕ) * -(muS / 2) = -muS by push_cast; ring, Real.exp_neg]
    dsimp only [αS, ζS, muS]
    rw [muStar2T_def, Real.exp_log hmu_arg, alphaStar2T_def, zetaStar2T_def,
      add_inv_sub_two_eq ha.1.ne', add_inv_sub_two_eq hz.1.ne']
    field_simp [h0.ne', ha.1.ne', hz.1.ne', h11.ne', h12.ne', (show Jinf + J1 ≠ 0 by linarith),
      (show Jinf - J1 ≠ 0 by linarith), (sub_pos.2 ha.2).ne', (sub_pos.2 hz.2).ne']; ring
  exact ((alpha2T_spec ha hz hze _).2.2 hαS.1
    ((sq_eq_sq₀ hlhs_pos.le (Real.exp_pos _).le).1 hsq)).symm

/-- Saddle-point characterization and uniqueness for $(\lambda_\ast, \mu_\ast)$ on
$0 < \mathscr{J}_1 < \min(1/2, \mathscr{J}_\infty)$ (`lines 1756--1770`). -/
theorem scgfInf2T_saddlePoint_spec {a z Jinf J1 : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hz : z ∈ Set.Ioo 0 1) (h0 : 0 < J1) (h1 : J1 < 1 / 2) (hlt : J1 < Jinf) :
    zeta2T z (lambdaStar2T z Jinf J1) = zetaStar2T Jinf J1 ∧
      z * Real.exp (lambdaStar2T z Jinf J1) < 1 ∧
      alpha2T a z (lambdaStar2T z Jinf J1) (muStar2T a z Jinf J1) = alphaStar2T J1 ∧
      deriv (fun s ↦ scgfInf2T a z s (muStar2T a z Jinf J1)) (lambdaStar2T z Jinf J1) = Jinf ∧
      deriv (fun s ↦ scgfInf2T a z (lambdaStar2T z Jinf J1) s) (muStar2T a z Jinf J1) = J1 ∧
      ∀ {lam mu : ℝ}, z * Real.exp lam < 1 →
        deriv (fun s ↦ scgfInf2T a z s mu) lam = Jinf →
        deriv (fun s ↦ scgfInf2T a z lam s) mu = J1 →
        lam = lambdaStar2T z Jinf J1 ∧ mu = muStar2T a z Jinf J1 := by
  set lamS := lambdaStar2T z Jinf J1; set muS := muStar2T a z Jinf J1
  obtain ⟨hζeq, hze⟩ := zeta2T_lambdaStar2T hz h0 hlt
  have hαeq := alpha2T_saddleStar ha hz h0 h1 hlt
  have hd_lam := (hasDerivAt_scgfInf2T_lam ha hz hze muS).deriv
  have hd_mu := (hasDerivAt_scgfInf2T_mu ha hz hze muS).deriv
  rw [hαeq, hζeq, alphaStar2T_def, zetaStar2T_def] at hd_lam
  rw [hαeq, alphaStar2T_def] at hd_mu
  have h1J1 : 1 - J1 ≠ 0 := by linarith
  have hJp : Jinf + J1 ≠ 0 := by linarith
  refine ⟨hζeq, hze, hαeq, hd_lam.trans (by field_simp [h0.ne']; ring),
    hd_mu.trans (by field_simp; ring), fun {lam mu} hze' hlam hmu ↦ ?_⟩
  rw [(hasDerivAt_scgfInf2T_lam ha hz hze' mu).deriv] at hlam
  rw [(hasDerivAt_scgfInf2T_mu ha hz hze' mu).deriv] at hmu
  have hα := alpha2T_mem_Ioo ha hz hze' mu; have hζ := zeta2T_mem_Ioo hz.1 hze'
  have hαu : alpha2T a z lam mu = alphaStar2T J1 := by
    rw [div_eq_iff (add_pos one_pos hα.1).ne'] at hmu
    rw [alphaStar2T_def, eq_div_iff h1J1]; linarith
  have hζu : zeta2T z lam = zetaStar2T Jinf J1 := by
    rw [hαu, alphaStar2T_def] at hlam
    have h1a' : 1 + J1 / (1 - J1) = 1 / (1 - J1) := by field_simp [h1J1]; ring
    rw [div_eq_iff (mul_ne_zero (h1a' ▸ div_ne_zero one_ne_zero h1J1)
      (sub_pos.2 hζ.2).ne')] at hlam
    rw [zetaStar2T_def, eq_div_iff hJp]
    have hclr := congrArg (· * (1 - J1)) hlam; field_simp [h1J1] at hclr; linarith
  refine ⟨Real.exp_injective (mul_left_cancel₀ hz.1.ne' ?_), ?_⟩
  · change zeta2T z lam = zeta2T z lamS; rw [hζu, hζeq]
  · have hb := beta1OfAZ_alpha2T_zeta2T (a := a) hz hze' mu
    have hbs := beta1OfAZ_alpha2T_zeta2T (a := a) hz hze muS
    rw [hαu, hζu] at hb; rw [hαeq, hζeq] at hbs; linarith

/-- Infinite-capacity 2TGGE rate function $G^{(\infty)}(\mathscr{J}_\infty, \mathscr{J}_1)$
(`G2re`). -/
noncomputable def rateFunInf2T (a z Jinf J1 : ℝ) : ℝ :=
  Jinf * Real.log ((Jinf - J1) / (z * (Jinf + J1))) +
    J1 * Real.log (4 * (1 - J1) * J1 ^ 3 * (a + a⁻¹ - 2) /
      ((Jinf ^ 2 - J1 ^ 2) * (1 - 2 * J1) ^ 2 * (z + z⁻¹ - 2))) -
    Real.log ((1 - a) * (1 - J1) / (1 - 2 * J1))
/-- Definitional equality for `BoxBallSystem.rateFunInf2T`. -/
lemma rateFunInf2T_def (a z Jinf J1 : ℝ) : rateFunInf2T a z Jinf J1 =
    Jinf * Real.log ((Jinf - J1) / (z * (Jinf + J1))) +
      J1 * Real.log (4 * (1 - J1) * J1 ^ 3 * (a + a⁻¹ - 2) /
        ((Jinf ^ 2 - J1 ^ 2) * (1 - 2 * J1) ^ 2 * (z + z⁻¹ - 2))) -
      Real.log ((1 - a) * (1 - J1) / (1 - 2 * J1)) := by rfl

/-- Saddle-point evaluation $G^{(\infty)} = \mathscr{J}_\infty \lambda_\ast +
\mathscr{J}_1 \mu_\ast - F^{(\infty)}(\lambda_\ast, \mu_\ast)$ (`lines 1773--1775`). -/
theorem rateFunInf2T_eq_legendre_at_star {a z Jinf J1 : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hz : z ∈ Set.Ioo 0 1) (h0 : 0 < J1) (h1 : J1 < 1 / 2) (hlt : J1 < Jinf) :
    rateFunInf2T a z Jinf J1 =
      Jinf * lambdaStar2T z Jinf J1 + J1 * muStar2T a z Jinf J1 -
        scgfInf2T a z (lambdaStar2T z Jinf J1) (muStar2T a z Jinf J1) := by
  have h1J1 : 1 - J1 ≠ 0 := by linarith
  rw [rateFunInf2T_def, scgfInf2T_def, alpha2T_saddleStar ha hz h0 h1 hlt, alphaStar2T_def,
    lambdaStar2T_def, muStar2T_def, show (1 - a) * (1 - J1) / (1 - 2 * J1) =
      (1 - a) / (1 - J1 / (1 - J1)) by field_simp; ring]

/-- Canonical Euclidean pairing on $\mathbb{R}^2$. -/
noncomputable def twoTempPairing : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q : ℝ × ℝ ↦ p.1 * q.1 + p.2 * q.2)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
/-- Definitional equality for `BoxBallSystem.twoTempPairing`. -/
lemma twoTempPairing_def : twoTempPairing = LinearMap.mk₂ ℝ (fun p q : ℝ × ℝ ↦ p.1 * q.1 +
    p.2 * q.2) (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring) := by rfl
/-- Evaluation of `BoxBallSystem.twoTempPairing`. -/
@[simp] lemma twoTempPairing_apply (p q : ℝ × ℝ) : twoTempPairing p q = p.1 * q.1 + p.2 * q.2 := by
  rfl

private lemma binary_kl_nonpos {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx0 : 0 < x)
    (hx1 : x < 1) : p * Real.log (x / p) + (1 - p) * Real.log ((1 - x) / (1 - p)) ≤ 0 := by
  have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx0 hp0)) hp0.le
  have h2 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (sub_pos.2 hx1) (sub_pos.2 hp1))) (sub_pos.2 hp1).le
  have hc : p * (x / p - 1) + (1 - p) * ((1 - x) / (1 - p) - 1) = 0 := by
    field_simp [hp0.ne', (sub_pos.2 hp1).ne']; ring
  linarith

private lemma scgfInf2T_legendre_le {a z Jinf J1 lam mu : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hz : z ∈ Set.Ioo 0 1) (h0 : 0 < J1) (h1 : J1 < 1 / 2) (hlt : J1 < Jinf)
    (hze : z * Real.exp lam < 1) :
    Jinf * lam + J1 * mu - scgfInf2T a z lam mu ≤ rateFunInf2T a z Jinf J1 := by
  set α := alpha2T a z lam mu; set ζ := zeta2T z lam
  set αS := alphaStar2T J1; set ζS := zetaStar2T Jinf J1
  set lamS := lambdaStar2T z Jinf J1; set muS := muStar2T a z Jinf J1
  have hα := alpha2T_mem_Ioo ha hz hze mu; have hζ := zeta2T_mem_Ioo hz.1 hze
  have hαS := alphaStar2T_mem_Ioo h0 h1; have hζS := zetaStar2T_mem_Ioo h0 hlt
  obtain ⟨hζSeq, hzeS⟩ := zeta2T_lambdaStar2T hz h0 hlt
  have hαSeq := alpha2T_saddleStar ha hz h0 h1 hlt
  have hα0 := hα.1; have hαS0 := hαS.1; have hζ0 := hζ.1; have hζS0 := hζS.1
  have h1a := sub_pos.2 ha.2; have h1α := sub_pos.2 hα.2; have h1αS := sub_pos.2 hαS.2
  have h1ζ := sub_pos.2 hζ.2; have h1ζS := sub_pos.2 hζS.2
  have hlam : lam - lamS = Real.log (ζ / ζS) := by
    rw [← Real.log_exp (lam - lamS), show Real.exp (lam - lamS) = ζ / ζS by
      dsimp [ζ, ζS, lamS]; rw [← hζSeq, zeta2T_def, zeta2T_def, Real.exp_sub]
      field_simp [hz.1.ne']]
  have hq : ∀ {lam' mu' : ℝ} (h' : z * Real.exp lam' < 1),
      (Real.exp ((beta1OfAZ a z - mu') / 2)) ^ 2 = (1 - alpha2T a z lam' mu') ^ 2 *
        zeta2T z lam' / ((1 - zeta2T z lam') ^ 2 * alpha2T a z lam' mu') := by
    intro lam' mu' h'
    have hα' := alpha2T_mem_Ioo ha hz h' mu'; have hζ' := zeta2T_mem_Ioo hz.1 h'
    rw [← (alpha2T_spec ha hz h' mu').1, rpow_half_sub_div_eq hα'.1 hζ'.1 hζ'.2.ne,
      div_pow, mul_pow, mul_pow, Real.sq_sqrt hζ'.1.le, Real.sq_sqrt hα'.1.le]
  have hexp : Real.exp (mu - muS) =
      ((1 - αS) / (1 - α)) ^ 2 * (α / αS) * ((1 - ζ) / (1 - ζS)) ^ 2 * (ζS / ζ) := by
    have hdiv := congrArg₂ (· / ·) (hq (mu' := muS) hzeS) (hq (mu' := mu) hze)
    rw [hζSeq, hαSeq, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub,
      show (2 : ℕ) * ((beta1OfAZ a z - muS) / 2) - (2 : ℕ) * ((beta1OfAZ a z - mu) / 2) =
        mu - muS by push_cast; ring] at hdiv
    dsimp only [α, ζ, αS, ζS] at hdiv ⊢; exact hdiv.trans (by field_simp)
  have hmu : mu - muS = -2 * Real.log ((1 - α) / (1 - αS)) + Real.log (α / αS) +
      2 * Real.log ((1 - ζ) / (1 - ζS)) - Real.log (ζ / ζS) := by
    have hlog := congrArg Real.log hexp
    rw [Real.log_exp, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, ← inv_div (1 - α) (1 - αS), Real.log_inv, ← inv_div ζ ζS,
      Real.log_inv, Nat.cast_ofNat] at hlog; linarith
  have hscgf : scgfInf2T a z lam mu - scgfInf2T a z lamS muS = -Real.log ((1 - α) / (1 - αS)) :=
    by rw [scgfInf2T_def, scgfInf2T_def, hαSeq, Real.log_div h1a.ne' h1α.ne',
      Real.log_div h1a.ne' h1αS.ne', Real.log_div h1α.ne' h1αS.ne']; ring
  have hKL1 : (Jinf - J1) * Real.log (ζ / ζS) + 2 * J1 * Real.log ((1 - ζ) / (1 - ζS)) =
      (Jinf + J1) * (ζS * Real.log (ζ / ζS) + (1 - ζS) * Real.log ((1 - ζ) / (1 - ζS))) := by
    dsimp [ζS, zetaStar2T]; field_simp [show Jinf + J1 ≠ 0 by linarith]; ring
  have hKL2 : J1 * Real.log (α / αS) + (1 - 2 * J1) * Real.log ((1 - α) / (1 - αS)) =
      (1 - J1) * (αS * Real.log (α / αS) + (1 - αS) * Real.log ((1 - α) / (1 - αS))) := by
    dsimp [αS, alphaStar2T]; field_simp [show 1 - J1 ≠ 0 by linarith]; ring
  have hgap : (Jinf * lam + J1 * mu - scgfInf2T a z lam mu) - rateFunInf2T a z Jinf J1 =
      (Jinf + J1) * (ζS * Real.log (ζ / ζS) + (1 - ζS) * Real.log ((1 - ζ) / (1 - ζS))) +
        (1 - J1) * (αS * Real.log (α / αS) + (1 - αS) * Real.log ((1 - α) / (1 - αS))) := by
    rw [rateFunInf2T_eq_legendre_at_star ha hz h0 h1 hlt, ← hKL1, ← hKL2,
      show Jinf * lam + J1 * mu - scgfInf2T a z lam mu -
          (Jinf * lamS + J1 * muS - scgfInf2T a z lamS muS) =
        Jinf * (lam - lamS) + J1 * (mu - muS) -
          (scgfInf2T a z lam mu - scgfInf2T a z lamS muS) by ring, hlam, hmu, hscgf]; ring
  have hkl_ζ := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ Jinf + J1)
    (binary_kl_nonpos hζS0 hζS.2 hζ0 hζ.2)
  have hkl_α := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - J1)
    (binary_kl_nonpos hαS0 hαS.2 hα0 hα.2)
  linarith

/-- Two-dimensional Legendre--Fenchel duality between $F^{(\infty)}$ and $G^{(\infty)}$ via
`TauCeti.fenchelConjugate`. -/
theorem fenchelConjugate_scgfInf2T_eq_rateFunInf2T {a z Jinf J1 : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hz : z ∈ Set.Ioo 0 1) (h0 : 0 < J1) (h1 : J1 < 1 / 2) (hlt : J1 < Jinf) :
    TauCeti.fenchelConjugate twoTempPairing
      (fun p ↦ if z * Real.exp p.1 < 1 then (scgfInf2T a z p.1 p.2 : EReal) else ⊤)
      (Jinf, J1) = (rateFunInf2T a z Jinf J1 : EReal) := by
  rw [TauCeti.fenchelConjugate_apply]; refine le_antisymm (iSup_le fun p ↦ ?_) ?_
  · split_ifs with hze
    · rw [twoTempPairing_apply, ← EReal.coe_sub]
      exact EReal.coe_le_coe_iff.mpr (by
        simpa only [mul_comm p.1 Jinf, mul_comm p.2 J1] using
          scgfInf2T_legendre_le ha hz h0 h1 hlt hze)
    · simp
  · refine le_trans ?_ (le_iSup (fun p : ℝ × ℝ ↦ (twoTempPairing p (Jinf, J1) : EReal) -
      if z * Real.exp p.1 < 1 then (scgfInf2T a z p.1 p.2 : EReal) else ⊤)
      (lambdaStar2T z Jinf J1, muStar2T a z Jinf J1))
    simp only [(zeta2T_lambdaStar2T hz h0 hlt).2, ↓reduceIte, twoTempPairing_apply,
      ← EReal.coe_sub, rateFunInf2T_eq_legendre_at_star ha hz h0 h1 hlt, mul_comm _ Jinf,
      mul_comm _ J1]; exact le_rfl

/-- Removable singularity at $\mathscr{J}_1 = 1 / 2$ (`lines 1793--1794`). -/
theorem tendsto_rateFunInf2T_nhdsLT_half {a z Jinf : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hz : z ∈ Set.Ioo 0 1) (hJ : 1 / 2 < Jinf) :
    Tendsto (fun J1 ↦ rateFunInf2T a z Jinf J1) (𝓝[<] (1 / 2))
      (𝓝 (Jinf * Real.log ((Jinf - 1 / 2) / (z * (Jinf + 1 / 2))) +
        (1 / 2 : ℝ) * Real.log ((a + a⁻¹ - 2) / ((4 * Jinf ^ 2 - 1) * (z + z⁻¹ - 2))) -
        Real.log ((1 - a) / 2))) := by
  let P : ℝ → ℝ := fun J1 ↦
    4 * (1 - J1) * J1 ^ 3 * (a + a⁻¹ - 2) / ((Jinf ^ 2 - J1 ^ 2) * (z + z⁻¹ - 2))
  let Q : ℝ → ℝ := fun J1 ↦ (1 - a) * (1 - J1)
  have ha_inv := add_inv_sub_two_pos ha; have hz_inv := add_inv_sub_two_pos hz
  have h4J : 0 < 4 * Jinf ^ 2 - 1 := by nlinarith
  have hP_half : P (1 / 2) = (a + a⁻¹ - 2) / ((4 * Jinf ^ 2 - 1) * (z + z⁻¹ - 2)) := by
    dsimp [P]; rw [show Jinf ^ 2 - (1 / 2 : ℝ) ^ 2 = (4 * Jinf ^ 2 - 1) / 4 by ring]
    field_simp [h4J.ne', hz_inv.ne']; ring
  have hP_pos : 0 < P (1 / 2) := hP_half ▸ div_pos ha_inv (mul_pos h4J hz_inv)
  have hQ_pos : 0 < Q (1 / 2) := by dsimp [Q]; linarith [ha.2]
  have hQ_half : Q (1 / 2) = (1 - a) / 2 := by dsimp [Q]; ring
  have hc1 : ContinuousAt (fun J1 : ℝ ↦ (Jinf - J1) / (z * (Jinf + J1))) (1 / 2) :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (mul_pos hz.1 (by linarith)).ne'
  have ht1 : Tendsto (fun J1 : ℝ ↦ Jinf * Real.log ((Jinf - J1) / (z * (Jinf + J1))))
      (𝓝[<] (1 / 2)) (𝓝 (Jinf * Real.log ((Jinf - 1 / 2) / (z * (Jinf + 1 / 2))))) :=
    ((hc1.log (div_pos (by linarith) (mul_pos hz.1 (by linarith))).ne').tendsto.const_mul
      Jinf).mono_left nhdsWithin_le_nhds
  have hcP : ContinuousAt P (1 / 2) := by
    dsimp [P]; exact ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero (by nlinarith)
      hz_inv.ne')
  have ht2 : Tendsto (fun J1 : ℝ ↦ J1 * Real.log (P J1) - Real.log (Q J1)) (𝓝[<] (1 / 2))
      (𝓝 ((1 / 2 : ℝ) * Real.log ((a + a⁻¹ - 2) / ((4 * Jinf ^ 2 - 1) * (z + z⁻¹ - 2))) -
        Real.log ((1 - a) / 2))) := by
    rw [← hP_half, ← hQ_half]
    exact ((continuousAt_id.mul (hcP.log hP_pos.ne')).sub
      ((by dsimp [Q]; fun_prop : ContinuousAt Q (1 / 2)).log hQ_pos.ne')).tendsto.mono_left
      nhdsWithin_le_nhds
  have ht3 : Tendsto (fun J1 : ℝ ↦ (1 - 2 * J1) * Real.log (1 - 2 * J1)) (𝓝[<] (1 / 2))
      (𝓝 0) := by
    have h0 : (1 - 2 * (1 / 2 : ℝ)) * Real.log (1 - 2 * (1 / 2 : ℝ)) = 0 := by simp
    have hml : Continuous (fun J1 : ℝ ↦ (1 - 2 * J1) * Real.log (1 - 2 * J1)) :=
      Real.continuous_mul_log.comp (by fun_prop)
    exact (h0 ▸ hml.tendsto (1 / 2)).mono_left nhdsWithin_le_nhds
  have hsum : Tendsto (fun J1 ↦ Jinf * Real.log ((Jinf - J1) / (z * (Jinf + J1))) +
      (J1 * Real.log (P J1) - Real.log (Q J1)) + (1 - 2 * J1) * Real.log (1 - 2 * J1))
      (𝓝[<] (1 / 2)) (𝓝 (Jinf * Real.log ((Jinf - 1 / 2) / (z * (Jinf + 1 / 2))) +
        (1 / 2 : ℝ) * Real.log ((a + a⁻¹ - 2) / ((4 * Jinf ^ 2 - 1) * (z + z⁻¹ - 2))) -
        Real.log ((1 - a) / 2))) := by
    simpa only [add_zero, add_sub_assoc] using (ht1.add ht2).add ht3
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with J1 hJ1
  have h1J1 : 0 < 1 - J1 := by linarith [hJ1.2]
  have h12 : 0 < 1 - 2 * J1 := by linarith [hJ1.2]
  have hJ2 : 0 < Jinf ^ 2 - J1 ^ 2 := by nlinarith [hJ1.1, hJ1.2]
  have hPJ : 0 < P J1 := by
    dsimp [P]; exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) h1J1)
      (pow_pos hJ1.1 3)) ha_inv) (mul_pos hJ2 hz_inv)
  have hPeq : 4 * (1 - J1) * J1 ^ 3 * (a + a⁻¹ - 2) /
      ((Jinf ^ 2 - J1 ^ 2) * (1 - 2 * J1) ^ 2 * (z + z⁻¹ - 2)) = P J1 / (1 - 2 * J1) ^ 2 := by
    dsimp [P]; field_simp [hJ2.ne', h12.ne', hz_inv.ne']
  rw [rateFunInf2T_def, hPeq, show (1 - a) * (1 - J1) / (1 - 2 * J1) = Q J1 / (1 - 2 * J1) by rfl,
    Real.log_div hPJ.ne' (pow_ne_zero 2 h12.ne'), Real.log_pow, Nat.cast_ofNat,
    Real.log_div (mul_pos (sub_pos.2 ha.2) h1J1).ne' h12.ne']; ring

/-- Single-temperature reduction (`lines 1796--1801`) at $a = z$,
$\mathscr{J}_1 = \mathscr{J}_\infty / (1 + 2\mathscr{J}_\infty)$. -/
theorem rateFunInf2T_self {z Jinf : ℝ} (hz : z ∈ Set.Ioo 0 1) (hJ : 0 < Jinf) :
    let J1 := Jinf / (1 + 2 * Jinf)
    (0 < J1 ∧ J1 < 1 / 2 ∧ J1 < Jinf) ∧
      alphaStar2T J1 = zetaStar2T Jinf J1 ∧
      muStar2T z z Jinf J1 = 0 ∧
      rateFunInf2T z z Jinf J1 = rateFunInf1T z Jinf := by
  intro J1
  have h12J : 0 < 1 + 2 * Jinf := by linarith
  have h1J : 0 < 1 + Jinf := by linarith
  have h0 : 0 < J1 := div_pos hJ h12J
  have h1 : J1 < 1 / 2 := (div_lt_div_iff₀ h12J two_pos).2 (by linarith)
  have hlt : J1 < Jinf := (div_lt_iff₀ h12J).2 (by nlinarith)
  have hJ1_sub1 : 1 - J1 = (1 + Jinf) / (1 + 2 * Jinf) := by
    dsimp only [J1]; field_simp [h12J.ne']; ring
  have hJ1_add : Jinf + J1 = 2 * Jinf * (1 + Jinf) / (1 + 2 * Jinf) := by
    dsimp only [J1]; field_simp [h12J.ne']; ring
  have hJ1_sub : Jinf - J1 = 2 * Jinf ^ 2 / (1 + 2 * Jinf) := by
    dsimp only [J1]; field_simp [h12J.ne']; ring
  have hJ1_two : 1 - 2 * J1 = 1 / (1 + 2 * Jinf) := by
    dsimp only [J1]; field_simp [h12J.ne']; ring
  have hαζ : alphaStar2T J1 = zetaStar2T Jinf J1 := by
    rw [alphaStar2T_def, zetaStar2T_def, hJ1_sub1, hJ1_sub, hJ1_add]
    change Jinf / (1 + 2 * Jinf) / ((1 + Jinf) / (1 + 2 * Jinf)) = _
    field_simp [h12J.ne', h1J.ne', hJ.ne']
  have hmu : muStar2T z z Jinf J1 = 0 := by
    rw [muStar2T_def, show Jinf ^ 2 - J1 ^ 2 = (Jinf - J1) * (Jinf + J1) by ring,
      hJ1_sub1, hJ1_sub, hJ1_add, hJ1_two, add_inv_sub_two_eq hz.1.ne',
      show 4 * ((1 + Jinf) / (1 + 2 * Jinf)) * (Jinf / (1 + 2 * Jinf)) ^ 3 *
          ((1 - z) ^ 2 / z) / ((2 * Jinf ^ 2 / (1 + 2 * Jinf) * (2 * Jinf * (1 + Jinf) /
          (1 + 2 * Jinf))) * (1 / (1 + 2 * Jinf)) ^ 2 * ((1 - z) ^ 2 / z)) = 1 by
        field_simp [h12J.ne', h1J.ne', hJ.ne', (sub_pos.2 hz.2).ne', hz.1.ne']; ring,
      Real.log_one]
  refine ⟨⟨h0, h1, hlt⟩, hαζ, hmu, ?_⟩
  rw [rateFunInf2T_eq_legendre_at_star hz hz h0 h1 hlt, hmu, mul_zero, add_zero,
    scgfInf2T_self_zero hz (zeta2T_lambdaStar2T hz h0 hlt).2,
    lambdaStar2T_def, scgfInf1T_def, rateFunInf1T_def,
    show (Jinf - J1) / (z * (Jinf + J1)) = Jinf / (z * (1 + Jinf)) by
      rw [hJ1_sub, hJ1_add]; field_simp [h12J.ne', h1J.ne', hJ.ne', hz.1.ne'],
    show 1 - z * Real.exp (Real.log (Jinf / (z * (1 + Jinf)))) = 1 / (1 + Jinf) by
      rw [Real.exp_log (div_pos hJ (mul_pos hz.1 h1J))]; field_simp [hz.1.ne', h1J.ne']; ring,
    Real.log_div hJ.ne' (mul_pos hz.1 h1J).ne', Real.log_mul hz.1.ne' h1J.ne',
    Real.log_div (sub_pos.2 hz.2).ne' (div_pos one_pos h1J).ne', one_div, Real.log_inv]; ring

/-! ### 6. Source Discrepancy Counterexamples (`README.md#formalization-notes`) -/

/-- Source erratum witness (Sec. 3.2, line 1299): at $l = 1$, $z = 1 / 2$, $G^{(1)}(j)$ reaches its
unique global *minimum* $0 < \ln(3 / 2) = G^{(1)}(0)$ at $j = (F^{(1)})'(0)$, not a maximum. -/
theorem rateFun1T_counterexample_not_max_zero :
    rateFun1T 1 (1 / 2) (deriv (scgf1T 1 (1 / 2)) 0) = 0 ∧
      rateFun1T 1 (1 / 2) 0 = Real.log (3 / 2) ∧
      rateFun1T 1 (1 / 2) (deriv (scgf1T 1 (1 / 2)) 0) < rateFun1T 1 (1 / 2) 0 := by
  have hz : (0 : ℝ) < 1 / 2 := by norm_num
  have hmin := (rateFun1T_deriv_zero_iff 1 hz).1
  have h0 : rateFun1T 1 (1 / 2) 0 = Real.log (3 / 2) := by
    rw [rateFun1T_zero 1 hz (by norm_num)]; norm_num
  exact ⟨hmin, h0, by rw [hmin, h0]; exact Real.log_pos (by norm_num)⟩

/-- Source erratum witness (Appendix C, lines 1756--1792): on the physical domain $a, z \in (0,1)$,
$z e^\lambda < 1$, $\partial_\mu F^{(\infty)} < 1/2$ and $j^{(l)}_1 < 1/2$; at $(1/3, 1/2, 1, 3/5)$
no tilt realizes $\mathscr{J}_1 = 3/5$, $\alpha_\ast > 1$, and
$(1 - a)(1 - \mathscr{J}_1)/(1 - 2\mathscr{J}_1) < 0$. -/
theorem scgfInf2T_solitonCurrent_lt_half_and_counterexample :
    (∀ {a z lam : ℝ}, a ∈ Set.Ioo 0 1 → z ∈ Set.Ioo 0 1 → z * Real.exp lam < 1 → ∀ mu : ℝ,
      deriv (fun s ↦ scgfInf2T a z lam s) mu < 1 / 2 ∧
        ∀ l : ℕ, solitonCurrent2T l (alpha2T a z lam mu) (zeta2T z lam) < 1 / 2) ∧
      (¬ ∃ lam mu : ℝ, (1 / 2 : ℝ) * Real.exp lam < 1 ∧
        deriv (fun s ↦ scgfInf2T (1 / 3) (1 / 2) lam s) mu = 3 / 5) ∧
      1 < alphaStar2T (3 / 5) ∧
      (1 - (1 / 3 : ℝ)) * (1 - 3 / 5) / (1 - 2 * (3 / 5)) < 0 := by
  have hlt : ∀ {a z lam : ℝ}, a ∈ Set.Ioo 0 1 → z ∈ Set.Ioo 0 1 → z * Real.exp lam < 1 →
      ∀ mu : ℝ, deriv (fun s ↦ scgfInf2T a z lam s) mu < 1 / 2 ∧
        ∀ l : ℕ, solitonCurrent2T l (alpha2T a z lam mu) (zeta2T z lam) < 1 / 2 := by
    intro a z lam ha hz hze mu
    have hα := alpha2T_mem_Ioo ha hz hze mu; have hζ := zeta2T_mem_Ioo hz.1 hze
    have hfrac : alpha2T a z lam mu / (1 + alpha2T a z lam mu) < 1 / 2 := by
      rw [div_lt_div_iff₀ (add_pos one_pos hα.1) two_pos]; linarith [hα.2]
    refine ⟨(hasDerivAt_scgfInf2T_mu ha hz hze mu).deriv ▸ hfrac, fun l ↦ ?_⟩
    rw [solitonCurrent2T_def]
    have hnum_le : 1 - zeta2T z lam ^ l ≤ 1 - alpha2T a z lam mu * zeta2T z lam ^ l := by
      have : 0 ≤ zeta2T z lam ^ l := pow_nonneg hζ.1.le l; nlinarith [hα.2]
    have hden := one_sub_mul_pow_pos hα.1.le hα.2 hζ.1.le hζ.2 l
    calc alpha2T a z lam mu * (1 - zeta2T z lam ^ l) /
          ((1 + alpha2T a z lam mu) * (1 - alpha2T a z lam mu * zeta2T z lam ^ l))
        ≤ alpha2T a z lam mu / (1 + alpha2T a z lam mu) := by
          rw [div_le_div_iff₀ (mul_pos (add_pos one_pos hα.1) hden) (add_pos one_pos hα.1)]
          linarith [mul_le_mul_of_nonneg_left hnum_le (mul_pos hα.1 (add_pos one_pos hα.1)).le]
      _ < 1 / 2 := hfrac
  refine ⟨hlt, ?_, by rw [alphaStar2T_def]; norm_num, by norm_num⟩
  rintro ⟨lam, mu, hze, hEq⟩
  linarith [(hlt (by norm_num : (1 / 3 : ℝ) ∈ Set.Ioo 0 1)
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) hze mu).1]

end BoxBallSystem
end Papers.arxiv_2201_13126
