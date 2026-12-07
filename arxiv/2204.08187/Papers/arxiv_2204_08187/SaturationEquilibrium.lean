module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Bai, Saurabh Amin, Xudong Wang, Li
   Jin, "Securing Signal-free Intersections against Strategic Jamming Attacks: A Macroscopic
   Approach", arXiv:2204.08187, https://arxiv.org/abs/2204.08187v2. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08187.Model

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pure-Strategy Nash Equilibrium Under Saturation-Rate Selection

This module formalizes the equilibrium analysis and cost-regime structure in Lean with standard
axioms for the two-player security game in which the attacker selects the Poisson jamming rate
$\lambda \in [0, \bar{\lambda}]$ and the system operator selects the nominal intersection
saturation capacity $f \in [0, \bar{f}]$:

- **Smooth middle-branch operator objective and stationary point**: the minimum stable nominal
  capacity `minStableSaturation` ($f_{\min} = \frac{\bar{\lambda} + \mu}{\eta\bar{\lambda} + \mu}
  r$), the smooth middle-regime objective `operatorSaturationReal` and its exact derivative
  `operatorSaturationDeriv`, strict concavity, boundary derivative limits $+\infty$ and $-\infty$,
  and existence and uniqueness of the unconstrained stationary point `optimalSaturation`
  ($\widehat{f}$).
- **Piecewise finite operator objective and kink analysis at $r / \eta$**: the continuous
  piecewise-smooth finite objective `operatorSaturationFinite`, non-differentiability at the
  underload threshold $f = r / \eta$, and the sharp bifurcation governed by
  $\frac{c_0 \bar{\lambda} \eta}{\mu^2}(\bar{f} - r / \eta)^2 < c_2$ separating interior
  stationary-point maximization at $\widehat{f}$ from corner maximization at the kink $r / \eta$.
- **Pure-strategy Nash equilibrium characterization**: both the verbatim high-demand
  characterization ($\eta \bar{f} < r$) and the sharp general characterization ($0 < r$) of
  existence and uniqueness of `IsSaturationNashEquilibrium` at $(\bar{\lambda}, \widehat{f})$.
- **Comparative-cost regimes and concrete benchmarks**: the four qualitative equilibrium /
  non-existence regimes in $(c_1, c_2)$-space together with exact rational benchmarks and
  counterexamples on the paper's parameter table.

## Main declarations

- `Papers.arxiv_2204_08187.minStableSaturation`,
  `Papers.arxiv_2204_08187.operatorSaturationReal`,
  `Papers.arxiv_2204_08187.operatorSaturationDeriv`,
  `Papers.arxiv_2204_08187.operatorSaturationFinite`,
  `Papers.arxiv_2204_08187.optimalSaturation`.
- `Papers.arxiv_2204_08187.existsUnique_deriv_operatorSaturationReal_eq_zero`,
  `Papers.arxiv_2204_08187.optimalSaturation_lt_div_eta_iff`,
  `Papers.arxiv_2204_08187.not_differentiableAt_operatorSaturationFinite_div_eta`,
  `Papers.arxiv_2204_08187.operatorSaturationUtility_lt_optimalSaturation`,
  `Papers.arxiv_2204_08187.operatorSaturationUtility_lt_div_eta_of_le_threshold`.
- `Papers.arxiv_2204_08187.isSaturationNashEquilibrium_iff_of_lt`,
  `Papers.arxiv_2204_08187.exists_isSaturationNashEquilibrium_iff_of_lt`,
  `Papers.arxiv_2204_08187.existsUnique_isSaturationNashEquilibrium_of_lt`,
  `Papers.arxiv_2204_08187.isSaturationNashEquilibrium_iff`,
  `Papers.arxiv_2204_08187.exists_isSaturationNashEquilibrium_iff`,
  `Papers.arxiv_2204_08187.existsUnique_isSaturationNashEquilibrium`.
- `Papers.arxiv_2204_08187.exists_isSaturationNashEquilibrium_of_small_attack_cost`,
  `Papers.arxiv_2204_08187.not_exists_isSaturationNashEquilibrium_of_large_attack_cost`,
  `Papers.arxiv_2204_08187.not_exists_isSaturationNashEquilibrium_of_small_tech_cost`,
  `Papers.arxiv_2204_08187.exists_c₂_isSaturationNashEquilibrium`.
- `Papers.arxiv_2204_08187.isSaturationNashEquilibrium_benchmark_high_tech_cost`,
  `Papers.arxiv_2204_08187.not_exists_isSaturationNashEquilibrium_benchmark_low_tech_cost`,
  `Papers.arxiv_2204_08187.isSaturationNashEquilibrium_benchmark_high_demand`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2204.08187v2`):

- Section III-B, Proof of Theorem 1 (lines 299–304): `minStableSaturation` through
  `operatorSaturationUtility_lt_div_eta_of_le_threshold`.
- Section III-B, Theorem 1 and Proof (lines 235–248, 291–311):
  `saturationPeakStability_iff_of_lt` through `existsUnique_isSaturationNashEquilibrium_of_lt`.
- Section III-B, Table 1 and cost-regime items 1–4 (lines 250–289):
  `strictAntiOn_optimalSaturation_techCost` through
  `isSaturationNashEquilibrium_benchmark_high_demand`.

## Formalization Notes

- In `arXiv:2204.08187v2` Section III-B, Theorem 1 (lines 235–248), Condition (1a) writes peak
  stability $(\bar{\lambda} + \mu) r < \mu \bar{f} + \bar{\lambda} \eta \bar{f}$ in solved quotient
  form $\bar{\lambda} < \frac{\mu(r - \bar{f})}{-(r - \eta \bar{f})}$. Dividing by
  $-(r - \eta \bar{f})$ reverses the inequality only when $\eta \bar{f} < r$
  (`saturationPeakStability_iff_of_lt`, `exists_isSaturationNashEquilibrium_iff_of_lt`). When
  $0 < r < \eta \bar{f}$ — including Table 1 ($r = 0.3 < 0.4 = \eta \bar{f}$) — literal (1a)
  evaluates to $0.1 < -1.4$ (false) even when a unique Nash equilibrium exists
  (`isSaturationNashEquilibrium_benchmark_high_tech_cost`).
- Moreover, when $0 < r < \eta \bar{f}$, the piecewise objective $u_2(\bar{\lambda}, f)$ switches
  at $f = r / \eta \in (f_{\min}, \bar{f})$ to $-\frac{c_2}{\bar{f} - f}$ and is non-differentiable
  at $r / \eta$ (`not_differentiableAt_operatorSaturationFinite_div_eta`). An interior stationary
  point $\widehat{f} < r / \eta$ of $u_2(\bar{\lambda}, \cdot)$ exists if and only if
  $\frac{c_0 \bar{\lambda} \eta}{\mu^2}(\bar{f} - r / \eta)^2 < c_2$
  (`optimalSaturation_lt_div_eta_iff`); for $c_2$ at or below this threshold, $u_2(\bar{\lambda},
  \cdot)$ is maximized at the kink $r / \eta$ and no pure-strategy Nash equilibrium exists
  (`not_exists_isSaturationNashEquilibrium_of_small_tech_cost`,
  `not_exists_isSaturationNashEquilibrium_benchmark_low_tech_cost`), matching item 3 of Section
  III-B (lines 285–286). `exists_isSaturationNashEquilibrium_iff` proves the sharp characterization
  across all $r > 0$.
-/

@[expose] public section

namespace Papers.arxiv_2204_08187

/-! ### Smooth Middle-Branch Operator Objective and Derivatives -/

private theorem hasDerivAt_inv_sub_const {c fBar f : ℝ} (hf : f ≠ fBar) :
    HasDerivAt (fun x ↦ c / (fBar - x)) (c / (fBar - f) ^ 2) f := by
  have hsub : fBar - f ≠ 0 := sub_ne_zero.mpr hf.symm
  have hd : HasDerivAt (fun x ↦ fBar - x) (0 - 1) f :=
    (hasDerivAt_const f fBar).sub (hasDerivAt_id f)
  refine (HasDerivAt.div (hasDerivAt_const f c) hd hsub).congr_deriv ?_
  field_simp [hsub]; ring

private theorem hasDerivAt_inv_sq_sub_const {c fBar f : ℝ} (hf : f ≠ fBar) :
    HasDerivAt (fun x ↦ c / (fBar - x) ^ 2) (2 * c / (fBar - f) ^ 3) f := by
  have hsub : fBar - f ≠ 0 := sub_ne_zero.mpr hf.symm
  have hd : HasDerivAt (fun x ↦ fBar - x) (0 - 1) f :=
    (hasDerivAt_const f fBar).sub (hasDerivAt_id f)
  have hd2 : HasDerivAt (fun x ↦ (fBar - x) ^ 2) ((2 : ℕ) * (fBar - f) ^ (2 - 1) * (0 - 1)) f :=
    HasDerivAt.pow hd 2
  refine (HasDerivAt.div (hasDerivAt_const f c) hd2 (pow_ne_zero 2 hsub)).congr_deriv ?_
  field_simp [hsub]; ring

/-- Minimum nominal saturation capacity $f_{\min} = \frac{\lambda + \mu}{\eta \lambda + \mu} r$
required for queue stability at attacking rate $\lambda$ and recovery rate $\mu$. -/
noncomputable def minStableSaturation (lam mu r eta : ℝ) : ℝ :=
  (lam + mu) / (eta * lam + mu) * r

/-- Definitional expansion of `minStableSaturation`. -/
theorem minStableSaturation_def (lam mu r eta : ℝ) :
    minStableSaturation lam mu r eta = (lam + mu) / (eta * lam + mu) * r := rfl

/-- Strict positivity of `minStableSaturation` for $\lambda \ge 0$, $\mu > 0$, $r > 0$, and
$\eta \ge 0$. -/
theorem minStableSaturation_pos {lam mu r eta : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) (hr : 0 < r)
    (heta₀ : 0 ≤ eta) : 0 < minStableSaturation lam mu r eta := by
  rw [minStableSaturation_def]
  exact mul_pos (div_pos (by linarith) (by nlinarith)) hr

/-- Lower bound $r \le \mathrm{minStableSaturation}(\lambda, \mu, r, \eta)$ for $\lambda \ge 0$,
$\mu > 0$, $r \ge 0$, and $0 \le \eta \le 1$. -/
theorem le_minStableSaturation {lam mu r eta : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) (hr : 0 ≤ r)
    (heta₀ : 0 ≤ eta) (heta₁ : eta ≤ 1) : r ≤ minStableSaturation lam mu r eta := by
  rw [minStableSaturation_def]
  exact le_mul_of_one_le_left hr ((one_le_div (by nlinarith)).mpr (by nlinarith))

/-- Strict lower bound $r < \mathrm{minStableSaturation}(\lambda, \mu, r, \eta)$ for $\lambda > 0$,
$\mu > 0$, $r > 0$, and $0 \le \eta < 1$. -/
theorem lt_minStableSaturation {lam mu r eta : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hr : 0 < r)
    (heta₀ : 0 ≤ eta) (heta₁ : eta < 1) : r < minStableSaturation lam mu r eta := by
  rw [minStableSaturation_def]
  exact lt_mul_of_one_lt_left hr ((one_lt_div (by nlinarith)).mpr (by nlinarith))

/-- Strict upper bound $\mathrm{minStableSaturation}(\lambda, \mu, r, \eta) < r / \eta$ separating
the stability pole from the underload threshold for $\lambda \ge 0$, $\mu > 0$, $r > 0$, and
$0 < \eta < 1$. -/
theorem minStableSaturation_lt_div_eta {lam mu r eta : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (hr : 0 < r) (heta₀ : 0 < eta) (heta₁ : eta < 1) :
    minStableSaturation lam mu r eta < r / eta := by
  rw [minStableSaturation_def, div_mul_eq_mul_div, div_lt_div_iff₀ (by nlinarith) heta₀]
  nlinarith [mul_pos hr hmu]

/-- Equivalence $\mathrm{minStableSaturation}(\lambda, \mu, r, \eta) < f \iff (\lambda + \mu) r <
\mu f + \lambda (\eta f)$ when $\lambda \ge 0$, $\mu > 0$, and $\eta \ge 0$. -/
theorem minStableSaturation_lt_iff_stable {lam mu r eta f : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (heta₀ : 0 ≤ eta) :
    minStableSaturation lam mu r eta < f ↔ (lam + mu) * r < mu * f + lam * (eta * f) := by
  rw [minStableSaturation_def, div_mul_eq_mul_div, div_lt_iff₀ (by nlinarith)]
  constructor <;> intro h <;> linarith

/-- Real smooth middle-branch system operator utility
$-c_0 \mathrm{meanQueueFormula}(r, \lambda, \mu, f, \eta f) - \frac{c_2}{\bar{f} - f}$. -/
noncomputable def operatorSaturationReal (c₀ c₂ r eta mu fBar lam f : ℝ) : ℝ :=
  -c₀ * meanQueueFormula r lam mu f (eta * f) - c₂ / (fBar - f)

/-- Definitional expansion of `operatorSaturationReal`. -/
theorem operatorSaturationReal_def (c₀ c₂ r eta mu fBar lam f : ℝ) :
    operatorSaturationReal c₀ c₂ r eta mu fBar lam f =
      -c₀ * meanQueueFormula r lam mu f (eta * f) - c₂ / (fBar - f) := rfl

/-- Bridge equality identifying `operatorSaturationUtility` with coerced `operatorSaturationReal`
across the stable overloaded interval $(\mathrm{minStableSaturation}, \min(\bar{f}, r / \eta))$. -/
theorem operatorSaturationUtility_eq_coe_operatorSaturationReal {c₀ c₂ r eta mu fBar lam f : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (heta₀ : 0 ≤ eta)
    (hfMin : minStableSaturation lam mu r eta < f) (hf'r : eta * f < r) (hf : f < fBar) :
    operatorSaturationUtility c₀ c₂ r eta mu fBar lam f =
      (operatorSaturationReal c₀ c₂ r eta mu fBar lam f : EReal) := by
  rw [operatorSaturationReal_def]
  exact operatorSaturationUtility_of_stable hf'r hlam hmu
    ((minStableSaturation_lt_iff_stable hlam hmu heta₀).mp hfMin) hf

/-- First derivative $\frac{\partial u_2(\lambda, f)}{\partial f} = -c_0 \frac{\partial
\bar{X}}{\partial f} - \frac{c_2}{(\bar{f} - f)^2}$ of `operatorSaturationReal` with respect to
nominal capacity $f$. -/
noncomputable def operatorSaturationDeriv (c₀ c₂ r eta mu fBar lam f : ℝ) : ℝ :=
  c₀ * (lam * (lam + mu) * (1 - eta) ^ 2 * r ^ 2 /
      ((eta * lam + mu) ^ 3 * (f - minStableSaturation lam mu r eta) ^ 2) +
    lam * eta * (1 - eta) / (mu * (eta * lam + mu))) -
  c₂ / (fBar - f) ^ 2

/-- Definitional expansion of `operatorSaturationDeriv`. -/
theorem operatorSaturationDeriv_def (c₀ c₂ r eta mu fBar lam f : ℝ) :
    operatorSaturationDeriv c₀ c₂ r eta mu fBar lam f =
      c₀ * (lam * (lam + mu) * (1 - eta) ^ 2 * r ^ 2 /
          ((eta * lam + mu) ^ 3 * (f - minStableSaturation lam mu r eta) ^ 2) +
        lam * eta * (1 - eta) / (mu * (eta * lam + mu))) -
      c₂ / (fBar - f) ^ 2 := rfl

/-- Exact derivative of $f \mapsto \mathrm{operatorSaturationReal}(c_0, c_2, r, \eta, \mu, \bar{f},
\lambda, f)$ away from the poles $f_{\min}$ and $\bar{f}$. -/
theorem hasDerivAt_operatorSaturationReal {c₀ c₂ r eta mu fBar lam f : ℝ} (hmu : mu ≠ 0)
    (heta_den : eta * lam + mu ≠ 0) (hfMin : f ≠ minStableSaturation lam mu r eta)
    (hfBar : f ≠ fBar) :
    HasDerivAt (operatorSaturationReal c₀ c₂ r eta mu fBar lam)
      (operatorSaturationDeriv c₀ c₂ r eta mu fBar lam f) f := by
  rw [funext (operatorSaturationReal_def c₀ c₂ r eta mu fBar lam), operatorSaturationDeriv_def,
    minStableSaturation_def]
  have hq := (hasDerivAt_meanQueueFormula_capacity (r := r) hmu heta_den
    (by simpa [minStableSaturation_def] using hfMin)).const_mul (-c₀)
  exact (hq.sub (hasDerivAt_inv_sub_const hfBar)).congr_deriv (by ring)

/-- Value of `deriv (operatorSaturationReal ...)` away from $f_{\min}$ and $\bar{f}$. -/
theorem deriv_operatorSaturationReal {c₀ c₂ r eta mu fBar lam f : ℝ} (hmu : mu ≠ 0)
    (heta_den : eta * lam + mu ≠ 0) (hfMin : f ≠ minStableSaturation lam mu r eta)
    (hfBar : f ≠ fBar) :
    deriv (operatorSaturationReal c₀ c₂ r eta mu fBar lam) f =
      operatorSaturationDeriv c₀ c₂ r eta mu fBar lam f :=
  (hasDerivAt_operatorSaturationReal hmu heta_den hfMin hfBar).deriv

/-- Evaluation of `operatorSaturationDeriv` at the underload threshold $f = r / \eta$. -/
theorem operatorSaturationDeriv_at_div_eta {c₀ c₂ r eta mu fBar lam : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (hr : 0 < r) (heta₀ : 0 < eta) (heta₁ : eta < 1) (hfBar : r / eta ≠ fBar) :
    operatorSaturationDeriv c₀ c₂ r eta mu fBar lam (r / eta) =
      c₀ * lam * eta / mu ^ 2 - c₂ / (fBar - r / eta) ^ 2 := by
  have heta_den : eta * lam + mu ≠ 0 := by positivity
  have hfMin : r / eta ≠ minStableSaturation lam mu r eta :=
    (minStableSaturation_lt_div_eta hlam.le hmu hr heta₀ heta₁).ne'
  have hd1 := hasDerivAt_operatorSaturationReal (c₀ := c₀) (c₂ := c₂) hmu.ne' heta_den hfMin hfBar
  have hd2 : HasDerivAt (operatorSaturationReal c₀ c₂ r eta mu fBar lam)
      (c₀ * lam * eta / mu ^ 2 - c₂ / (fBar - r / eta) ^ 2) (r / eta) := by
    rw [funext (operatorSaturationReal_def c₀ c₂ r eta mu fBar lam)]
    exact (((hasDerivAt_meanQueueFormula_capacity_at_div_eta hlam hmu hr heta₀ heta₁).const_mul
      (-c₀)).sub (hasDerivAt_inv_sub_const hfBar)).congr_deriv (by ring)
  exact hd1.unique hd2

/-- Second derivative of `operatorSaturationReal` (derivative of `operatorSaturationDeriv`) away
from $f_{\min}$ and $\bar{f}$. -/
theorem hasDerivAt_operatorSaturationDeriv {c₀ c₂ r eta mu fBar lam f : ℝ}
    (heta_den : eta * lam + mu ≠ 0) (hfMin : f ≠ minStableSaturation lam mu r eta)
    (hfBar : f ≠ fBar) :
    HasDerivAt (operatorSaturationDeriv c₀ c₂ r eta mu fBar lam)
      (-(2 * c₀ * lam * (lam + mu) * (1 - eta) ^ 2 * r ^ 2 /
          ((eta * lam + mu) ^ 3 * (f - minStableSaturation lam mu r eta) ^ 3)) -
        2 * c₂ / (fBar - f) ^ 3) f := by
  have hfn : operatorSaturationDeriv c₀ c₂ r eta mu fBar lam = fun x ↦
      (-c₀) * (-(lam * (lam + mu) * (1 - eta) ^ 2 * r ^ 2 /
          ((eta * lam + mu) ^ 3 * (x - (lam + mu) / (eta * lam + mu) * r) ^ 2) +
        lam * eta * (1 - eta) / (mu * (eta * lam + mu)))) - c₂ / (fBar - x) ^ 2 := by
    ext x; rw [operatorSaturationDeriv_def, minStableSaturation_def]; ring
  rw [hfn, minStableSaturation_def]
  have hq := (hasDerivAt_deriv_meanQueueFormula_capacity (r := r) (mu := mu) heta_den
    (by simpa [minStableSaturation_def] using hfMin)).const_mul (-c₀)
  exact (hq.sub (hasDerivAt_inv_sq_sub_const hfBar)).congr_deriv (by ring)

/-- Strict negativity $\frac{\partial^2 u_2(\lambda, f)}{\partial f^2} < 0$ on
$(\mathrm{minStableSaturation}, \bar{f})$. -/
theorem deriv_operatorSaturationDeriv_neg {c₀ c₂ r eta mu fBar lam f : ℝ} (hc₀ : 0 ≤ c₀)
    (hc₂ : 0 < c₂) (hlam : 0 ≤ lam) (hmu : 0 < mu) (heta₀ : 0 ≤ eta)
    (hf : f ∈ Set.Ioo (minStableSaturation lam mu r eta) fBar) :
    -(2 * c₀ * lam * (lam + mu) * (1 - eta) ^ 2 * r ^ 2 /
        ((eta * lam + mu) ^ 3 * (f - minStableSaturation lam mu r eta) ^ 3)) -
      2 * c₂ / (fBar - f) ^ 3 < 0 := by
  have heta_den : 0 < eta * lam + mu := by nlinarith
  have hsub₁ : 0 < f - minStableSaturation lam mu r eta := sub_pos.mpr hf.1
  have hsub₂ : 0 < fBar - f := sub_pos.mpr hf.2
  have hterm₁ : 0 ≤ 2 * c₀ * lam * (lam + mu) * (1 - eta) ^ 2 * r ^ 2 /
      ((eta * lam + mu) ^ 3 * (f - minStableSaturation lam mu r eta) ^ 3) := by positivity
  have hterm₂ : 0 < 2 * c₂ / (fBar - f) ^ 3 := by positivity
  linarith

/-- Strict decrease of `operatorSaturationDeriv` on $(\mathrm{minStableSaturation}, \bar{f})$. -/
theorem strictAntiOn_operatorSaturationDeriv {c₀ c₂ r eta mu fBar lam : ℝ} (hc₀ : 0 ≤ c₀)
    (hc₂ : 0 < c₂) (hlam : 0 ≤ lam) (hmu : 0 < mu) (heta₀ : 0 ≤ eta) :
    StrictAntiOn (operatorSaturationDeriv c₀ c₂ r eta mu fBar lam)
      (Set.Ioo (minStableSaturation lam mu r eta) fBar) := by
  have heta_den : 0 < eta * lam + mu := by nlinarith
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun x hx ↦ (hasDerivAt_operatorSaturationDeriv heta_den.ne' hx.1.ne'
      hx.2.ne).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  rw [(hasDerivAt_operatorSaturationDeriv heta_den.ne' hx.1.ne' hx.2.ne).deriv]
  exact deriv_operatorSaturationDeriv_neg hc₀ hc₂ hlam hmu heta₀ hx

/-- Strict concavity of `operatorSaturationReal` on $(\mathrm{minStableSaturation}, \bar{f})$. -/
theorem strictConcaveOn_operatorSaturationReal {c₀ c₂ r eta mu fBar lam : ℝ} (hc₀ : 0 ≤ c₀)
    (hc₂ : 0 < c₂) (hlam : 0 ≤ lam) (hmu : 0 < mu) (heta₀ : 0 ≤ eta) :
    StrictConcaveOn ℝ (Set.Ioo (minStableSaturation lam mu r eta) fBar)
      (operatorSaturationReal c₀ c₂ r eta mu fBar lam) := by
  have heta_den : 0 < eta * lam + mu := by nlinarith
  refine strictConcaveOn_of_deriv2_neg (convex_Ioo _ _)
    (fun x hx ↦ (hasDerivAt_operatorSaturationReal hmu.ne' heta_den.ne' hx.1.ne'
      hx.2.ne).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  have heq : deriv (operatorSaturationReal c₀ c₂ r eta mu fBar lam) =ᶠ[nhds x]
      operatorSaturationDeriv c₀ c₂ r eta mu fBar lam := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact deriv_operatorSaturationReal hmu.ne' heta_den.ne' hy.1.ne' hy.2.ne
  have hd2 := (hasDerivAt_operatorSaturationDeriv heta_den.ne' hx.1.ne'
    hx.2.ne).congr_of_eventuallyEq heq
  simpa only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply,
    hd2.deriv] using deriv_operatorSaturationDeriv_neg hc₀ hc₂ hlam hmu heta₀ hx

/-- Right-hand boundary limit $\lim_{f \to f_{\min}^+} \frac{\partial u_2(\lambda, f)}{\partial f}
= +\infty$ when $f_{\min} < \bar{f}$. -/
theorem tendsto_operatorSaturationDeriv_atTop {c₀ c₂ r eta mu fBar lam : ℝ} (hc₀ : 0 < c₀)
    (hc₂ : 0 < c₂) (hlam : 0 < lam) (hmu : 0 < mu) (hr : 0 < r) (heta₀ : 0 < eta)
    (heta₁ : eta < 1) (hfMin : minStableSaturation lam mu r eta < fBar) :
    Filter.Tendsto (operatorSaturationDeriv c₀ c₂ r eta mu fBar lam)
      (nhdsWithin (minStableSaturation lam mu r eta)
        (Set.Ioi (minStableSaturation lam mu r eta))) Filter.atTop := by
  let fMin := minStableSaturation lam mu r eta
  have heta_sub : 0 < 1 - eta := sub_pos.mpr heta₁
  have heta_den : 0 < eta * lam + mu := by positivity
  let A := c₀ * (lam * (lam + mu) * (1 - eta) ^ 2 * r ^ 2 / (eta * lam + mu) ^ 3)
  have hA : 0 < A := by positivity
  let B := c₀ * (lam * eta * (1 - eta) / (mu * (eta * lam + mu)))
  let h := (fBar - fMin) / 2
  have hh : 0 < h := by dsimp only [h, fMin]; linarith
  rw [Filter.tendsto_atTop]; intro M
  let K := max 1 (M - (B - c₂ / h ^ 2))
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ := min h (Real.sqrt (A / K))
  have hδ : 0 < δ := lt_min hh (Real.sqrt_pos.mpr (div_pos hA hK))
  filter_upwards [Ioo_mem_nhdsGT (by linarith : fMin < fMin + δ)] with f hf
  have hf_sub_pos : 0 < f - fMin := sub_pos.mpr hf.1
  have hf_sub_le_δ : f - fMin ≤ δ := by linarith [hf.2]
  have hfBar_sub : h ≤ fBar - f := by
    have := hf_sub_le_δ.trans (min_le_left _ _); dsimp only [h] at this ⊢; linarith
  have hcost_le : c₂ / (fBar - f) ^ 2 ≤ c₂ / h ^ 2 :=
    div_le_div_of_nonneg_left hc₂.le (sq_pos_of_pos hh) (pow_le_pow_left₀ hh.le hfBar_sub 2)
  have hsq_le : (f - fMin) ^ 2 ≤ A / K :=
    (pow_le_pow_left₀ hf_sub_pos.le (hf_sub_le_δ.trans (min_le_right _ _)) 2).trans_eq
      (Real.sq_sqrt (div_pos hA hK).le)
  have hK_le : K ≤ A / (f - fMin) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hf_sub_pos)]; linarith [(le_div_iff₀ hK).mp hsq_le]
  have hMC : M - (B - c₂ / h ^ 2) ≤ A / (f - fMin) ^ 2 := (le_max_right 1 _).trans hK_le
  have heq : operatorSaturationDeriv c₀ c₂ r eta mu fBar lam f =
      A / (f - fMin) ^ 2 + B - c₂ / (fBar - f) ^ 2 := by
    rw [operatorSaturationDeriv_def, div_mul_eq_div_div]; dsimp only [A, B, fMin]; ring
  rw [heq]; linarith

/-- Left-hand boundary limit $\lim_{f \to \bar{f}^-} \frac{\partial u_2(\lambda, f)}{\partial f} =
-\infty$ when $f_{\min} < \bar{f}$. -/
theorem tendsto_operatorSaturationDeriv_atBot {c₀ c₂ r eta mu fBar lam : ℝ} (hc₀ : 0 < c₀)
    (hc₂ : 0 < c₂) (hlam : 0 < lam) (hmu : 0 < mu) (hr : 0 < r) (heta₀ : 0 < eta)
    (heta₁ : eta < 1) (hfMin : minStableSaturation lam mu r eta < fBar) :
    Filter.Tendsto (operatorSaturationDeriv c₀ c₂ r eta mu fBar lam)
      (nhdsWithin fBar (Set.Iio fBar)) Filter.atBot := by
  let fMin := minStableSaturation lam mu r eta
  have heta_sub : 0 < 1 - eta := sub_pos.mpr heta₁
  have heta_den : 0 < eta * lam + mu := by positivity
  let A := c₀ * (lam * (lam + mu) * (1 - eta) ^ 2 * r ^ 2 / (eta * lam + mu) ^ 3)
  have hA : 0 < A := by positivity
  let B := c₀ * (lam * eta * (1 - eta) / (mu * (eta * lam + mu)))
  let h := (fBar - fMin) / 2
  have hh : 0 < h := by dsimp only [h, fMin]; linarith
  rw [Filter.tendsto_atBot]; intro M
  let K := max 1 (A / h ^ 2 + B - M)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ := min h (Real.sqrt (c₂ / K))
  have hδ : 0 < δ := lt_min hh (Real.sqrt_pos.mpr (div_pos hc₂ hK))
  filter_upwards [Ioo_mem_nhdsLT (by linarith : fBar - δ < fBar)] with f hf
  have hfBar_pos : 0 < fBar - f := sub_pos.mpr hf.2
  have hfBar_le_δ : fBar - f ≤ δ := by linarith [hf.1]
  have hfMin_sub : h ≤ f - fMin := by
    have := hfBar_le_δ.trans (min_le_left _ _); dsimp only [h] at this ⊢; linarith
  have hA_le : A / (f - fMin) ^ 2 ≤ A / h ^ 2 :=
    div_le_div_of_nonneg_left hA.le (sq_pos_of_pos hh) (pow_le_pow_left₀ hh.le hfMin_sub 2)
  have hsq_le : (fBar - f) ^ 2 ≤ c₂ / K :=
    (pow_le_pow_left₀ hfBar_pos.le (hfBar_le_δ.trans (min_le_right _ _)) 2).trans_eq
      (Real.sq_sqrt (div_pos hc₂ hK).le)
  have hK_le : K ≤ c₂ / (fBar - f) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hfBar_pos)]; linarith [(le_div_iff₀ hK).mp hsq_le]
  have hUM : A / h ^ 2 + B - M ≤ c₂ / (fBar - f) ^ 2 := (le_max_right 1 _).trans hK_le
  have heq : operatorSaturationDeriv c₀ c₂ r eta mu fBar lam f =
      A / (f - fMin) ^ 2 + B - c₂ / (fBar - f) ^ 2 := by
    rw [operatorSaturationDeriv_def, div_mul_eq_div_div]; dsimp only [A, B, fMin]; ring
  rw [heq]; linarith

/-! ### Stationary Point `optimalSaturation`, `operatorSaturationFinite`, and Kink Analysis -/

/-- Existence and uniqueness of the root of $\frac{\partial}{\partial f}
\mathrm{operatorSaturationReal} = 0$ on $(\mathrm{minStableSaturation}, \bar{f})$. -/
theorem existsUnique_deriv_operatorSaturationReal_eq_zero {c₀ c₂ lamBar mu fBar r eta : ℝ}
    (hc₀ : 0 < c₀) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar) (hmu : 0 < mu) (hr : 0 < r)
    (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar)) :
    ∃! f, f ∈ Set.Ioo (minStableSaturation lamBar mu r eta) fBar ∧
      deriv (operatorSaturationReal c₀ c₂ r eta mu fBar lamBar) f = 0 := by
  let fMin := minStableSaturation lamBar mu r eta
  have hfMin_lt := (minStableSaturation_lt_iff_stable hlamBar.le hmu heta₀.le).mpr hstab
  have heta_den : 0 < eta * lamBar + mu := by positivity
  let d := operatorSaturationDeriv c₀ c₂ r eta mu fBar lamBar
  have hanti := strictAntiOn_operatorSaturationDeriv (c₀ := c₀) (c₂ := c₂) (r := r) (fBar := fBar)
    hc₀.le hc₂ hlamBar.le hmu heta₀.le
  have htop := tendsto_operatorSaturationDeriv_atTop hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hfMin_lt
  have hbot := tendsto_operatorSaturationDeriv_atBot hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hfMin_lt
  obtain ⟨a, ha_pos, ha_mem⟩ :=
    ((htop.eventually (Filter.eventually_gt_atTop 0)).and (Ioo_mem_nhdsGT hfMin_lt)).exists
  obtain ⟨b, hb_neg, hb_mem⟩ :=
    ((hbot.eventually (Filter.eventually_lt_atBot 0)).and (Ioo_mem_nhdsLT ha_mem.2)).exists
  have hsub : Set.Icc a b ⊆ Set.Ioo fMin fBar := fun x hx ↦
    ⟨ha_mem.1.trans_le hx.1, hx.2.trans_lt hb_mem.2⟩
  have hcont : ContinuousOn d (Set.Icc a b) := fun x hx ↦
    (hasDerivAt_operatorSaturationDeriv heta_den.ne' (hsub hx).1.ne'
      (hsub hx).2.ne).continuousAt.continuousWithinAt
  obtain ⟨f₀, hf₀_ab, hf₀_zero⟩ := intermediate_value_Icc' hb_mem.1.le hcont ⟨hb_neg.le, ha_pos.le⟩
  have hf₀_mem : f₀ ∈ Set.Ioo fMin fBar := hsub hf₀_ab
  refine ⟨f₀, ⟨hf₀_mem, ?_⟩, fun y ⟨hy_mem, hy_zero⟩ ↦ ?_⟩
  · rw [deriv_operatorSaturationReal hmu.ne' heta_den.ne' hf₀_mem.1.ne' hf₀_mem.2.ne]
    exact hf₀_zero
  · rw [deriv_operatorSaturationReal hmu.ne' heta_den.ne' hy_mem.1.ne' hy_mem.2.ne] at hy_zero
    exact hanti.injOn hy_mem hf₀_mem (hy_zero.trans hf₀_zero.symm)

/-- Unique stationary nominal capacity $\widehat{f} \in (\mathrm{minStableSaturation}, \bar{f})$
solving $\frac{\partial}{\partial f}\mathrm{operatorSaturationReal} = 0$ (and $0$ outside the valid
domain). -/
noncomputable def optimalSaturation (c₀ c₂ lamBar mu fBar r eta : ℝ) : ℝ :=
  if h : 0 < c₀ ∧ 0 < c₂ ∧ 0 < lamBar ∧ 0 < mu ∧ 0 < r ∧ 0 < eta ∧ eta < 1 ∧
      (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar) then
    (existsUnique_deriv_operatorSaturationReal_eq_zero h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2).choose
  else 0

/-- Definitional expansion of `optimalSaturation`. -/
theorem optimalSaturation_def (c₀ c₂ lamBar mu fBar r eta : ℝ) :
    optimalSaturation c₀ c₂ lamBar mu fBar r eta =
      if h : 0 < c₀ ∧ 0 < c₂ ∧ 0 < lamBar ∧ 0 < mu ∧ 0 < r ∧ 0 < eta ∧ eta < 1 ∧
          (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar) then
        (existsUnique_deriv_operatorSaturationReal_eq_zero h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
          h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2).choose
      else 0 := rfl

/-- Joint interval membership and vanishing-derivative specification for `optimalSaturation`. -/
theorem optimalSaturation_spec {c₀ c₂ lamBar mu fBar r eta : ℝ} (hc₀ : 0 < c₀) (hc₂ : 0 < c₂)
    (hlamBar : 0 < lamBar) (hmu : 0 < mu) (hr : 0 < r) (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar)) :
    optimalSaturation c₀ c₂ lamBar mu fBar r eta ∈
      Set.Ioo (minStableSaturation lamBar mu r eta) fBar ∧
    deriv (operatorSaturationReal c₀ c₂ r eta mu fBar lamBar)
      (optimalSaturation c₀ c₂ lamBar mu fBar r eta) = 0 := by
  rw [optimalSaturation_def]; split_ifs with hcond
  · exact (existsUnique_deriv_operatorSaturationReal_eq_zero hc₀ hc₂ hlamBar hmu hr heta₀ heta₁
      hstab).choose_spec.1
  · exact False.elim (hcond ⟨hc₀, hc₂, hlamBar, hmu, hr, heta₀, heta₁, hstab⟩)

/-- Membership $\mathrm{optimalSaturation} \in (\mathrm{minStableSaturation}, \bar{f})$. -/
theorem optimalSaturation_mem_Ioo {c₀ c₂ lamBar mu fBar r eta : ℝ} (hc₀ : 0 < c₀) (hc₂ : 0 < c₂)
    (hlamBar : 0 < lamBar) (hmu : 0 < mu) (hr : 0 < r) (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar)) :
    optimalSaturation c₀ c₂ lamBar mu fBar r eta ∈
      Set.Ioo (minStableSaturation lamBar mu r eta) fBar :=
  (optimalSaturation_spec hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab).1

/-- Vanishing derivative `deriv (operatorSaturationReal ...) (optimalSaturation ...) = 0`. -/
theorem deriv_operatorSaturationReal_optimalSaturation {c₀ c₂ lamBar mu fBar r eta : ℝ}
    (hc₀ : 0 < c₀) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar) (hmu : 0 < mu) (hr : 0 < r)
    (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar)) :
    deriv (operatorSaturationReal c₀ c₂ r eta mu fBar lamBar)
      (optimalSaturation c₀ c₂ lamBar mu fBar r eta) = 0 :=
  (optimalSaturation_spec hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab).2

/-- Explicit formula evaluation `operatorSaturationDeriv ... (optimalSaturation ...) = 0`. -/
theorem operatorSaturationDeriv_optimalSaturation {c₀ c₂ lamBar mu fBar r eta : ℝ}
    (hc₀ : 0 < c₀) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar) (hmu : 0 < mu) (hr : 0 < r)
    (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar)) :
    operatorSaturationDeriv c₀ c₂ r eta mu fBar lamBar
      (optimalSaturation c₀ c₂ lamBar mu fBar r eta) = 0 := by
  have hmem := optimalSaturation_mem_Ioo hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
  rw [← deriv_operatorSaturationReal hmu.ne' (by positivity) hmem.1.ne' hmem.2.ne]
  exact deriv_operatorSaturationReal_optimalSaturation hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab

/-- Uniqueness characterization of `optimalSaturation` by vanishing derivative. -/
theorem eq_optimalSaturation_of_deriv_eq_zero {c₀ c₂ lamBar mu fBar r eta f : ℝ}
    (hc₀ : 0 < c₀) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar) (hmu : 0 < mu) (hr : 0 < r)
    (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar))
    (hf : f ∈ Set.Ioo (minStableSaturation lamBar mu r eta) fBar)
    (hderiv : deriv (operatorSaturationReal c₀ c₂ r eta mu fBar lamBar) f = 0) :
    f = optimalSaturation c₀ c₂ lamBar mu fBar r eta :=
  (existsUnique_deriv_operatorSaturationReal_eq_zero hc₀ hc₂ hlamBar hmu hr heta₀ heta₁
    hstab).unique ⟨hf, hderiv⟩ (optimalSaturation_spec hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab)

/-- Strict increase of `operatorSaturationReal` on `(minStableSaturation, optimalSaturation]`. -/
theorem strictMonoOn_operatorSaturationReal_Ioc_optimalSaturation
    {c₀ c₂ lamBar mu fBar r eta : ℝ} (hc₀ : 0 < c₀) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar)
    (hmu : 0 < mu) (hr : 0 < r) (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar)) :
    StrictMonoOn (operatorSaturationReal c₀ c₂ r eta mu fBar lamBar)
      (Set.Ioc (minStableSaturation lamBar mu r eta)
        (optimalSaturation c₀ c₂ lamBar mu fBar r eta)) := by
  have hfHat := optimalSaturation_mem_Ioo hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
  have heta_den : 0 < eta * lamBar + mu := by positivity
  have hanti := strictAntiOn_operatorSaturationDeriv (c₀ := c₀) (c₂ := c₂) (r := r) (fBar := fBar)
    hc₀.le hc₂ hlamBar.le hmu heta₀.le
  have hzero := operatorSaturationDeriv_optimalSaturation hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (fun x hx ↦ (hasDerivAt_operatorSaturationReal hmu.ne' heta_den.ne' hx.1.ne'
      (hx.2.trans_lt hfHat.2).ne).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  rw [deriv_operatorSaturationReal hmu.ne' heta_den.ne' hx.1.ne' (hx.2.trans hfHat.2).ne, ← hzero]
  exact hanti ⟨hx.1, hx.2.trans hfHat.2⟩ hfHat hx.2

/-- Strict decrease of `operatorSaturationReal` on `[optimalSaturation, fBar)`. -/
theorem strictAntiOn_operatorSaturationReal_Ico_optimalSaturation
    {c₀ c₂ lamBar mu fBar r eta : ℝ} (hc₀ : 0 < c₀) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar)
    (hmu : 0 < mu) (hr : 0 < r) (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar)) :
    StrictAntiOn (operatorSaturationReal c₀ c₂ r eta mu fBar lamBar)
      (Set.Ico (optimalSaturation c₀ c₂ lamBar mu fBar r eta) fBar) := by
  have hfHat := optimalSaturation_mem_Ioo hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
  have heta_den : 0 < eta * lamBar + mu := by positivity
  have hanti := strictAntiOn_operatorSaturationDeriv (c₀ := c₀) (c₂ := c₂) (r := r) (fBar := fBar)
    hc₀.le hc₂ hlamBar.le hmu heta₀.le
  have hzero := operatorSaturationDeriv_optimalSaturation hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
  refine strictAntiOn_of_deriv_neg (convex_Ico _ _)
    (fun x hx ↦ (hasDerivAt_operatorSaturationReal hmu.ne' heta_den.ne'
      (hfHat.1.trans_le hx.1).ne' hx.2.ne).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ico] at hx
  rw [deriv_operatorSaturationReal hmu.ne' heta_den.ne' (hfHat.1.trans hx.1).ne' hx.2.ne, ← hzero]
  exact hanti hfHat ⟨hfHat.1.trans hx.1, hx.2⟩ hx.1

/-- Strict global maximization of `operatorSaturationReal` at `optimalSaturation` across
$(\mathrm{minStableSaturation}, \bar{f})$. -/
theorem operatorSaturationReal_lt_at_optimalSaturation {c₀ c₂ lamBar mu fBar r eta f : ℝ}
    (hc₀ : 0 < c₀) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar) (hmu : 0 < mu) (hr : 0 < r)
    (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar))
    (hf : f ∈ Set.Ioo (minStableSaturation lamBar mu r eta) fBar)
    (hne : f ≠ optimalSaturation c₀ c₂ lamBar mu fBar r eta) :
    operatorSaturationReal c₀ c₂ r eta mu fBar lamBar f <
      operatorSaturationReal c₀ c₂ r eta mu fBar lamBar
        (optimalSaturation c₀ c₂ lamBar mu fBar r eta) := by
  have hfHat := optimalSaturation_mem_Ioo hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_operatorSaturationReal_Ioc_optimalSaturation hc₀ hc₂ hlamBar hmu hr heta₀
      heta₁ hstab ⟨hf.1, hlt.le⟩ ⟨hfHat.1, le_rfl⟩ hlt
  · exact strictAntiOn_operatorSaturationReal_Ico_optimalSaturation hc₀ hc₂ hlamBar hmu hr heta₀
      heta₁ hstab ⟨le_rfl, hfHat.2⟩ ⟨hgt.le, hf.2⟩ hgt

/-- Exact criterion $\mathrm{optimalSaturation} < r / \eta \iff (r < \eta \bar{f} \to
\frac{c_0 \bar{\lambda} \eta}{\mu^2}(\bar{f} - r / \eta)^2 < c_2)$ locating the stationary point
strictly below the underload kink $r / \eta$. -/
theorem optimalSaturation_lt_div_eta_iff {c₀ c₂ lamBar mu fBar r eta : ℝ} (hc₀ : 0 < c₀)
    (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar) (hmu : 0 < mu) (hr : 0 < r) (heta₀ : 0 < eta)
    (heta₁ : eta < 1) (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar)) :
    optimalSaturation c₀ c₂ lamBar mu fBar r eta < r / eta ↔
      (r < eta * fBar → c₀ * lamBar * eta / mu ^ 2 * (fBar - r / eta) ^ 2 < c₂) := by
  let fHat := optimalSaturation c₀ c₂ lamBar mu fBar r eta
  have hfHat := optimalSaturation_mem_Ioo hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
  rcases le_or_gt (eta * fBar) r with hle | hgt
  · exact ⟨fun _ hlt ↦ absurd hlt (not_lt.mpr hle),
      fun _ ↦ hfHat.2.trans_le ((le_div_iff₀ heta₀).mpr (by linarith))⟩
  · have hdiv_lt : r / eta < fBar := (div_lt_iff₀ heta₀).mpr (by linarith)
    have hdiv_mem : r / eta ∈ Set.Ioo (minStableSaturation lamBar mu r eta) fBar :=
      ⟨minStableSaturation_lt_div_eta hlamBar.le hmu hr heta₀ heta₁, hdiv_lt⟩
    have hanti := strictAntiOn_operatorSaturationDeriv (c₀ := c₀) (c₂ := c₂) (r := r) (fBar := fBar)
      hc₀.le hc₂ hlamBar.le hmu heta₀.le
    have hzero := operatorSaturationDeriv_optimalSaturation hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
    have hat := operatorSaturationDeriv_at_div_eta (c₀ := c₀) (c₂ := c₂) hlamBar hmu hr heta₀
      heta₁ hdiv_lt.ne
    have hsq : 0 < (fBar - r / eta) ^ 2 := sq_pos_of_pos (sub_pos.mpr hdiv_lt)
    refine ⟨fun hlt _ ↦ ?_, fun himp ↦ ?_⟩
    · have hd_lt : operatorSaturationDeriv c₀ c₂ r eta mu fBar lamBar (r / eta) < 0 := by
        rw [← hzero]; exact hanti hfHat hdiv_mem hlt
      rwa [hat, sub_lt_zero, lt_div_iff₀ hsq] at hd_lt
    · have hd_lt : operatorSaturationDeriv c₀ c₂ r eta mu fBar lamBar (r / eta) <
          operatorSaturationDeriv c₀ c₂ r eta mu fBar lamBar fHat := by
        rw [hzero, hat, sub_lt_zero, lt_div_iff₀ hsq]; exact himp hgt
      by_contra hge; linarith [hanti.antitoneOn hdiv_mem hfHat (not_lt.mp hge)]

/-- Piecewise-smooth finite operator objective equal to $-\frac{c_2}{\bar{f} - f}$ on the
underloaded branch $r \le \eta f$ and `operatorSaturationReal` on $\eta f < r$. -/
noncomputable def operatorSaturationFinite (c₀ c₂ r eta mu fBar lam f : ℝ) : ℝ :=
  if r ≤ eta * f then -c₂ / (fBar - f)
  else operatorSaturationReal c₀ c₂ r eta mu fBar lam f

/-- Definitional expansion of `operatorSaturationFinite`. -/
theorem operatorSaturationFinite_def (c₀ c₂ r eta mu fBar lam f : ℝ) :
    operatorSaturationFinite c₀ c₂ r eta mu fBar lam f =
      if r ≤ eta * f then -c₂ / (fBar - f)
      else operatorSaturationReal c₀ c₂ r eta mu fBar lam f := rfl

/-- Underloaded branch evaluation of `operatorSaturationFinite` when $r \le \eta f$. -/
theorem operatorSaturationFinite_of_ge {c₀ c₂ r eta mu fBar lam f : ℝ} (hrf' : r ≤ eta * f) :
    operatorSaturationFinite c₀ c₂ r eta mu fBar lam f = -c₂ / (fBar - f) := by
  rw [operatorSaturationFinite_def, ite_eq_left hrf']

/-- Agreement `operatorSaturationFinite = operatorSaturationReal` for all $f \le r / \eta$. -/
theorem operatorSaturationFinite_eq_operatorSaturationReal_of_le {c₀ c₂ r eta mu fBar lam f : ℝ}
    (heta₀ : 0 < eta) (hf : f ≤ r / eta) :
    operatorSaturationFinite c₀ c₂ r eta mu fBar lam f =
      operatorSaturationReal c₀ c₂ r eta mu fBar lam f := by
  rw [operatorSaturationFinite_def]; rcases lt_or_eq_of_le hf with hlt | rfl
  · rw [ite_eq_right (not_le.mpr (by linarith [(lt_div_iff₀ heta₀).mp hlt]))]
  · rw [ite_eq_left (by rw [mul_div_cancel₀ _ heta₀.ne']), operatorSaturationReal_def,
      meanQueueFormula_capacity_at_div_eta heta₀.ne', mul_zero, zero_sub, neg_div]

/-- Bridge equality `operatorSaturationUtility = (operatorSaturationFinite : EReal)` across
$(\mathrm{minStableSaturation}, \bar{f})$. -/
theorem operatorSaturationUtility_eq_coe_operatorSaturationFinite {c₀ c₂ r eta mu fBar lam f : ℝ}
    (hr0 : 0 ≤ r) (hlam : 0 ≤ lam) (hmu : 0 < mu) (heta₀ : 0 ≤ eta)
    (hf : f ∈ Set.Ioo (minStableSaturation lam mu r eta) fBar) :
    operatorSaturationUtility c₀ c₂ r eta mu fBar lam f =
      (operatorSaturationFinite c₀ c₂ r eta mu fBar lam f : EReal) := by
  rw [operatorSaturationFinite_def]; split_ifs with hle
  · rw [operatorSaturationUtility_of_le hr0 hle hf.2, neg_div]
  · exact operatorSaturationUtility_eq_coe_operatorSaturationReal hlam hmu heta₀ hf.1
      (not_le.mp hle) hf.2

/-- Below or at `minStableSaturation`, `operatorSaturationUtility` equals $\bot$. -/
theorem operatorSaturationUtility_eq_bot_of_le_minStableSaturation {c₀ c₂ r eta mu fBar lam f : ℝ}
    (hc₀ : 0 < c₀) (hlam : 0 ≤ lam) (hmu : 0 < mu) (hr : 0 < r) (heta₀ : 0 < eta)
    (heta₁ : eta < 1) (hf : f ≤ minStableSaturation lam mu r eta) :
    operatorSaturationUtility c₀ c₂ r eta mu fBar lam f = ⊥ := by
  have hlt_div : f < r / eta := hf.trans_lt (minStableSaturation_lt_div_eta hlam hmu hr heta₀ heta₁)
  have hf'r : eta * f < r := by linarith [(lt_div_iff₀ heta₀).mp hlt_div]
  have hunst : mu * f + lam * (eta * f) ≤ (lam + mu) * r := by
    by_contra hgt; exact not_lt_of_ge hf
      ((minStableSaturation_lt_iff_stable hlam hmu heta₀.le).mpr (not_le.mp hgt))
  rw [operatorSaturationUtility_def,
    meanQueueLength_eq_top_of_unstable hf'r (Or.inr (Or.inr hunst)), EReal.coe_mul_top_of_pos hc₀,
    EReal.neg_top, EReal.bot_sub]

/-- Strict decrease of `operatorSaturationFinite` on $[r / \eta, \bar{f})$. -/
theorem strictAntiOn_operatorSaturationFinite_Ico_div_eta {c₀ c₂ r eta mu fBar lam : ℝ}
    (hc₂ : 0 < c₂) (heta₀ : 0 < eta) :
    StrictAntiOn (operatorSaturationFinite c₀ c₂ r eta mu fBar lam) (Set.Ico (r / eta) fBar) := by
  intro f₁ hf₁ f₂ hf₂ hlt
  change operatorSaturationFinite c₀ c₂ r eta mu fBar lam f₂ <
    operatorSaturationFinite c₀ c₂ r eta mu fBar lam f₁
  rw [operatorSaturationFinite_of_ge (by linarith [(div_le_iff₀ heta₀).mp hf₂.1]),
    operatorSaturationFinite_of_ge (by linarith [(div_le_iff₀ heta₀).mp hf₁.1]),
    neg_div, neg_div, neg_lt_neg_iff]
  exact div_lt_div_of_pos_left hc₂ (sub_pos.mpr hf₂.2) (by linarith)

/-- Non-differentiability of `operatorSaturationFinite` at the underload kink $f = r / \eta$. -/
theorem not_differentiableAt_operatorSaturationFinite_div_eta {c₀ c₂ r eta mu fBar lamBar : ℝ}
    (hc₀ : 0 < c₀) (hlamBar : 0 < lamBar) (hmu : 0 < mu) (hr : 0 < r) (heta₀ : 0 < eta)
    (heta₁ : eta < 1) (hfBar : r / eta ≠ fBar) :
    ¬ DifferentiableAt ℝ (operatorSaturationFinite c₀ c₂ r eta mu fBar lamBar) (r / eta) := by
  intro hd
  let g := operatorSaturationFinite c₀ c₂ r eta mu fBar lamBar
  let L₁ := c₀ * lamBar * eta / mu ^ 2 - c₂ / (fBar - r / eta) ^ 2
  let L₂ := -c₂ / (fBar - r / eta) ^ 2
  have hfMin := (minStableSaturation_lt_div_eta hlamBar.le hmu hr heta₀ heta₁).ne'
  have hd_left_real :
      HasDerivAt (operatorSaturationReal c₀ c₂ r eta mu fBar lamBar) L₁ (r / eta) := by
    change HasDerivAt _ (c₀ * lamBar * eta / mu ^ 2 - c₂ / (fBar - r / eta) ^ 2) _
    rw [← operatorSaturationDeriv_at_div_eta hlamBar hmu hr heta₀ heta₁ hfBar]
    exact hasDerivAt_operatorSaturationReal hmu.ne' (by positivity) hfMin hfBar
  have hd_left : HasDerivWithinAt g L₁ (Set.Iio (r / eta)) (r / eta) :=
    hd_left_real.hasDerivWithinAt.congr
      (fun x hx ↦ operatorSaturationFinite_eq_operatorSaturationReal_of_le heta₀ hx.le)
      (operatorSaturationFinite_eq_operatorSaturationReal_of_le heta₀ le_rfl)
  have hd_right : HasDerivWithinAt g L₂ (Set.Ioi (r / eta)) (r / eta) :=
    (hasDerivAt_inv_sub_const (c := -c₂) hfBar).hasDerivWithinAt.congr
      (fun x hx ↦ operatorSaturationFinite_of_ge
        (by linarith [(div_lt_iff₀ heta₀).mp (Set.mem_Ioi.mp hx)]))
      (operatorSaturationFinite_of_ge (by rw [mul_div_cancel₀ _ heta₀.ne']))
  have h1 : deriv g (r / eta) = L₁ :=
    (hd.derivWithin (uniqueDiffWithinAt_Iio (r / eta))).symm.trans
      (hd_left.derivWithin (uniqueDiffWithinAt_Iio (r / eta)))
  have h2 : deriv g (r / eta) = L₂ :=
    (hd.derivWithin (uniqueDiffWithinAt_Ioi (r / eta))).symm.trans
      (hd_right.derivWithin (uniqueDiffWithinAt_Ioi (r / eta)))
  have heq : L₁ = L₂ := h1.symm.trans h2
  have hpos : 0 < c₀ * lamBar * eta / mu ^ 2 := by positivity
  dsimp only [L₁, L₂] at heq; rw [neg_div] at heq; linarith

private theorem not_hasDerivAt_operatorSaturationFinite_fBar {c₀ c₂ r eta mu fBar lamBar L : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₂ : 0 < c₂) (hlamBar : 0 ≤ lamBar) (hmu : 0 < mu) (heta₀ : 0 ≤ eta)
    (hfMin : minStableSaturation lamBar mu r eta < fBar) :
    ¬ HasDerivAt (operatorSaturationFinite c₀ c₂ r eta mu fBar lamBar) L fBar := by
  intro hd
  let g := operatorSaturationFinite c₀ c₂ r eta mu fBar lamBar
  let fMin := minStableSaturation lamBar mu r eta
  have hgt_ev : ∀ᶠ x in nhdsWithin fBar (Set.Iio fBar), g fBar - 1 < g x :=
    hd.continuousAt.continuousWithinAt.eventually (Ioi_mem_nhds (by linarith))
  let K := max 1 (2 - g fBar)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ := min ((fBar - fMin) / 2) (c₂ / K)
  have hδ : 0 < δ := lt_min (by dsimp only [fMin]; linarith) (div_pos hc₂ hK)
  obtain ⟨x, hx_gt, hx_Ioo⟩ :=
    (hgt_ev.and (Ioo_mem_nhdsLT (by linarith : fBar - δ < fBar))).exists
  have hx_fMin : fMin < x := by
    have := (by linarith [hx_Ioo.1] : fBar - x < δ).trans_le (min_le_left _ _); linarith
  have hx_sub_lt : fBar - x < c₂ / K :=
    (by linarith [hx_Ioo.1] : fBar - x < δ).trans_le (min_le_right _ _)
  have hcost_gt : K < c₂ / (fBar - x) := by
    rw [lt_div_iff₀ (sub_pos.mpr hx_Ioo.2)]; linarith [(lt_div_iff₀ hK).mp hx_sub_lt]
  have hgx_le : g x ≤ -(c₂ / (fBar - x)) := by
    dsimp only [g]; rw [operatorSaturationFinite_def]; split_ifs with hle
    · rw [neg_div]
    · rw [operatorSaturationReal_def]
      nlinarith [meanQueueFormula_nonneg hlamBar hmu (not_le.mp hle).le
        ((minStableSaturation_lt_iff_stable hlamBar hmu heta₀).mp hx_fMin)]
  linarith [le_max_right 1 (2 - g fBar)]

private theorem not_hasDerivAt_operatorSaturationFinite_zero_of_ge_div_eta
    {c₀ c₂ r eta mu fBar lamBar f : ℝ} (hc₀ : 0 < c₀) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar)
    (hmu : 0 < mu) (hr : 0 < r) (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (hge : r / eta ≤ f) (hf_lt : f < fBar) :
    ¬ HasDerivAt (operatorSaturationFinite c₀ c₂ r eta mu fBar lamBar) 0 f := by
  intro hd; rcases eq_or_lt_of_le hge with rfl | hgt_div
  · exact not_differentiableAt_operatorSaturationFinite_div_eta hc₀ hlamBar hmu hr heta₀ heta₁
      hf_lt.ne hd.differentiableAt
  · have hd_under : HasDerivAt (fun x ↦ -c₂ / (fBar - x)) 0 f := by
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hgt_div] with x hx
      exact (operatorSaturationFinite_of_ge
        (by linarith [(div_lt_iff₀ heta₀).mp (Set.mem_Ioi.mp hx)])).symm
    have hzero := (hasDerivAt_inv_sub_const (c := -c₂) hf_lt.ne).unique hd_under
    linarith [div_neg_of_neg_of_pos (neg_neg_of_pos hc₂) (sq_pos_of_pos (sub_pos.mpr hf_lt))]

/-- In the high-demand regime $\eta \bar{f} \le r$, `optimalSaturation` lies below $r / \eta$. -/
theorem optimalSaturation_lt_div_eta_of_le {c₀ c₂ lamBar mu fBar r eta : ℝ} (hc₀ : 0 < c₀)
    (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar) (hmu : 0 < mu) (hr : 0 < r) (heta₀ : 0 < eta)
    (heta₁ : eta < 1) (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar))
    (hle : eta * fBar ≤ r) :
    optimalSaturation c₀ c₂ lamBar mu fBar r eta < r / eta :=
  (optimalSaturation_lt_div_eta_iff hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab).mpr fun hlt ↦
    absurd hlt (not_lt.mpr hle)

/-- In the high-demand regime $\eta \bar{f} \le r$, `operatorSaturationFinite` agrees with
`operatorSaturationReal` on $(\mathrm{minStableSaturation}, \bar{f})$. -/
theorem eqOn_operatorSaturationFinite_operatorSaturationReal_of_le {c₀ c₂ r eta mu fBar lam : ℝ}
    (heta₀ : 0 < eta) (hle : eta * fBar ≤ r) :
    Set.EqOn (operatorSaturationFinite c₀ c₂ r eta mu fBar lam)
      (operatorSaturationReal c₀ c₂ r eta mu fBar lam)
      (Set.Ioo (minStableSaturation lam mu r eta) fBar) := fun f hf ↦
  operatorSaturationFinite_eq_operatorSaturationReal_of_le heta₀
    (hf.2.le.trans ((le_div_iff₀ heta₀).mpr (by linarith)))

/-- When $\mathrm{optimalSaturation} < r / \eta$, `operatorSaturationFinite` has derivative $0$ at
`optimalSaturation`. -/
theorem hasDerivAt_operatorSaturationFinite_optimalSaturation {c₀ c₂ lamBar mu fBar r eta : ℝ}
    (hc₀ : 0 < c₀) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar) (hmu : 0 < mu) (hr : 0 < r)
    (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar))
    (hkink : r < eta * fBar → c₀ * lamBar * eta / mu ^ 2 * (fBar - r / eta) ^ 2 < c₂) :
    HasDerivAt (operatorSaturationFinite c₀ c₂ r eta mu fBar lamBar) 0
      (optimalSaturation c₀ c₂ lamBar mu fBar r eta) := by
  let fHat := optimalSaturation c₀ c₂ lamBar mu fBar r eta
  have hfHat := optimalSaturation_mem_Ioo hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
  have hlt_div : fHat < r / eta :=
    (optimalSaturation_lt_div_eta_iff hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab).mpr hkink
  have hd_real : HasDerivAt (operatorSaturationReal c₀ c₂ r eta mu fBar lamBar) 0 fHat := by
    rw [← operatorSaturationDeriv_optimalSaturation hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab]
    exact hasDerivAt_operatorSaturationReal hmu.ne' (by positivity) hfHat.1.ne' hfHat.2.ne
  refine hd_real.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Iio.mem_nhds hlt_div] with x hx
  exact operatorSaturationFinite_eq_operatorSaturationReal_of_le heta₀ hx.le

/-- Vanishing derivative `deriv (operatorSaturationFinite ...) (optimalSaturation ...) = 0` above
the kink threshold. -/
theorem deriv_operatorSaturationFinite_optimalSaturation {c₀ c₂ lamBar mu fBar r eta : ℝ}
    (hc₀ : 0 < c₀) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar) (hmu : 0 < mu) (hr : 0 < r)
    (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar))
    (hkink : r < eta * fBar → c₀ * lamBar * eta / mu ^ 2 * (fBar - r / eta) ^ 2 < c₂) :
    deriv (operatorSaturationFinite c₀ c₂ r eta mu fBar lamBar)
      (optimalSaturation c₀ c₂ lamBar mu fBar r eta) = 0 :=
  (hasDerivAt_operatorSaturationFinite_optimalSaturation hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
    hkink).deriv

/-- In the high-demand regime $\eta \bar{f} \le r$, `deriv (operatorSaturationFinite ...)` vanishes
at `optimalSaturation`. -/
theorem deriv_operatorSaturationFinite_optimalSaturation_of_le {c₀ c₂ lamBar mu fBar r eta : ℝ}
    (hc₀ : 0 < c₀) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar) (hmu : 0 < mu) (hr : 0 < r)
    (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar)) (hle : eta * fBar ≤ r) :
    deriv (operatorSaturationFinite c₀ c₂ r eta mu fBar lamBar)
      (optimalSaturation c₀ c₂ lamBar mu fBar r eta) = 0 :=
  deriv_operatorSaturationFinite_optimalSaturation hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
    fun hlt ↦ absurd hlt (not_lt.mpr hle)

/-- When $\frac{c_0 \bar{\lambda} \eta}{\mu^2}(\bar{f} - r / \eta)^2 < c_2$, `optimalSaturation`
lies in $(\mathrm{minStableSaturation}, r / \eta)$. -/
theorem optimalSaturation_mem_Ioo_div_eta_of_lt {c₀ c₂ lamBar mu fBar r eta : ℝ} (hc₀ : 0 < c₀)
    (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar) (hmu : 0 < mu) (hr : 0 < r) (heta₀ : 0 < eta)
    (heta₁ : eta < 1) (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar))
    (hc₂_gt : c₀ * lamBar * eta / mu ^ 2 * (fBar - r / eta) ^ 2 < c₂) :
    optimalSaturation c₀ c₂ lamBar mu fBar r eta ∈
      Set.Ioo (minStableSaturation lamBar mu r eta) (r / eta) :=
  ⟨(optimalSaturation_mem_Ioo hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab).1,
    (optimalSaturation_lt_div_eta_iff hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab).mpr fun _ ↦ hc₂_gt⟩

/-- Exact stationary-point characterization on `(minStableSaturation, fBar]`. -/
theorem hasDerivAt_operatorSaturationFinite_zero_iff_eq_optimalSaturation
    {c₀ c₂ lamBar mu fBar r eta f : ℝ} (hc₀ : 0 < c₀) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar)
    (hmu : 0 < mu) (hr : 0 < r) (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar))
    (hkink : r < eta * fBar → c₀ * lamBar * eta / mu ^ 2 * (fBar - r / eta) ^ 2 < c₂)
    (hf : f ∈ Set.Ioc (minStableSaturation lamBar mu r eta) fBar) :
    HasDerivAt (operatorSaturationFinite c₀ c₂ r eta mu fBar lamBar) 0 f ↔
      f = optimalSaturation c₀ c₂ lamBar mu fBar r eta := by
  refine ⟨fun hd ↦ ?_, fun h ↦ h ▸
    hasDerivAt_operatorSaturationFinite_optimalSaturation hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
      hkink⟩
  have hfMin_lt := (minStableSaturation_lt_iff_stable hlamBar.le hmu heta₀.le).mpr hstab
  rcases eq_or_lt_of_le hf.2 with rfl | hf_lt
  · exact False.elim
      (not_hasDerivAt_operatorSaturationFinite_fBar hc₀.le hc₂ hlamBar.le hmu heta₀.le hfMin_lt hd)
  rcases lt_or_ge f (r / eta) with hlt_div | hge_div
  · have hd_real : HasDerivAt (operatorSaturationReal c₀ c₂ r eta mu fBar lamBar) 0 f := by
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds hlt_div] with x hx
      exact (operatorSaturationFinite_eq_operatorSaturationReal_of_le heta₀ hx.le).symm
    exact eq_optimalSaturation_of_deriv_eq_zero hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
      ⟨hf.1, hf_lt⟩ hd_real.deriv
  · exact False.elim (not_hasDerivAt_operatorSaturationFinite_zero_of_ge_div_eta hc₀ hc₂ hlamBar
      hmu hr heta₀ heta₁ hge_div hf_lt hd)

/-- Strict unique global maximization of `operatorSaturationUtility ... lamBar` on $[0, \bar{f}]$
at `optimalSaturation` above the kink threshold. -/
theorem operatorSaturationUtility_lt_optimalSaturation {c₀ c₂ lamBar mu fBar r eta f : ℝ}
    (hc₀ : 0 < c₀) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar) (hmu : 0 < mu) (hr : 0 < r)
    (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar))
    (hkink : r < eta * fBar → c₀ * lamBar * eta / mu ^ 2 * (fBar - r / eta) ^ 2 < c₂)
    (hf : f ∈ Set.Icc 0 fBar) (hne : f ≠ optimalSaturation c₀ c₂ lamBar mu fBar r eta) :
    operatorSaturationUtility c₀ c₂ r eta mu fBar lamBar f <
      operatorSaturationUtility c₀ c₂ r eta mu fBar lamBar
        (optimalSaturation c₀ c₂ lamBar mu fBar r eta) := by
  let fMin := minStableSaturation lamBar mu r eta
  let fHat := optimalSaturation c₀ c₂ lamBar mu fBar r eta
  have hfHat := optimalSaturation_mem_Ioo hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
  have hlt_div : fHat < r / eta :=
    (optimalSaturation_lt_div_eta_iff hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab).mpr hkink
  have hHat_val := operatorSaturationUtility_eq_coe_operatorSaturationFinite (c₀ := c₀) (c₂ := c₂)
    hr.le hlamBar.le hmu heta₀.le hfHat
  rcases le_or_gt f fMin with hle_min | hgt_min
  · rw [operatorSaturationUtility_eq_bot_of_le_minStableSaturation hc₀ hlamBar.le hmu hr heta₀
      heta₁ hle_min, hHat_val]; exact EReal.bot_lt_coe _
  rcases eq_or_lt_of_le hf.2 with rfl | hf_lt
  · rw [operatorSaturationUtility_eq_bot_of_ge le_rfl, hHat_val]; exact EReal.bot_lt_coe _
  rw [operatorSaturationUtility_eq_coe_operatorSaturationFinite hr.le hlamBar.le hmu heta₀.le
    ⟨hgt_min, hf_lt⟩, hHat_val, EReal.coe_lt_coe_iff,
    operatorSaturationFinite_eq_operatorSaturationReal_of_le heta₀ hlt_div.le]
  rcases le_or_gt f (r / eta) with hle_div | hgt_div
  · rw [operatorSaturationFinite_eq_operatorSaturationReal_of_le heta₀ hle_div]
    exact operatorSaturationReal_lt_at_optimalSaturation hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
      ⟨hgt_min, hf_lt⟩ hne
  · have hdiv_lt_fBar : r / eta < fBar := hgt_div.trans hf_lt
    have hdiv_mem : r / eta ∈ Set.Ioo fMin fBar :=
      ⟨minStableSaturation_lt_div_eta hlamBar.le hmu hr heta₀ heta₁, hdiv_lt_fBar⟩
    calc operatorSaturationFinite c₀ c₂ r eta mu fBar lamBar f
        < operatorSaturationFinite c₀ c₂ r eta mu fBar lamBar (r / eta) :=
          strictAntiOn_operatorSaturationFinite_Ico_div_eta hc₂ heta₀ ⟨le_rfl, hdiv_lt_fBar⟩
            ⟨hgt_div.le, hf_lt⟩ hgt_div
      _ = operatorSaturationReal c₀ c₂ r eta mu fBar lamBar (r / eta) :=
          operatorSaturationFinite_eq_operatorSaturationReal_of_le heta₀ le_rfl
      _ < operatorSaturationReal c₀ c₂ r eta mu fBar lamBar fHat :=
          operatorSaturationReal_lt_at_optimalSaturation hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
            hdiv_mem hlt_div.ne'

/-- Non-strict global maximization of `operatorSaturationUtility ... lamBar` on $[0, \bar{f}]$ at
`optimalSaturation` above the kink threshold. -/
theorem operatorSaturationUtility_le_optimalSaturation {c₀ c₂ lamBar mu fBar r eta f : ℝ}
    (hc₀ : 0 < c₀) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar) (hmu : 0 < mu) (hr : 0 < r)
    (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar))
    (hkink : r < eta * fBar → c₀ * lamBar * eta / mu ^ 2 * (fBar - r / eta) ^ 2 < c₂)
    (hf : f ∈ Set.Icc 0 fBar) :
    operatorSaturationUtility c₀ c₂ r eta mu fBar lamBar f ≤
      operatorSaturationUtility c₀ c₂ r eta mu fBar lamBar
        (optimalSaturation c₀ c₂ lamBar mu fBar r eta) := by
  rcases eq_or_ne f (optimalSaturation c₀ c₂ lamBar mu fBar r eta) with rfl | hne
  · exact le_rfl
  · exact (operatorSaturationUtility_lt_optimalSaturation hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
      hkink hf hne).le

/-- Strict increase of `operatorSaturationFinite` on $(\mathrm{minStableSaturation}, r / \eta]$ at
or below the kink threshold. -/
theorem strictMonoOn_operatorSaturationFinite_Ioc_div_eta {c₀ c₂ lamBar mu fBar r eta : ℝ}
    (hc₀ : 0 < c₀) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar) (hmu : 0 < mu) (hr : 0 < r)
    (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar)) (hrlt : r < eta * fBar)
    (hc₂_le : c₂ ≤ c₀ * lamBar * eta / mu ^ 2 * (fBar - r / eta) ^ 2) :
    StrictMonoOn (operatorSaturationFinite c₀ c₂ r eta mu fBar lamBar)
      (Set.Ioc (minStableSaturation lamBar mu r eta) (r / eta)) := by
  have hge_hat : r / eta ≤ optimalSaturation c₀ c₂ lamBar mu fBar r eta := by
    by_contra hlt; linarith [(optimalSaturation_lt_div_eta_iff hc₀ hc₂ hlamBar hmu hr heta₀ heta₁
      hstab).mp (not_le.mp hlt) hrlt]
  have hmono_real := strictMonoOn_operatorSaturationReal_Ioc_optimalSaturation hc₀ hc₂ hlamBar hmu
    hr heta₀ heta₁ hstab
  intro f₁ hf₁ f₂ hf₂ hlt
  change operatorSaturationFinite c₀ c₂ r eta mu fBar lamBar f₁ <
    operatorSaturationFinite c₀ c₂ r eta mu fBar lamBar f₂
  rw [operatorSaturationFinite_eq_operatorSaturationReal_of_le heta₀ hf₁.2,
    operatorSaturationFinite_eq_operatorSaturationReal_of_le heta₀ hf₂.2]
  exact hmono_real ⟨hf₁.1, hf₁.2.trans hge_hat⟩ ⟨hf₂.1, hf₂.2.trans hge_hat⟩ hlt

/-- Absence of stationary points of `operatorSaturationFinite` on
$(\mathrm{minStableSaturation}, \bar{f})$ when $r < \eta \bar{f}$ and $c_2$ is at or below the kink
threshold. -/
theorem not_hasDerivAt_operatorSaturationFinite_zero_of_le_threshold
    {c₀ c₂ lamBar mu fBar r eta f : ℝ} (hc₀ : 0 < c₀) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar)
    (hmu : 0 < mu) (hr : 0 < r) (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar)) (hrlt : r < eta * fBar)
    (hc₂_le : c₂ ≤ c₀ * lamBar * eta / mu ^ 2 * (fBar - r / eta) ^ 2)
    (hf : f ∈ Set.Ioo (minStableSaturation lamBar mu r eta) fBar) :
    ¬ HasDerivAt (operatorSaturationFinite c₀ c₂ r eta mu fBar lamBar) 0 f := by
  intro hd
  have hge_hat : r / eta ≤ optimalSaturation c₀ c₂ lamBar mu fBar r eta := by
    by_contra hlt; linarith [(optimalSaturation_lt_div_eta_iff hc₀ hc₂ hlamBar hmu hr heta₀ heta₁
      hstab).mp (not_le.mp hlt) hrlt]
  rcases lt_or_ge f (r / eta) with hlt_div | hge_div
  · have hd_real : HasDerivAt (operatorSaturationReal c₀ c₂ r eta mu fBar lamBar) 0 f := by
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds hlt_div] with x hx
      exact (operatorSaturationFinite_eq_operatorSaturationReal_of_le heta₀ hx.le).symm
    linarith [eq_optimalSaturation_of_deriv_eq_zero hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
      hf hd_real.deriv]
  · exact not_hasDerivAt_operatorSaturationFinite_zero_of_ge_div_eta hc₀ hc₂ hlamBar hmu hr heta₀
      heta₁ hge_div hf.2 hd

/-- Strict unique maximization of `operatorSaturationUtility ... lamBar` on $[0, \bar{f}]$ at the
kink $f = r / \eta$ when $r < \eta \bar{f}$ and $c_2$ is at or below the kink threshold. -/
theorem operatorSaturationUtility_lt_div_eta_of_le_threshold {c₀ c₂ lamBar mu fBar r eta f : ℝ}
    (hc₀ : 0 < c₀) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar) (hmu : 0 < mu) (hr : 0 < r)
    (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar)) (hrlt : r < eta * fBar)
    (hc₂_le : c₂ ≤ c₀ * lamBar * eta / mu ^ 2 * (fBar - r / eta) ^ 2)
    (hf : f ∈ Set.Icc 0 fBar) (hne : f ≠ r / eta) :
    operatorSaturationUtility c₀ c₂ r eta mu fBar lamBar f <
      operatorSaturationUtility c₀ c₂ r eta mu fBar lamBar (r / eta) := by
  let fMin := minStableSaturation lamBar mu r eta
  have hdiv_lt : r / eta < fBar := (div_lt_iff₀ heta₀).mpr (by linarith)
  have hdiv_mem : r / eta ∈ Set.Ioo fMin fBar :=
    ⟨minStableSaturation_lt_div_eta hlamBar.le hmu hr heta₀ heta₁, hdiv_lt⟩
  have hdiv_val := operatorSaturationUtility_eq_coe_operatorSaturationFinite (c₀ := c₀) (c₂ := c₂)
    hr.le hlamBar.le hmu heta₀.le hdiv_mem
  rcases le_or_gt f fMin with hle_min | hgt_min
  · rw [operatorSaturationUtility_eq_bot_of_le_minStableSaturation hc₀ hlamBar.le hmu hr heta₀
      heta₁ hle_min, hdiv_val]; exact EReal.bot_lt_coe _
  rcases eq_or_lt_of_le hf.2 with rfl | hf_lt
  · rw [operatorSaturationUtility_eq_bot_of_ge le_rfl, hdiv_val]; exact EReal.bot_lt_coe _
  rw [operatorSaturationUtility_eq_coe_operatorSaturationFinite hr.le hlamBar.le hmu heta₀.le
    ⟨hgt_min, hf_lt⟩, hdiv_val, EReal.coe_lt_coe_iff]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_operatorSaturationFinite_Ioc_div_eta hc₀ hc₂ hlamBar hmu hr heta₀ heta₁
      hstab hrlt hc₂_le ⟨hgt_min, hlt.le⟩ ⟨hdiv_mem.1, le_rfl⟩ hlt
  · exact strictAntiOn_operatorSaturationFinite_Ico_div_eta hc₂ heta₀ ⟨le_rfl, hdiv_lt⟩
      ⟨hgt.le, hf_lt⟩ hgt

/-! ### Section III-B: Pure-Strategy Nash Equilibrium Characterization (Theorem 1) -/

/-- Equivalence between peak-attack stability and solved quotient form when $\eta \bar{f} < r$. -/
theorem saturationPeakStability_iff_of_lt {lamBar mu fBar r eta : ℝ} (hlt : eta * fBar < r) :
    ((lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar)) ↔
      lamBar < mu * (r - fBar) / -(r - eta * fBar) := by
  have hnum : mu * (r - fBar) = -(mu * (fBar - r)) := by ring
  rw [hnum, neg_div_neg_eq, lt_div_iff₀ (sub_pos.mpr hlt)]; constructor <;> intro h <;> linarith

/-- Equivalence between the displayed marginal-attack-cost bound and $c_1 \bar{\lambda} \le c_0
\mathrm{meanQueueFormula}(r, \bar{\lambda}, \mu, \widehat{f}, \eta \widehat{f})$. -/
theorem saturationAttackThreshold_iff_meanQueueFormula {c₀ c₁ lamBar mu r eta fHat : ℝ}
    (hlamBar : 0 < lamBar) :
    c₁ ≤ c₀ * (eta * fHat - fHat) * (r - eta * fHat) /
        (mu * (lamBar * (r - eta * fHat) + mu * (r - fHat))) ↔
      c₁ * lamBar ≤ c₀ * meanQueueFormula r lamBar mu fHat (eta * fHat) := by
  have hid : (c₀ * (eta * fHat - fHat) * (r - eta * fHat) /
        (mu * (lamBar * (r - eta * fHat) + mu * (r - fHat)))) * lamBar =
      c₀ * meanQueueFormula r lamBar mu fHat (eta * fHat) := by
    rw [meanQueueFormula_def, div_mul_div_comm, mul_div_assoc', ← mul_div_right_comm]
    congr 1; ring
  rw [← mul_le_mul_iff_left₀ hlamBar, hid]

/-- Sharp general characterization of `IsSaturationNashEquilibrium` across all positive inflow
rates $r > 0$: $(\lambda^*, f^*)$ is a pure-strategy Nash equilibrium if and only if peak-attack
stability holds, $c_2$ exceeds the kink threshold when $r < \eta \bar{f}$, $c_1$ satisfies the
upper threshold at $\widehat{f}$, $\lambda^* = \bar{\lambda}$, and $f^* = \widehat{f}$. -/
theorem isSaturationNashEquilibrium_iff {c₀ c₁ c₂ lamBar mu fBar r eta lamStar fStar : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar) (hmu : 0 < mu)
    (hr : 0 < r) (heta₀ : 0 < eta) (heta₁ : eta < 1) :
    IsSaturationNashEquilibrium c₀ c₁ c₂ lamBar mu fBar r eta lamStar fStar ↔
      let fHat := optimalSaturation c₀ c₂ lamBar mu fBar r eta
      (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar) ∧
      (r < eta * fBar → c₀ * lamBar * eta / mu ^ 2 * (fBar - r / eta) ^ 2 < c₂) ∧
      c₁ ≤ c₀ * (eta * fHat - fHat) * (r - eta * fHat) /
        (mu * (lamBar * (r - eta * fHat) + mu * (r - fHat))) ∧
      lamStar = lamBar ∧ fStar = fHat := by
  let fHat := optimalSaturation c₀ c₂ lamBar mu fBar r eta
  constructor
  · intro hNE
    rw [isSaturationNashEquilibrium_iff_unilateral] at hNE
    rcases hNE with ⟨hlam_mem, hf_mem, hfin, hAtt, hSO⟩
    have hrfStar : r < fStar := by
      rcases meanQueueLength_ne_top_iff.mp hfin with ⟨_, hle⟩ | ⟨hf'r, _, _, hstab_star⟩
      · nlinarith [pos_of_mul_pos_right (hr.trans_le hle) heta₀.le]
      · exact sub_pos.mp (pos_of_mul_pos_right (by nlinarith [hlam_mem.1] : 0 < mu * (fStar - r))
          hmu.le)
    have hlamStar_pos : 0 < lamStar := by
      rcases eq_or_lt_of_le hlam_mem.1 with rfl | hpos
      · let fMid := (r + fStar) / 2
        have hfMid_mem : fMid ∈ Set.Icc 0 fBar :=
          ⟨by dsimp only [fMid]; linarith, by dsimp only [fMid]; linarith [hf_mem.2]⟩
        have hfMid_lt : fMid < fStar := by dsimp only [fMid]; linarith
        have hu0 : ∀ f, r < f → f < fBar →
            operatorSaturationUtility c₀ c₂ r eta mu fBar 0 f =
              ((-(c₂ / (fBar - f)) : ℝ) : EReal) := fun f hrf hfb ↦ by
          rw [operatorSaturationUtility_def, meanQueueLength_zero_lam hr.le hrf hmu,
            saturationTechCost_of_lt hfb, mul_zero, neg_zero, zero_sub, EReal.coe_neg]
        have hbr := hSO fMid hfMid_mem
        rw [hu0 fMid (by dsimp only [fMid]; linarith) (hfMid_lt.trans hf_mem.2),
          hu0 fStar hrfStar hf_mem.2, EReal.coe_le_coe_iff, neg_le_neg_iff] at hbr
        have hlt_cost : c₂ / (fBar - fMid) < c₂ / (fBar - fStar) :=
          div_lt_div_of_pos_left hc₂ (sub_pos.mpr hf_mem.2) (by linarith)
        linarith
      · exact hpos
    have hf'r_star : eta * fStar < r := by
      by_contra hge
      have hle := not_lt.mp hge
      have hbr := hAtt 0 ⟨le_rfl, hlamBar.le⟩
      rw [attackerSaturationUtility_of_le hr.le hle, attackerSaturationUtility_of_le hr.le hle,
        mul_zero, neg_zero, EReal.coe_le_coe_iff] at hbr
      nlinarith
    have hstab_star : (lamStar + mu) * r < mu * fStar + lamStar * (eta * fStar) := by
      rcases meanQueueLength_ne_top_iff.mp hfin with ⟨_, hle⟩ | ⟨_, _, _, hst⟩
      · linarith
      · exact hst
    have hu_att_star := attackerSaturationUtility_of_stable (c₀ := c₀) (c₁ := c₁) hf'r_star
      hlam_mem.1 hmu hstab_star
    have hstab_bar_star : (lamBar + mu) * r < mu * fStar + lamBar * (eta * fStar) := by
      by_contra hge
      have htop : attackerSaturationUtility c₀ c₁ r eta mu lamBar fStar = ⊤ := by
        rw [attackerSaturationUtility_def,
          meanQueueLength_eq_top_of_unstable hf'r_star (Or.inr (Or.inr (not_lt.mp hge))),
          EReal.coe_mul_top_of_pos hc₀, EReal.top_sub_coe]
      have hbr := hAtt lamBar ⟨hlamBar.le, le_rfl⟩
      rw [htop, hu_att_star, top_le_iff] at hbr
      exact EReal.coe_ne_top _ hbr
    have hstab_peak : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar) :=
      hstab_bar_star.trans (add_lt_add (mul_lt_mul_of_pos_left hf_mem.2 hmu)
        (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hf_mem.2 heta₀) hlamBar))
    have hlam_eq : lamStar = lamBar := by
      rcases eq_or_lt_of_le hlam_mem.2 with heq | hlt
      · exact heq
      exfalso
      have hsec := meanQueueFormula_lt_div_mul_of_mem_Ioo hmu hf'r_star hrfStar
        (by linarith : lamBar * (r - eta * fStar) < mu * (fStar - r)) ⟨hlamStar_pos, hlt⟩
      have hbr0 := hAtt 0 ⟨le_rfl, hlamBar.le⟩
      rw [attackerSaturationUtility_zero_lam hr.le hrfStar hmu, hu_att_star, ← EReal.coe_zero,
        EReal.coe_le_coe_iff] at hbr0
      have hbr_bar := hAtt lamBar ⟨hlamBar.le, le_rfl⟩
      rw [attackerSaturationUtility_of_stable hf'r_star hlamBar.le hmu hstab_bar_star, hu_att_star,
        EReal.coe_le_coe_iff] at hbr_bar
      let Ubar := c₀ * meanQueueFormula r lamBar mu fStar (eta * fStar) - c₁ * lamBar
      let Ustar := c₀ * meanQueueFormula r lamStar mu fStar (eta * fStar) - c₁ * lamStar
      have hU_lt : Ustar < (lamStar / lamBar) * Ubar := by
        have hmul := mul_lt_mul_of_pos_left hsec hc₀
        have hc₁_eq : (lamStar / lamBar) * (c₁ * lamBar) = c₁ * lamStar := by
          field_simp [hlamBar.ne']
        dsimp only [Ustar, Ubar]; linarith
      have hUbar_pos : 0 < Ubar :=
        pos_of_mul_pos_right (by change 0 ≤ Ustar at hbr0; linarith)
          (div_pos hlamStar_pos hlamBar).le
      have hmul_lt : (lamStar / lamBar) * Ubar < Ubar :=
        mul_lt_of_lt_one_left hUbar_pos ((div_lt_one hlamBar).mpr hlt)
      change Ubar ≤ Ustar at hbr_bar; linarith
    rw [hlam_eq] at hSO hAtt
    have hfStar_lt_div : fStar < r / eta := (lt_div_iff₀ heta₀).mpr (by linarith)
    have hkink : r < eta * fBar → c₀ * lamBar * eta / mu ^ 2 * (fBar - r / eta) ^ 2 < c₂ := by
      intro hrlt; by_contra hle_th
      have hdiv_lt_fBar : r / eta < fBar := (div_lt_iff₀ heta₀).mpr (by linarith)
      exact not_lt_of_ge (hSO (r / eta) ⟨by positivity, hdiv_lt_fBar.le⟩)
        (operatorSaturationUtility_lt_div_eta_of_le_threshold hc₀ hc₂ hlamBar hmu hr heta₀ heta₁
          hstab_peak hrlt (not_lt.mp hle_th) ⟨hf_mem.1, hf_mem.2.le⟩ hfStar_lt_div.ne)
    have hf_eq : fStar = fHat := by
      by_contra hne
      have hfHat_Ioo := optimalSaturation_mem_Ioo hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab_peak
      have hfHat_Icc : fHat ∈ Set.Icc 0 fBar :=
        ⟨(minStableSaturation_pos hlamBar.le hmu hr heta₀.le).le.trans hfHat_Ioo.1.le,
          hfHat_Ioo.2.le⟩
      exact not_lt_of_ge (hSO fHat hfHat_Icc)
        (operatorSaturationUtility_lt_optimalSaturation hc₀ hc₂ hlamBar hmu hr heta₀ heta₁
          hstab_peak hkink ⟨hf_mem.1, hf_mem.2.le⟩ hne)
    have hbr0 := hAtt 0 ⟨le_rfl, hlamBar.le⟩
    rw [attackerSaturationUtility_zero_lam hr.le hrfStar hmu,
      attackerSaturationUtility_of_stable hf'r_star hlamBar.le hmu hstab_bar_star, ← EReal.coe_zero,
      EReal.coe_le_coe_iff, hf_eq] at hbr0
    exact ⟨hstab_peak, hkink,
      (saturationAttackThreshold_iff_meanQueueFormula hlamBar).mpr (by linarith), hlam_eq, hf_eq⟩
  · rintro ⟨hstab_peak, hkink, hc₁_cond, hlam_eq, hf_eq⟩
    rw [hlam_eq, hf_eq, isSaturationNashEquilibrium_iff_unilateral]
    have hfHat_Ioo := optimalSaturation_mem_Ioo hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab_peak
    have hfMin_pos := minStableSaturation_pos hlamBar.le hmu hr heta₀.le
    have hrfHat : r < fHat :=
      (lt_minStableSaturation hlamBar hmu hr heta₀.le heta₁).trans hfHat_Ioo.1
    have hlt_div : fHat < r / eta :=
      (optimalSaturation_lt_div_eta_iff hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab_peak).mpr hkink
    have hf'r : eta * fHat < r := by linarith [(lt_div_iff₀ heta₀).mp hlt_div]
    have hstab_fHat := (minStableSaturation_lt_iff_stable hlamBar.le hmu heta₀.le).mp hfHat_Ioo.1
    have hc₁_q := (saturationAttackThreshold_iff_meanQueueFormula hlamBar).mp hc₁_cond
    refine ⟨⟨hlamBar.le, le_rfl⟩, ⟨(hfMin_pos.trans hfHat_Ioo.1).le, hfHat_Ioo.2⟩, ?_, ?_,
      fun f hf ↦ operatorSaturationUtility_le_optimalSaturation hc₀ hc₂ hlamBar hmu hr heta₀
        heta₁ hstab_peak hkink hf⟩
    · rw [meanQueueLength_of_stable hf'r hlamBar.le hmu hstab_fHat]; exact EReal.coe_ne_top _
    · intro lam hlam
      rcases eq_or_lt_of_le hlam.1 with rfl | hlam_pos
      · rw [attackerSaturationUtility_zero_lam hr.le hrfHat hmu,
          attackerSaturationUtility_of_stable hf'r hlamBar.le hmu hstab_fHat, ← EReal.coe_zero,
          EReal.coe_le_coe_iff]; linarith
      rcases eq_or_lt_of_le hlam.2 with rfl | hlam_lt
      · exact le_rfl
      have hstab_lam : (lam + mu) * r < mu * fHat + lam * (eta * fHat) := by
        linarith [mul_le_mul_of_nonneg_right hlam.2 (sub_pos.mpr hf'r).le]
      rw [attackerSaturationUtility_of_stable hf'r hlam.1 hmu hstab_lam,
        attackerSaturationUtility_of_stable hf'r hlamBar.le hmu hstab_fHat, EReal.coe_le_coe_iff]
      have hsec := meanQueueFormula_lt_div_mul_of_mem_Ioo hmu hf'r hrfHat
        (by linarith : lamBar * (r - eta * fHat) < mu * (fHat - r)) ⟨hlam_pos, hlam_lt⟩
      have hmul := mul_lt_mul_of_pos_left hsec hc₀
      have hc₁_eq : (lam / lamBar) * (c₁ * lamBar) = c₁ * lam := by field_simp [hlamBar.ne']
      let Ubar := c₀ * meanQueueFormula r lamBar mu fHat (eta * fHat) - c₁ * lamBar
      have hle_Ubar : (lam / lamBar) * Ubar ≤ Ubar :=
        mul_le_of_le_one_left (by dsimp only [Ubar]; linarith) ((div_le_one hlamBar).mpr hlam.2)
      dsimp only [Ubar] at hle_Ubar; linarith

/-- Sharp general existence characterization of `IsSaturationNashEquilibrium` across all positive
inflow rates $r > 0$. -/
theorem exists_isSaturationNashEquilibrium_iff {c₀ c₁ c₂ lamBar mu fBar r eta : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar) (hmu : 0 < mu)
    (hr : 0 < r) (heta₀ : 0 < eta) (heta₁ : eta < 1) :
    (∃ lamStar fStar, IsSaturationNashEquilibrium c₀ c₁ c₂ lamBar mu fBar r eta lamStar fStar) ↔
      let fHat := optimalSaturation c₀ c₂ lamBar mu fBar r eta
      (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar) ∧
      (r < eta * fBar → c₀ * lamBar * eta / mu ^ 2 * (fBar - r / eta) ^ 2 < c₂) ∧
      c₁ ≤ c₀ * (eta * fHat - fHat) * (r - eta * fHat) /
        (mu * (lamBar * (r - eta * fHat) + mu * (r - fHat))) :=
  ⟨fun ⟨_, _, hNE⟩ ↦
    let h := (isSaturationNashEquilibrium_iff hc₀ hc₁ hc₂ hlamBar hmu hr heta₀ heta₁).mp hNE
    ⟨h.1, h.2.1, h.2.2.1⟩,
   fun ⟨hstab, hkink, hc₁_cond⟩ ↦ ⟨lamBar, optimalSaturation c₀ c₂ lamBar mu fBar r eta,
    (isSaturationNashEquilibrium_iff hc₀ hc₁ hc₂ hlamBar hmu hr heta₀ heta₁).mpr
      ⟨hstab, hkink, hc₁_cond, rfl, rfl⟩⟩⟩

/-- Unique existence of the pure-strategy Nash equilibrium $(\bar{\lambda}, \widehat{f})$ under the
sharp general equilibrium conditions. -/
theorem existsUnique_isSaturationNashEquilibrium {c₀ c₁ c₂ lamBar mu fBar r eta : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar) (hmu : 0 < mu)
    (hr : 0 < r) (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar))
    (hkink : r < eta * fBar → c₀ * lamBar * eta / mu ^ 2 * (fBar - r / eta) ^ 2 < c₂)
    (hc₁_cond : c₁ ≤
      let fHat := optimalSaturation c₀ c₂ lamBar mu fBar r eta
      c₀ * (eta * fHat - fHat) * (r - eta * fHat) /
        (mu * (lamBar * (r - eta * fHat) + mu * (r - fHat)))) :
    ∃! p : ℝ × ℝ, IsSaturationNashEquilibrium c₀ c₁ c₂ lamBar mu fBar r eta p.1 p.2 := by
  refine ⟨(lamBar, optimalSaturation c₀ c₂ lamBar mu fBar r eta),
    (isSaturationNashEquilibrium_iff hc₀ hc₁ hc₂ hlamBar hmu hr heta₀ heta₁).mpr
      ⟨hstab, hkink, hc₁_cond, rfl, rfl⟩, fun ⟨lamStar, fStar⟩ hNE ↦ ?_⟩
  have h := (isSaturationNashEquilibrium_iff hc₀ hc₁ hc₂ hlamBar hmu hr heta₀ heta₁).mp hNE
  exact Prod.ext h.2.2.2.1 h.2.2.2.2

/-- High-demand ($\eta \bar{f} < r$) characterization of `IsSaturationNashEquilibrium` matching the
verbatim solved-quotient inequalities. -/
theorem isSaturationNashEquilibrium_iff_of_lt {c₀ c₁ c₂ lamBar mu fBar r eta lamStar fStar : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar) (hmu : 0 < mu)
    (hfBar : 0 < fBar) (heta₀ : 0 < eta) (heta₁ : eta < 1) (hlt : eta * fBar < r) :
    IsSaturationNashEquilibrium c₀ c₁ c₂ lamBar mu fBar r eta lamStar fStar ↔
      let fHat := optimalSaturation c₀ c₂ lamBar mu fBar r eta
      lamBar < mu * (r - fBar) / -(r - eta * fBar) ∧
      c₁ ≤ c₀ * (eta * fHat - fHat) * (r - eta * fHat) /
        (mu * (lamBar * (r - eta * fHat) + mu * (r - fHat))) ∧
      lamStar = lamBar ∧ fStar = fHat := by
  rw [isSaturationNashEquilibrium_iff hc₀ hc₁ hc₂ hlamBar hmu
    ((mul_pos heta₀ hfBar).trans hlt) heta₀ heta₁]
  dsimp only; rw [saturationPeakStability_iff_of_lt hlt]
  exact ⟨fun ⟨h1a, _, h1b, heq⟩ ↦ ⟨h1a, h1b, heq⟩,
    fun ⟨h1a, h1b, heq⟩ ↦ ⟨h1a, fun hgt ↦ absurd hgt (not_lt.mpr hlt.le), h1b, heq⟩⟩

/-- High-demand ($\eta \bar{f} < r$) existence characterization of `IsSaturationNashEquilibrium`
matching the verbatim solved-quotient inequalities. -/
theorem exists_isSaturationNashEquilibrium_iff_of_lt {c₀ c₁ c₂ lamBar mu fBar r eta : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar) (hmu : 0 < mu)
    (hfBar : 0 < fBar) (heta₀ : 0 < eta) (heta₁ : eta < 1) (hlt : eta * fBar < r) :
    (∃ lamStar fStar, IsSaturationNashEquilibrium c₀ c₁ c₂ lamBar mu fBar r eta lamStar fStar) ↔
      let fHat := optimalSaturation c₀ c₂ lamBar mu fBar r eta
      lamBar < mu * (r - fBar) / -(r - eta * fBar) ∧
      c₁ ≤ c₀ * (eta * fHat - fHat) * (r - eta * fHat) /
        (mu * (lamBar * (r - eta * fHat) + mu * (r - fHat))) := by
  rw [exists_isSaturationNashEquilibrium_iff hc₀ hc₁ hc₂ hlamBar hmu
    ((mul_pos heta₀ hfBar).trans hlt) heta₀ heta₁]
  dsimp only; rw [saturationPeakStability_iff_of_lt hlt]
  exact ⟨fun ⟨h1a, _, h1b⟩ ↦ ⟨h1a, h1b⟩,
    fun ⟨h1a, h1b⟩ ↦ ⟨h1a, fun hgt ↦ absurd hgt (not_lt.mpr hlt.le), h1b⟩⟩

/-- Unique existence of the pure-strategy Nash equilibrium $(\bar{\lambda}, \widehat{f})$ in the
high-demand regime $\eta \bar{f} < r$. -/
theorem existsUnique_isSaturationNashEquilibrium_of_lt {c₀ c₁ c₂ lamBar mu fBar r eta : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar) (hmu : 0 < mu)
    (hfBar : 0 < fBar) (heta₀ : 0 < eta) (heta₁ : eta < 1) (hlt : eta * fBar < r)
    (h1a : lamBar < mu * (r - fBar) / -(r - eta * fBar))
    (h1b : c₁ ≤
      let fHat := optimalSaturation c₀ c₂ lamBar mu fBar r eta
      c₀ * (eta * fHat - fHat) * (r - eta * fHat) /
        (mu * (lamBar * (r - eta * fHat) + mu * (r - fHat)))) :
    ∃! p : ℝ × ℝ, IsSaturationNashEquilibrium c₀ c₁ c₂ lamBar mu fBar r eta p.1 p.2 :=
  existsUnique_isSaturationNashEquilibrium hc₀ hc₁ hc₂ hlamBar hmu
    ((mul_pos heta₀ hfBar).trans hlt) heta₀ heta₁
    ((saturationPeakStability_iff_of_lt hlt).mpr h1a)
    (fun hgt ↦ absurd hgt (not_lt.mpr hlt.le)) h1b

/-! ### Comparative-Cost Regimes and Concrete Rational Benchmarks -/

/-- Strict decrease of `optimalSaturation` as a function of the technological cost parameter
$c_2 \in (0, \infty)$. -/
theorem strictAntiOn_optimalSaturation_techCost {c₀ lamBar mu fBar r eta : ℝ} (hc₀ : 0 < c₀)
    (hlamBar : 0 < lamBar) (hmu : 0 < mu) (hr : 0 < r) (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar)) :
    StrictAntiOn (fun c₂ ↦ optimalSaturation c₀ c₂ lamBar mu fBar r eta) (Set.Ioi 0) := by
  intro c₂ hc₂ c₂' hc₂' hlt; rw [Set.mem_Ioi] at hc₂ hc₂'
  let f₁ := optimalSaturation c₀ c₂ lamBar mu fBar r eta
  let f₂ := optimalSaturation c₀ c₂' lamBar mu fBar r eta
  have hf₁ := optimalSaturation_mem_Ioo hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
  have hf₂ := optimalSaturation_mem_Ioo hc₀ hc₂' hlamBar hmu hr heta₀ heta₁ hstab
  have hz₁ := operatorSaturationDeriv_optimalSaturation hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
  have hz₂ := operatorSaturationDeriv_optimalSaturation hc₀ hc₂' hlamBar hmu hr heta₀ heta₁ hstab
  have hd_lt : operatorSaturationDeriv c₀ c₂' r eta mu fBar lamBar f₁ <
      operatorSaturationDeriv c₀ c₂' r eta mu fBar lamBar f₂ := by
    rw [hz₂, ← hz₁, operatorSaturationDeriv_def, operatorSaturationDeriv_def]
    linarith [div_lt_div_of_pos_right hlt (sq_pos_of_pos (sub_pos.mpr hf₁.2))]
  have hanti := strictAntiOn_operatorSaturationDeriv (c₀ := c₀) (c₂ := c₂') (r := r) (fBar := fBar)
    hc₀.le hc₂' hlamBar.le hmu heta₀.le
  by_contra hge; linarith [hanti.antitoneOn hf₁ hf₂ (not_lt.mp hge)]

/-- Comparative-cost regime (low attacking cost $c_1$): for fixed $c_2 > 0$ (above the kink
threshold when $r < \eta \bar{f}$) under peak-attack stability, there exists $C_1 > 0$ such that a
pure-strategy Nash equilibrium exists for every $0 < c_1 \le C_1$. -/
theorem exists_isSaturationNashEquilibrium_of_small_attack_cost {c₀ c₂ lamBar mu fBar r eta : ℝ}
    (hc₀ : 0 < c₀) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar) (hmu : 0 < mu) (hr : 0 < r)
    (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar))
    (hkink : r < eta * fBar → c₀ * lamBar * eta / mu ^ 2 * (fBar - r / eta) ^ 2 < c₂) :
    ∃ C₁ > 0, ∀ c₁, 0 < c₁ → c₁ ≤ C₁ →
      ∃ lamStar fStar,
        IsSaturationNashEquilibrium c₀ c₁ c₂ lamBar mu fBar r eta lamStar fStar := by
  let fHat := optimalSaturation c₀ c₂ lamBar mu fBar r eta
  have hfHat_Ioo := optimalSaturation_mem_Ioo hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
  have hlt_div : fHat < r / eta :=
    (optimalSaturation_lt_div_eta_iff hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab).mpr hkink
  have hf'r : eta * fHat < r := by linarith [(lt_div_iff₀ heta₀).mp hlt_div]
  have hq_pos := meanQueueFormula_pos hlamBar hmu hf'r
    ((minStableSaturation_lt_iff_stable hlamBar.le hmu heta₀.le).mp hfHat_Ioo.1)
  let C₁ := c₀ * (eta * fHat - fHat) * (r - eta * fHat) /
    (mu * (lamBar * (r - eta * fHat) + mu * (r - fHat)))
  have hC₁_eq : C₁ * lamBar = c₀ * meanQueueFormula r lamBar mu fHat (eta * fHat) := by
    dsimp only [C₁]; rw [meanQueueFormula_def, div_mul_div_comm, mul_div_assoc',
      ← mul_div_right_comm]; congr 1; ring
  exact ⟨C₁, pos_of_mul_pos_left (by rw [hC₁_eq]; exact mul_pos hc₀ hq_pos) hlamBar.le,
    fun c₁ hc₁ hc₁_le ↦ (exists_isSaturationNashEquilibrium_iff hc₀ hc₁ hc₂ hlamBar hmu hr heta₀
      heta₁).mpr ⟨hstab, hkink, hc₁_le⟩⟩

/-- Comparative-cost regime (high attacking cost $c_1$): for fixed $c_2 > 0$, there exists $C_1 > 0$
such that no pure-strategy Nash equilibrium exists whenever $c_1 > C_1$. -/
theorem not_exists_isSaturationNashEquilibrium_of_large_attack_cost
    {c₀ c₂ lamBar mu fBar r eta : ℝ} (hc₀ : 0 < c₀) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar)
    (hmu : 0 < mu) (hr : 0 < r) (heta₀ : 0 < eta) (heta₁ : eta < 1) :
    ∃ C₁ > 0, ∀ c₁, C₁ < c₁ →
      ¬ ∃ lamStar fStar,
        IsSaturationNashEquilibrium c₀ c₁ c₂ lamBar mu fBar r eta lamStar fStar := by
  let fHat := optimalSaturation c₀ c₂ lamBar mu fBar r eta
  let B := c₀ * (eta * fHat - fHat) * (r - eta * fHat) /
    (mu * (lamBar * (r - eta * fHat) + mu * (r - fHat)))
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun c₁ hc₁ hNE ↦ ?_⟩
  have hc₁_pos : 0 < c₁ := (lt_of_lt_of_le zero_lt_one (le_max_left 1 B)).trans hc₁
  exact not_le_of_gt ((le_max_right 1 B).trans_lt hc₁)
    ((exists_isSaturationNashEquilibrium_iff hc₀ hc₁_pos hc₂ hlamBar hmu hr heta₀ heta₁).mp
      hNE).2.2

/-- Comparative-cost regime (low technological cost $c_2$ under $0 < r < \eta \bar{f}$): whenever
$0 < c_2 \le \frac{c_0 \bar{\lambda} \eta}{\mu^2}(\bar{f} - r / \eta)^2$, no pure-strategy Nash
equilibrium exists for any attacking cost $c_1 > 0$. -/
theorem not_exists_isSaturationNashEquilibrium_of_small_tech_cost
    {c₀ c₁ c₂ lamBar mu fBar r eta : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hlamBar : 0 < lamBar) (hmu : 0 < mu) (hr : 0 < r) (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (hrlt : r < eta * fBar) (hc₂_le : c₂ ≤ c₀ * lamBar * eta / mu ^ 2 * (fBar - r / eta) ^ 2) :
    ¬ ∃ lamStar fStar,
      IsSaturationNashEquilibrium c₀ c₁ c₂ lamBar mu fBar r eta lamStar fStar := fun hNE ↦
  not_lt_of_ge hc₂_le
    (((exists_isSaturationNashEquilibrium_iff hc₀ hc₁ hc₂ hlamBar hmu hr heta₀ heta₁).mp hNE).2.1
      hrlt)

private theorem strictAntiOn_meanQueueFormula_capacity {r lam mu eta : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (heta₀ : 0 < eta) (heta₁ : eta < 1) :
    StrictAntiOn (fun f ↦ meanQueueFormula r lam mu f (eta * f))
      (Set.Ioi (minStableSaturation lam mu r eta)) := by
  have heta_den : 0 < eta * lam + mu := by positivity
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) ?_ fun x hx ↦ ?_
  · intro x hx; rw [Set.mem_Ioi, minStableSaturation_def] at hx
    exact (hasDerivAt_meanQueueFormula_capacity hmu.ne' heta_den.ne'
      hx.ne').continuousAt.continuousWithinAt
  · rw [interior_Ioi, Set.mem_Ioi, minStableSaturation_def] at hx
    rw [(hasDerivAt_meanQueueFormula_capacity hmu.ne' heta_den.ne' hx.ne').deriv]
    exact deriv_meanQueueFormula_capacity_neg hlam hmu heta₀ heta₁ hx

/-- Comparative-cost regime (high technological cost $c_2$): for any fixed attacking cost $c_1 > 0$
under peak-attack stability, there exists $C_2 > 0$ such that a pure-strategy Nash equilibrium
exists for every $c_2 \ge C_2$. -/
theorem exists_c₂_isSaturationNashEquilibrium {c₀ c₁ lamBar mu fBar r eta : ℝ} (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) (hlamBar : 0 < lamBar) (hmu : 0 < mu) (hr : 0 < r) (heta₀ : 0 < eta)
    (heta₁ : eta < 1) (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar)) :
    ∃ C₂ > 0, ∀ c₂, C₂ ≤ c₂ →
      ∃ lamStar fStar,
        IsSaturationNashEquilibrium c₀ c₁ c₂ lamBar mu fBar r eta lamStar fStar := by
  let fMin := minStableSaturation lamBar mu r eta
  have hfMin_lt_fBar := (minStableSaturation_lt_iff_stable hlamBar.le hmu heta₀.le).mpr hstab
  have hfMin_lt_div := minStableSaturation_lt_div_eta hlamBar.le hmu hr heta₀ heta₁
  let fTop := min fBar (r / eta)
  have hfMin_lt_top : fMin < fTop := lt_min hfMin_lt_fBar hfMin_lt_div
  have heta_sub : 0 < 1 - eta := sub_pos.mpr heta₁
  have heta_den : 0 < eta * lamBar + mu := by positivity
  let P := lamBar * (1 - eta) / (mu * (eta * lamBar + mu))
  have hP : 0 < P := by positivity
  let A₀ := fMin * (r - eta * fMin)
  have hA₀ : 0 < A₀ := mul_pos (minStableSaturation_pos hlamBar.le hmu hr heta₀.le)
    (by linarith [(lt_div_iff₀ heta₀).mp hfMin_lt_div])
  let A₁ := r - 2 * eta * fMin
  let L := A₁ - eta * (fTop - fMin)
  let target := max 1 (c₁ * lamBar / (c₀ * P) - L)
  have htarget : 0 < target := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ := min ((fTop - fMin) / 2) (A₀ / target)
  have hδ : 0 < δ := lt_min (by linarith) (div_pos hA₀ htarget)
  let f₁ := fMin + δ
  have hf₁_gt : fMin < f₁ := by dsimp only [f₁]; linarith
  have hf₁_lt_top : f₁ < fTop := by
    have := min_le_left ((fTop - fMin) / 2) (A₀ / target); dsimp only [f₁, δ]; linarith
  have hf₁_lt_fBar : f₁ < fBar := hf₁_lt_top.trans_le (min_le_left _ _)
  have hq_f₁ : c₁ * lamBar ≤ c₀ * meanQueueFormula r lamBar mu f₁ (eta * f₁) := by
    have hpf := meanQueueFormula_capacity_eq_partial_fraction (r := r) (lam := lamBar) (mu := mu)
      (f := f₁) (eta := eta) hmu.ne' heta_den.ne'
      (by simpa [fMin, minStableSaturation_def] using hf₁_gt.ne')
    change meanQueueFormula r lamBar mu f₁ (eta * f₁) =
      P * (A₀ / (f₁ - fMin) + A₁ - eta * (f₁ - fMin)) at hpf
    have hsub_eq : f₁ - fMin = δ := by dsimp only [f₁]; ring
    have hA_ge : target ≤ A₀ / δ := by
      rw [le_div_iff₀ hδ]; linarith [(le_div_iff₀ htarget).mp (min_le_right _ _ : δ ≤ A₀ / target)]
    have htar_ge : c₁ * lamBar / (c₀ * P) - L ≤ A₀ / δ := (le_max_right 1 _).trans hA_ge
    have hlin_ge : L ≤ A₁ - eta * δ := by
      have : δ ≤ fTop - fMin := by linarith [hf₁_lt_top]
      dsimp only [L]; nlinarith
    have hmul_le := (div_le_iff₀ (mul_pos hc₀ hP)).mp
      (by linarith : c₁ * lamBar / (c₀ * P) ≤ A₀ / δ + A₁ - eta * δ)
    have hring : (A₀ / δ + A₁ - eta * δ) * (c₀ * P) = c₀ * (P * (A₀ / δ + A₁ - eta * δ)) := by ring
    rw [hpf, hsub_eq]; linarith
  let Q₁ := c₀ * (lamBar * (lamBar + mu) * (1 - eta) ^ 2 * r ^ 2 /
      ((eta * lamBar + mu) ^ 3 * (f₁ - fMin) ^ 2) +
    lamBar * eta * (1 - eta) / (mu * (eta * lamBar + mu)))
  let kinkTh := c₀ * lamBar * eta / mu ^ 2 * (fBar - r / eta) ^ 2
  let M₂ := max (kinkTh + 1) (Q₁ * (fBar - f₁) ^ 2 + 1)
  let C₂ := max 1 M₂
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₂)
  refine ⟨C₂, hC₂_pos, fun c₂ hc₂_ge ↦ ?_⟩
  have hc₂_pos : 0 < c₂ := hC₂_pos.trans_le hc₂_ge
  have hM₂_le : M₂ ≤ c₂ := (le_max_right 1 M₂).trans hc₂_ge
  have hkink : r < eta * fBar → kinkTh < c₂ := fun _ ↦ by
    linarith [le_max_left (kinkTh + 1) (Q₁ * (fBar - f₁) ^ 2 + 1)]
  let fHat := optimalSaturation c₀ c₂ lamBar mu fBar r eta
  have hfHat_Ioo := optimalSaturation_mem_Ioo hc₀ hc₂_pos hlamBar hmu hr heta₀ heta₁ hstab
  have hd_f₁_neg : operatorSaturationDeriv c₀ c₂ r eta mu fBar lamBar f₁ < 0 := by
    have hQ_lt : Q₁ * (fBar - f₁) ^ 2 < c₂ := by
      linarith [le_max_right (kinkTh + 1) (Q₁ * (fBar - f₁) ^ 2 + 1)]
    rw [operatorSaturationDeriv_def]; change Q₁ - c₂ / (fBar - f₁) ^ 2 < 0
    rwa [sub_lt_zero, lt_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hf₁_lt_fBar))]
  have hfHat_lt_f₁ : fHat < f₁ := by
    have hanti := strictAntiOn_operatorSaturationDeriv (c₀ := c₀) (c₂ := c₂) (r := r) (fBar := fBar)
      hc₀.le hc₂_pos hlamBar.le hmu heta₀.le
    have hz := operatorSaturationDeriv_optimalSaturation hc₀ hc₂_pos hlamBar hmu hr heta₀ heta₁
      hstab
    by_contra hge; linarith [hanti.antitoneOn ⟨hf₁_gt, hf₁_lt_fBar⟩ hfHat_Ioo (not_lt.mp hge)]
  have hq_gt := strictAntiOn_meanQueueFormula_capacity (r := r) hlamBar hmu heta₀ heta₁
    hfHat_Ioo.1 hf₁_gt hfHat_lt_f₁
  exact (exists_isSaturationNashEquilibrium_iff hc₀ hc₁ hc₂_pos hlamBar hmu hr heta₀ heta₁).mpr
    ⟨hstab, hkink, (saturationAttackThreshold_iff_meanQueueFormula hlamBar).mpr
      (hq_f₁.trans (mul_lt_mul_of_pos_left hq_gt hc₀).le)⟩

/-- Exact evaluation `optimalSaturation 1 (5/4) (1/10) (1/5) 1 (3/10) (2/5) = 1/2`. -/
theorem optimalSaturation_benchmark_high_tech_cost :
    optimalSaturation 1 (5 / 4) (1 / 10) (1 / 5) 1 (3 / 10) (2 / 5) = 1 / 2 := by
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo (minStableSaturation (1 / 10) (1 / 5) (3 / 10) (2 / 5)) 1 := by
    rw [minStableSaturation_def]; constructor <;> norm_num
  have hderiv : deriv (operatorSaturationReal 1 (5 / 4) (3 / 10) (2 / 5) (1 / 5) 1 (1 / 10))
      (1 / 2) = 0 := by
    rw [deriv_operatorSaturationReal (by norm_num) (by norm_num) hmem.1.ne' hmem.2.ne,
      operatorSaturationDeriv_def, minStableSaturation_def]; norm_num
  exact (eq_optimalSaturation_of_deriv_eq_zero (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmem hderiv).symm

/-- Concrete benchmark at low inflow $r = 3 / 10 < \eta \bar{f} = 2 / 5$ with $c_2 = 5 / 4$ and
$c_1 = 1$: `(1 / 10, 1 / 2)` is the unique pure-strategy Nash equilibrium even though the
solved-quotient inequality $1 / 10 < \frac{(1 / 5)(3 / 10 - 1)}{-(3 / 10 - (2 / 5) \cdot 1)}$
fails. -/
theorem isSaturationNashEquilibrium_benchmark_high_tech_cost :
    IsSaturationNashEquilibrium 1 1 (5 / 4) (1 / 10) (1 / 5) 1 (3 / 10) (2 / 5) (1 / 10) (1 / 2) ∧
    (∀ lamStar fStar,
      IsSaturationNashEquilibrium 1 1 (5 / 4) (1 / 10) (1 / 5) 1 (3 / 10) (2 / 5) lamStar fStar ↔
        lamStar = 1 / 10 ∧ fStar = 1 / 2) ∧
    ¬ ((1 / 10 : ℝ) < (1 / 5) * (3 / 10 - 1) / -(3 / 10 - (2 / 5) * 1)) := by
  have hchar : ∀ lamStar fStar,
      IsSaturationNashEquilibrium 1 1 (5 / 4) (1 / 10) (1 / 5) 1 (3 / 10) (2 / 5) lamStar fStar ↔
        lamStar = 1 / 10 ∧ fStar = 1 / 2 := fun lamStar fStar ↦ by
    rw [isSaturationNashEquilibrium_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    dsimp only; rw [optimalSaturation_benchmark_high_tech_cost]
    exact ⟨fun h ↦ h.2.2.2, fun ⟨hl, hf⟩ ↦ ⟨by norm_num, fun _ ↦ by norm_num, by norm_num, hl, hf⟩⟩
  exact ⟨(hchar (1 / 10) (1 / 2)).mpr ⟨rfl, rfl⟩, hchar, by norm_num⟩

/-- Concrete benchmark at low inflow $r = 3 / 10 < \eta \bar{f} = 2 / 5$ with low technological
cost $c_2 = 1 / 32 \le 1 / 16$: peak-attack stability holds, yet `operatorSaturationFinite` has no
stationary point on $(3 / 8, 1)$ and no pure-strategy Nash equilibrium exists. -/
theorem not_exists_isSaturationNashEquilibrium_benchmark_low_tech_cost :
    ((1 / 10 : ℝ) + 1 / 5) * (3 / 10) < (1 / 5) * 1 + (1 / 10) * ((2 / 5) * 1) ∧
    minStableSaturation (1 / 10) (1 / 5) (3 / 10) (2 / 5) = 3 / 8 ∧
    (¬ ∃ f ∈ Set.Ioo (3 / 8 : ℝ) 1,
      HasDerivAt (operatorSaturationFinite 1 (1 / 32) (3 / 10) (2 / 5) (1 / 5) 1 (1 / 10)) 0 f) ∧
    ¬ ∃ lamStar fStar,
      IsSaturationNashEquilibrium 1 1 (1 / 32) (1 / 10) (1 / 5) 1 (3 / 10) (2 / 5)
        lamStar fStar := by
  have hfMin : minStableSaturation (1 / 10) (1 / 5) (3 / 10) (2 / 5) = 3 / 8 := by
    rw [minStableSaturation_def]; norm_num
  refine ⟨by norm_num, hfMin, fun ⟨f, hf, hd⟩ ↦ ?_,
    not_exists_isSaturationNashEquilibrium_of_small_tech_cost (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)⟩
  rw [← hfMin] at hf
  exact not_hasDerivAt_operatorSaturationFinite_zero_of_le_threshold (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hf hd

/-- Exact evaluation `optimalSaturation 1 (37/128) (1/10) (1/5) 1 (3/5) (2/5) = 7/8` in the
high-demand regime $\eta \bar{f} = 2 / 5 < 3 / 5 = r$. -/
theorem optimalSaturation_benchmark_high_demand :
    optimalSaturation 1 (37 / 128) (1 / 10) (1 / 5) 1 (3 / 5) (2 / 5) = 7 / 8 := by
  have hmem : (7 / 8 : ℝ) ∈ Set.Ioo (minStableSaturation (1 / 10) (1 / 5) (3 / 5) (2 / 5)) 1 := by
    rw [minStableSaturation_def]; constructor <;> norm_num
  have hderiv : deriv (operatorSaturationReal 1 (37 / 128) (3 / 5) (2 / 5) (1 / 5) 1 (1 / 10))
      (7 / 8) = 0 := by
    rw [deriv_operatorSaturationReal (by norm_num) (by norm_num) hmem.1.ne' hmem.2.ne,
      operatorSaturationDeriv_def, minStableSaturation_def]; norm_num
  exact (eq_optimalSaturation_of_deriv_eq_zero (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmem hderiv).symm

/-- Non-degenerate high-demand witness ($\eta \bar{f} = 2 / 5 < 3 / 5 = r$, $c_2 = 37 / 128$,
$c_1 = 1 / 10$, $\widehat{f} = 7 / 8$) jointly satisfying all hypotheses of the verbatim
high-demand equilibrium theorem and establishing the unique equilibrium `(1 / 10, 7 / 8)`. -/
theorem isSaturationNashEquilibrium_benchmark_high_demand :
    let fHat := optimalSaturation 1 (37 / 128) (1 / 10) (1 / 5) 1 (3 / 5) (2 / 5)
    (2 / 5 : ℝ) * 1 < 3 / 5 ∧
    (1 / 10 : ℝ) < (1 / 5) * (3 / 5 - 1) / -(3 / 5 - (2 / 5) * 1) ∧
    (1 / 10 : ℝ) ≤ 1 * ((2 / 5) * fHat - fHat) * (3 / 5 - (2 / 5) * fHat) /
      ((1 / 5) * ((1 / 10) * (3 / 5 - (2 / 5) * fHat) + (1 / 5) * (3 / 5 - fHat))) ∧
    IsSaturationNashEquilibrium 1 (1 / 10) (37 / 128) (1 / 10) (1 / 5) 1 (3 / 5) (2 / 5)
      (1 / 10) (7 / 8) := by
  intro fHat
  have hfHat : fHat = 7 / 8 := optimalSaturation_benchmark_high_demand
  have h1a : (1 / 10 : ℝ) < (1 / 5) * (3 / 5 - 1) / -(3 / 5 - (2 / 5) * 1) := by norm_num
  have h1b : (1 / 10 : ℝ) ≤ 1 * ((2 / 5) * fHat - fHat) * (3 / 5 - (2 / 5) * fHat) /
      ((1 / 5) * ((1 / 10) * (3 / 5 - (2 / 5) * fHat) + (1 / 5) * (3 / 5 - fHat))) := by
    rw [hfHat]; norm_num
  exact ⟨by norm_num, h1a, h1b, (isSaturationNashEquilibrium_iff_of_lt (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).mpr ⟨h1a, h1b, rfl, hfHat.symm⟩⟩

end Papers.arxiv_2204_08187
