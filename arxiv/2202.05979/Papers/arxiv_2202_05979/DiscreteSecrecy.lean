module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, and Melike Erol-Kantarci,
"On the Impacts of Phase Shifting Design and Eavesdropping Uncertainty on Secrecy Metrics of
RIS-aided Systems", arXiv:2202.05979 (v1), https://arxiv.org/abs/2202.05979. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.MeijerG.LaplaceIncompleteGamma
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Papers.arxiv_2202_05979.DiscreteDistributions

/-!
# Secrecy Performance Under Random Discrete Phase Shifting and Asymptotic Analysis

This module formalizes the closed-form secrecy metrics under random discrete phase shifting, their
integral derivations via Meijer's $G$-function and incomplete Gamma transforms, and their
analytical and asymptotic properties from Long Kong, Steven Kisseleff, Symeon Chatzinotas,
Björn Ottersten, and Melike Erol-Kantarci, *"On the Impacts of Phase Shifting Design and
Eavesdropping Uncertainty on Secrecy Metrics of RIS-aided Systems"*, `arXiv:2202.05979v1`.

## Main declarations

* `Papers.arxiv_2202_05979.sopDiscrete`, `Papers.arxiv_2202_05979.sopLowerDiscrete`,
  `Papers.arxiv_2202_05979.pnzDiscrete`: Closed-form expressions for the secrecy outage
  probability $\mathcal{P}_{\mathrm{out}}^D$, the SOP lower bound
  $\mathcal{P}_{\mathrm{out}}^{D,L}$,
  and the probability of non-zero secrecy capacity $\mathcal{P}_{\mathrm{nz}}^D$ under random
  discrete phase shifting in terms of Meijer's $G$-function $G_{2,2}^{1,2}$.
* `Papers.arxiv_2202_05979.discreteIntegralI`,
  `Papers.arxiv_2202_05979.discreteIntegralI_eq_exp_mul_meijerG`,
  `Papers.arxiv_2202_05979.discreteIntegralI_eq_tsum_mul_meijerG`,
  `Papers.arxiv_2202_05979.prop_sopDiscrete_eq_integral_I3_I4`: The auxiliary Meijer-$G$ integrals
  $\mathcal{I}_3$ and $\mathcal{I}_4$, their closed-form evaluations via $G_{0,1}^{1,0}$,
  $G_{1,2}^{1,1}$, and $G_{2,2}^{1,2}$, and the reduction of $\mathcal{P}_{\mathrm{out}}^D$ to
  $\mathcal{I}_3 - \mathcal{I}_4$.
* `Papers.arxiv_2202_05979.integral_exp_mul_lowerIncompleteGamma_sopDiscrete`,
  `Papers.arxiv_2202_05979.integral_pdfBobDiscrete_mul_lowerIncompleteGamma`,
  `Papers.arxiv_2202_05979.prop_sopDiscrete_eq_complement_integral`,
  `Papers.arxiv_2202_05979.prop_sopLowerDiscrete_eq_complement_integral`,
  `Papers.arxiv_2202_05979.prop_sopDiscrete_eq_sopIntegral`,
  `Papers.arxiv_2202_05979.prop_sopLowerDiscrete_eq_sopLowerIntegral`,
  `Papers.arxiv_2202_05979.prop_pnzDiscrete_eq_pnzIntegral`: Direct integral derivations of
  $\mathcal{P}_{\mathrm{out}}^D$, $\mathcal{P}_{\mathrm{out}}^{D,L}$, and
  $\mathcal{P}_{\mathrm{nz}}^D$ from the discrete-phase SNR distributions via Gradshteyn–Ryzhik
  Eq. (7.813.1), together with bridge identities to `sopIntegral` and `sopLowerIntegral`.
* `Papers.arxiv_2202_05979.appendixC_misprinted_integrand_ne`,
  `Papers.arxiv_2202_05979.sectionIV_appendixC_misprinted_integrand_ne`: Formal counterexamples
  for the typographical scaling factor $L$ inside $\gamma(1 + 2/\delta, \cdot)$ in Appendix C
  Eqs. (26) and (29).
* `Papers.arxiv_2202_05979.sopDiscrete_eq_one_sub_exp_mul`,
  `Papers.arxiv_2202_05979.sopDiscrete_sub_sopLowerDiscrete`,
  `Papers.arxiv_2202_05979.sopLowerDiscrete_le_sopDiscrete`,
  `Papers.arxiv_2202_05979.sopDiscrete_at_W_zero_indep_of_L`,
  `Papers.arxiv_2202_05979.tendsto_exp_factor_atTop_gammaBarB`,
  `Papers.arxiv_2202_05979.tendsto_sopDiscrete_nhds_zero_Rt`,
  `Papers.arxiv_2202_05979.tendsto_sopDiscrete_atTop_L`: Exact exponential factorization relating
  $\mathcal{P}_{\mathrm{out}}^D$ and $\mathcal{P}_{\mathrm{out}}^{D,L}$, $L$-invariance properties,
  and the three asymptotic tightness regimes ($\bar{\gamma}_B \to \infty$, $R_t \to 0$, and
  $L \to \infty$), together with concrete instantiation on `sectionIVChannel`.

## Source correspondence

* Section III.B, Proposition 4, Eqs. (15)–(17): `sopDiscrete`,
  `sopDiscrete_eq_tsum_inside`, `sopLowerDiscrete`, `pnzDiscrete`.
* Appendix C, Eqs. (26)–(30): `discreteIntegralI`,
  `discreteIntegralI_eq_exp_mul_meijerG`, `discreteIntegralI_eq_tsum_mul_meijerG`,
  `prop_sopDiscrete_eq_integral_I3_I4`, `integral_exp_mul_lowerIncompleteGamma_sopDiscrete`,
  `integral_pdfBobDiscrete_mul_lowerIncompleteGamma`, `prop_sopDiscrete_eq_complement_integral`,
  `prop_sopLowerDiscrete_eq_complement_integral`, `prop_sopDiscrete_eq_sopIntegral`,
  `prop_sopLowerDiscrete_eq_sopLowerIntegral`, `prop_sopLowerDiscrete_eq_appendix_C_integral`,
  `prop_sopDiscrete_eq_appendix_C_integral`, `prop_pnzDiscrete_eq_pnzIntegral`.
* Section IV, observations (i)–(iii) (lines 260–266): `sopDiscrete_eq_one_sub_exp_mul`,
  `sopDiscrete_sub_sopLowerDiscrete`, `sopLowerDiscrete_le_sopDiscrete`,
  `sopDiscrete_at_W_zero_eq_sopLowerDiscrete`, `sopDiscrete_at_W_zero_indep_of_L`,
  `tendsto_exp_factor_atTop_gammaBarB`, `tendsto_sopDiscrete_nhds_zero_Rt`,
  `tendsto_sopDiscrete_atTop_L`, `sectionIVChannel_discreteSecrecy_instantiation`.

## Formalization notes

* In Appendix C, Eqs. (26) and (29) (lines 356 and 392 of `PLS_RIS_uncertainty.tex`), when
  substituting $f_E^D(\gamma)$ from Eq. (9), the argument inside
  the lower incomplete Gamma function $\gamma(1 + 2/\delta, \cdot)$ is written as
  $\frac{L R_i^\delta}{\bar{\gamma}_E} x$ (with $L$ in the numerator) instead of
  $\frac{R_i^\delta}{L \bar{\gamma}_E} x$ (with $L$ in the denominator as in Eq. 9); see
  `appendixC_misprinted_integrand_ne` and `sectionIV_appendixC_misprinted_integrand_ne`. Under the
  change of variables $y = \frac{R_s x}{L \bar{\gamma}_B}$ used in step $(b)$, the argument
  $\frac{R_i^\delta}{L \bar{\gamma}_E} x$ from Eq. (9) cancels $L$ to yield
  $\frac{\bar{\gamma}_B R_i^\delta}{R_s \bar{\gamma}_E} y$ in Eqs. (27)–(28) and the final closed
  forms in Eqs. (15)–(16). See `Papers/arxiv_2202_05979/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter MeasureTheory Set

open scoped Interval Real Topology

namespace Papers.arxiv_2202_05979

/-! ### 1. Closed-Form Discrete-Phase Secrecy Metrics -/

/-- Closed-form secrecy outage probability $\mathcal{P}_{\mathrm{out}}^D$ under random discrete
phase shifting:
$$\mathcal{P}_{\mathrm{out}}^D = 1 - \frac{2}{\delta(R_2^2 - R_1^2)}
  \left(\frac{R_s \bar{\gamma}_E}{\bar{\gamma}_B}\right)^{2/\delta}
  \left(\sum_{k=0}^\infty \frac{1}{k!}\left(-\frac{W}{L\bar{\gamma}_B}\right)^k\right)
  \left[G_{2,2}^{1,2}\left(\frac{R_2^\delta \bar{\gamma}_B}{R_s \bar{\gamma}_E} \;\middle|\;
    \begin{matrix} 1 + 2/\delta, 1 \\ 1 + 2/\delta, 0 \end{matrix}\right) -
  G_{2,2}^{1,2}\left(\frac{R_1^\delta \bar{\gamma}_B}{R_s \bar{\gamma}_E} \;\middle|\;
    \begin{matrix} 1 + 2/\delta, 1 \\ 1 + 2/\delta, 0 \end{matrix}\right)\right].$$ -/
def sopDiscrete (δ L γBarB γBarE R₁ R₂ Rs W : ℝ) : ℝ :=
  1 - (2 / (δ * (R₂ ^ 2 - R₁ ^ 2))) * (Rs * γBarE / γBarB) ^ (2 / δ) *
    (∑' k : ℕ, ((1 : ℝ) / (k.factorial : ℝ)) * (-(W / (L * γBarB))) ^ k) *
    (Real.meijerG 1 2 ![1 + 2 / δ, 1] ![1 + 2 / δ, 0] (R₂ ^ δ * γBarB / (Rs * γBarE)) -
      Real.meijerG 1 2 ![1 + 2 / δ, 1] ![1 + 2 / δ, 0] (R₁ ^ δ * γBarB / (Rs * γBarE)))

/-- Unfolds `sopDiscrete`. -/
theorem sopDiscrete_def (δ L γBarB γBarE R₁ R₂ Rs W : ℝ) :
    sopDiscrete δ L γBarB γBarE R₁ R₂ Rs W =
      1 - (2 / (δ * (R₂ ^ 2 - R₁ ^ 2))) * (Rs * γBarE / γBarB) ^ (2 / δ) *
        (∑' k : ℕ, ((1 : ℝ) / (k.factorial : ℝ)) * (-(W / (L * γBarB))) ^ k) *
        (Real.meijerG 1 2 ![1 + 2 / δ, 1] ![1 + 2 / δ, 0] (R₂ ^ δ * γBarB / (Rs * γBarE)) -
          Real.meijerG 1 2 ![1 + 2 / δ, 1] ![1 + 2 / δ, 0] (R₁ ^ δ * γBarB / (Rs * γBarE))) := by
  rfl

/-- Equivalent series form of `sopDiscrete` with the $G_{2,2}^{1,2}$ difference inside
the $k$-summation. -/
theorem sopDiscrete_eq_tsum_inside (δ L γBarB γBarE R₁ R₂ Rs W : ℝ) :
    sopDiscrete δ L γBarB γBarE R₁ R₂ Rs W =
      1 - (2 / (δ * (R₂ ^ 2 - R₁ ^ 2))) * (Rs * γBarE / γBarB) ^ (2 / δ) *
        ∑' k : ℕ, ((1 : ℝ) / (k.factorial : ℝ)) * (-(W / (L * γBarB))) ^ k *
          (Real.meijerG 1 2 ![1 + 2 / δ, 1] ![1 + 2 / δ, 0] (R₂ ^ δ * γBarB / (Rs * γBarE)) -
            Real.meijerG 1 2 ![1 + 2 / δ, 1] ![1 + 2 / δ, 0]
              (R₁ ^ δ * γBarB / (Rs * γBarE))) := by
  rw [sopDiscrete_def, tsum_mul_right, mul_assoc]

/-- Closed-form lower bound of the secrecy outage probability $\mathcal{P}_{\mathrm{out}}^{D,L}$
under random discrete phase shifting:
$$\mathcal{P}_{\mathrm{out}}^{D,L} = 1 - \frac{2}{\delta(R_2^2 - R_1^2)}
  \left(\frac{R_s \bar{\gamma}_E}{\bar{\gamma}_B}\right)^{2/\delta}
  \left[G_{2,2}^{1,2}\left(\frac{R_2^\delta \bar{\gamma}_B}{R_s \bar{\gamma}_E} \;\middle|\;
    \begin{matrix} 1 + 2/\delta, 1 \\ 1 + 2/\delta, 0 \end{matrix}\right) -
  G_{2,2}^{1,2}\left(\frac{R_1^\delta \bar{\gamma}_B}{R_s \bar{\gamma}_E} \;\middle|\;
    \begin{matrix} 1 + 2/\delta, 1 \\ 1 + 2/\delta, 0 \end{matrix}\right)\right].$$ -/
def sopLowerDiscrete (δ γBarB γBarE R₁ R₂ Rs : ℝ) : ℝ :=
  1 - (2 / (δ * (R₂ ^ 2 - R₁ ^ 2))) * (Rs * γBarE / γBarB) ^ (2 / δ) *
    (Real.meijerG 1 2 ![1 + 2 / δ, 1] ![1 + 2 / δ, 0] (R₂ ^ δ * γBarB / (Rs * γBarE)) -
      Real.meijerG 1 2 ![1 + 2 / δ, 1] ![1 + 2 / δ, 0] (R₁ ^ δ * γBarB / (Rs * γBarE)))

/-- Unfolds `sopLowerDiscrete`. -/
theorem sopLowerDiscrete_def (δ γBarB γBarE R₁ R₂ Rs : ℝ) :
    sopLowerDiscrete δ γBarB γBarE R₁ R₂ Rs =
      1 - (2 / (δ * (R₂ ^ 2 - R₁ ^ 2))) * (Rs * γBarE / γBarB) ^ (2 / δ) *
        (Real.meijerG 1 2 ![1 + 2 / δ, 1] ![1 + 2 / δ, 0] (R₂ ^ δ * γBarB / (Rs * γBarE)) -
          Real.meijerG 1 2 ![1 + 2 / δ, 1] ![1 + 2 / δ, 0] (R₁ ^ δ * γBarB / (Rs * γBarE))) := by
  rfl

/-- Closed-form probability of non-zero secrecy capacity $\mathcal{P}_{\mathrm{nz}}^D$ under random
discrete phase shifting:
$$\mathcal{P}_{\mathrm{nz}}^D = 1 - \frac{2}{\delta(R_2^2 - R_1^2)}
  \left(\frac{\bar{\gamma}_E}{\bar{\gamma}_B}\right)^{2/\delta}
  \left[G_{2,2}^{1,2}\left(\frac{R_2^\delta \bar{\gamma}_B}{\bar{\gamma}_E} \;\middle|\;
    \begin{matrix} 2/\delta, 1 \\ 2/\delta, 0 \end{matrix}\right) -
  G_{2,2}^{1,2}\left(\frac{R_1^\delta \bar{\gamma}_B}{\bar{\gamma}_E} \;\middle|\;
    \begin{matrix} 2/\delta, 1 \\ 2/\delta, 0 \end{matrix}\right)\right].$$ -/
def pnzDiscrete (δ γBarB γBarE R₁ R₂ : ℝ) : ℝ :=
  1 - (2 / (δ * (R₂ ^ 2 - R₁ ^ 2))) * (γBarE / γBarB) ^ (2 / δ) *
    (Real.meijerG 1 2 ![2 / δ, 1] ![2 / δ, 0] (R₂ ^ δ * γBarB / γBarE) -
      Real.meijerG 1 2 ![2 / δ, 1] ![2 / δ, 0] (R₁ ^ δ * γBarB / γBarE))

/-- Unfolds `pnzDiscrete`. -/
theorem pnzDiscrete_def (δ γBarB γBarE R₁ R₂ : ℝ) :
    pnzDiscrete δ γBarB γBarE R₁ R₂ =
      1 - (2 / (δ * (R₂ ^ 2 - R₁ ^ 2))) * (γBarE / γBarB) ^ (2 / δ) *
        (Real.meijerG 1 2 ![2 / δ, 1] ![2 / δ, 0] (R₂ ^ δ * γBarB / γBarE) -
          Real.meijerG 1 2 ![2 / δ, 1] ![2 / δ, 0] (R₁ ^ δ * γBarB / γBarE)) := by
  rfl

/-- The exponential Maclaurin series identity
$\sum_{k=0}^\infty \frac{1}{k!} x^k = \exp(x)$ on $\mathbb{R}$. -/
theorem tsum_inv_factorial_mul_pow (x : ℝ) :
    (∑' k : ℕ, ((1 : ℝ) / (k.factorial : ℝ)) * x ^ k) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine tsum_congr fun k ↦ ?_
  ring

/-! ### 2. Auxiliary Meijer-`G` Integrals $\mathcal{I}_3$ and $\mathcal{I}_4$ -/

/-- Auxiliary Meijer-$G$ integral $\mathcal{I}(R)$ representing $\mathcal{I}_3$ (at $R = R_2$) and
$\mathcal{I}_4$ (at $R = R_1$) in the derivation of $\mathcal{P}_{\mathrm{out}}^D$:
$$\mathcal{I}(R) = \int_0^\infty y^{-1 - 2/\delta}
  G_{0,1}^{1,0}\left(y + \frac{W}{L\bar{\gamma}_B} \;\middle|\;
    \begin{matrix} - \\ 0 \end{matrix}\right)
  G_{1,2}^{1,1}\left(\frac{\bar{\gamma}_B R^\delta}{R_s \bar{\gamma}_E} y \;\middle|\;
    \begin{matrix} 1 \\ 1 + 2/\delta, 0 \end{matrix}\right) dy.$$ -/
def discreteIntegralI (δ L γBarB γBarE R Rs W : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), y ^ (-1 - 2 / δ) *
    Real.meijerG 1 0 ![] ![0] (y + W / (L * γBarB)) *
    Real.meijerG 1 1 ![1] ![1 + 2 / δ, 0] ((γBarB * R ^ δ / (Rs * γBarE)) * y)

/-- Unfolds `discreteIntegralI`. -/
theorem discreteIntegralI_def (δ L γBarB γBarE R Rs W : ℝ) :
    discreteIntegralI δ L γBarB γBarE R Rs W =
      ∫ y in Ioi (0 : ℝ), y ^ (-1 - 2 / δ) *
        Real.meijerG 1 0 ![] ![0] (y + W / (L * γBarB)) *
        Real.meijerG 1 1 ![1] ![1 + 2 / δ, 0] ((γBarB * R ^ δ / (Rs * γBarE)) * y) := by
  rfl

/-- Closed-form evaluation of `discreteIntegralI` in terms of $\exp(-W/(L\bar{\gamma}_B))$ and
$G_{2,2}^{1,2}$: for $\delta, L, \bar{\gamma}_B, \bar{\gamma}_E, R, R_s > 0$ and $W \ge 0$,
$$\mathcal{I}(R) = \exp\left(-\frac{W}{L\bar{\gamma}_B}\right)
  G_{2,2}^{1,2}\left(\frac{R^\delta \bar{\gamma}_B}{R_s \bar{\gamma}_E} \;\middle|\;
    \begin{matrix} 1 + 2/\delta, 1 \\ 1 + 2/\delta, 0 \end{matrix}\right).$$ -/
theorem discreteIntegralI_eq_exp_mul_meijerG {δ L γBarB γBarE R Rs W : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE) (hR : 0 < R) (hRs : 0 < Rs)
    (hW : 0 ≤ W) :
    discreteIntegralI δ L γBarB γBarE R Rs W =
      Real.exp (-(W / (L * γBarB))) *
        Real.meijerG 1 2 ![1 + 2 / δ, 1] ![1 + 2 / δ, 0] (R ^ δ * γBarB / (Rs * γBarE)) := by
  have hα : 0 < 1 + 2 / δ := by positivity
  have hz : 0 < R ^ δ * γBarB / (Rs * γBarE) := by positivity
  have hWLB : 0 ≤ W / (L * γBarB) := div_nonneg hW (mul_pos hL hB).le
  rw [discreteIntegralI_def, Real.meijerG_two_two_eq_integral_lowerIncompleteGamma hα hz,
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  have hyW : 0 < y + W / (L * γBarB) := add_pos_of_pos_of_nonneg hy hWLB
  have hzy : 0 < (γBarB * R ^ δ / (Rs * γBarE)) * y := mul_pos (by positivity) hy
  rw [Real.meijerG_exp_neg hyW, Real.meijerG_lowerIncompleteGamma hα hzy,
    show -(y + W / (L * γBarB)) = -(W / (L * γBarB)) + -y by ring, Real.exp_add,
    show (-1 - 2 / δ : ℝ) = -(1 + 2 / δ) by ring,
    show γBarB * R ^ δ / (Rs * γBarE) = R ^ δ * γBarB / (Rs * γBarE) by ring]
  ring

/-- Series form of `discreteIntegralI` expanding $\exp(-W/(L\bar{\gamma}_B))$ into its
Maclaurin series. -/
theorem discreteIntegralI_eq_tsum_mul_meijerG {δ L γBarB γBarE R Rs W : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE) (hR : 0 < R) (hRs : 0 < Rs)
    (hW : 0 ≤ W) :
    discreteIntegralI δ L γBarB γBarE R Rs W =
      (∑' k : ℕ, ((1 : ℝ) / (k.factorial : ℝ)) * (-(W / (L * γBarB))) ^ k) *
        Real.meijerG 1 2 ![1 + 2 / δ, 1] ![1 + 2 / δ, 0] (R ^ δ * γBarB / (Rs * γBarE)) := by
  rw [discreteIntegralI_eq_exp_mul_meijerG hδ hL hB hE hR hRs hW, tsum_inv_factorial_mul_pow]

/-- Reduction of the discrete-phase secrecy outage probability $\mathcal{P}_{\mathrm{out}}^D$ to
the difference of the auxiliary Meijer-$G$ integrals $\mathcal{I}_3 - \mathcal{I}_4$:
$$1 - \frac{2}{\delta(R_2^2 - R_1^2)}
  \left(\frac{R_s \bar{\gamma}_E}{\bar{\gamma}_B}\right)^{2/\delta}
  (\mathcal{I}_3 - \mathcal{I}_4) = \mathcal{P}_{\mathrm{out}}^D.$$ -/
theorem prop_sopDiscrete_eq_integral_I3_I4 {δ L γBarB γBarE R₁ R₂ Rs W : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE) (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) (hRs : 0 < Rs) (hW : 0 ≤ W) :
    1 - (2 / (δ * (R₂ ^ 2 - R₁ ^ 2))) * (Rs * γBarE / γBarB) ^ (2 / δ) *
        (discreteIntegralI δ L γBarB γBarE R₂ Rs W -
          discreteIntegralI δ L γBarB γBarE R₁ Rs W) =
      sopDiscrete δ L γBarB γBarE R₁ R₂ Rs W := by
  rw [discreteIntegralI_eq_tsum_mul_meijerG hδ hL hB hE hR₂ hRs hW,
    discreteIntegralI_eq_tsum_mul_meijerG hδ hL hB hE hR₁ hRs hW, sopDiscrete_def]
  ring

/-! ### 3. Direct Integral Derivations via Gradshteyn–Ryzhik Eq. (7.813.1) -/

/-- Upper bound $\gamma(\alpha, u) \le u^\alpha / \alpha$ on the lower incomplete Gamma function for
$\alpha > 0$ and $u \ge 0$, obtained by monotonicity of $x \mapsto x^\alpha / \alpha -
\gamma(\alpha, x)$ on $[0, \infty)$. -/
theorem lowerIncompleteGamma_le_rpow_div {α u : ℝ} (hα : 0 < α) (hu : 0 ≤ u) :
    TauCeti.lowerIncompleteGamma α u ≤ u ^ α / α := by
  let g : ℝ → ℝ := fun x ↦ x ^ α / α - TauCeti.lowerIncompleteGamma α x
  have hcont : ContinuousOn g (Ici 0) :=
    (((continuous_id.rpow_const fun _ ↦ Or.inr hα.le).div_const α).sub
      (TauCeti.continuous_lowerIncompleteGamma α)).continuousOn
  have hderiv : ∀ x ∈ interior (Ici (0 : ℝ)),
      HasDerivWithinAt g (x ^ (α - 1) * (1 - Real.exp (-x))) (interior (Ici 0)) x := by
    intro x hx
    rw [interior_Ici] at hx
    have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ α / α) (x ^ (α - 1)) x := by
      refine ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.ne')).div_const α).congr_deriv ?_
      exact mul_div_cancel_left₀ _ hα.ne'
    have hd2 := TauCeti.hasDerivAt_lowerIncompleteGamma hα hx
    exact ((hd1.sub hd2).congr_deriv (by ring)).hasDerivWithinAt
  have hnonneg : ∀ x ∈ interior (Ici (0 : ℝ)), 0 ≤ x ^ (α - 1) * (1 - Real.exp (-x)) := by
    intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := hx
    have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact mul_nonneg (Real.rpow_nonneg hx_pos.le _) (sub_nonneg.mpr hexp)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont hderiv hnonneg
  have h0 : g 0 ≤ g u := hmono (mem_Ici.mpr le_rfl) hu hu
  have hg0 : g 0 = 0 := by
    simp [g, Real.zero_rpow hα.ne', TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right]
  rw [hg0] at h0
  exact sub_nonneg.mp h0

/-- Integrability of the Laplace–incomplete-Gamma integrand
$x \mapsto x^{-\alpha} \exp(-a x) \gamma(\alpha, b x)$ on $(0, \infty)$ for $\alpha, a, b > 0$. -/
theorem integrableOn_rpow_exp_mul_lowerIncompleteGamma {α a b : ℝ}
    (hα : 0 < α) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn
      (fun x : ℝ ↦ x ^ (-α) * Real.exp (-(a * x)) * TauCeti.lowerIncompleteGamma α (b * x))
      (Ioi 0) := by
  refine (Real.integrableOn_rpow_exp_mul_lowerIncompleteGamma hα ha hb).congr_fun
    (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [neg_mul]

/-- Single-radius component integral identity for $\mathcal{P}_{\mathrm{out}}^D$ and
$\mathcal{P}_{\mathrm{out}}^{D,L}$ via Gradshteyn–Ryzhik Eq. (7.813.1): for
$\delta, L, \bar{\gamma}_B, \bar{\gamma}_E, R, R_s > 0$,
$$\int_0^\infty \left(\frac{L\bar{\gamma}_E}{\gamma}\right)^{1 + 2/\delta}
  \exp\left(-\frac{R_s \gamma}{L\bar{\gamma}_B}\right)
  \gamma\left(1 + \frac{2}{\delta}, \frac{R^\delta}{L\bar{\gamma}_E}\gamma\right) d\gamma
  = L\bar{\gamma}_E \left(\frac{R_s \bar{\gamma}_E}{\bar{\gamma}_B}\right)^{2/\delta}
    G_{2,2}^{1,2}\left(\frac{R^\delta \bar{\gamma}_B}{R_s \bar{\gamma}_E} \;\middle|\;
      \begin{matrix} 1 + 2/\delta, 1 \\ 1 + 2/\delta, 0 \end{matrix}\right).$$ -/
theorem integral_exp_mul_lowerIncompleteGamma_sopDiscrete {δ L γBarB γBarE R Rs : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE) (hR : 0 < R) (hRs : 0 < Rs) :
    (∫ γ in Ioi (0 : ℝ),
      (L * γBarE / γ) ^ (1 + 2 / δ) * Real.exp (-(Rs * γ / (L * γBarB))) *
        TauCeti.lowerIncompleteGamma (1 + 2 / δ) (R ^ δ / (L * γBarE) * γ)) =
      (L * γBarE) * (Rs * γBarE / γBarB) ^ (2 / δ) *
        Real.meijerG 1 2 ![1 + 2 / δ, 1] ![1 + 2 / δ, 0] (R ^ δ * γBarB / (Rs * γBarE)) := by
  have hα : 0 < 1 + 2 / δ := by positivity
  have ha : 0 < Rs / (L * γBarB) := by positivity
  have hb : 0 < R ^ δ / (L * γBarE) := by positivity
  have hLE : 0 < L * γBarE := mul_pos hL hE
  have hcongr :
      (∫ γ in Ioi (0 : ℝ),
        (L * γBarE / γ) ^ (1 + 2 / δ) * Real.exp (-(Rs * γ / (L * γBarB))) *
          TauCeti.lowerIncompleteGamma (1 + 2 / δ) (R ^ δ / (L * γBarE) * γ)) =
      (L * γBarE) ^ (1 + 2 / δ) *
        ∫ γ in Ioi (0 : ℝ),
          γ ^ (-(1 + 2 / δ)) * Real.exp (-(Rs / (L * γBarB)) * γ) *
            TauCeti.lowerIncompleteGamma (1 + 2 / δ) ((R ^ δ / (L * γBarE)) * γ) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun γ (hγ : 0 < γ) ↦ ?_
    rw [Real.div_rpow hLE.le hγ.le, Real.rpow_neg hγ.le, div_eq_mul_inv,
      show -(Rs * γ / (L * γBarB)) = -(Rs / (L * γBarB)) * γ by ring]
    ring
  have harg : (R ^ δ / (L * γBarE)) / (Rs / (L * γBarB)) = R ^ δ * γBarB / (Rs * γBarE) := by
    field_simp [hL.ne', hB.ne', hE.ne', hRs.ne']
  rw [hcongr, Real.integral_rpow_exp_mul_lowerIncompleteGamma hα ha hb,
    show 1 + 2 / δ - 1 = 2 / δ by ring, harg]
  have hpow : (L * γBarE) ^ (1 + 2 / δ) * (Rs / (L * γBarB)) ^ (2 / δ) =
      (L * γBarE) * (Rs * γBarE / γBarB) ^ (2 / δ) := by
    rw [Real.rpow_add hLE, Real.rpow_one, mul_assoc, ← Real.mul_rpow hLE.le ha.le]
    congr 2
    field_simp [hL.ne', hB.ne']
  rw [← mul_assoc, hpow]

/-- Single-radius component integral identity for $\mathcal{P}_{\mathrm{nz}}^D$ via
Gradshteyn–Ryzhik Eq. (7.813.1): for $\delta, L, \bar{\gamma}_B, \bar{\gamma}_E, R > 0$,
$$\int_0^\infty f_B^D(\gamma) \left(\frac{L\bar{\gamma}_E}{\gamma}\right)^{2/\delta}
  \gamma\left(\frac{2}{\delta}, \frac{R^\delta \gamma}{L\bar{\gamma}_E}\right) d\gamma
  = \left(\frac{\bar{\gamma}_E}{\bar{\gamma}_B}\right)^{2/\delta}
    G_{2,2}^{1,2}\left(\frac{R^\delta \bar{\gamma}_B}{\bar{\gamma}_E} \;\middle|\;
      \begin{matrix} 2/\delta, 1 \\ 2/\delta, 0 \end{matrix}\right).$$ -/
theorem integral_pdfBobDiscrete_mul_lowerIncompleteGamma {δ L γBarB γBarE R : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE) (hR : 0 < R) :
    (∫ γ in Ioi (0 : ℝ),
      pdfBobDiscrete L γBarB γ *
        ((L * γBarE / γ) ^ (2 / δ) *
          TauCeti.lowerIncompleteGamma (2 / δ) (R ^ δ * γ / (L * γBarE)))) =
      (γBarE / γBarB) ^ (2 / δ) *
        Real.meijerG 1 2 ![2 / δ, 1] ![2 / δ, 0] (R ^ δ * γBarB / γBarE) := by
  have hα : 0 < 2 / δ := div_pos two_pos hδ
  have ha : 0 < 1 / (L * γBarB) := by positivity
  have hb : 0 < R ^ δ / (L * γBarE) := by positivity
  have hLE : 0 < L * γBarE := mul_pos hL hE
  have hcongr :
      (∫ γ in Ioi (0 : ℝ),
        pdfBobDiscrete L γBarB γ *
          ((L * γBarE / γ) ^ (2 / δ) *
            TauCeti.lowerIncompleteGamma (2 / δ) (R ^ δ * γ / (L * γBarE)))) =
      ((1 / (L * γBarB)) * (L * γBarE) ^ (2 / δ)) *
        ∫ γ in Ioi (0 : ℝ),
          γ ^ (-(2 / δ)) * Real.exp (-(1 / (L * γBarB)) * γ) *
            TauCeti.lowerIncompleteGamma (2 / δ) ((R ^ δ / (L * γBarE)) * γ) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun γ (hγ : 0 < γ) ↦ ?_
    rw [pdfBobDiscrete_def, Real.div_rpow hLE.le hγ.le, Real.rpow_neg hγ.le,
      show -(γ / (L * γBarB)) = -(1 / (L * γBarB)) * γ by ring,
      show R ^ δ * γ / (L * γBarE) = (R ^ δ / (L * γBarE)) * γ by ring, div_eq_mul_inv]
    ring
  have harg : (R ^ δ / (L * γBarE)) / (1 / (L * γBarB)) = R ^ δ * γBarB / γBarE := by
    field_simp [hL.ne', hB.ne', hE.ne']
  rw [hcongr, Real.integral_rpow_exp_mul_lowerIncompleteGamma hα ha hb, harg]
  have hpow : (1 / (L * γBarB)) * (L * γBarE) ^ (2 / δ) * (1 / (L * γBarB)) ^ (2 / δ - 1) =
      (γBarE / γBarB) ^ (2 / δ) := by
    have ha1 : (1 / (L * γBarB)) * (1 / (L * γBarB)) ^ (2 / δ - 1) =
        (1 / (L * γBarB)) ^ (2 / δ) := by
      conv_rhs => rw [show 2 / δ = 1 + (2 / δ - 1) by ring, Real.rpow_add ha, Real.rpow_one]
    have hmul : (L * γBarE) ^ (2 / δ) * (1 / (L * γBarB)) ^ (2 / δ) =
        (γBarE / γBarB) ^ (2 / δ) := by
      rw [← Real.mul_rpow hLE.le ha.le]
      congr 1
      field_simp [hL.ne', hB.ne']
    calc
      (1 / (L * γBarB)) * (L * γBarE) ^ (2 / δ) * (1 / (L * γBarB)) ^ (2 / δ - 1)
        = (L * γBarE) ^ (2 / δ) *
            ((1 / (L * γBarB)) * (1 / (L * γBarB)) ^ (2 / δ - 1)) := by ring
      _ = (L * γBarE) ^ (2 / δ) * (1 / (L * γBarB)) ^ (2 / δ) := by rw [ha1]
      _ = (γBarE / γBarB) ^ (2 / δ) := hmul
  rw [← mul_assoc, hpow]

/-- Direct integral derivation of the discrete-phase SOP lower bound
$\mathcal{P}_{\mathrm{out}}^{D,L}$ from Bob's complementary CDF
$\bar{F}_B^D(R_s \gamma) = \exp(-R_s \gamma / (L\bar{\gamma}_B))$ and Eve's discrete-phase SNR PDF
$f_E^D(\gamma)$:
$$1 - \int_0^\infty \exp\left(-\frac{R_s \gamma}{L\bar{\gamma}_B}\right) f_E^D(\gamma) \, d\gamma
  = \mathcal{P}_{\mathrm{out}}^{D,L}.$$ -/
theorem prop_sopLowerDiscrete_eq_complement_integral {δ L γBarB γBarE R₁ R₂ Rs : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE) (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) (hRs : 0 < Rs) :
    1 - (∫ γ in Ioi (0 : ℝ),
        Real.exp (-(Rs * γ / (L * γBarB))) * pdfEveDiscrete δ L γBarE R₁ R₂ γ) =
      sopLowerDiscrete δ γBarB γBarE R₁ R₂ Rs := by
  have hα : 0 < 1 + 2 / δ := by positivity
  have ha : 0 < Rs / (L * γBarB) := by positivity
  have hLE : 0 < L * γBarE := mul_pos hL hE
  have hint_sub : ∀ {R : ℝ}, 0 < R →
      IntegrableOn
        (fun γ : ℝ ↦ (L * γBarE / γ) ^ (1 + 2 / δ) * Real.exp (-(Rs * γ / (L * γBarB))) *
          TauCeti.lowerIncompleteGamma (1 + 2 / δ) (R ^ δ / (L * γBarE) * γ))
        (Ioi 0) := by
    intro R hR
    have hbR : 0 < R ^ δ / (L * γBarE) := by positivity
    have h1 : IntegrableOn
        (fun x : ℝ ↦ (L * γBarE) ^ (1 + 2 / δ) *
          (x ^ (-(1 + 2 / δ)) * Real.exp (-((Rs / (L * γBarB)) * x)) *
            TauCeti.lowerIncompleteGamma (1 + 2 / δ) ((R ^ δ / (L * γBarE)) * x)))
        (Ioi 0) :=
      (integrableOn_rpow_exp_mul_lowerIncompleteGamma hα ha hbR).const_mul
        ((L * γBarE) ^ (1 + 2 / δ))
    refine IntegrableOn.congr_fun h1 (fun γ (hγ : 0 < γ) ↦ ?_) measurableSet_Ioi
    rw [Real.div_rpow hLE.le hγ.le, Real.rpow_neg hγ.le, div_eq_mul_inv,
      show -(Rs / (L * γBarB) * γ) = -(Rs * γ / (L * γBarB)) by ring]
    ring
  have hsplit :
      (∫ γ in Ioi (0 : ℝ),
        Real.exp (-(Rs * γ / (L * γBarB))) * pdfEveDiscrete δ L γBarE R₁ R₂ γ) =
      (2 / (δ * L * γBarE * (R₂ ^ 2 - R₁ ^ 2))) *
        ((∫ γ in Ioi (0 : ℝ),
            (L * γBarE / γ) ^ (1 + 2 / δ) * Real.exp (-(Rs * γ / (L * γBarB))) *
              TauCeti.lowerIncompleteGamma (1 + 2 / δ) (R₂ ^ δ / (L * γBarE) * γ)) -
          (∫ γ in Ioi (0 : ℝ),
            (L * γBarE / γ) ^ (1 + 2 / δ) * Real.exp (-(Rs * γ / (L * γBarB))) *
              TauCeti.lowerIncompleteGamma (1 + 2 / δ) (R₁ ^ δ / (L * γBarE) * γ))) := by
    rw [← MeasureTheory.integral_sub (hint_sub hR₂) (hint_sub hR₁),
      ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ ?_
    rw [pdfEveDiscrete_def]
    ring
  rw [hsplit, integral_exp_mul_lowerIncompleteGamma_sopDiscrete hδ hL hB hE hR₂ hRs,
    integral_exp_mul_lowerIncompleteGamma_sopDiscrete hδ hL hB hE hR₁ hRs, sopLowerDiscrete_def]
  have hL_ne : L ≠ 0 := hL.ne'
  have hE_ne : γBarE ≠ 0 := hE.ne'
  field_simp [hL_ne, hE_ne]

/-- Direct integral derivation of the discrete-phase secrecy outage probability
$\mathcal{P}_{\mathrm{out}}^D$ from Bob's complementary CDF
$\bar{F}_B^D(R_s \gamma + W) = \exp(-(R_s \gamma + W) / (L\bar{\gamma}_B))$ and Eve's
discrete-phase SNR PDF $f_E^D(\gamma)$:
$$1 - \int_0^\infty \exp\left(-\frac{R_s \gamma + W}{L\bar{\gamma}_B}\right)
  f_E^D(\gamma) \, d\gamma = \mathcal{P}_{\mathrm{out}}^D.$$ -/
theorem prop_sopDiscrete_eq_complement_integral {δ L γBarB γBarE R₁ R₂ Rs W : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE) (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) (hRs : 0 < Rs) :
    1 - (∫ γ in Ioi (0 : ℝ),
        Real.exp (-((Rs * γ + W) / (L * γBarB))) * pdfEveDiscrete δ L γBarE R₁ R₂ γ) =
      sopDiscrete δ L γBarB γBarE R₁ R₂ Rs W := by
  have hfactor :
      (∫ γ in Ioi (0 : ℝ),
        Real.exp (-((Rs * γ + W) / (L * γBarB))) * pdfEveDiscrete δ L γBarE R₁ R₂ γ) =
      Real.exp (-(W / (L * γBarB))) *
        ∫ γ in Ioi (0 : ℝ),
          Real.exp (-(Rs * γ / (L * γBarB))) * pdfEveDiscrete δ L γBarE R₁ R₂ γ := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ ?_
    rw [show -((Rs * γ + W) / (L * γBarB)) =
        -(W / (L * γBarB)) + -(Rs * γ / (L * γBarB)) by ring,
      Real.exp_add, mul_assoc]
  have hlow := prop_sopLowerDiscrete_eq_complement_integral hδ hL hB hE hR₁ hR₂ hRs
  have hint_eq :
      (∫ γ in Ioi (0 : ℝ),
        Real.exp (-(Rs * γ / (L * γBarB))) * pdfEveDiscrete δ L γBarE R₁ R₂ γ) =
      1 - sopLowerDiscrete δ γBarB γBarE R₁ R₂ Rs := by
    linarith
  rw [hfactor, hint_eq, sopLowerDiscrete_def, sopDiscrete_def, tsum_inv_factorial_mul_pow]
  ring

/-- Direct bridge identity equating the general integral operator `sopIntegral` applied to
Bob's discrete-phase CDF `cdfBobDiscrete L γBarB` and Eve's discrete-phase PDF
`pdfEveDiscrete δ L γBarE R₁ R₂` with the closed-form metric `sopDiscrete`. -/
theorem prop_sopDiscrete_eq_sopIntegral {δ L γBarB γBarE R₁ R₂ Rs W : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE) (hR₁ : 0 < R₁)
    (hR : R₁ < R₂) (hRs : 0 < Rs) :
    sopIntegral (cdfBobDiscrete L γBarB) (pdfEveDiscrete δ L γBarE R₁ R₂) Rs W =
      sopDiscrete δ L γBarB γBarE R₁ R₂ Rs W := by
  have hint_pdf : IntegrableOn (pdfEveDiscrete δ L γBarE R₁ R₂) (Ioi (0 : ℝ)) :=
    integrableOn_pdfEveDiscrete hδ hL hE hR₁ hR
  have hint_exp : IntegrableOn
      (fun γ : ℝ ↦
        Real.exp (-((Rs * γ + W) / (L * γBarB))) * pdfEveDiscrete δ L γBarE R₁ R₂ γ)
      (Ioi (0 : ℝ)) := by
    refine (hint_pdf.const_mul (Real.exp (-(W / (L * γBarB))))).mono'
      ((Real.continuous_exp.comp
        (((continuous_const.mul continuous_id).add continuous_const).div_const
          (L * γBarB)).neg).aestronglyMeasurable.mul hint_pdf.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ (hγ : 0 < γ)
    have hpdf_nn : 0 ≤ pdfEveDiscrete δ L γBarE R₁ R₂ γ :=
      pdfEveDiscrete_nonneg hδ hL hE hR₁ hR hγ
    have hexp_le : Real.exp (-(Rs * γ / (L * γBarB))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hpdf_nn),
      show -((Rs * γ + W) / (L * γBarB)) =
        -(W / (L * γBarB)) + -(Rs * γ / (L * γBarB)) by ring, Real.exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hpdf_nn hexp_le) (Real.exp_pos _).le
  rw [sopIntegral_def]
  have hsub :
      (∫ γ in Ioi (0 : ℝ),
        cdfBobDiscrete L γBarB (Rs * γ + W) * pdfEveDiscrete δ L γBarE R₁ R₂ γ) =
      (∫ γ in Ioi (0 : ℝ), pdfEveDiscrete δ L γBarE R₁ R₂ γ) -
        (∫ γ in Ioi (0 : ℝ),
          Real.exp (-((Rs * γ + W) / (L * γBarB))) * pdfEveDiscrete δ L γBarE R₁ R₂ γ) := by
    rw [← MeasureTheory.integral_sub hint_pdf hint_exp]
    refine setIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ ?_
    rw [cdfBobDiscrete_def]
    ring
  rw [hsub, integral_Ioi_pdfEveDiscrete hδ hL hE hR₁ hR,
    prop_sopDiscrete_eq_complement_integral hδ hL hB hE hR₁ (hR₁.trans hR) hRs]

/-- Direct bridge identity equating the general integral operator `sopLowerIntegral` applied to
Bob's discrete-phase CDF `cdfBobDiscrete L γBarB` and Eve's discrete-phase PDF
`pdfEveDiscrete δ L γBarE R₁ R₂` with the closed-form lower bound `sopLowerDiscrete`. -/
theorem prop_sopLowerDiscrete_eq_sopLowerIntegral {δ L γBarB γBarE R₁ R₂ Rs : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE) (hR₁ : 0 < R₁)
    (hR : R₁ < R₂) (hRs : 0 < Rs) :
    sopLowerIntegral (cdfBobDiscrete L γBarB) (pdfEveDiscrete δ L γBarE R₁ R₂) Rs =
      sopLowerDiscrete δ γBarB γBarE R₁ R₂ Rs := by
  have h0 : sopLowerIntegral (cdfBobDiscrete L γBarB) (pdfEveDiscrete δ L γBarE R₁ R₂) Rs =
      sopIntegral (cdfBobDiscrete L γBarB) (pdfEveDiscrete δ L γBarE R₁ R₂) Rs 0 := by
    simp [sopLowerIntegral_def, sopIntegral_def]
  rw [h0, prop_sopDiscrete_eq_sopIntegral hδ hL hB hE hR₁ hR hRs, sopDiscrete_def,
    sopLowerDiscrete_def, tsum_inv_factorial_mul_pow]
  simp

/-- Explicit incomplete-Gamma integral representation of the discrete-phase SOP lower bound
$\mathcal{P}_{\mathrm{out}}^{D,L}$ obtained by expanding $f_E^D(\gamma)$ inside the complement
integral:
$$1 - \frac{2}{\delta L\bar{\gamma}_E (R_2^2 - R_1^2)} \int_0^\infty
  \left(\frac{L\bar{\gamma}_E}{\gamma}\right)^{1 + 2/\delta}
  \exp\left(-\frac{R_s \gamma}{L\bar{\gamma}_B}\right)
  \left[\gamma\left(1 + \frac{2}{\delta}, \frac{R_2^\delta}{L\bar{\gamma}_E}\gamma\right) -
    \gamma\left(1 + \frac{2}{\delta}, \frac{R_1^\delta}{L\bar{\gamma}_E}\gamma\right)\right] d\gamma
  = \mathcal{P}_{\mathrm{out}}^{D,L}.$$ -/
theorem prop_sopLowerDiscrete_eq_appendix_C_integral {δ L γBarB γBarE R₁ R₂ Rs : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE) (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) (hRs : 0 < Rs) :
    1 - (2 / (δ * L * γBarE * (R₂ ^ 2 - R₁ ^ 2))) *
        (∫ γ in Ioi (0 : ℝ),
          (L * γBarE / γ) ^ (1 + 2 / δ) * Real.exp (-(Rs * γ / (L * γBarB))) *
            (TauCeti.lowerIncompleteGamma (1 + 2 / δ) (R₂ ^ δ / (L * γBarE) * γ) -
              TauCeti.lowerIncompleteGamma (1 + 2 / δ) (R₁ ^ δ / (L * γBarE) * γ))) =
      sopLowerDiscrete δ γBarB γBarE R₁ R₂ Rs := by
  rw [← MeasureTheory.integral_const_mul,
    ← prop_sopLowerDiscrete_eq_complement_integral hδ hL hB hE hR₁ hR₂ hRs]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ ?_
  rw [pdfEveDiscrete_def]
  ring

/-- Explicit incomplete-Gamma integral representation of the discrete-phase secrecy outage
probability $\mathcal{P}_{\mathrm{out}}^D$ obtained by expanding $f_E^D(x)$ inside the complement
integral:
$$1 - \frac{2(L\bar{\gamma}_E)^{2/\delta}}{\delta(R_2^2 - R_1^2)} \int_0^\infty
  x^{-1 - 2/\delta} \exp\left(-\frac{R_s x + W}{L\bar{\gamma}_B}\right)
  \left[\gamma\left(1 + \frac{2}{\delta}, \frac{R_2^\delta}{L\bar{\gamma}_E}x\right) -
    \gamma\left(1 + \frac{2}{\delta}, \frac{R_1^\delta}{L\bar{\gamma}_E}x\right)\right] dx
  = \mathcal{P}_{\mathrm{out}}^D.$$ -/
theorem prop_sopDiscrete_eq_appendix_C_integral {δ L γBarB γBarE R₁ R₂ Rs W : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE) (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) (hRs : 0 < Rs) :
    1 - (2 * (L * γBarE) ^ (2 / δ) / (δ * (R₂ ^ 2 - R₁ ^ 2))) *
        (∫ x in Ioi (0 : ℝ),
          x ^ (-1 - 2 / δ) * Real.exp (-((Rs * x + W) / (L * γBarB))) *
            (TauCeti.lowerIncompleteGamma (1 + 2 / δ) (R₂ ^ δ / (L * γBarE) * x) -
              TauCeti.lowerIncompleteGamma (1 + 2 / δ) (R₁ ^ δ / (L * γBarE) * x))) =
      sopDiscrete δ L γBarB γBarE R₁ R₂ Rs W := by
  have hLE : 0 < L * γBarE := mul_pos hL hE
  rw [← MeasureTheory.integral_const_mul,
    ← prop_sopDiscrete_eq_complement_integral hδ hL hB hE hR₁ hR₂ hRs]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [pdfEveDiscrete_def, Real.div_rpow hLE.le hx.le, Real.rpow_add hLE, Real.rpow_one,
    show (-1 - 2 / δ : ℝ) = -(1 + 2 / δ) by ring, Real.rpow_neg hx.le, div_eq_mul_inv]
  have hL_ne : L ≠ 0 := hL.ne'
  have hE_ne : γBarE ≠ 0 := hE.ne'
  field_simp [hL_ne, hE_ne]

/-- Pointwise inequality for Appendix C Eqs. (26) and (29) (lines 356 and 392 of
`PLS_RIS_uncertainty.tex`): when $L > 1$, $\delta > 0$, $\bar{\gamma}_E > 0$, $0 < R_1 < R_2$,
and $x > 0$ lies in the small-$x$ regime
$(L^2 - 1) \frac{R_2^\delta}{L\bar{\gamma}_E} x \le 2(1 + 2/\delta) \ln L$, the misprinted
incomplete-Gamma difference $\gamma(1 + 2/\delta, \frac{L R_2^\delta}{\bar{\gamma}_E} x) -
\gamma(1 + 2/\delta, \frac{L R_1^\delta}{\bar{\gamma}_E} x)$ strictly exceeds the exact
difference $\gamma(1 + 2/\delta, \frac{R_2^\delta}{L\bar{\gamma}_E} x) -
\gamma(1 + 2/\delta, \frac{R_1^\delta}{L\bar{\gamma}_E} x)$. -/
theorem appendixC_misprinted_integrand_ne_of_le {δ L γBarE R₁ R₂ x : ℝ}
    (hδ : 0 < δ) (hL : 1 < L) (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    (hx : 0 < x)
    (hx_le : (L ^ 2 - 1) * (R₂ ^ δ / (L * γBarE) * x) ≤ 2 * (1 + 2 / δ) * Real.log L) :
    TauCeti.lowerIncompleteGamma (1 + 2 / δ) (L * R₂ ^ δ / γBarE * x) -
        TauCeti.lowerIncompleteGamma (1 + 2 / δ) (L * R₁ ^ δ / γBarE * x) ≠
      TauCeti.lowerIncompleteGamma (1 + 2 / δ) (R₂ ^ δ / (L * γBarE) * x) -
        TauCeti.lowerIncompleteGamma (1 + 2 / δ) (R₁ ^ δ / (L * γBarE) * x) := by
  have hL0 : 0 < L := zero_lt_one.trans hL
  have hL2_gt : 1 < L ^ 2 := one_lt_pow₀ hL two_ne_zero
  have hL2 : 0 < L ^ 2 := zero_lt_one.trans hL2_gt
  have hα : 0 < 1 + 2 / δ := by positivity
  let α : ℝ := 1 + 2 / δ
  let f : ℝ → ℝ := fun u ↦
    TauCeti.lowerIncompleteGamma α (L ^ 2 * u) - TauCeti.lowerIncompleteGamma α u
  let a₁ : ℝ := R₁ ^ δ / (L * γBarE) * x
  let a₂ : ℝ := R₂ ^ δ / (L * γBarE) * x
  have ha₁ : 0 < a₁ := by positivity
  have ha : a₁ < a₂ :=
    mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_right (Real.rpow_lt_rpow hR₁.le hR hδ) (mul_pos hL0 hE)) hx
  have hcont : ContinuousOn f (Icc a₁ a₂) :=
    ((TauCeti.continuous_lowerIncompleteGamma α).comp (continuous_const.mul continuous_id) |>.sub
      (TauCeti.continuous_lowerIncompleteGamma α)).continuousOn
  have hderiv : ∀ u ∈ interior (Icc a₁ a₂),
      HasDerivWithinAt f
        ((L ^ 2 * u) ^ (α - 1) * Real.exp (-(L ^ 2 * u)) * L ^ 2 -
          u ^ (α - 1) * Real.exp (-u))
        (interior (Icc a₁ a₂)) u := by
    intro u hu
    rw [interior_Icc] at hu
    have hu_pos : 0 < u := ha₁.trans hu.1
    have hd1 : HasDerivAt (fun t : ℝ ↦ TauCeti.lowerIncompleteGamma α (L ^ 2 * t))
        (((L ^ 2 * u) ^ (α - 1) * Real.exp (-(L ^ 2 * u))) * L ^ 2) u :=
      (TauCeti.hasDerivAt_lowerIncompleteGamma hα (mul_pos hL2 hu_pos)).comp u
        (by simpa using (hasDerivAt_id u).const_mul (L ^ 2))
    have hd2 := TauCeti.hasDerivAt_lowerIncompleteGamma hα hu_pos
    exact (hd1.sub hd2).hasDerivWithinAt
  have hpos : ∀ u ∈ interior (Icc a₁ a₂),
      0 < (L ^ 2 * u) ^ (α - 1) * Real.exp (-(L ^ 2 * u)) * L ^ 2 -
        u ^ (α - 1) * Real.exp (-u) := by
    intro u hu
    rw [interior_Icc] at hu
    have hu_pos : 0 < u := ha₁.trans hu.1
    have hlt_log : (L ^ 2 - 1) * u < 2 * α * Real.log L :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hu.2 (sub_pos.mpr hL2_gt)) hx_le
    have hL2_pow : (L ^ 2) ^ (α - 1) * L ^ 2 = (L ^ 2) ^ α := by
      calc
        (L ^ 2) ^ (α - 1) * L ^ 2 = (L ^ 2) ^ (α - 1) * (L ^ 2) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ = (L ^ 2) ^ (α - 1 + 1) := (Real.rpow_add hL2 (α - 1) 1).symm
        _ = (L ^ 2) ^ α := by ring_nf
    have hL2_exp : (L ^ 2) ^ α = Real.exp (2 * α * Real.log L) := by
      rw [Real.rpow_def_of_pos hL2, Real.log_pow]
      push_cast
      ring_nf
    have hfactor :
        (L ^ 2 * u) ^ (α - 1) * Real.exp (-(L ^ 2 * u)) * L ^ 2 -
          u ^ (α - 1) * Real.exp (-u) =
        u ^ (α - 1) * Real.exp (-u) *
          (Real.exp (2 * α * Real.log L - (L ^ 2 - 1) * u) - 1) := by
      rw [Real.mul_rpow hL2.le hu_pos.le,
        show -(L ^ 2 * u) = -u + -((L ^ 2 - 1) * u) by ring, Real.exp_add, Real.exp_sub]
      calc
        (L ^ 2) ^ (α - 1) * u ^ (α - 1) * (Real.exp (-u) * Real.exp (-((L ^ 2 - 1) * u))) * L ^ 2 -
            u ^ (α - 1) * Real.exp (-u)
          = u ^ (α - 1) * Real.exp (-u) *
              (((L ^ 2) ^ (α - 1) * L ^ 2) * Real.exp (-((L ^ 2 - 1) * u)) - 1) := by ring
        _ = u ^ (α - 1) * Real.exp (-u) *
              (Real.exp (2 * α * Real.log L) / Real.exp ((L ^ 2 - 1) * u) - 1) := by
            rw [hL2_pow, hL2_exp, Real.exp_neg ((L ^ 2 - 1) * u), div_eq_mul_inv]
    rw [hfactor]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hu_pos _) (Real.exp_pos _))
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (sub_pos.mpr hlt_log)))
  have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a₁ a₂) hcont hderiv hpos
  have hlt : f a₁ < f a₂ := hmono (left_mem_Icc.mpr ha.le) (right_mem_Icc.mpr ha.le) ha
  have hb₁ : L ^ 2 * a₁ = L * R₁ ^ δ / γBarE * x := by
    dsimp only [a₁]
    field_simp [hL0.ne']
  have hb₂ : L ^ 2 * a₂ = L * R₂ ^ δ / γBarE * x := by
    dsimp only [a₂]
    field_simp [hL0.ne']
  dsimp only [f] at hlt
  rw [hb₁, hb₂] at hlt
  intro heq
  linarith

/-- Counterexample theorem for Appendix C Eqs. (26) and (29) (lines 356 and 392 of
`PLS_RIS_uncertainty.tex`): for every $L > 1$, $\delta > 0$, $\bar{\gamma}_E > 0$, and
$0 < R_1 < R_2$, there exists $x > 0$ at which the misprinted incomplete-Gamma difference
$\gamma(1 + 2/\delta, \frac{L R_2^\delta}{\bar{\gamma}_E} x) -
\gamma(1 + 2/\delta, \frac{L R_1^\delta}{\bar{\gamma}_E} x)$ strictly differs from the exact
difference $\gamma(1 + 2/\delta, \frac{R_2^\delta}{L\bar{\gamma}_E} x) -
\gamma(1 + 2/\delta, \frac{R_1^\delta}{L\bar{\gamma}_E} x)$. -/
theorem appendixC_misprinted_integrand_ne {δ L γBarE R₁ R₂ : ℝ}
    (hδ : 0 < δ) (hL : 1 < L) (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    ∃ x > (0 : ℝ),
      TauCeti.lowerIncompleteGamma (1 + 2 / δ) (L * R₂ ^ δ / γBarE * x) -
          TauCeti.lowerIncompleteGamma (1 + 2 / δ) (L * R₁ ^ δ / γBarE * x) ≠
        TauCeti.lowerIncompleteGamma (1 + 2 / δ) (R₂ ^ δ / (L * γBarE) * x) -
          TauCeti.lowerIncompleteGamma (1 + 2 / δ) (R₁ ^ δ / (L * γBarE) * x) := by
  have hL0 : 0 < L := zero_lt_one.trans hL
  have hL2_gt : 1 < L ^ 2 := one_lt_pow₀ hL two_ne_zero
  have hlog : 0 < Real.log L := Real.log_pos hL
  have hR₂ : 0 < R₂ := hR₁.trans hR
  let x : ℝ := L * γBarE * Real.log L / ((L ^ 2 - 1) * R₂ ^ δ)
  have hx : 0 < x := div_pos (by positivity) (mul_pos (sub_pos.mpr hL2_gt) (by positivity))
  refine ⟨x, hx, appendixC_misprinted_integrand_ne_of_le hδ hL hE hR₁ hR hx ?_⟩
  have hsimp : (L ^ 2 - 1) * (R₂ ^ δ / (L * γBarE) * x) = Real.log L := by
    dsimp only [x]
    field_simp [hL0.ne', hE.ne', (sub_pos.mpr hL2_gt).ne', (Real.rpow_pos_of_pos hR₂ δ).ne']
  rw [hsimp]
  have hα2 : 2 ≤ 2 * (1 + 2 / δ) := by
    have : 0 < 2 / δ := by positivity
    linarith
  nlinarith

/-- Concrete instantiation of the Appendix C Eqs. (26) and (29) integrand discrepancy on
`sectionIVChannel` ($L = 8$, $R_1 = 1/10$, $R_2 = 1$, $\delta = 37/10$). -/
theorem sectionIV_appendixC_misprinted_integrand_ne :
    let ch := sectionIVChannel
    let δ := ch.pathLossExp
    let L : ℝ := 8
    let γBarE := avgSNR ch.transmitPower ch.noiseVariance ch.distAliceRIS δ
    let R₁ := ch.innerRadius
    let R₂ := ch.outerRadius
    ∃ x > (0 : ℝ),
      TauCeti.lowerIncompleteGamma (1 + 2 / δ) (L * R₂ ^ δ / γBarE * x) -
          TauCeti.lowerIncompleteGamma (1 + 2 / δ) (L * R₁ ^ δ / γBarE * x) ≠
        TauCeti.lowerIncompleteGamma (1 + 2 / δ) (R₂ ^ δ / (L * γBarE) * x) -
          TauCeti.lowerIncompleteGamma (1 + 2 / δ) (R₁ ^ δ / (L * γBarE) * x) := by
  dsimp only
  have hpos := (RISWiretapChannel.positive_iff sectionIVChannel).mp sectionIVChannel_positive
  rcases hpos with ⟨hP, hN₀, hd_AR, _, hδ, hR₁, hR, _⟩
  exact appendixC_misprinted_integrand_ne hδ (by norm_num)
    (avgSNR_pos sectionIVChannel.pathLossExp hP hN₀ hd_AR) hR₁ hR

/-- Direct integral derivation of the discrete-phase probability of non-zero secrecy capacity
$\mathcal{P}_{\mathrm{nz}}^D = \int_0^\infty f_B^D(\gamma) F_E^D(\gamma) \, d\gamma$:
`pnzIntegral (pdfBobDiscrete L γBarB) (cdfEveDiscrete δ L γBarE R₁ R₂) =
  pnzDiscrete δ γBarB γBarE R₁ R₂`. -/
theorem prop_pnzDiscrete_eq_pnzIntegral {δ L γBarB γBarE R₁ R₂ : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE) (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) :
    pnzIntegral (pdfBobDiscrete L γBarB) (cdfEveDiscrete δ L γBarE R₁ R₂) =
      pnzDiscrete δ γBarB γBarE R₁ R₂ := by
  have hα : 0 < 2 / δ := div_pos two_pos hδ
  have ha : 0 < 1 / (L * γBarB) := by positivity
  have hLE : 0 < L * γBarE := mul_pos hL hE
  have hint_bob : IntegrableOn (pdfBobDiscrete L γBarB) (Ioi 0) :=
    integrableOn_pdfBobDiscrete hL hB
  let g : ℝ → ℝ → ℝ := fun R γ ↦
    pdfBobDiscrete L γBarB γ *
      ((L * γBarE / γ) ^ (2 / δ) *
        TauCeti.lowerIncompleteGamma (2 / δ) (R ^ δ * γ / (L * γBarE)))
  have hint_sub : ∀ {R : ℝ}, 0 < R → IntegrableOn (g R) (Ioi 0) := by
    intro R hR
    have hbR : 0 < R ^ δ / (L * γBarE) := by positivity
    have h1 : IntegrableOn
        (fun x : ℝ ↦ ((1 / (L * γBarB)) * (L * γBarE) ^ (2 / δ)) *
          (x ^ (-(2 / δ)) * Real.exp (-((1 / (L * γBarB)) * x)) *
            TauCeti.lowerIncompleteGamma (2 / δ) ((R ^ δ / (L * γBarE)) * x)))
        (Ioi 0) :=
      (integrableOn_rpow_exp_mul_lowerIncompleteGamma hα ha hbR).const_mul
        ((1 / (L * γBarB)) * (L * γBarE) ^ (2 / δ))
    refine IntegrableOn.congr_fun h1 (fun γ (hγ : 0 < γ) ↦ ?_) measurableSet_Ioi
    dsimp only [g]
    rw [pdfBobDiscrete_def, Real.div_rpow hLE.le hγ.le, Real.rpow_neg hγ.le,
      show -(1 / (L * γBarB) * γ) = -(γ / (L * γBarB)) by ring,
      show R ^ δ / (L * γBarE) * γ = R ^ δ * γ / (L * γBarE) by ring, div_eq_mul_inv]
    ring
  have hint_diff :
      IntegrableOn (fun γ : ℝ ↦ (2 / (δ * (R₂ ^ 2 - R₁ ^ 2))) * (g R₂ γ - g R₁ γ)) (Ioi 0) :=
    ((hint_sub hR₂).sub (hint_sub hR₁)).const_mul (2 / (δ * (R₂ ^ 2 - R₁ ^ 2)))
  have hsplit :
      pnzIntegral (pdfBobDiscrete L γBarB) (cdfEveDiscrete δ L γBarE R₁ R₂) =
        (∫ γ in Ioi (0 : ℝ), pdfBobDiscrete L γBarB γ) -
          (2 / (δ * (R₂ ^ 2 - R₁ ^ 2))) *
            ((∫ γ in Ioi (0 : ℝ), g R₂ γ) - (∫ γ in Ioi (0 : ℝ), g R₁ γ)) := by
    rw [pnzIntegral_def, ← MeasureTheory.integral_sub (hint_sub hR₂) (hint_sub hR₁),
      ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_sub hint_bob hint_diff]
    refine setIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ ?_
    dsimp only [g]
    rw [cdfEveDiscrete_def]
    ring
  rw [hsplit, integral_Ioi_pdfBobDiscrete hL hB]
  dsimp only [g]
  rw [integral_pdfBobDiscrete_mul_lowerIncompleteGamma hδ hL hB hE hR₂,
    integral_pdfBobDiscrete_mul_lowerIncompleteGamma hδ hL hB hE hR₁, pnzDiscrete_def]
  ring

/-! ### 4. Analytical Properties, $L$-Invariance, and Asymptotic Tightness -/

/-- Exact exponential factorization relating $\mathcal{P}_{\mathrm{out}}^D$ and its lower bound
$\mathcal{P}_{\mathrm{out}}^{D,L}$:
$$\mathcal{P}_{\mathrm{out}}^D = 1 - \exp\left(-\frac{W}{L\bar{\gamma}_B}\right)
  \left(1 - \mathcal{P}_{\mathrm{out}}^{D,L}\right).$$ -/
theorem sopDiscrete_eq_one_sub_exp_mul (δ L γBarB γBarE R₁ R₂ Rs W : ℝ) :
    sopDiscrete δ L γBarB γBarE R₁ R₂ Rs W =
      1 - Real.exp (-(W / (L * γBarB))) * (1 - sopLowerDiscrete δ γBarB γBarE R₁ R₂ Rs) := by
  rw [sopDiscrete_def, sopLowerDiscrete_def, tsum_inv_factorial_mul_pow]
  ring

/-- Exact gap identity between $\mathcal{P}_{\mathrm{out}}^D$ and
$\mathcal{P}_{\mathrm{out}}^{D,L}$:
$$\mathcal{P}_{\mathrm{out}}^D - \mathcal{P}_{\mathrm{out}}^{D,L}
  = \left(1 - \exp\left(-\frac{W}{L\bar{\gamma}_B}\right)\right)
    \left(1 - \mathcal{P}_{\mathrm{out}}^{D,L}\right).$$ -/
theorem sopDiscrete_sub_sopLowerDiscrete (δ L γBarB γBarE R₁ R₂ Rs W : ℝ) :
    sopDiscrete δ L γBarB γBarE R₁ R₂ Rs W - sopLowerDiscrete δ γBarB γBarE R₁ R₂ Rs =
      (1 - Real.exp (-(W / (L * γBarB)))) * (1 - sopLowerDiscrete δ γBarB γBarE R₁ R₂ Rs) := by
  rw [sopDiscrete_eq_one_sub_exp_mul]
  ring

/-- The discrete-phase SOP lower bound $\mathcal{P}_{\mathrm{out}}^{D,L}$ is nonnegative for
$\delta, \bar{\gamma}_B, \bar{\gamma}_E, R_s > 0$ and $0 < R_1 < R_2$. -/
theorem sopLowerDiscrete_nonneg {δ γBarB γBarE R₁ R₂ Rs : ℝ}
    (hδ : 0 < δ) (hB : 0 < γBarB) (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    (hRs : 0 < Rs) :
    0 ≤ sopLowerDiscrete δ γBarB γBarE R₁ R₂ Rs := by
  rw [← prop_sopLowerDiscrete_eq_sopLowerIntegral hδ zero_lt_one hB hE hR₁ hR hRs,
    sopLowerIntegral_def]
  exact setIntegral_nonneg measurableSet_Ioi fun γ (hγ : 0 < γ) ↦
    mul_nonneg (cdfBobDiscrete_nonneg zero_lt_one hB (mul_pos hRs hγ).le)
      (pdfEveDiscrete_nonneg hδ zero_lt_one hE hR₁ hR hγ)

/-- The discrete-phase SOP lower bound $\mathcal{P}_{\mathrm{out}}^{D,L}$ is at most $1$ for
$\delta, \bar{\gamma}_B, \bar{\gamma}_E, R_s > 0$ and $0 < R_1 < R_2$. -/
theorem sopLowerDiscrete_le_one {δ γBarB γBarE R₁ R₂ Rs : ℝ}
    (hδ : 0 < δ) (hB : 0 < γBarB) (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    (hRs : 0 < Rs) :
    sopLowerDiscrete δ γBarB γBarE R₁ R₂ Rs ≤ 1 := by
  have hcomp :=
    prop_sopLowerDiscrete_eq_complement_integral hδ zero_lt_one hB hE hR₁ (hR₁.trans hR) hRs
  have hnonneg : 0 ≤ ∫ γ in Ioi (0 : ℝ),
      Real.exp (-(Rs * γ / (1 * γBarB))) * pdfEveDiscrete δ 1 γBarE R₁ R₂ γ :=
    setIntegral_nonneg measurableSet_Ioi fun γ (hγ : 0 < γ) ↦
      mul_nonneg (Real.exp_pos _).le (pdfEveDiscrete_nonneg hδ zero_lt_one hE hR₁ hR hγ)
  linarith

/-- The closed-form metric $\mathcal{P}_{\mathrm{out}}^{D,L}$ is a valid lower bound on
$\mathcal{P}_{\mathrm{out}}^D$ ($\mathcal{P}_{\mathrm{out}}^{D,L} \le \mathcal{P}_{\mathrm{out}}^D$)
whenever $\delta, L, \bar{\gamma}_B, \bar{\gamma}_E, R_s > 0$, $0 < R_1 < R_2$, and $W \ge 0$. -/
theorem sopLowerDiscrete_le_sopDiscrete {δ L γBarB γBarE R₁ R₂ Rs W : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE) (hR₁ : 0 < R₁)
    (hR : R₁ < R₂) (hRs : 0 < Rs) (hW : 0 ≤ W) :
    sopLowerDiscrete δ γBarB γBarE R₁ R₂ Rs ≤ sopDiscrete δ L γBarB γBarE R₁ R₂ Rs W := by
  have hle1 : sopLowerDiscrete δ γBarB γBarE R₁ R₂ Rs ≤ 1 :=
    sopLowerDiscrete_le_one hδ hB hE hR₁ hR hRs
  have hexp : Real.exp (-(W / (L * γBarB))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [div_nonneg hW (mul_pos hL hB).le])
  have hprod : 0 ≤
      (1 - Real.exp (-(W / (L * γBarB)))) * (1 - sopLowerDiscrete δ γBarB γBarE R₁ R₂ Rs) :=
    mul_nonneg (sub_nonneg.mpr hexp) (sub_nonneg.mpr hle1)
  linarith [sopDiscrete_sub_sopLowerDiscrete δ L γBarB γBarE R₁ R₂ Rs W]

/-- At zero shift threshold $W = 0$, the exact discrete-phase SOP $\mathcal{P}_{\mathrm{out}}^D$
coincides with the $L$-independent lower bound $\mathcal{P}_{\mathrm{out}}^{D,L}$. -/
@[simp]
theorem sopDiscrete_at_W_zero_eq_sopLowerDiscrete (δ L γBarB γBarE R₁ R₂ Rs : ℝ) :
    sopDiscrete δ L γBarB γBarE R₁ R₂ Rs 0 = sopLowerDiscrete δ γBarB γBarE R₁ R₂ Rs := by
  rw [sopDiscrete_eq_one_sub_exp_mul, zero_div, neg_zero, Real.exp_zero, one_mul, sub_sub_cancel]

/-- At zero shift threshold $W = 0$, $\mathcal{P}_{\mathrm{out}}^D$ is invariant with respect to the
number of RIS reflecting elements $L$. -/
theorem sopDiscrete_at_W_zero_indep_of_L (δ L₁ L₂ γBarB γBarE R₁ R₂ Rs : ℝ) :
    sopDiscrete δ L₁ γBarB γBarE R₁ R₂ Rs 0 = sopDiscrete δ L₂ γBarB γBarE R₁ R₂ Rs 0 := by
  rw [sopDiscrete_at_W_zero_eq_sopLowerDiscrete, sopDiscrete_at_W_zero_eq_sopLowerDiscrete]

/-- Asymptotic tightness regime (1) ($\bar{\gamma}_B \to \infty$): for $L > 0$, the exponential gap
factor $1 - \exp(-W / (L\bar{\gamma}_B))$ between $\mathcal{P}_{\mathrm{out}}^D$ and
$\mathcal{P}_{\mathrm{out}}^{D,L}$ converges to $0$ as $\bar{\gamma}_B \to \infty$. -/
theorem tendsto_exp_factor_atTop_gammaBarB (L W : ℝ) (hL : 0 < L) :
    Tendsto (fun γBarB : ℝ ↦ 1 - Real.exp (-(W / (L * γBarB)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun γBarB : ℝ ↦ L * γBarB) atTop atTop :=
    Tendsto.const_mul_atTop hL tendsto_id
  have h2 : Tendsto (fun γBarB : ℝ ↦ W / (L * γBarB)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  have h3 : Tendsto (fun γBarB : ℝ ↦ Real.exp (-(W / (L * γBarB)))) atTop (𝓝 (Real.exp (-0))) :=
    (Real.continuous_exp.tendsto (-0)).comp h2.neg
  have h4 := (tendsto_const_nhds (x := (1 : ℝ))).sub h3
  simpa using h4

/-- Asymptotic tightness regime (1) ($\bar{\gamma}_B \to \infty$): for $\delta, L, \bar{\gamma}_E,
R_s > 0$ and $0 < R_1 < R_2$, the gap $\mathcal{P}_{\mathrm{out}}^D -
\mathcal{P}_{\mathrm{out}}^{D,L}$ converges to $0$ as $\bar{\gamma}_B \to \infty$. -/
theorem tendsto_sopDiscrete_sub_sopLowerDiscrete_atTop_gammaBarB
    {δ L γBarE R₁ R₂ Rs : ℝ} (W : ℝ) (hδ : 0 < δ) (hL : 0 < L) (hE : 0 < γBarE)
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hRs : 0 < Rs) :
    Tendsto (fun γBarB : ℝ ↦
        sopDiscrete δ L γBarB γBarE R₁ R₂ Rs W - sopLowerDiscrete δ γBarB γBarE R₁ R₂ Rs)
      atTop (𝓝 0) := by
  have hfac : Tendsto (fun γBarB : ℝ ↦ |1 - Real.exp (-(W / (L * γBarB)))|) atTop (𝓝 0) := by
    simpa [abs_zero] using (tendsto_exp_factor_atTop_gammaBarB L W hL).abs
  refine squeeze_zero_norm' ?_ hfac
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γBarB hB
  rw [Real.norm_eq_abs, sopDiscrete_sub_sopLowerDiscrete, abs_mul]
  have hnn : 0 ≤ sopLowerDiscrete δ γBarB γBarE R₁ R₂ Rs :=
    sopLowerDiscrete_nonneg hδ hB hE hR₁ hR hRs
  have hle : sopLowerDiscrete δ γBarB γBarE R₁ R₂ Rs ≤ 1 :=
    sopLowerDiscrete_le_one hδ hB hE hR₁ hR hRs
  have habs_le : |1 - sopLowerDiscrete δ γBarB γBarE R₁ R₂ Rs| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith
  exact mul_le_of_le_one_right (abs_nonneg _) habs_le

/-- Asymptotic tightness regime (3) ($L \to \infty$): for $\bar{\gamma}_B > 0$,
$\mathcal{P}_{\mathrm{out}}^D$ converges to $\mathcal{P}_{\mathrm{out}}^{D,L}$ as the number of RIS
elements $L \to \infty$. -/
theorem tendsto_sopDiscrete_atTop_L (δ γBarB γBarE R₁ R₂ Rs W : ℝ) (hB : 0 < γBarB) :
    Tendsto (fun L : ℝ ↦ sopDiscrete δ L γBarB γBarE R₁ R₂ Rs W) atTop
      (𝓝 (sopLowerDiscrete δ γBarB γBarE R₁ R₂ Rs)) := by
  have h1 : Tendsto (fun L : ℝ ↦ L * γBarB) atTop atTop :=
    Tendsto.atTop_mul_const hB tendsto_id
  have h2 : Tendsto (fun L : ℝ ↦ W / (L * γBarB)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  have h3 : Tendsto (fun L : ℝ ↦ Real.exp (-(W / (L * γBarB)))) atTop (𝓝 (Real.exp (-0))) :=
    (Real.continuous_exp.tendsto (-0)).comp h2.neg
  have h4 := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (h3.mul (tendsto_const_nhds (x := 1 - sopLowerDiscrete δ γBarB γBarE R₁ R₂ Rs)))
  simp only [neg_zero, Real.exp_zero, one_mul, sub_sub_cancel,
    ← sopDiscrete_eq_one_sub_exp_mul] at h4
  exact h4

/-- Standard exponential integral $\int_0^\infty e^{-y} \, dy = 1$. -/
theorem integral_Ioi_exp_neg : (∫ y in Ioi (0 : ℝ), Real.exp (-y)) = 1 := by
  have h := integral_Ioi_pdfBobDiscrete zero_lt_one zero_lt_one
  simpa [pdfBobDiscrete_def] using h

/-- Nonnegativity and power upper bound
$0 \le G_{2,2}^{1,2}(z \mid \alpha, 1; \alpha, 0) \le z^\alpha / \alpha$ for $\alpha > 0$ and
$z > 0$. -/
theorem meijerG_12_22_bounds_of_pos {α z : ℝ} (hα : 0 < α) (hz : 0 < z) :
    0 ≤ Real.meijerG 1 2 ![α, 1] ![α, 0] z ∧ Real.meijerG 1 2 ![α, 1] ![α, 0] z ≤ z ^ α / α := by
  rw [Real.meijerG_two_two_eq_integral_lowerIncompleteGamma hα hz]
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun y (hy : 0 < y) ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hy.le _) (Real.exp_pos _).le)
      (TauCeti.lowerIncompleteGamma_nonneg _ _), ?_⟩
  have hint_exp : IntegrableOn (fun y : ℝ ↦ Real.exp (-y)) (Ioi 0) :=
    (integrableOn_pdfBobDiscrete zero_lt_one zero_lt_one).congr_fun
      (fun y _ ↦ by simp [pdfBobDiscrete_def]) measurableSet_Ioi
  have hle :
      (∫ y in Ioi (0 : ℝ), y ^ (-α) * Real.exp (-y) * TauCeti.lowerIncompleteGamma α (z * y)) ≤
        ∫ y in Ioi (0 : ℝ), (z ^ α / α) * Real.exp (-y) := by
    refine setIntegral_mono_on
      ((integrableOn_rpow_exp_mul_lowerIncompleteGamma hα zero_lt_one hz).congr_fun
        (fun y _ ↦ by simp) measurableSet_Ioi)
      (hint_exp.const_mul _) measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    calc
      y ^ (-α) * Real.exp (-y) * TauCeti.lowerIncompleteGamma α (z * y)
        ≤ y ^ (-α) * Real.exp (-y) * ((z * y) ^ α / α) :=
          mul_le_mul_of_nonneg_left (lowerIncompleteGamma_le_rpow_div hα (mul_nonneg hz.le hy.le))
            (mul_nonneg (Real.rpow_nonneg hy.le _) (Real.exp_pos _).le)
      _ = (z ^ α / α) * Real.exp (-y) := by
          rw [Real.mul_rpow hz.le hy.le]
          have hypow : y ^ (-α) * y ^ α = 1 := by
            rw [← Real.rpow_add hy, neg_add_cancel, Real.rpow_zero]
          linear_combination (z ^ α / α) * Real.exp (-y) * hypow
  rwa [MeasureTheory.integral_const_mul, integral_Ioi_exp_neg, mul_one] at hle

/-- Below the positive half-line ($z \le 0$), $G_{2,2}^{1,2}(z \mid \alpha, 1; \alpha, 0) = 0$. -/
theorem meijerG_12_22_eq_zero_of_nonpos_right (α : ℝ) {z : ℝ} (hz : z ≤ 0) :
    Real.meijerG 1 2 ![α, 1] ![α, 0] z = 0 :=
  Real.meijerG_of_nonpos 1 2 ![α, 1] ![α, 0] hz

/-- Outside the positive parameter range ($\alpha \le 0$),
$G_{2,2}^{1,2}(z \mid \alpha, 1; \alpha, 0) = 0$. -/
theorem meijerG_12_22_eq_zero_of_nonpos_left {α : ℝ} (hα : α ≤ 0) (z : ℝ) :
    Real.meijerG 1 2 ![α, 1] ![α, 0] z = 0 := by
  refine Real.meijerG_of_not_separated ?_ z
  rw [Real.meijerGSeparated_iff]
  rintro ⟨_, _, hsep⟩
  have h0 := hsep (1 : Fin 2) (0 : Fin 2) (by decide) (by decide)
  simp at h0
  linarith

/-- Uniform bound on $|G_{2,2}^{1,2}(c / R_s(R_t) \mid \alpha, 1; \alpha, 0)|$ for target secrecy
rates $R_t \in [-1, 1]$. -/
theorem abs_meijerG_12_22_div_secrecyRateRatio_le (α c : ℝ) {Rt : ℝ}
    (hRt : Rt ∈ Icc (-1 : ℝ) 1) :
    |Real.meijerG 1 2 ![α, 1] ![α, 0] (c / secrecyRateRatio Rt)| ≤ |(2 * c) ^ α / α| := by
  by_cases hα : 0 < α
  · by_cases hc : 0 < c
    · have hbounds := meijerG_12_22_bounds_of_pos hα (div_pos hc (secrecyRateRatio_pos Rt))
      have hRs_ge : (2 : ℝ) ^ (-1 : ℝ) ≤ secrecyRateRatio Rt := by
        rw [secrecyRateRatio_def]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two hRt.1
      have hz_le : c / secrecyRateRatio Rt ≤ 2 * c := by
        calc
          c / secrecyRateRatio Rt ≤ c / (2 : ℝ) ^ (-1 : ℝ) :=
            div_le_div_of_nonneg_left hc.le (by positivity) hRs_ge
          _ = 2 * c := by rw [Real.rpow_neg_one, div_inv_eq_mul, mul_comm]
      have hpow_le : (c / secrecyRateRatio Rt) ^ α / α ≤ (2 * c) ^ α / α :=
        div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (div_pos hc (secrecyRateRatio_pos Rt)).le hz_le hα.le) hα.le
      rw [abs_of_nonneg hbounds.1,
        abs_of_pos (div_pos (Real.rpow_pos_of_pos (by positivity : 0 < 2 * c) α) hα)]
      exact hbounds.2.trans hpow_le
    · push Not at hc
      rw [meijerG_12_22_eq_zero_of_nonpos_right α
        (div_nonpos_of_nonpos_of_nonneg hc (secrecyRateRatio_pos Rt).le), abs_zero]
      exact abs_nonneg _
  · push Not at hα
    rw [meijerG_12_22_eq_zero_of_nonpos_left hα, abs_zero]
    exact abs_nonneg _

/-- Asymptotic tightness regime (2) ($R_t \to 0$): for $L > 0$ and $\bar{\gamma}_B > 0$, the gap
$\mathcal{P}_{\mathrm{out}}^D(R_t) - \mathcal{P}_{\mathrm{out}}^{D,L}(R_t)$ converges to $0$ as the
target secrecy rate $R_t \to 0$. -/
theorem tendsto_sopDiscrete_nhds_zero_Rt (δ L γBarB γBarE R₁ R₂ : ℝ)
    (hL : 0 < L) (hB : 0 < γBarB) :
    Tendsto (fun Rt : ℝ ↦
      sopDiscrete δ L γBarB γBarE R₁ R₂ (secrecyRateRatio Rt) (secrecyRateShift Rt) -
        sopLowerDiscrete δ γBarB γBarE R₁ R₂ (secrecyRateRatio Rt)) (𝓝 0) (𝓝 0) := by
  have hRs_cont : Continuous secrecyRateRatio := by
    rw [funext secrecyRateRatio_def]
    exact continuous_const.rpow continuous_id fun _ ↦ Or.inl two_ne_zero
  have hW_cont : Continuous secrecyRateShift := by
    rw [funext secrecyRateShift_def]
    exact (continuous_const.rpow continuous_id fun _ ↦ Or.inl two_ne_zero).sub continuous_const
  let α := 1 + 2 / δ
  let c₁ := R₁ ^ δ * γBarB / γBarE
  let c₂ := R₂ ^ δ * γBarB / γBarE
  let M := |(2 * c₂) ^ α / α| + |(2 * c₁) ^ α / α|
  let K : ℝ → ℝ := fun Rt ↦
    |(1 - Real.exp (-(secrecyRateShift Rt / (L * γBarB)))) *
      (2 / (δ * (R₂ ^ 2 - R₁ ^ 2))) *
      (secrecyRateRatio Rt * γBarE / γBarB) ^ (2 / δ)| * M
  have hpow_cont :
      ContinuousAt (fun Rt : ℝ ↦ (secrecyRateRatio Rt * γBarE / γBarB) ^ (2 / δ)) 0 := by
    by_cases hE : γBarE = 0
    · have heq : (fun Rt : ℝ ↦ (secrecyRateRatio Rt * γBarE / γBarB) ^ (2 / δ)) =
          fun _ ↦ (0 : ℝ) ^ (2 / δ) := by
        ext Rt; simp [hE]
      rw [heq]; exact continuousAt_const
    · have h0_ne : secrecyRateRatio 0 * γBarE / γBarB ≠ 0 := by
        simp [secrecyRateRatio_def, hE, hB.ne']
      exact ContinuousAt.comp (g := fun x : ℝ ↦ x ^ (2 / δ))
        (f := fun Rt : ℝ ↦ secrecyRateRatio Rt * γBarE / γBarB)
        (Real.continuousAt_rpow_const _ (2 / δ) (Or.inl h0_ne))
        ((hRs_cont.mul continuous_const).div_const γBarB).continuousAt
  have hexp_cont :
      ContinuousAt (fun Rt : ℝ ↦ 1 - Real.exp (-(secrecyRateShift Rt / (L * γBarB)))) 0 :=
    continuousAt_const.sub ((Real.continuous_exp.continuousAt).comp
      (hW_cont.continuousAt.div continuousAt_const (mul_pos hL hB).ne').neg)
  have hK_cont : ContinuousAt K 0 :=
    (((hexp_cont.mul continuousAt_const).mul hpow_cont).abs).mul continuousAt_const
  have hK_tendsto : Tendsto K (𝓝 0) (𝓝 0) := by
    have hK0 : K 0 = 0 := by simp [K, secrecyRateShift_def]
    simpa [hK0] using hK_cont.tendsto
  refine squeeze_zero_norm' ?_ hK_tendsto
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
    with Rt hRt
  rw [Real.norm_eq_abs, sopDiscrete_sub_sopLowerDiscrete, sopLowerDiscrete_def, sub_sub_cancel,
    show R₁ ^ δ * γBarB / (secrecyRateRatio Rt * γBarE) = c₁ / secrecyRateRatio Rt by
      dsimp only [c₁]; ring,
    show R₂ ^ δ * γBarB / (secrecyRateRatio Rt * γBarE) = c₂ / secrecyRateRatio Rt by
      dsimp only [c₂]; ring,
    ← mul_assoc, ← mul_assoc, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc
    |Real.meijerG 1 2 ![1 + 2 / δ, 1] ![1 + 2 / δ, 0] (c₂ / secrecyRateRatio Rt) -
        Real.meijerG 1 2 ![1 + 2 / δ, 1] ![1 + 2 / δ, 0] (c₁ / secrecyRateRatio Rt)|
      ≤ |Real.meijerG 1 2 ![α, 1] ![α, 0] (c₂ / secrecyRateRatio Rt)| +
          |Real.meijerG 1 2 ![α, 1] ![α, 0] (c₁ / secrecyRateRatio Rt)| := abs_sub _ _
    _ ≤ M := add_le_add (abs_meijerG_12_22_div_secrecyRateRatio_le α c₂ hRt)
        (abs_meijerG_12_22_div_secrecyRateRatio_le α c₁ hRt)

/-- Joint verification of the discrete-phase secrecy metrics, integral derivations, and asymptotic
tightness theorems on the concrete benchmark channel `sectionIVChannel`
($d_{AR} = 1$, $d_{RB} = 4/5$, $R_1 = 1/10$, $R_2 = 1$, $\delta = 37/10$, $L = 8$, $R_t = 4/5$). -/
theorem sectionIVChannel_discreteSecrecy_instantiation :
    let ch := sectionIVChannel
    let γBarB := avgSNR ch.transmitPower ch.noiseVariance ch.distAliceRIS ch.pathLossExp
    let γBarE := avgSNR ch.transmitPower ch.noiseVariance ch.distAliceRIS ch.pathLossExp
    let Rt : ℝ := 4 / 5
    let Rs := secrecyRateRatio Rt
    let W := secrecyRateShift Rt
    ch.Positive ∧
      sopLowerDiscrete ch.pathLossExp γBarB γBarE ch.innerRadius ch.outerRadius Rs ≤
        sopDiscrete ch.pathLossExp (ch.numElements : ℝ) γBarB γBarE ch.innerRadius
          ch.outerRadius Rs W ∧
      sopLowerDiscrete ch.pathLossExp γBarB γBarE ch.innerRadius ch.outerRadius Rs ≤ 1 ∧
      sopIntegral (cdfBobDiscrete (ch.numElements : ℝ) γBarB)
          (pdfEveDiscrete ch.pathLossExp (ch.numElements : ℝ) γBarE ch.innerRadius
            ch.outerRadius) Rs W =
        sopDiscrete ch.pathLossExp (ch.numElements : ℝ) γBarB γBarE ch.innerRadius
          ch.outerRadius Rs W ∧
      pnzIntegral (pdfBobDiscrete (ch.numElements : ℝ) γBarB)
          (cdfEveDiscrete ch.pathLossExp (ch.numElements : ℝ) γBarE ch.innerRadius
            ch.outerRadius) =
        pnzDiscrete ch.pathLossExp γBarB γBarE ch.innerRadius ch.outerRadius ∧
      Tendsto (fun L : ℝ ↦
          sopDiscrete ch.pathLossExp L γBarB γBarE ch.innerRadius ch.outerRadius Rs W)
        atTop
        (𝓝 (sopLowerDiscrete ch.pathLossExp γBarB γBarE ch.innerRadius ch.outerRadius Rs)) := by
  dsimp only
  have hpos := (RISWiretapChannel.positive_iff sectionIVChannel).mp sectionIVChannel_positive
  rcases hpos with ⟨hP, hN₀, hd_AR, _, hδ, hR₁, hR, hL_nat⟩
  have hB : 0 < avgSNR sectionIVChannel.transmitPower sectionIVChannel.noiseVariance
      sectionIVChannel.distAliceRIS sectionIVChannel.pathLossExp :=
    avgSNR_pos sectionIVChannel.pathLossExp hP hN₀ hd_AR
  have hL : 0 < (sectionIVChannel.numElements : ℝ) := by
    exact_mod_cast (Nat.zero_lt_one.trans_le hL_nat)
  have hRs : 0 < secrecyRateRatio (4 / 5 : ℝ) := secrecyRateRatio_pos _
  have hW : 0 ≤ secrecyRateShift (4 / 5 : ℝ) := secrecyRateShift_nonneg (by norm_num)
  have hR₂ : 0 < sectionIVChannel.outerRadius := hR₁.trans hR
  refine ⟨sectionIVChannel_positive,
    sopLowerDiscrete_le_sopDiscrete hδ hL hB hB hR₁ hR hRs hW,
    sopLowerDiscrete_le_one hδ hB hB hR₁ hR hRs,
    prop_sopDiscrete_eq_sopIntegral hδ hL hB hB hR₁ hR hRs,
    prop_pnzDiscrete_eq_pnzIntegral hδ hL hB hB hR₁ hR₂,
    tendsto_sopDiscrete_atTop_L _ _ _ _ _ _ _ hB⟩

end Papers.arxiv_2202_05979

end
