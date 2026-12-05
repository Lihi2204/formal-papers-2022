module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Papanikos, Benedikt Wirth, "A
   non-convex variational model for joint polyenergetic CT reconstruction, sensor denoising and
   material decomposition", arXiv:2206.02908 (v1), https://arxiv.org/abs/2206.02908. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2206_02908.DataFidelity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Closed-Form Optimal Photon Count, Bregman Optimality, and KL Taylor Bound

This module formalizes in Lean with standard Lean axioms the closed-form Lambert-$W$ photon-count
minimizer, Bregman global uniqueness, unscaled $y$-update counterexample, and scalar second-order
Kullback–Leibler Taylor upper bound in Sections 2.3 and 3 of Georgios Papanikos and Benedikt
Wirth, *"A non-convex variational model for joint polyenergetic CT reconstruction, sensor
denoising and material decomposition"* (`arXiv:2206.02908v1`).

## Main declarations

* `Papers.arxiv_2206_02908.lambertW_mul_exp_bounds`: linear growth bound
  $0 \le W_0(a e^b) \le |b| + a$.
* `Papers.arxiv_2206_02908.optimalTotalPhotonCountRaw`,
  `Papers.arxiv_2206_02908.optimalPhotonCountRaw`,
  `Papers.arxiv_2206_02908.optimalTotalPhotonCountTop`,
  `Papers.arxiv_2206_02908.optimalPhotonCountTop`,
  `Papers.arxiv_2206_02908.optimalPhotonCountTop_identities_and_minimality`,
  `Papers.arxiv_2206_02908.optimalTotalPhotonCount`,
  `Papers.arxiv_2206_02908.optimalPhotonCount`,
  `Papers.arxiv_2206_02908.optimalPhotonCount_identities_and_minimality`: closed-form
  Lambert-$W$ formulas for $(y_{\boldsymbol{w}}, Y_{\boldsymbol{w}})$ and Bregman unique global
  minimality of `dataFidelity`.
* `Papers.arxiv_2206_02908.unscaledStepYRaw`,
  `Papers.arxiv_2206_02908.lambertW_lt_four_mul_lambertW_div_four`,
  `Papers.arxiv_2206_02908.stepY_unscaled_not_optimal_for_sigma_two`: explicit 2D circular CT
  witness showing that the unscaled formula in `\eqref{eqn:stepY}` fails to minimize
  `dataFidelity` when $\sigma = 2$.
* `Papers.arxiv_2206_02908.klDivReal_exp_taylor_upper`: exact second-order Taylor
  majorization of $s \mapsto d_{\mathrm{KL}}(y, I_0(E) e^{-s})$.

## Source correspondence

* Section 2.3 ("Well-posedness analysis"):
  * Lemma 2.5 : `optimalTotalPhotonCountTop`, `optimalPhotonCountTop`,
    `optimalPhotonCountTop_identities_and_minimality`, `optimalTotalPhotonCount`,
    `optimalPhotonCount`, `optimalPhotonCount_identities_and_minimality`.
* Section 3.1 ("Alternation and forward backward splitting"):
  * Equation (3.1)  discrepancy: `unscaledStepYRaw`,
    `lambertW_lt_four_mul_lambertW_div_four`, `stepY_unscaled_not_optimal_for_sigma_two`.
* Section 3.4 ("Convergence analysis"):
  * Scalar Taylor majorization for Proposition 3.3 :
    `klDivReal_exp_taylor_upper`.

## Formalization Notes

* Equation (3.1)  in `arXiv:2206.02908v1` writes the $y$-update in the
  unscaled form $\mathscr{I}(\boldsymbol{w}^{k-1}) W_0(\mathscr{F}(\boldsymbol{w}^{k-1})
  \exp(f / \sigma^2)) / \mathscr{F}(\boldsymbol{w}^{k-1})$, omitting the $\sigma^2$ and
  $1 / \sigma^2$ factors present in Lemma 2.5 : the true minimizer is
  $\mathscr{I}(\boldsymbol{w}^{k-1}) \sigma^2 W_0(\frac{1}{\sigma^2}
  \mathscr{F}(\boldsymbol{w}^{k-1}) \exp(f / \sigma^2)) / \mathscr{F}(\boldsymbol{w}^{k-1})$.
  The two expressions agree when $\sigma = 1$ and differ whenever $\sigma > 0$, $\sigma \neq 1$.
-/

public section

noncomputable section

open MeasureTheory Measure Metric Module Set Filter Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_02908

/-! ### 1. Lambert-W Bounds and Bregman Optimality for Fixed Material Field -/

/-- Nonnegativity and linear growth bound for the principal Lambert $W$ branch on exponential
products: for all $a \ge 0$ and $b \in \mathbb{R}$, $0 \le W_0(a e^b) \le |b| + a$. -/
theorem lambertW_mul_exp_bounds {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    0 ≤ Real.lambertW (a * Real.exp b) ∧ Real.lambertW (a * Real.exp b) ≤ |b| + a := by
  have hx0 : 0 ≤ a * Real.exp b := mul_nonneg ha (Real.exp_pos b).le
  have hx : -Real.exp (-1) ≤ a * Real.exp b :=
    (neg_nonpos.mpr (Real.exp_pos _).le).trans hx0
  have hw0 : 0 ≤ |b| + a := add_nonneg (abs_nonneg b) ha
  refine ⟨Real.lambertW_nonneg hx0, (Real.lambertW_le_iff hx (by linarith)).mpr ?_⟩
  exact mul_le_mul (le_add_of_nonneg_left (abs_nonneg b))
    (Real.exp_le_exp.mpr ((le_abs_self b).trans (le_add_of_nonneg_right ha)))
    (Real.exp_pos b).le hw0

private lemma isNonnegMaterial_sup_zero' {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {q : ℝ≥0∞}
    (w : MaterialDistributionLp Ω q Nmat) :
    IsNonnegMaterial (fun i ↦ w i ⊔ 0) := by
  rw [isNonnegMaterial_def]
  intro i
  filter_upwards [Lp.coeFn_sup (w i) 0, Lp.coeFn_zero ℝ q (domainMeasure Ω)] with z hsup h0
  rw [hsup, Pi.sup_apply, h0, Pi.zero_apply]
  exact le_sup_right

private lemma sup_zero_eq_self_of_nonneg' {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {q : ℝ≥0∞}
    {w : MaterialDistributionLp Ω q Nmat} (hw : IsNonnegMaterial w) :
    (fun i ↦ w i ⊔ 0) = w := by
  rw [isNonnegMaterial_def] at hw
  funext i
  ext1
  filter_upwards [Lp.coeFn_sup (w i) 0, Lp.coeFn_zero ℝ q (domainMeasure Ω), hw i]
    with z hsup h0 hz
  rw [hsup, Pi.sup_apply, h0, Pi.zero_apply, sup_eq_left.mpr hz]

section OptimalPhotonCount

variable {n Nmat : ℕ} [Fact (2 ≤ n)]
  {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
  {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
  (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
  (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))

/-- Pointwise optimal energy-integrated photon count
$Y_{\boldsymbol{w}}(r) = \sigma^2 W_0(\frac{1}{\sigma^2} \mathscr{F}(\boldsymbol{w})(r)
\exp(f(r) / \sigma^2))$. -/
def optimalTotalPhotonCountRaw
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (g : Fin Nmat → ℝ → ℝ)
    (σ : ℝ) (f : RaySpace n → ℝ) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (w : MaterialDistributionLp Ω q Nmat) (r : RaySpace n) : ℝ :=
  σ ^ 2 * Real.lambertW
    ((1 / σ ^ 2) * polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w r * Real.exp (f r / σ ^ 2))

/-- Definitional unfolding of `optimalTotalPhotonCountRaw`. -/
theorem optimalTotalPhotonCountRaw_def
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (g : Fin Nmat → ℝ → ℝ)
    (σ : ℝ) (f : RaySpace n → ℝ) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (w : MaterialDistributionLp Ω q Nmat) (r : RaySpace n) :
    optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w r =
      σ ^ 2 * Real.lambertW ((1 / σ ^ 2) *
        polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w r * Real.exp (f r / σ ^ 2)) := by
  rfl

/-- Pointwise optimal energy-resolved photon count
$y_{\boldsymbol{w}}(E, r) = \mathscr{I}(\boldsymbol{w})(E, r)
\exp((f(r) - Y_{\boldsymbol{w}}(r)) / \sigma^2)$. -/
def optimalPhotonCountRaw
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (g : Fin Nmat → ℝ → ℝ)
    (σ : ℝ) (f : RaySpace n → ℝ) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (w : MaterialDistributionLp Ω q Nmat) (Er : ℝ × RaySpace n) : ℝ :=
  expectedIntensityRaw hΩb hdisj I₀ g w Er *
    Real.exp ((f Er.2 -
      optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w Er.2) / σ ^ 2)

/-- Definitional unfolding of `optimalPhotonCountRaw`. -/
theorem optimalPhotonCountRaw_def
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (g : Fin Nmat → ℝ → ℝ)
    (σ : ℝ) (f : RaySpace n → ℝ) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (w : MaterialDistributionLp Ω q Nmat) (Er : ℝ × RaySpace n) :
    optimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w Er =
      expectedIntensityRaw hΩb hdisj I₀ g w Er *
        Real.exp ((f Er.2 -
          optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w Er.2) / σ ^ 2) := by
  rfl

/-- Pointwise fixed-point equation and bounds for `optimalTotalPhotonCountRaw`: whenever
$\sigma > 0$ and $I_0 \ge 0$ a.e., $0 \le Y_{\boldsymbol{w}}(r) \le |f(r)| +
\mathscr{F}(\boldsymbol{w})(r)$ and $Y_{\boldsymbol{w}}(r) = \mathscr{F}(\boldsymbol{w})(r)
\exp((f(r) - Y_{\boldsymbol{w}}(r)) / \sigma^2)$. -/
theorem optimalTotalPhotonCountRaw_fixedPoint_and_bounds
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (g : Fin Nmat → ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ) (f : RaySpace n → ℝ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat) (r : RaySpace n) :
    0 ≤ optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w r ∧
      optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w r ≤
        |f r| + polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w r ∧
      optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w r =
        polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w r *
          Real.exp ((f r - optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w r) /
            σ ^ 2) := by
  let Fw := polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w r
  have hFw : 0 ≤ Fw := polyCTForwardRaw_nonneg hΩb hdisj Emin Emax I₀ hI₀_nonneg g w r
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have ha : 0 ≤ (1 / σ ^ 2) * Fw := mul_nonneg (one_div_nonneg.mpr hσ2.le) hFw
  obtain ⟨hW_nn, hW_le⟩ := lambertW_mul_exp_bounds ha (f r / σ ^ 2)
  refine ⟨mul_nonneg hσ2.le hW_nn, ?_, ?_⟩
  · calc
      σ ^ 2 * Real.lambertW ((1 / σ ^ 2) * Fw * Real.exp (f r / σ ^ 2))
        ≤ σ ^ 2 * (|f r / σ ^ 2| + (1 / σ ^ 2) * Fw) :=
          mul_le_mul_of_nonneg_left hW_le hσ2.le
      _ = |f r| + Fw := by
          rw [abs_div, abs_of_pos hσ2]
          field_simp [hσ2.ne']
  · let z := (1 / σ ^ 2) * Fw * Real.exp (f r / σ ^ 2)
    have hz : -Real.exp (-1) ≤ z :=
      (neg_nonpos.mpr (Real.exp_pos _).le).trans (mul_nonneg ha (Real.exp_pos _).le)
    have hmul := Real.lambertW_mul_exp hz
    have hexp_split : Real.exp ((f r - σ ^ 2 * Real.lambertW z) / σ ^ 2) =
        Real.exp (f r / σ ^ 2) * Real.exp (-Real.lambertW z) := by
      have hsub : (f r - σ ^ 2 * Real.lambertW z) / σ ^ 2 = f r / σ ^ 2 - Real.lambertW z := by
        field_simp [hσ2.ne']
      rw [hsub, sub_eq_add_neg, Real.exp_add]
    change σ ^ 2 * Real.lambertW z = Fw * Real.exp ((f r - σ ^ 2 * Real.lambertW z) / σ ^ 2)
    rw [hexp_split]
    calc
      σ ^ 2 * Real.lambertW z
        = σ ^ 2 * (Real.lambertW z * Real.exp (Real.lambertW z)) *
            Real.exp (-Real.lambertW z) := by
          rw [mul_assoc (σ ^ 2), mul_assoc (Real.lambertW z), ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, mul_one]
      _ = σ ^ 2 * z * Real.exp (-Real.lambertW z) := by rw [hmul]
      _ = Fw * (Real.exp (f r / σ ^ 2) * Real.exp (-Real.lambertW z)) := by
          dsimp [z]
          field_simp [hσ2.ne']

/-- Pointwise ratio form of `optimalPhotonCountRaw`: whenever $\sigma > 0$, $I_0 \ge 0$ a.e., and
$\mathscr{F}(\boldsymbol{w})(r) \neq 0$,
$y_{\boldsymbol{w}}(E, r) = \mathscr{I}(\boldsymbol{w})(E, r) \sigma^2
W_0(\frac{1}{\sigma^2} \mathscr{F}(\boldsymbol{w})(r) \exp(f(r) / \sigma^2)) /
\mathscr{F}(\boldsymbol{w})(r)$. -/
theorem optimalPhotonCountRaw_eq_mul_div
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (g : Fin Nmat → ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ) (f : RaySpace n → ℝ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat) (Er : ℝ × RaySpace n)
    (hFw : polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w Er.2 ≠ 0) :
    optimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w Er =
      expectedIntensityRaw hΩb hdisj I₀ g w Er *
        (optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w Er.2 /
          polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w Er.2) := by
  have hfp := (optimalTotalPhotonCountRaw_fixedPoint_and_bounds hΩb hdisj Emin Emax I₀
    hI₀_nonneg g hσ f w Er.2).2.2
  have hexp : Real.exp ((f Er.2 -
      optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w Er.2) / σ ^ 2) =
      optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w Er.2 /
        polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w Er.2 := by
    rw [eq_div_iff hFw, mul_comm]
    exact hfp.symm
  rw [optimalPhotonCountRaw_def, hexp]

private lemma memLp_two_optimalTotalPhotonCountRaw_aux
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (g : Fin Nmat → ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat)
    (hFw_mem : MemLp (polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w) 2 (rayMeasure Ω ξ)) :
    MemLp (optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w) 2 (rayMeasure Ω ξ) := by
  let Fw := polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hz_aesm : AEStronglyMeasurable
      (fun r : RaySpace n ↦ (1 / σ ^ 2) * Fw r * Real.exp (f r / σ ^ 2)) (rayMeasure Ω ξ) := by
    have hdiv : AEStronglyMeasurable (fun r : RaySpace n ↦ f r / σ ^ 2) (rayMeasure Ω ξ) := by
      simpa only [div_eq_mul_inv] using (Lp.aestronglyMeasurable f).mul_const (σ ^ 2)⁻¹
    exact (hFw_mem.aestronglyMeasurable.const_mul (1 / σ ^ 2)).mul
      (Real.continuous_exp.comp_aestronglyMeasurable hdiv)
  have hz_mem : ∀ᵐ r ∂rayMeasure Ω ξ,
      (1 / σ ^ 2) * Fw r * Real.exp (f r / σ ^ 2) ∈ Set.Ici (-Real.exp (-1)) :=
    Eventually.of_forall fun r ↦ (neg_nonpos.mpr (Real.exp_pos _).le).trans
      (mul_nonneg (mul_nonneg (one_div_nonneg.mpr hσ2.le)
        (polyCTForwardRaw_nonneg hΩb hdisj Emin Emax I₀ hI₀_nonneg g w r)) (Real.exp_pos _).le)
  have hY_aesm : AEStronglyMeasurable
      (optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w) (rayMeasure Ω ξ) := by
    classical
    let lamP : ℝ → ℝ := (Set.Ici (-Real.exp (-1))).piecewise Real.lambertW 0
    have hlamP_meas : Measurable lamP :=
      Real.continuousOn_lambertW.measurable_piecewise continuousOn_const measurableSet_Ici
    have hcomp : AEStronglyMeasurable
        (fun r : RaySpace n ↦
          lamP ((1 / σ ^ 2) * Fw r * Real.exp (f r / σ ^ 2))) (rayMeasure Ω ξ) :=
      (hlamP_meas.comp_aemeasurable hz_aesm.aemeasurable).aestronglyMeasurable
    have hcongr : (fun r : RaySpace n ↦
          lamP ((1 / σ ^ 2) * Fw r * Real.exp (f r / σ ^ 2))) =ᵐ[rayMeasure Ω ξ]
        fun r : RaySpace n ↦
          Real.lambertW ((1 / σ ^ 2) * Fw r * Real.exp (f r / σ ^ 2)) :=
      hz_mem.mono fun r hr ↦ Set.piecewise_eq_of_mem _ _ _ hr
    exact (hcomp.congr hcongr).const_mul (σ ^ 2)
  refine ((Lp.memLp f).abs.add hFw_mem).mono hY_aesm (Eventually.of_forall fun r ↦ ?_)
  obtain ⟨hnn, hle, _⟩ := optimalTotalPhotonCountRaw_fixedPoint_and_bounds hΩb hdisj Emin Emax I₀
    hI₀_nonneg g hσ f w r
  have hFw_nn : 0 ≤ Fw r := polyCTForwardRaw_nonneg hΩb hdisj Emin Emax I₀ hI₀_nonneg g w r
  simp only [Pi.add_apply, Pi.abs_apply]
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (add_nonneg (abs_nonneg _) hFw_nn)]
  exact hle

private lemma memLp_one_optimalPhotonCountRaw_aux
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat)
    (hIw_int : Integrable (expectedIntensityRaw hΩb hdisj I₀ g w)
      (energyRayMeasure Ω ξ Emin Emax))
    (hFw_mem : MemLp (polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w) 2 (rayMeasure Ω ξ)) :
    MemLp (optimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w) 1
      (energyRayMeasure Ω ξ Emin Emax) := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  let YwRaw := optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w
  let ywRaw := optimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w
  have hYw_mem2 := memLp_two_optimalTotalPhotonCountRaw_aux hΩb hdisj Emin Emax I₀ hI₀_nonneg g
    hσ f w hFw_mem
  have hYw_int : Integrable YwRaw (rayMeasure Ω ξ) :=
    memLp_one_iff_integrable.mp (hYw_mem2.mono_exponent one_le_two)
  have hexp_aesm : AEStronglyMeasurable
      (fun Er : ℝ × RaySpace n ↦ Real.exp ((f Er.2 - YwRaw Er.2) / σ ^ 2))
      (energyRayMeasure Ω ξ Emin Emax) := by
    have hdiv : AEStronglyMeasurable
        (fun r : RaySpace n ↦ (f r - YwRaw r) / σ ^ 2) (rayMeasure Ω ξ) := by
      have hsub : AEStronglyMeasurable (fun r : RaySpace n ↦ f r - YwRaw r) (rayMeasure Ω ξ) :=
        (Lp.aestronglyMeasurable f).sub hYw_mem2.aestronglyMeasurable
      simpa only [div_eq_mul_inv] using hsub.mul_const (σ ^ 2)⁻¹
    exact (Real.continuous_exp.comp_aestronglyMeasurable hdiv).comp_snd
  have hyw_aesm : AEStronglyMeasurable ywRaw (energyRayMeasure Ω ξ Emin Emax) :=
    (aestronglyMeasurable_expectedIntensityRaw hΩb hdisj Emin Emax I₀ hI₀_meas g hg_meas w).mul
      hexp_aesm
  refine memLp_one_iff_integrable.mpr ⟨hyw_aesm, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hyw_aesm.eNorm]
  have hslice : (fun r : RaySpace n ↦ ∫⁻ E, ‖ywRaw (E, r)‖ₑ ∂energyMeasure Emin Emax)
      =ᵐ[rayMeasure Ω ξ] fun r ↦ ENNReal.ofReal (YwRaw r) := by
    filter_upwards [hIw_int.prod_left_ae] with r hIr
    have hnn_E : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ ywRaw (E, r) :=
      hI₀_nonneg.mono fun E hE ↦ by
        dsimp only [ywRaw, optimalPhotonCountRaw]
        rw [expectedIntensityRaw_def]
        exact mul_nonneg (mul_nonneg hE (Real.exp_pos _).le) (Real.exp_pos _).le
    have hint_E : Integrable (fun E ↦ ywRaw (E, r)) (energyMeasure Emin Emax) := by
      dsimp [ywRaw, optimalPhotonCountRaw]; exact hIr.mul_const _
    have hcongr : ∫⁻ E, ‖ywRaw (E, r)‖ₑ ∂energyMeasure Emin Emax =
        ∫⁻ E, ENNReal.ofReal (ywRaw (E, r)) ∂energyMeasure Emin Emax :=
      lintegral_congr_ae (hnn_E.mono fun E hE ↦ Real.eNorm_eq_ofReal hE)
    have hval : ∫ E, ywRaw (E, r) ∂energyMeasure Emin Emax = YwRaw r := by
      dsimp [ywRaw, optimalPhotonCountRaw]
      rw [integral_mul_const, ← polyCTForwardRaw_def]
      exact (optimalTotalPhotonCountRaw_fixedPoint_and_bounds hΩb hdisj Emin Emax I₀ hI₀_nonneg
        g hσ f w r).2.2.symm
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_E hnn_E, hval]
  rw [lintegral_congr_ae hslice]
  refine (lintegral_mono fun r ↦ ?_).trans_lt hYw_int.2
  rw [Real.eNorm_eq_ofReal (optimalTotalPhotonCountRaw_fixedPoint_and_bounds hΩb hdisj Emin Emax
    I₀ hI₀_nonneg g hσ f w r).1]

private lemma bregman_optimality_aux
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat)
    (hIw_int : Integrable (expectedIntensityRaw hΩb hdisj I₀ g w)
      (energyRayMeasure Ω ξ Emin Emax))
    (hFw_mem : MemLp (polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w) 2 (rayMeasure Ω ξ)) :
    let h_mem1 := memLp_one_optimalPhotonCountRaw_aux hΩb hdisj Emin Emax I₀ hI₀_meas
      hI₀_nonneg g hg_meas hσ f w hIw_int hFw_mem
    let yw := h_mem1.toLp (optimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w)
    (∀ y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax),
      dataFidelity hΩb hdisj Emin Emax I₀ g σ f yw w ≤
        dataFidelity hΩb hdisj Emin Emax I₀ g σ f y w ∧
        (dataFidelity hΩb hdisj Emin Emax I₀ g σ f y w =
          dataFidelity hΩb hdisj Emin Emax I₀ g σ f yw w ↔ y = yw)) ∧
      dataFidelity hΩb hdisj Emin Emax I₀ g σ f yw w < ⊤ := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  have : ENNReal.HolderConjugate 2 2 := inferInstance
  intro h_mem1 yw
  let Iw := expectedIntensityRaw hΩb hdisj I₀ g w
  let Fw := polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w
  let YwRaw := optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w
  let ywRaw := optimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w
  let c : RaySpace n → ℝ := fun r ↦ (f r - YwRaw r) / σ ^ 2
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hcoeff_pos : 0 < 1 / (2 * σ ^ 2) := by positivity
  have hYw_mem2 := memLp_two_optimalTotalPhotonCountRaw_aux hΩb hdisj Emin Emax I₀ hI₀_nonneg g
    hσ f w hFw_mem
  have hc_mem2 : MemLp c 2 (rayMeasure Ω ξ) := by
    have hsub : MemLp (fun r ↦ f r - YwRaw r) 2 (rayMeasure Ω ξ) := (Lp.memLp f).sub hYw_mem2
    simpa only [c, div_eq_mul_inv] using hsub.mul_const (σ ^ 2)⁻¹
  have hyw_coe : (yw : ℝ × RaySpace n → ℝ) =ᵐ[energyRayMeasure Ω ξ Emin Emax] ywRaw :=
    MemLp.coeFn_toLp h_mem1
  have hY_yw_ae : energyIntegralLp Emin Emax yw =ᵐ[rayMeasure Ω ξ] YwRaw := by
    have hswap : ∀ᵐ rE ∂(rayMeasure Ω ξ).prod (energyMeasure Emin Emax),
        yw (rE.2, rE.1) = ywRaw (rE.2, rE.1) :=
      MeasureTheory.QuasiMeasurePreserving.ae
        Measure.measurePreserving_swap.quasiMeasurePreserving hyw_coe
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with r hr
    rw [energyIntegralLp_def, integral_congr_ae hr]
    dsimp [ywRaw, optimalPhotonCountRaw]
    rw [integral_mul_const, ← polyCTForwardRaw_def]
    exact (optimalTotalPhotonCountRaw_fixedPoint_and_bounds hΩb hdisj Emin Emax I₀ hI₀_nonneg g
      hσ f w r).2.2.symm
  have hquad_yw_int : Integrable (fun r ↦ (f r - YwRaw r) ^ 2) (rayMeasure Ω ξ) :=
    (memLp_two_iff_integrable_sq ((Lp.aestronglyMeasurable f).sub hYw_mem2.aestronglyMeasurable)).mp
      ((Lp.memLp f).sub hYw_mem2)
  have hA_yw_eq : ∫⁻ r, ENNReal.ofReal ((f r - energyIntegralLp Emin Emax yw r) ^ 2)
      ∂rayMeasure Ω ξ = ENNReal.ofReal (∫ r, (f r - YwRaw r) ^ 2 ∂rayMeasure Ω ξ) := by
    have hc1 : ∫⁻ r, ENNReal.ofReal ((f r - energyIntegralLp Emin Emax yw r) ^ 2) ∂rayMeasure Ω ξ =
        ∫⁻ r, ENNReal.ofReal ((f r - YwRaw r) ^ 2) ∂rayMeasure Ω ξ :=
      lintegral_congr_ae (hY_yw_ae.mono fun r hr ↦ by dsimp only; rw [hr])
    rw [hc1, ← ofReal_integral_eq_lintegral_ofReal hquad_yw_int
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  have hkl_yw_ae : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax,
      klDivReal (yw Er) (Iw Er) = ENNReal.ofReal (ywRaw Er * c Er.2 - ywRaw Er + Iw Er) ∧
        0 ≤ ywRaw Er * c Er.2 - ywRaw Er + Iw Er := by
    filter_upwards [hyw_coe,
      expectedIntensityRaw_nonneg_ae hΩb hdisj Emin Emax I₀ hI₀_nonneg g w] with Er hcoe hInn
    rw [hcoe]
    rcases eq_or_lt_of_le hInn with hI0 | hI_pos
    · have hy0 : ywRaw Er = 0 := by
        dsimp [ywRaw, optimalPhotonCountRaw]; rw [← hI0, zero_mul]
      dsimp only [Iw]
      rw [hy0, ← hI0]
      simp
    · have hy_pos : 0 < ywRaw Er := mul_pos hI_pos (Real.exp_pos _)
      have hdiv : ywRaw Er / Iw Er = Real.exp (c Er.2) := by
        dsimp [ywRaw, optimalPhotonCountRaw, c, Iw, YwRaw]; field_simp [hI_pos.ne']
      dsimp only [Iw] at hdiv ⊢
      have hnn := klDivReal_real_nonneg hy_pos.le hI_pos
      rw [hdiv, Real.log_exp] at hnn
      rw [klDivReal_of_pos hy_pos hI_pos, hdiv, Real.log_exp]
      exact ⟨rfl, hnn⟩
  let kwSlice : RaySpace n → ℝ := fun r ↦ YwRaw r * c r - YwRaw r + Fw r
  have hkwSlice_int : Integrable kwSlice (rayMeasure Ω ξ) :=
    (((hYw_mem2.integrable_mul hc_mem2).sub
      (memLp_one_iff_integrable.mp (hYw_mem2.mono_exponent one_le_two))).add
      (memLp_one_iff_integrable.mp (hFw_mem.mono_exponent one_le_two)))
  have hkl_yw_aem : AEMeasurable (fun Er ↦ klDivReal (yw Er) (Iw Er))
      (energyRayMeasure Ω ξ Emin Emax) :=
    measurable_klDivReal.comp_aemeasurable
      ((Lp.aestronglyMeasurable yw).aemeasurable.prodMk hIw_int.aestronglyMeasurable.aemeasurable)
  have hB_yw_eq : ∫⁻ Er, klDivReal (yw Er) (Iw Er) ∂energyRayMeasure Ω ξ Emin Emax =
      ENNReal.ofReal (∫ r, kwSlice r ∂rayMeasure Ω ξ) := by
    rw [lintegral_prod_symm _ hkl_yw_aem]
    have hswap : ∀ᵐ rE ∂(rayMeasure Ω ξ).prod (energyMeasure Emin Emax),
        klDivReal (yw (rE.2, rE.1)) (Iw (rE.2, rE.1)) =
          ENNReal.ofReal (ywRaw (rE.2, rE.1) * c rE.1 - ywRaw (rE.2, rE.1) + Iw (rE.2, rE.1)) ∧
          0 ≤ ywRaw (rE.2, rE.1) * c rE.1 - ywRaw (rE.2, rE.1) + Iw (rE.2, rE.1) :=
      MeasureTheory.QuasiMeasurePreserving.ae
        Measure.measurePreserving_swap.quasiMeasurePreserving hkl_yw_ae
    have hslice_eq : (fun r ↦ ∫⁻ E, klDivReal (yw (E, r)) (Iw (E, r)) ∂energyMeasure Emin Emax)
        =ᵐ[rayMeasure Ω ξ] fun r ↦ ENNReal.ofReal (kwSlice r) := by
      filter_upwards [Measure.ae_ae_of_ae_prod hswap, hIw_int.prod_left_ae] with r hr hIr
      have hyr_int : Integrable (fun E ↦ ywRaw (E, r)) (energyMeasure Emin Emax) := by
        dsimp [ywRaw, optimalPhotonCountRaw]; exact hIr.mul_const _
      have hexpr_int : Integrable (fun E ↦ ywRaw (E, r) * c r - ywRaw (E, r) + Iw (E, r))
          (energyMeasure Emin Emax) := ((hyr_int.mul_const (c r)).sub hyr_int).add hIr
      have hint_val : ∫ E, (ywRaw (E, r) * c r - ywRaw (E, r) + Iw (E, r))
          ∂energyMeasure Emin Emax = kwSlice r := by
        have hy_int_eq : ∫ E, ywRaw (E, r) ∂energyMeasure Emin Emax = YwRaw r := by
          dsimp [ywRaw, optimalPhotonCountRaw]
          rw [integral_mul_const, ← polyCTForwardRaw_def]
          exact (optimalTotalPhotonCountRaw_fixedPoint_and_bounds hΩb hdisj Emin Emax I₀
            hI₀_nonneg g hσ f w r).2.2.symm
        have hsub_int : Integrable (fun E ↦ ywRaw (E, r) * c r - ywRaw (E, r))
            (energyMeasure Emin Emax) := (hyr_int.mul_const (c r)).sub hyr_int
        rw [integral_add hsub_int hIr,
          integral_sub (hyr_int.mul_const (c r)) hyr_int, integral_mul_const, hy_int_eq]
        dsimp only [kwSlice, Fw]
        rw [polyCTForwardRaw_def]
      rw [lintegral_congr_ae (hr.mono fun _ h ↦ h.1), ← hint_val,
        ← ofReal_integral_eq_lintegral_ofReal hexpr_int (hr.mono fun _ h ↦ h.2)]
    have hkw_nn : ∀ᵐ r ∂rayMeasure Ω ξ, 0 ≤ kwSlice r := by
      filter_upwards [Measure.ae_ae_of_ae_prod hswap, hIw_int.prod_left_ae] with r hr hIr
      have hyr_int : Integrable (fun E ↦ ywRaw (E, r)) (energyMeasure Emin Emax) := by
        dsimp [ywRaw, optimalPhotonCountRaw]; exact hIr.mul_const _
      have hy_int_eq : ∫ E, ywRaw (E, r) ∂energyMeasure Emin Emax = YwRaw r := by
        dsimp [ywRaw, optimalPhotonCountRaw]
        rw [integral_mul_const, ← polyCTForwardRaw_def]
        exact (optimalTotalPhotonCountRaw_fixedPoint_and_bounds hΩb hdisj Emin Emax I₀
          hI₀_nonneg g hσ f w r).2.2.symm
      have hval : kwSlice r = ∫ E, (ywRaw (E, r) * c r - ywRaw (E, r) + Iw (E, r))
          ∂energyMeasure Emin Emax := by
        have hsub_int : Integrable (fun E ↦ ywRaw (E, r) * c r - ywRaw (E, r))
            (energyMeasure Emin Emax) := (hyr_int.mul_const (c r)).sub hyr_int
        rw [integral_add hsub_int hIr,
          integral_sub (hyr_int.mul_const (c r)) hyr_int, integral_mul_const, hy_int_eq]
        dsimp only [kwSlice, Fw]
        rw [polyCTForwardRaw_def]
      rw [hval]
      exact integral_nonneg_of_ae (hr.mono fun _ h ↦ h.2)
    rw [lintegral_congr_ae hslice_eq,
      ← ofReal_integral_eq_lintegral_ofReal hkwSlice_int hkw_nn]
  have hDF_yw_lt : dataFidelity hΩb hdisj Emin Emax I₀ g σ f yw w < ⊤ := by
    rw [dataFidelity_def, hA_yw_eq, hB_yw_eq]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  refine ⟨fun y ↦ ?_, hDF_yw_lt⟩
  by_cases hy_fin : dataFidelity hΩb hdisj Emin Emax I₀ g σ f y w = ⊤
  · rw [hy_fin]
    refine ⟨le_top, ⟨fun h ↦ False.elim (hDF_yw_lt.ne h.symm), fun h ↦ ?_⟩⟩
    subst h; exact False.elim (hDF_yw_lt.ne hy_fin)
  · have hy_lt : dataFidelity hΩb hdisj Emin Emax I₀ g σ f y w < ⊤ := lt_top_iff_ne_top.mpr hy_fin
    rw [dataFidelity_def] at hy_lt
    obtain ⟨hA_mul_lt, hB_y_lt⟩ := ENNReal.add_lt_top.mp hy_lt
    have hcoeff_ne0 : ENNReal.ofReal (1 / (2 * σ ^ 2)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hcoeff_pos).ne'
    have hA_y_lt : ∫⁻ r, ENNReal.ofReal ((f r - energyIntegralLp Emin Emax y r) ^ 2)
        ∂rayMeasure Ω ξ < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hcoeff_ne0] at hA_mul_lt
      exact lt_irrefl ⊤ hA_mul_lt
    let Y := energyIntegralLp Emin Emax y
    have hY_aesm := aestronglyMeasurable_energyIntegralLp Emin Emax y
    have hquad_y_int : Integrable (fun r ↦ (f r - Y r) ^ 2) (rayMeasure Ω ξ) :=
      ⟨((Lp.aestronglyMeasurable f).sub hY_aesm).pow 2, by
        simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (sq_nonneg _)] using hA_y_lt⟩
    have hfY_mem2 : MemLp (fun r ↦ f r - Y r) 2 (rayMeasure Ω ξ) :=
      (memLp_two_iff_integrable_sq ((Lp.aestronglyMeasurable f).sub hY_aesm)).mpr hquad_y_int
    have hY_mem2 : MemLp Y 2 (rayMeasure Ω ξ) := by
      have heq : Y = fun r ↦ f r - (f r - Y r) := funext fun r ↦ by ring
      rw [heq]
      exact (Lp.memLp f).sub hfY_mem2
    have hA_y_eq : ∫⁻ r, ENNReal.ofReal ((f r - Y r) ^ 2) ∂rayMeasure Ω ξ =
        ENNReal.ofReal (∫ r, (f r - Y r) ^ 2 ∂rayMeasure Ω ξ) :=
      (ofReal_integral_eq_lintegral_ofReal hquad_y_int
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
    have hkl_y_aem : AEMeasurable (fun Er ↦ klDivReal (y Er) (Iw Er))
        (energyRayMeasure Ω ξ Emin Emax) :=
      measurable_klDivReal.comp_aemeasurable
        ((Lp.aestronglyMeasurable y).aemeasurable.prodMk hIw_int.aestronglyMeasurable.aemeasurable)
    have hkl_yyw_aem : AEMeasurable (fun Er ↦ klDivReal (y Er) (yw Er))
        (energyRayMeasure Ω ξ Emin Emax) :=
      measurable_klDivReal.comp_aemeasurable
        ((Lp.aestronglyMeasurable y).aemeasurable.prodMk
          (Lp.aestronglyMeasurable yw).aemeasurable)
    have hk_y_int : Integrable (fun Er ↦ (klDivReal (y Er) (Iw Er)).toReal)
        (energyRayMeasure Ω ξ Emin Emax) :=
      integrable_toReal_of_lintegral_ne_top hkl_y_aem hB_y_lt.ne
    have hk_yw_int : Integrable (fun Er ↦ (klDivReal (yw Er) (Iw Er)).toReal)
        (energyRayMeasure Ω ξ Emin Emax) :=
      integrable_toReal_of_lintegral_ne_top hkl_yw_aem
        (by rw [hB_yw_eq]; exact ENNReal.ofReal_ne_top)
    have hpt_decomp : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax,
        klDivReal (y Er) (yw Er) ≠ ⊤ ∧
          (klDivReal (y Er) (yw Er)).toReal =
            (klDivReal (y Er) (Iw Er)).toReal - (klDivReal (yw Er) (Iw Er)).toReal -
              (y Er - yw Er) * c Er.2 := by
      filter_upwards [ae_lt_top' hkl_y_aem hB_y_lt.ne, hyw_coe,
        expectedIntensityRaw_nonneg_ae hΩb hdisj Emin Emax I₀ hI₀_nonneg g w]
        with Er hy_ne hcoe hInn
      obtain ⟨hy_nn, _, himp⟩ := klDivReal_ne_top_iff.mp hy_ne.ne
      rw [hcoe]
      rcases eq_or_lt_of_le hInn with hI0 | hI_pos
      · have hy0 : y Er = 0 := himp hI0.symm
        have hyw0 : ywRaw Er = 0 := by dsimp [ywRaw, optimalPhotonCountRaw]; rw [← hI0, zero_mul]
        dsimp only [Iw]
        rw [hy0, hyw0, ← hI0]
        simp
      · have hyw_pos : 0 < ywRaw Er := mul_pos hI_pos (Real.exp_pos _)
        have hfin_yyw : klDivReal (y Er) (ywRaw Er) ≠ ⊤ :=
          klDivReal_ne_top_iff.mpr ⟨hy_nn, hyw_pos.le, fun h0 ↦ absurd h0 hyw_pos.ne'⟩
        refine ⟨hfin_yyw, ?_⟩
        have hdiv_yw : ywRaw Er / Iw Er = Real.exp (c Er.2) := by
          dsimp [ywRaw, optimalPhotonCountRaw, c, Iw, YwRaw]; field_simp [hI_pos.ne']
        dsimp only [Iw] at hdiv_yw ⊢
        rw [klDivReal_of_nonneg_of_pos hy_nn hyw_pos,
          ENNReal.toReal_ofReal (klDivReal_real_nonneg hy_nn hyw_pos),
          klDivReal_of_nonneg_of_pos hy_nn hI_pos,
          ENNReal.toReal_ofReal (klDivReal_real_nonneg hy_nn hI_pos),
          klDivReal_of_pos hyw_pos hI_pos,
          ENNReal.toReal_ofReal (klDivReal_real_nonneg hyw_pos.le hI_pos),
          hdiv_yw, Real.log_exp]
        rcases eq_or_lt_of_le hy_nn with hy0 | hy_pos
        · rw [← hy0]; ring
        · have hlog_split :
              Real.log (y Er / expectedIntensityRaw hΩb hdisj I₀ g w Er) =
                Real.log (y Er / ywRaw Er) + c Er.2 := by
            have h1 : y Er / expectedIntensityRaw hΩb hdisj I₀ g w Er =
                (y Er / ywRaw Er) * (ywRaw Er / expectedIntensityRaw hΩb hdisj I₀ g w Er) := by
              field_simp [hyw_pos.ne', hI_pos.ne']
            rw [h1, Real.log_mul (div_pos hy_pos hyw_pos).ne' (div_pos hyw_pos hI_pos).ne',
              hdiv_yw, Real.log_exp]
          rw [hlog_split]; ring
    let sliceYYw : RaySpace n → ℝ := fun r ↦
      (∫ E, (klDivReal (y (E, r)) (Iw (E, r))).toReal ∂energyMeasure Emin Emax) -
        (∫ E, (klDivReal (yw (E, r)) (Iw (E, r))).toReal ∂energyMeasure Emin Emax) -
        (Y r - YwRaw r) * c r
    have hYc_int : Integrable (fun r ↦ (Y r - YwRaw r) * c r) (rayMeasure Ω ξ) :=
      (hY_mem2.sub hYw_mem2).integrable_mul hc_mem2
    have hsliceYYw_int : Integrable sliceYYw (rayMeasure Ω ξ) :=
      ((hk_y_int.integral_prod_right).sub (hk_yw_int.integral_prod_right)).sub hYc_int
    have hswap_pt := MeasureTheory.QuasiMeasurePreserving.ae
      Measure.measurePreserving_swap.quasiMeasurePreserving hpt_decomp
    have hy_int_prod : Integrable y (energyRayMeasure Ω ξ Emin Emax) :=
      memLp_one_iff_integrable.mp (Lp.memLp y)
    have hyw_int_prod : Integrable yw (energyRayMeasure Ω ξ Emin Emax) :=
      memLp_one_iff_integrable.mp (Lp.memLp yw)
    have hae_all : ∀ᵐ r ∂rayMeasure Ω ξ,
        (∫⁻ E, klDivReal (y (E, r)) (yw (E, r)) ∂energyMeasure Emin Emax =
          ENNReal.ofReal (sliceYYw r)) ∧ 0 ≤ sliceYYw r := by
      filter_upwards [Measure.ae_ae_of_ae_prod hswap_pt, hk_y_int.prod_left_ae,
        hk_yw_int.prod_left_ae, hy_int_prod.prod_left_ae, hyw_int_prod.prod_left_ae,
        hY_yw_ae] with r hr hky hkyw hyr hywr hYyw
      have hrhs_int : Integrable (fun E ↦
          (klDivReal (y (E, r)) (Iw (E, r))).toReal -
            (klDivReal (yw (E, r)) (Iw (E, r))).toReal - (y (E, r) - yw (E, r)) * c r)
          (energyMeasure Emin Emax) :=
        (hky.sub hkyw).sub ((hyr.sub hywr).mul_const (c r))
      have hrhs_nn : ∀ᵐ E ∂energyMeasure Emin Emax,
          0 ≤ (klDivReal (y (E, r)) (Iw (E, r))).toReal -
            (klDivReal (yw (E, r)) (Iw (E, r))).toReal - (y (E, r) - yw (E, r)) * c r :=
        hr.mono fun _ hE ↦ by
          simp only [Prod.swap_prod_mk] at hE
          exact hE.2 ▸ ENNReal.toReal_nonneg
      have hrhs_val : ∫ E, ((klDivReal (y (E, r)) (Iw (E, r))).toReal -
            (klDivReal (yw (E, r)) (Iw (E, r))).toReal - (y (E, r) - yw (E, r)) * c r)
          ∂energyMeasure Emin Emax = sliceYYw r := by
        have hsub_kl : Integrable (fun E ↦
            (klDivReal (y (E, r)) (Iw (E, r))).toReal -
              (klDivReal (yw (E, r)) (Iw (E, r))).toReal)
            (energyMeasure Emin Emax) := hky.sub hkyw
        have hsub_y : Integrable (fun E ↦ (y (E, r) - yw (E, r)) * c r)
            (energyMeasure Emin Emax) := (hyr.sub hywr).mul_const (c r)
        rw [integral_sub hsub_kl hsub_y, integral_sub hky hkyw, integral_mul_const,
          integral_sub hyr hywr, ← energyIntegralLp_def, ← energyIntegralLp_def, hYyw]
      have hcongr_E : (fun E ↦ klDivReal (y (E, r)) (yw (E, r))) =ᵐ[energyMeasure Emin Emax]
          fun E ↦ ENNReal.ofReal ((klDivReal (y (E, r)) (Iw (E, r))).toReal -
            (klDivReal (yw (E, r)) (Iw (E, r))).toReal - (y (E, r) - yw (E, r)) * c r) :=
        hr.mono fun _ hE ↦ by
          simp only [Prod.swap_prod_mk] at hE
          dsimp only
          rw [← hE.2, ENNReal.ofReal_toReal hE.1]
      have hnn_r : 0 ≤ sliceYYw r := hrhs_val ▸ integral_nonneg_of_ae hrhs_nn
      refine ⟨?_, hnn_r⟩
      rw [lintegral_congr_ae hcongr_E, ← ofReal_integral_eq_lintegral_ofReal hrhs_int hrhs_nn,
        hrhs_val]
    have hslice_eq := hae_all.mono fun _ h ↦ h.1
    have hslice_nn := hae_all.mono fun _ h ↦ h.2
    have hKL_yyw_eq : ∫⁻ Er, klDivReal (y Er) (yw Er) ∂energyRayMeasure Ω ξ Emin Emax =
        ENNReal.ofReal (∫ r, sliceYYw r ∂rayMeasure Ω ξ) := by
      rw [lintegral_prod_symm _ hkl_yyw_aem, lintegral_congr_ae hslice_eq,
        ← ofReal_integral_eq_lintegral_ofReal hsliceYYw_int hslice_nn]
    have hKL_yyw_toReal : (∫⁻ Er, klDivReal (y Er) (yw Er)
        ∂energyRayMeasure Ω ξ Emin Emax).toReal =
        (∫⁻ Er, klDivReal (y Er) (Iw Er) ∂energyRayMeasure Ω ξ Emin Emax).toReal -
          (∫⁻ Er, klDivReal (yw Er) (Iw Er) ∂energyRayMeasure Ω ξ Emin Emax).toReal -
          ∫ r, (Y r - YwRaw r) * c r ∂rayMeasure Ω ξ := by
      have hnn_int : 0 ≤ ∫ r, sliceYYw r ∂rayMeasure Ω ξ :=
        integral_nonneg_of_ae hslice_nn
      rw [hKL_yyw_eq, ENNReal.toReal_ofReal hnn_int]
      have hsplit : ∫ r, sliceYYw r ∂rayMeasure Ω ξ =
          (∫ r, ((∫ E, (klDivReal (y (E, r)) (Iw (E, r))).toReal ∂energyMeasure Emin Emax) -
            ∫ E, (klDivReal (yw (E, r)) (Iw (E, r))).toReal ∂energyMeasure Emin Emax)
              ∂rayMeasure Ω ξ) -
          ∫ r, (Y r - YwRaw r) * c r ∂rayMeasure Ω ξ :=
        integral_sub ((hk_y_int.integral_prod_right).sub (hk_yw_int.integral_prod_right)) hYc_int
      have hsplit2 :
          (∫ r, ((∫ E, (klDivReal (y (E, r)) (Iw (E, r))).toReal ∂energyMeasure Emin Emax) -
            ∫ E, (klDivReal (yw (E, r)) (Iw (E, r))).toReal ∂energyMeasure Emin Emax)
              ∂rayMeasure Ω ξ) =
          (∫ r, ∫ E, (klDivReal (y (E, r)) (Iw (E, r))).toReal ∂energyMeasure Emin Emax
              ∂rayMeasure Ω ξ) -
            ∫ r, ∫ E, (klDivReal (yw (E, r)) (Iw (E, r))).toReal ∂energyMeasure Emin Emax
              ∂rayMeasure Ω ξ :=
        integral_sub hk_y_int.integral_prod_right hk_yw_int.integral_prod_right
      rw [hsplit, hsplit2, ← integral_prod_symm _ hk_y_int, ← integral_prod_symm _ hk_yw_int,
        integral_toReal hkl_y_aem (ae_lt_top' hkl_y_aem hB_y_lt.ne),
        integral_toReal hkl_yw_aem
          (ae_lt_top' hkl_yw_aem (by rw [hB_yw_eq]; exact ENNReal.ofReal_ne_top))]
    have hquad_diff_int : Integrable (fun r ↦ (Y r - YwRaw r) ^ 2) (rayMeasure Ω ξ) :=
      (memLp_two_iff_integrable_sq (hY_aesm.sub hYw_mem2.aestronglyMeasurable)).mp
        (hY_mem2.sub hYw_mem2)
    have hquad_ident : (1 / (2 * σ ^ 2)) * (∫ r, (f r - Y r) ^ 2 ∂rayMeasure Ω ξ -
        ∫ r, (f r - YwRaw r) ^ 2 ∂rayMeasure Ω ξ) =
        (1 / (2 * σ ^ 2)) * ∫ r, (Y r - YwRaw r) ^ 2 ∂rayMeasure Ω ξ +
          ∫ r, (Y r - YwRaw r) * (-c r) ∂rayMeasure Ω ξ := by
      rw [← integral_sub hquad_y_int hquad_yw_int, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hquad_diff_int.const_mul _) (by simpa using hYc_int.neg)]
      refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
      dsimp [c]
      field_simp [hσ2.ne']
      ring
    have hDF_y_toReal : (dataFidelity hΩb hdisj Emin Emax I₀ g σ f y w).toReal =
        (1 / (2 * σ ^ 2)) * ∫ r, (f r - Y r) ^ 2 ∂rayMeasure Ω ξ +
          (∫⁻ Er, klDivReal (y Er) (Iw Er) ∂energyRayMeasure Ω ξ Emin Emax).toReal := by
      rw [dataFidelity_def, hA_y_eq,
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          hB_y_lt.ne,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hcoeff_pos.le,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hDF_yw_toReal : (dataFidelity hΩb hdisj Emin Emax I₀ g σ f yw w).toReal =
        (1 / (2 * σ ^ 2)) * ∫ r, (f r - YwRaw r) ^ 2 ∂rayMeasure Ω ξ +
          (∫⁻ Er, klDivReal (yw Er) (Iw Er) ∂energyRayMeasure Ω ξ Emin Emax).toReal := by
      rw [dataFidelity_def, hA_yw_eq,
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          (by rw [hB_yw_eq]; exact ENNReal.ofReal_ne_top),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hcoeff_pos.le,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hbregman : (dataFidelity hΩb hdisj Emin Emax I₀ g σ f y w).toReal -
        (dataFidelity hΩb hdisj Emin Emax I₀ g σ f yw w).toReal =
        (1 / (2 * σ ^ 2)) * ∫ r, (Y r - YwRaw r) ^ 2 ∂rayMeasure Ω ξ +
          (∫⁻ Er, klDivReal (y Er) (yw Er) ∂energyRayMeasure Ω ξ Emin Emax).toReal := by
      have hneg_c : ∫ r, (Y r - YwRaw r) * (-c r) ∂rayMeasure Ω ξ =
          -∫ r, (Y r - YwRaw r) * c r ∂rayMeasure Ω ξ := by
        simp only [mul_neg, integral_neg]
      linarith [hDF_y_toReal, hDF_yw_toReal, hquad_ident, hKL_yyw_toReal, hneg_c]
    have hquad_nn : 0 ≤ (1 / (2 * σ ^ 2)) * ∫ r, (Y r - YwRaw r) ^ 2 ∂rayMeasure Ω ξ :=
      mul_nonneg hcoeff_pos.le (integral_nonneg fun _ ↦ sq_nonneg _)
    have hkl_nn : 0 ≤ (∫⁻ Er, klDivReal (y Er) (yw Er) ∂energyRayMeasure Ω ξ Emin Emax).toReal :=
      ENNReal.toReal_nonneg
    have hle_DF : dataFidelity hΩb hdisj Emin Emax I₀ g σ f yw w ≤
        dataFidelity hΩb hdisj Emin Emax I₀ g σ f y w := by
      rw [← ENNReal.toReal_le_toReal hDF_yw_lt.ne hy_fin]
      linarith
    refine ⟨hle_DF, ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
    have htoReal0 : (∫⁻ Er, klDivReal (y Er) (yw Er)
        ∂energyRayMeasure Ω ξ Emin Emax).toReal = 0 := by
      have hdiff0 : (dataFidelity hΩb hdisj Emin Emax I₀ g σ f y w).toReal -
          (dataFidelity hΩb hdisj Emin Emax I₀ g σ f yw w).toReal = 0 := by rw [heq, sub_self]
      linarith
    have hlint0 : ∫⁻ Er, klDivReal (y Er) (yw Er) ∂energyRayMeasure Ω ξ Emin Emax = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp htoReal0 |>.resolve_right
        (by rw [hKL_yyw_eq]; exact ENNReal.ofReal_ne_top)
    have hae0 := (lintegral_eq_zero_iff' hkl_yyw_aem).mp hlint0
    ext1
    filter_upwards [hae0] with Er hEr
    exact (klDivReal_eq_zero_iff.mp hEr).2

/-- $L^2(\Sigma)$ regularity of `optimalTotalPhotonCountRaw` for arbitrary signed
$\boldsymbol{w} \in (L^\infty(\Omega))^{N_{\mathrm{mat}}}$. -/
theorem memLp_two_optimalTotalPhotonCountRaw_of_top
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, |g i E| ≤ C)
    {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (w : MaterialDistributionLp Ω ⊤ Nmat) :
    MemLp (optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f (q := ⊤) w) 2
      (rayMeasure Ω ξ) := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  exact memLp_two_optimalTotalPhotonCountRaw_aux hΩb hdisj Emin Emax I₀ hI₀_nonneg g hσ f w
    ((memLp_top_polyCTForwardRaw_of_top hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_int g hg_meas
      hg_bdd w).mono_exponent le_top)

/-- Optimal energy-integrated photon count $Y_{\boldsymbol{w}} \in L^2(\Sigma)$ for arbitrary
signed $\boldsymbol{w} \in (L^\infty(\Omega))^{N_{\mathrm{mat}}}$. -/
def optimalTotalPhotonCountTop
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, |g i E| ≤ C)
    {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (w : MaterialDistributionLp Ω ⊤ Nmat) : Lp ℝ 2 (rayMeasure Ω ξ) :=
  (memLp_two_optimalTotalPhotonCountRaw_of_top hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int
    g hg_meas hg_bdd hσ f w).toLp
    (optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f (q := ⊤) w)

/-- $L^1([E_{\min}, E_{\max}] \times \Sigma)$ regularity of `optimalPhotonCountRaw` for arbitrary
signed $\boldsymbol{w} \in (L^\infty(\Omega))^{N_{\mathrm{mat}}}$. -/
theorem memLp_one_optimalPhotonCountRaw_of_top
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, |g i E| ≤ C)
    {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (w : MaterialDistributionLp Ω ⊤ Nmat) :
    MemLp (optimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f (q := ⊤) w) 1
      (energyRayMeasure Ω ξ Emin Emax) := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  exact memLp_one_optimalPhotonCountRaw_aux hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg g hg_meas
    hσ f w
    (integrable_expectedIntensityRaw_of_top hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_int g hg_meas
      hg_bdd w)
    ((memLp_top_polyCTForwardRaw_of_top hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_int g hg_meas
      hg_bdd w).mono_exponent le_top)

/-- Optimal energy-resolved photon count $y_{\boldsymbol{w}} \in
L^1([E_{\min}, E_{\max}] \times \Sigma)$ for arbitrary signed
$\boldsymbol{w} \in (L^\infty(\Omega))^{N_{\mathrm{mat}}}$. -/
def optimalPhotonCountTop
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, |g i E| ≤ C)
    {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (w : MaterialDistributionLp Ω ⊤ Nmat) : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax) :=
  (memLp_one_optimalPhotonCountRaw_of_top hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
    hg_meas hg_bdd hσ f w).toLp
    (optimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f (q := ⊤) w)

theorem coeFn_optimalTotalPhotonCountTop
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, |g i E| ≤ C)
    {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (w : MaterialDistributionLp Ω ⊤ Nmat) :
    optimalTotalPhotonCountTop hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
      hg_bdd hσ f w =ᵐ[rayMeasure Ω ξ]
      optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f (q := ⊤) w :=
  MemLp.coeFn_toLp _

theorem coeFn_optimalPhotonCountTop
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, |g i E| ≤ C)
    {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (w : MaterialDistributionLp Ω ⊤ Nmat) :
    optimalPhotonCountTop hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
      hg_bdd hσ f w =ᵐ[energyRayMeasure Ω ξ Emin Emax]
      optimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f (q := ⊤) w :=
  MemLp.coeFn_toLp _

/-- Closed-form characterizing identities and unique global minimality of the photon count
$(y_{\boldsymbol{w}}, Y_{\boldsymbol{w}})$ for any $f \in L^2(\Sigma)$ and
$\boldsymbol{w} \in (L^\infty(\Omega))^{N_{\mathrm{mat}}}$. -/
theorem optimalPhotonCountTop_identities_and_minimality
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, |g i E| ≤ C)
    {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (w : MaterialDistributionLp Ω ⊤ Nmat) :
    let Yw := optimalTotalPhotonCountTop hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
      hg_meas hg_bdd hσ f w
    let yw := optimalPhotonCountTop hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
      hg_meas hg_bdd hσ f w
    (∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax,
      yw Er = expectedIntensityRaw hΩb hdisj I₀ g w Er *
        Real.exp ((f Er.2 - Yw Er.2) / σ ^ 2)) ∧
    (energyIntegralLp Emin Emax yw =ᵐ[rayMeasure Ω ξ] Yw) ∧
    (∀ᵐ r ∂rayMeasure Ω ξ,
      Yw r = polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w r *
        Real.exp ((f r - Yw r) / σ ^ 2) ∧
      Yw r = σ ^ 2 * Real.lambertW ((1 / σ ^ 2) *
        polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w r * Real.exp (f r / σ ^ 2))) ∧
    dataFidelity hΩb hdisj Emin Emax I₀ g σ f yw w < ⊤ ∧
    ∀ y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax),
      dataFidelity hΩb hdisj Emin Emax I₀ g σ f yw w ≤
        dataFidelity hΩb hdisj Emin Emax I₀ g σ f y w ∧
      (dataFidelity hΩb hdisj Emin Emax I₀ g σ f y w =
        dataFidelity hΩb hdisj Emin Emax I₀ g σ f yw w ↔ y = yw) := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  intro Yw yw
  have hcY := coeFn_optimalTotalPhotonCountTop hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int
    g hg_meas hg_bdd hσ f w
  have hcy := coeFn_optimalPhotonCountTop hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
    hg_meas hg_bdd hσ f w
  have hcY_snd : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax,
      Yw Er.2 = optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w Er.2 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hcY
  have hid1 : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax,
      yw Er = expectedIntensityRaw hΩb hdisj I₀ g w Er *
        Real.exp ((f Er.2 - Yw Er.2) / σ ^ 2) := by
    filter_upwards [hcy, hcY_snd] with Er hy hY
    rw [hy, hY, optimalPhotonCountRaw_def]
  have hid2 : energyIntegralLp Emin Emax yw =ᵐ[rayMeasure Ω ξ] Yw := by
    have hswap : ∀ᵐ rE ∂(rayMeasure Ω ξ).prod (energyMeasure Emin Emax),
        yw (rE.2, rE.1) = optimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w (rE.2, rE.1) :=
      MeasureTheory.QuasiMeasurePreserving.ae
        Measure.measurePreserving_swap.quasiMeasurePreserving hcy
    filter_upwards [Measure.ae_ae_of_ae_prod hswap, hcY] with r hr hYr
    rw [energyIntegralLp_def, integral_congr_ae hr, hYr]
    dsimp [optimalPhotonCountRaw]
    rw [integral_mul_const, ← polyCTForwardRaw_def]
    exact (optimalTotalPhotonCountRaw_fixedPoint_and_bounds hΩb hdisj Emin Emax I₀ hI₀_nonneg g
      hσ f w r).2.2.symm
  have hid3 : ∀ᵐ r ∂rayMeasure Ω ξ,
      Yw r = polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w r * Real.exp ((f r - Yw r) / σ ^ 2) ∧
      Yw r = σ ^ 2 * Real.lambertW ((1 / σ ^ 2) *
        polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w r * Real.exp (f r / σ ^ 2)) := by
    filter_upwards [hcY] with r hYr
    rw [hYr]
    exact ⟨(optimalTotalPhotonCountRaw_fixedPoint_and_bounds hΩb hdisj Emin Emax I₀ hI₀_nonneg g
      hσ f w r).2.2, rfl⟩
  have hbreg := bregman_optimality_aux hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg g hg_meas hσ f w
    (integrable_expectedIntensityRaw_of_top hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_int g hg_meas
      hg_bdd w)
    ((memLp_top_polyCTForwardRaw_of_top hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_int g hg_meas
      hg_bdd w).mono_exponent le_top)
  exact ⟨hid1, hid2, hid3, hbreg.2, hbreg.1⟩

/-- $L^2(\Sigma)$ regularity of `optimalTotalPhotonCountRaw` for nonnegative material fields
$\boldsymbol{w} \in (L^q(\Omega))^{N_{\mathrm{mat}}}$ ($1 \le q \le \infty$). -/
theorem memLp_two_optimalTotalPhotonCountRaw
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {w : MaterialDistributionLp Ω q Nmat}
    (hw : IsNonnegMaterial w) :
    MemLp (optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w) 2 (rayMeasure Ω ξ) :=
  memLp_two_optimalTotalPhotonCountRaw_aux hΩb hdisj Emin Emax I₀ hI₀_nonneg g hσ f w
    (memLp_polyCTForwardRaw hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
      hg_nonneg 2 hw)

/-- Optimal energy-integrated photon count $Y_{\boldsymbol{w}} \in L^2(\Sigma)$ on
$(L^q(\Omega))^{N_{\mathrm{mat}}}$ (clamping negative material components to $0$ outside the
nonnegative cone, so it agrees with `optimalTotalPhotonCountRaw` for all $\boldsymbol{w} \ge 0$).
-/
def optimalTotalPhotonCount
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat) :
    Lp ℝ 2 (rayMeasure Ω ξ) :=
  (memLp_two_optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
    hg_meas hg_nonneg hσ f (isNonnegMaterial_sup_zero' w)).toLp
    (optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f (fun i ↦ w i ⊔ 0))

/-- $L^1([E_{\min}, E_{\max}] \times \Sigma)$ regularity of `optimalPhotonCountRaw` for
nonnegative material fields $\boldsymbol{w} \in (L^q(\Omega))^{N_{\mathrm{mat}}}$. -/
theorem memLp_one_optimalPhotonCountRaw
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {w : MaterialDistributionLp Ω q Nmat}
    (hw : IsNonnegMaterial w) :
    MemLp (optimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w) 1
      (energyRayMeasure Ω ξ Emin Emax) :=
  memLp_one_optimalPhotonCountRaw_aux hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg g hg_meas hσ f w
    (memLp_one_iff_integrable.mp (memLp_one_expectedIntensityRaw hΩb hdisj Emin Emax I₀ hI₀_meas
      hI₀_nonneg hI₀_int g hg_meas hg_nonneg hw))
    (memLp_polyCTForwardRaw hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
      hg_nonneg 2 hw)

/-- Optimal energy-resolved photon count $y_{\boldsymbol{w}} \in
L^1([E_{\min}, E_{\max}] \times \Sigma)$ on $(L^q(\Omega))^{N_{\mathrm{mat}}}$. -/
def optimalPhotonCount
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat) :
    Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax) :=
  (memLp_one_optimalPhotonCountRaw hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
    hg_nonneg hσ f (isNonnegMaterial_sup_zero' w)).toLp
    (optimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f (fun i ↦ w i ⊔ 0))

theorem coeFn_optimalTotalPhotonCount_of_nonneg
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {w : MaterialDistributionLp Ω q Nmat}
    (hw : IsNonnegMaterial w) :
    optimalTotalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
      hg_nonneg hσ f w =ᵐ[rayMeasure Ω ξ]
      optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w := by
  have heq := sup_zero_eq_self_of_nonneg' hw
  exact (MemLp.coeFn_toLp _).trans
    (EventuallyEq.of_eq (congrArg (optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f) heq))

theorem coeFn_optimalPhotonCount_of_nonneg
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {w : MaterialDistributionLp Ω q Nmat}
    (hw : IsNonnegMaterial w) :
    optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
      hg_nonneg hσ f w =ᵐ[energyRayMeasure Ω ξ Emin Emax]
      optimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w := by
  have heq := sup_zero_eq_self_of_nonneg' hw
  exact (MemLp.coeFn_toLp _).trans
    (EventuallyEq.of_eq (congrArg (optimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f) heq))

/-- Closed-form characterizing identities and unique global minimality of
$(y_{\boldsymbol{w}}, Y_{\boldsymbol{w}})$ for nonnegative material fields
$\boldsymbol{w} \in (L^q(\Omega))^{N_{\mathrm{mat}}}$. -/
theorem optimalPhotonCount_identities_and_minimality
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {w : MaterialDistributionLp Ω q Nmat}
    (hw : IsNonnegMaterial w) :
    let Yw := optimalTotalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
      hg_meas hg_nonneg hσ f w
    let yw := optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
      hg_meas hg_nonneg hσ f w
    (∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax,
      yw Er = expectedIntensityRaw hΩb hdisj I₀ g w Er *
        Real.exp ((f Er.2 - Yw Er.2) / σ ^ 2)) ∧
    (energyIntegralLp Emin Emax yw =ᵐ[rayMeasure Ω ξ] Yw) ∧
    (∀ᵐ r ∂rayMeasure Ω ξ,
      Yw r = polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w r *
        Real.exp ((f r - Yw r) / σ ^ 2) ∧
      Yw r = σ ^ 2 * Real.lambertW ((1 / σ ^ 2) *
        polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w r * Real.exp (f r / σ ^ 2))) ∧
    dataFidelity hΩb hdisj Emin Emax I₀ g σ f yw w < ⊤ ∧
    ∀ y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax),
      dataFidelity hΩb hdisj Emin Emax I₀ g σ f yw w ≤
        dataFidelity hΩb hdisj Emin Emax I₀ g σ f y w ∧
      (dataFidelity hΩb hdisj Emin Emax I₀ g σ f y w =
        dataFidelity hΩb hdisj Emin Emax I₀ g σ f yw w ↔ y = yw) := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  intro Yw yw
  have hcY := coeFn_optimalTotalPhotonCount_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg
    hI₀_int g hg_meas hg_nonneg hσ f hw
  have hcy := coeFn_optimalPhotonCount_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg
    hI₀_int g hg_meas hg_nonneg hσ f hw
  have hcY_snd : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax,
      Yw Er.2 = optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w Er.2 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hcY
  have hid1 : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax,
      yw Er = expectedIntensityRaw hΩb hdisj I₀ g w Er *
        Real.exp ((f Er.2 - Yw Er.2) / σ ^ 2) := by
    filter_upwards [hcy, hcY_snd] with Er hy hY
    rw [hy, hY, optimalPhotonCountRaw_def]
  have hid2 : energyIntegralLp Emin Emax yw =ᵐ[rayMeasure Ω ξ] Yw := by
    have hswap : ∀ᵐ rE ∂(rayMeasure Ω ξ).prod (energyMeasure Emin Emax),
        yw (rE.2, rE.1) = optimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w (rE.2, rE.1) :=
      MeasureTheory.QuasiMeasurePreserving.ae
        Measure.measurePreserving_swap.quasiMeasurePreserving hcy
    filter_upwards [Measure.ae_ae_of_ae_prod hswap, hcY] with r hr hYr
    rw [energyIntegralLp_def, integral_congr_ae hr, hYr]
    dsimp [optimalPhotonCountRaw]
    rw [integral_mul_const, ← polyCTForwardRaw_def]
    exact (optimalTotalPhotonCountRaw_fixedPoint_and_bounds hΩb hdisj Emin Emax I₀ hI₀_nonneg g
      hσ f w r).2.2.symm
  have hid3 : ∀ᵐ r ∂rayMeasure Ω ξ,
      Yw r = polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w r * Real.exp ((f r - Yw r) / σ ^ 2) ∧
      Yw r = σ ^ 2 * Real.lambertW ((1 / σ ^ 2) *
        polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w r * Real.exp (f r / σ ^ 2)) := by
    filter_upwards [hcY] with r hYr
    rw [hYr]
    exact ⟨(optimalTotalPhotonCountRaw_fixedPoint_and_bounds hΩb hdisj Emin Emax I₀ hI₀_nonneg g
      hσ f w r).2.2, rfl⟩
  have hbreg := bregman_optimality_aux hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg g hg_meas hσ f w
    (memLp_one_iff_integrable.mp (memLp_one_expectedIntensityRaw hΩb hdisj Emin Emax I₀ hI₀_meas
      hI₀_nonneg hI₀_int g hg_meas hg_nonneg hw))
    (memLp_polyCTForwardRaw hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
      hg_nonneg 2 hw)
  have hyw_eq : yw = (memLp_one_optimalPhotonCountRaw_aux hΩb hdisj Emin Emax I₀ hI₀_meas
      hI₀_nonneg g hg_meas hσ f w
      (memLp_one_iff_integrable.mp (memLp_one_expectedIntensityRaw hΩb hdisj Emin Emax I₀ hI₀_meas
        hI₀_nonneg hI₀_int g hg_meas hg_nonneg hw))
      (memLp_polyCTForwardRaw hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
        hg_nonneg 2 hw)).toLp
      (optimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w) := by
    ext1
    exact hcy.trans (MemLp.coeFn_toLp _).symm
  dsimp only at hbreg
  rw [← hyw_eq] at hbreg
  exact ⟨hid1, hid2, hid3, hbreg.2, hbreg.1⟩

/-- Pointwise unscaled $y$-update expression
$\mathscr{I}(\boldsymbol{w})(E, r) \exp(f(r) / \sigma^2 -
W_0(\mathscr{F}(\boldsymbol{w})(r) \exp(f(r) / \sigma^2)))$ omitting the $1 / \sigma^2$ factor
inside $W_0$. -/
def unscaledStepYRaw
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (g : Fin Nmat → ℝ → ℝ)
    (σ : ℝ) (f : RaySpace n → ℝ) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (w : MaterialDistributionLp Ω q Nmat) (Er : ℝ × RaySpace n) : ℝ :=
  expectedIntensityRaw hΩb hdisj I₀ g w Er *
    Real.exp (f Er.2 / σ ^ 2 -
      Real.lambertW (polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w Er.2 * Real.exp (f Er.2 / σ ^ 2)))

/-- Definitional unfolding of `unscaledStepYRaw`. -/
theorem unscaledStepYRaw_def
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (g : Fin Nmat → ℝ → ℝ)
    (σ : ℝ) (f : RaySpace n → ℝ) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (w : MaterialDistributionLp Ω q Nmat) (Er : ℝ × RaySpace n) :
    unscaledStepYRaw hΩb hdisj Emin Emax I₀ g σ f w Er =
      expectedIntensityRaw hΩb hdisj I₀ g w Er *
        Real.exp (f Er.2 / σ ^ 2 - Real.lambertW
          (polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w Er.2 * Real.exp (f Er.2 / σ ^ 2))) := by
  rfl

end OptimalPhotonCount

/-- Strict inequality $W_0(z) < 4 W_0(z / 4)$ for every $z > 0$ (and in particular
$W_0(1) < 4 W_0(1 / 4)$), witnessing the discrepancy when $\sigma = 2$. -/
theorem lambertW_lt_four_mul_lambertW_div_four {z : ℝ} (hz : 0 < z) :
    Real.lambertW z < 4 * Real.lambertW (z / 4) := by
  have hz4 : 0 < z / 4 := div_pos hz (by norm_num)
  have hu : 0 < Real.lambertW (z / 4) := Real.lambertW_pos hz4
  have hz_ge : -Real.exp (-1) ≤ z := (neg_nonpos.mpr (Real.exp_pos _).le).trans hz.le
  have hz4_ge : -Real.exp (-1) ≤ z / 4 := (neg_nonpos.mpr (Real.exp_pos _).le).trans hz4.le
  have hmul4 : Real.lambertW (z / 4) * Real.exp (Real.lambertW (z / 4)) = z / 4 :=
    Real.lambertW_mul_exp hz4_ge
  have hgt : z < (4 * Real.lambertW (z / 4)) * Real.exp (4 * Real.lambertW (z / 4)) := by
    calc
      z = 4 * (Real.lambertW (z / 4) * Real.exp (Real.lambertW (z / 4))) := by linarith
      _ = (4 * Real.lambertW (z / 4)) * Real.exp (Real.lambertW (z / 4)) := by ring
      _ < (4 * Real.lambertW (z / 4)) * Real.exp (4 * Real.lambertW (z / 4)) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by positivity)
  by_contra hle
  push Not at hle
  have hle' := (Real.le_lambertW_iff hz_ge (by linarith)).mp hle
  linarith

/-- Concrete 2D circular CT counterexample for $\sigma = 2$, $I_0 = 1$, $[E_{\min}, E_{\max}] =
[0, 1]$, $f = 0$: for $\boldsymbol{w} = 0$ (where the unscaled formula equals $W_0(1)$ a.e. and
the true minimizer equals $4 W_0(1 / 4)$ a.e.) as well as for the simplex-admissible unit material
field $w_1 = 1_\Omega$ with $g_1 = 1$, the unscaled $y$-update strictly fails to minimize
`dataFidelity`. -/
theorem stepY_unscaled_not_optimal_for_sigma_two :
    let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, isOpen_ball⟩
    let ξ : Set (EuclideanSpace ℝ (Fin 2)) := circularSourceCurve2D 2
    have _ : IsSmoothSourceCurve ξ := isSmoothSourceCurve_circularSourceCurve2D (by norm_num)
    have _ : Fact (2 ≤ 2) := ⟨le_rfl⟩
    let hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) := Metric.isBounded_ball
    let hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      disjoint_circularSourceCurve2D_ball zero_lt_one (by norm_num)
    let I₀ : ℝ → ℝ := fun _ ↦ 1
    let g : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
    let hg_bdd : ∀ i : Fin 1, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure 0 1, |g i E| ≤ C :=
      fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ by simp [g]⟩
    let f : Lp ℝ 2 (rayMeasure Ω ξ) := 0
    let wZero : MaterialDistributionLp Ω ⊤ 1 := 0
    let wOne : MaterialDistributionLp Ω ⊤ 1 := fun _ ↦ domainConstOne hΩb ⊤
    let yOptZero := optimalPhotonCountTop hΩb hdisj 0 1 I₀ measurable_const
      (Eventually.of_forall fun _ ↦ zero_le_one) (integrable_const 1) g
      (fun _ ↦ measurable_const) hg_bdd (by norm_num : (0 : ℝ) < 2) f wZero
    let yUnscaledZero : Lp ℝ 1 (energyRayMeasure Ω ξ 0 1) :=
      have := isFiniteMeasure_energyRayMeasure (Ω := Ω) (ξ := ξ) 0 1
      (MeasureTheory.memLp_const (Real.lambertW 1)).toLp (fun _ ↦ Real.lambertW 1)
    (unscaledStepYRaw hΩb hdisj 0 1 I₀ g 2 f wZero =ᵐ[energyRayMeasure Ω ξ 0 1]
      fun _ ↦ Real.lambertW 1) ∧
    ((yOptZero : ℝ × RaySpace 2 → ℝ) =ᵐ[energyRayMeasure Ω ξ 0 1]
      fun _ ↦ 4 * Real.lambertW (1 / 4)) ∧
    Real.lambertW 1 < 4 * Real.lambertW (1 / 4) ∧
    dataFidelity hΩb hdisj 0 1 I₀ g 2 f yOptZero wZero <
      dataFidelity hΩb hdisj 0 1 I₀ g 2 f yUnscaledZero wZero ∧
    ∃ yUnscaledOne : Lp ℝ 1 (energyRayMeasure Ω ξ 0 1),
      (yUnscaledOne : ℝ × RaySpace 2 → ℝ) =ᵐ[energyRayMeasure Ω ξ 0 1]
        unscaledStepYRaw hΩb hdisj 0 1 I₀ g 2 f wOne ∧
      dataFidelity hΩb hdisj 0 1 I₀ g 2 f
          (optimalPhotonCountTop hΩb hdisj 0 1 I₀ measurable_const
            (Eventually.of_forall fun _ ↦ zero_le_one) (integrable_const 1) g
            (fun _ ↦ measurable_const) hg_bdd (by norm_num : (0 : ℝ) < 2) f wOne) wOne <
        dataFidelity hΩb hdisj 0 1 I₀ g 2 f yUnscaledOne wOne := by
  intro Ω ξ hξ h22 hΩb hdisj I₀ g hg_bdd f wZero wOne yOptZero yUnscaledZero
  have := isFiniteMeasure_rayMeasure Ω ξ
  have := isFiniteMeasure_energyRayMeasure (Ω := Ω) (ξ := ξ) 0 1
  have hE_vol : energyMeasure 0 1 Set.univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  have hE_int1 : ∫ _E, (1 : ℝ) ∂energyMeasure 0 1 = 1 := by
    rw [integral_const, smul_eq_mul, mul_one, Measure.real, hE_vol, ENNReal.toReal_one]
  have hprod_pos : 0 < energyRayMeasure Ω ξ 0 1 Set.univ := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, hE_vol, one_mul]
    exact rayMeasure_univ_pos ⟨0, Metric.mem_ball_self zero_lt_one⟩ hdisj
  have hf_ae : (f : RaySpace 2 → ℝ) =ᵐ[rayMeasure Ω ξ] 0 := Lp.coeFn_zero ℝ 2 (rayMeasure Ω ξ)
  have hf_snd : ∀ᵐ Er ∂energyRayMeasure Ω ξ 0 1, f Er.2 = 0 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hf_ae
  have hD0_ae : ∀ᵐ r ∂rayMeasure Ω ξ, divXRay hΩb hdisj ⊤ (wZero 0) r = 0 := by
    change ∀ᵐ r ∂rayMeasure Ω ξ, divXRay hΩb hdisj ⊤ 0 r = 0
    rw [map_zero]
    exact Lp.coeFn_zero ℝ ⊤ (rayMeasure Ω ξ)
  have hI_zero_ae : ∀ᵐ Er ∂energyRayMeasure Ω ξ 0 1,
      expectedIntensityRaw hΩb hdisj I₀ g wZero Er = 1 ∧
        polyCTForwardRaw hΩb hdisj 0 1 I₀ g wZero Er.2 = 1 := by
    filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      hD0_ae] with Er hD0
    have hI_E : ∀ E : ℝ, expectedIntensityRaw hΩb hdisj I₀ g wZero (E, Er.2) = 1 := fun E ↦ by
      rw [expectedIntensityRaw_def]
      simp [I₀, g, hD0]
    exact ⟨hI_E Er.1, by rw [polyCTForwardRaw_def]; simp_rw [hI_E]; exact hE_int1⟩
  have hunscaled0_ae : unscaledStepYRaw hΩb hdisj 0 1 I₀ g 2 f wZero =ᵐ[energyRayMeasure Ω ξ 0 1]
      fun _ ↦ Real.lambertW 1 := by
    filter_upwards [hf_snd, hI_zero_ae] with Er hf0 ⟨hI1, hF1⟩
    rw [unscaledStepYRaw_def, hI1, hF1, hf0]
    simp only [zero_div, Real.exp_zero, mul_one, zero_sub, one_mul]
    exact (Real.exp_neg (Real.lambertW 1)).trans (by
      rw [Real.exp_lambertW (by linarith [Real.exp_pos (-1)])
        (Real.lambertW_pos zero_lt_one).ne', one_div, inv_inv])
  have hopt0_ae : (yOptZero : ℝ × RaySpace 2 → ℝ) =ᵐ[energyRayMeasure Ω ξ 0 1]
      fun _ ↦ 4 * Real.lambertW (1 / 4) := by
    filter_upwards [coeFn_optimalPhotonCountTop hΩb hdisj 0 1 I₀ measurable_const
      (Eventually.of_forall fun _ ↦ zero_le_one) (integrable_const 1) g
      (fun _ ↦ measurable_const) hg_bdd (by norm_num : (0 : ℝ) < 2) f wZero,
      hf_snd, hI_zero_ae] with Er hcoe hf0 ⟨hI1, hF1⟩
    rw [hcoe, optimalPhotonCountRaw_eq_mul_div hΩb hdisj 0 1 I₀
      (Eventually.of_forall fun _ ↦ zero_le_one) g (by norm_num : (0 : ℝ) < 2) f wZero Er
      (by rw [hF1]; norm_num), optimalTotalPhotonCountRaw_def, hI1, hF1, hf0]
    norm_num
  have hlt_W : Real.lambertW 1 < 4 * Real.lambertW (1 / 4) := by
    simpa using lambertW_lt_four_mul_lambertW_div_four zero_lt_one
  have hne_zero : yUnscaledZero ≠ yOptZero := by
    intro heq
    have hae_eq : (fun _ : ℝ × RaySpace 2 ↦ Real.lambertW 1) =ᵐ[energyRayMeasure Ω ξ 0 1]
        fun _ ↦ 4 * Real.lambertW (1 / 4) := by
      have hc1 : (yUnscaledZero : ℝ × RaySpace 2 → ℝ) =ᵐ[energyRayMeasure Ω ξ 0 1]
          fun _ ↦ Real.lambertW 1 := MemLp.coeFn_toLp _
      have hc2 : (yUnscaledZero : ℝ × RaySpace 2 → ℝ) =ᵐ[energyRayMeasure Ω ξ 0 1]
          (yOptZero : ℝ × RaySpace 2 → ℝ) := by rw [heq]
      exact hc1.symm.trans (hc2.trans hopt0_ae)
    have hfalse : ∀ᵐ _ : ℝ × RaySpace 2 ∂energyRayMeasure Ω ξ 0 1, False :=
      hae_eq.mono fun _ h ↦ hlt_W.ne h
    rw [ae_iff] at hfalse
    simp only [not_false_eq_true, Set.ofPred_true] at hfalse
    exact hprod_pos.ne' hfalse
  have hmin0 := (optimalPhotonCountTop_identities_and_minimality hΩb hdisj 0 1 I₀
    measurable_const (Eventually.of_forall fun _ ↦ zero_le_one) (integrable_const 1) g
    (fun _ ↦ measurable_const) hg_bdd (by norm_num : (0 : ℝ) < 2) f wZero).2.2.2.2 yUnscaledZero
  have hstrict0 : dataFidelity hΩb hdisj 0 1 I₀ g 2 f yOptZero wZero <
      dataFidelity hΩb hdisj 0 1 I₀ g 2 f yUnscaledZero wZero :=
    lt_of_le_of_ne hmin0.1 (fun h ↦ hne_zero (hmin0.2.mp h.symm))
  have hmin1_sigma1 := memLp_one_optimalPhotonCountRaw_of_top hΩb hdisj 0 1 I₀ measurable_const
    (Eventually.of_forall fun _ ↦ zero_le_one) (integrable_const 1) g
    (fun _ ↦ measurable_const) hg_bdd zero_lt_one f wOne
  have hunscaled1_eq_sigma1 : unscaledStepYRaw hΩb hdisj 0 1 I₀ g 2 f wOne
      =ᵐ[energyRayMeasure Ω ξ 0 1] optimalPhotonCountRaw hΩb hdisj 0 1 I₀ g 1 f wOne := by
    filter_upwards [hf_snd] with Er hf0
    rw [unscaledStepYRaw_def, optimalPhotonCountRaw_def, optimalTotalPhotonCountRaw_def]
    simp [hf0]
  let yUnscaledOne : Lp ℝ 1 (energyRayMeasure Ω ξ 0 1) :=
    (hmin1_sigma1.ae_eq hunscaled1_eq_sigma1.symm).toLp
      (unscaledStepYRaw hΩb hdisj 0 1 I₀ g 2 f wOne)
  refine ⟨hunscaled0_ae, hopt0_ae, hlt_W, hstrict0, yUnscaledOne, MemLp.coeFn_toLp _, ?_⟩
  let yOptOne := optimalPhotonCountTop hΩb hdisj 0 1 I₀ measurable_const
    (Eventually.of_forall fun _ ↦ zero_le_one) (integrable_const 1) g
    (fun _ ↦ measurable_const) hg_bdd (by norm_num : (0 : ℝ) < 2) f wOne
  have hmin1 := (optimalPhotonCountTop_identities_and_minimality hΩb hdisj 0 1 I₀
    measurable_const (Eventually.of_forall fun _ ↦ zero_le_one) (integrable_const 1) g
    (fun _ ↦ measurable_const) hg_bdd (by norm_num : (0 : ℝ) < 2) f wOne).2.2.2.2 yUnscaledOne
  refine lt_of_le_of_ne hmin1.1 (fun h ↦ ?_)
  have heq1 : yUnscaledOne = yOptOne := hmin1.2.mp h.symm
  have hae_eq1 : unscaledStepYRaw hΩb hdisj 0 1 I₀ g 2 f wOne =ᵐ[energyRayMeasure Ω ξ 0 1]
      optimalPhotonCountRaw hΩb hdisj 0 1 I₀ g 2 f wOne := by
    have hc1 : (yUnscaledOne : ℝ × RaySpace 2 → ℝ) =ᵐ[energyRayMeasure Ω ξ 0 1]
        unscaledStepYRaw hΩb hdisj 0 1 I₀ g 2 f wOne := MemLp.coeFn_toLp _
    have hc2 : (yUnscaledOne : ℝ × RaySpace 2 → ℝ) =ᵐ[energyRayMeasure Ω ξ 0 1]
        (yOptOne : ℝ × RaySpace 2 → ℝ) := by rw [heq1]
    exact hc1.symm.trans (hc2.trans (coeFn_optimalPhotonCountTop hΩb hdisj 0 1 I₀ measurable_const
      (Eventually.of_forall fun _ ↦ zero_le_one) (integrable_const 1) g
      (fun _ ↦ measurable_const) hg_bdd (by norm_num : (0 : ℝ) < 2) f wOne))
  have hfalse : ∀ᵐ _ : ℝ × RaySpace 2 ∂energyRayMeasure Ω ξ 0 1, False := by
    filter_upwards [hae_eq1, hf_snd] with Er hEq hf0
    have hI_pos : 0 < expectedIntensityRaw hΩb hdisj I₀ g wOne Er := by
      rw [expectedIntensityRaw_def]
      exact mul_pos zero_lt_one (Real.exp_pos _)
    have hF_pos : 0 < polyCTForwardRaw hΩb hdisj 0 1 I₀ g wOne Er.2 := by
      have hI_eq : ∀ E : ℝ, expectedIntensityRaw hΩb hdisj I₀ g wOne (E, Er.2) =
          Real.exp (-divXRay hΩb hdisj ⊤ (wOne 0) Er.2) := fun E ↦ by
        rw [expectedIntensityRaw_def]
        simp [I₀, g]
      rw [polyCTForwardRaw_def]
      simp_rw [hI_eq]
      rw [integral_const, smul_eq_mul, Measure.real, hE_vol, ENNReal.toReal_one, one_mul]
      exact Real.exp_pos _
    have hu_val : unscaledStepYRaw hΩb hdisj 0 1 I₀ g 2 f wOne Er =
        expectedIntensityRaw hΩb hdisj I₀ g wOne Er *
          (Real.lambertW (polyCTForwardRaw hΩb hdisj 0 1 I₀ g wOne Er.2) /
            polyCTForwardRaw hΩb hdisj 0 1 I₀ g wOne Er.2) := by
      rw [unscaledStepYRaw_def, hf0]
      simp only [zero_div, Real.exp_zero, mul_one, zero_sub]
      rw [Real.exp_neg, Real.exp_lambertW
        ((neg_nonpos.mpr (Real.exp_pos _).le).trans hF_pos.le)
        (Real.lambertW_pos hF_pos).ne', inv_div]
    have ho_val : optimalPhotonCountRaw hΩb hdisj 0 1 I₀ g 2 f wOne Er =
        expectedIntensityRaw hΩb hdisj I₀ g wOne Er *
          (4 * Real.lambertW (polyCTForwardRaw hΩb hdisj 0 1 I₀ g wOne Er.2 / 4) /
            polyCTForwardRaw hΩb hdisj 0 1 I₀ g wOne Er.2) := by
      rw [optimalPhotonCountRaw_eq_mul_div hΩb hdisj 0 1 I₀
        (Eventually.of_forall fun _ ↦ zero_le_one) g (by norm_num : (0 : ℝ) < 2) f wOne Er
        hF_pos.ne', optimalTotalPhotonCountRaw_def, hf0]
      congr 2
      norm_num
      ring
    rw [hu_val, ho_val] at hEq
    have hdiv_eq := mul_left_cancel₀ hI_pos.ne' hEq
    have hW_eq : Real.lambertW (polyCTForwardRaw hΩb hdisj 0 1 I₀ g wOne Er.2) =
        4 * Real.lambertW (polyCTForwardRaw hΩb hdisj 0 1 I₀ g wOne Er.2 / 4) :=
      (div_left_inj₀ hF_pos.ne').mp hdiv_eq
    exact (lambertW_lt_four_mul_lambertW_div_four hF_pos).ne hW_eq
  rw [ae_iff] at hfalse
  simp only [not_false_eq_true, Set.ofPred_true] at hfalse
  exact hprod_pos.ne' hfalse

/-! ### 2. Second-Order KL Taylor Upper Bound -/

/-- Exact scalar second-order Taylor remainder identity and quadratic upper bound for
$t \mapsto d_{\mathrm{KL}}(y, I_0 e^{-s_0 - t h})$ when $s_0, s_0 + h \ge 0$, $I_0 \ge 0$,
$y \ge 0$, and $I_0 = 0 \implies y = 0$:
$$d_{\mathrm{KL}}(y, I_0 e^{-s_0 - h}) - d_{\mathrm{KL}}(y, I_0 e^{-s_0})
\le (y - I_0 e^{-s_0}) h + \frac{1}{2} I_0 h^2.$$ -/
theorem klDivReal_exp_taylor_upper {y I₀ s₀ h : ℝ} (hy : 0 ≤ y) (hI₀ : 0 ≤ I₀)
    (hy_zero : I₀ = 0 → y = 0) (hs₀ : 0 ≤ s₀) (hs₁ : 0 ≤ s₀ + h) :
    klDivReal y (I₀ * Real.exp (-(s₀ + h))) ≠ ⊤ ∧
      klDivReal y (I₀ * Real.exp (-s₀)) ≠ ⊤ ∧
      (klDivReal y (I₀ * Real.exp (-(s₀ + h)))).toReal -
          (klDivReal y (I₀ * Real.exp (-s₀))).toReal ≤
        (y - I₀ * Real.exp (-s₀)) * h + (1 / 2 : ℝ) * I₀ * h ^ 2 := by
  rcases eq_or_lt_of_le hI₀ with rfl | hI₀_pos
  · have hy0 : y = 0 := hy_zero rfl
    subst hy0
    simp
  · have hbar0_pos : 0 < I₀ * Real.exp (-s₀) := mul_pos hI₀_pos (Real.exp_pos _)
    have hbar1_pos : 0 < I₀ * Real.exp (-(s₀ + h)) := mul_pos hI₀_pos (Real.exp_pos _)
    have hfin1 : klDivReal y (I₀ * Real.exp (-(s₀ + h))) ≠ ⊤ :=
      klDivReal_ne_top_iff.mpr ⟨hy, hbar1_pos.le, fun h0 ↦ absurd h0 hbar1_pos.ne'⟩
    have hfin0 : klDivReal y (I₀ * Real.exp (-s₀)) ≠ ⊤ :=
      klDivReal_ne_top_iff.mpr ⟨hy, hbar0_pos.le, fun h0 ↦ absurd h0 hbar0_pos.ne'⟩
    refine ⟨hfin1, hfin0, ?_⟩
    rw [klDivReal_of_nonneg_of_pos hy hbar1_pos,
      ENNReal.toReal_ofReal (klDivReal_real_nonneg hy hbar1_pos),
      klDivReal_of_nonneg_of_pos hy hbar0_pos,
      ENNReal.toReal_ofReal (klDivReal_real_nonneg hy hbar0_pos)]
    have hlog_diff :
        (y * Real.log (y / (I₀ * Real.exp (-(s₀ + h)))) - y + I₀ * Real.exp (-(s₀ + h))) -
          (y * Real.log (y / (I₀ * Real.exp (-s₀))) - y + I₀ * Real.exp (-s₀)) =
          y * h + (I₀ * Real.exp (-(s₀ + h)) - I₀ * Real.exp (-s₀)) := by
      rcases eq_or_lt_of_le hy with rfl | hy_pos
      · simp
      · rw [Real.log_div hy_pos.ne' hbar1_pos.ne', Real.log_div hy_pos.ne' hbar0_pos.ne',
          Real.log_mul hI₀_pos.ne' (Real.exp_ne_zero _),
          Real.log_mul hI₀_pos.ne' (Real.exp_ne_zero _),
          Real.log_exp, Real.log_exp]
        ring
    rw [hlog_diff]
    have h_exp_taylor : Real.exp (-(s₀ + h)) - Real.exp (-s₀) ≤
        -Real.exp (-s₀) * h + (1 / 2 : ℝ) * h ^ 2 := by
      let ψ : ℝ → ℝ := fun t ↦ Real.exp (-(s₀ + t * h)) - Real.exp (-s₀) +
        Real.exp (-s₀) * (t * h) - (1 / 2 : ℝ) * h ^ 2 * t ^ 2
      let ψ' : ℝ → ℝ := fun t ↦ -h * Real.exp (-(s₀ + t * h)) +
        h * Real.exp (-s₀) - h ^ 2 * t
      let ψ'' : ℝ → ℝ := fun t ↦ h ^ 2 * (Real.exp (-(s₀ + t * h)) - 1)
      have hderiv1 : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ -(s₀ + x * h)) (-h) t := by
          have h0 := (((hasDerivAt_id t).mul_const h).const_add s₀).fun_neg
          rwa [one_mul] at h0
        have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(s₀ + x * h)))
            (Real.exp (-(s₀ + t * h)) * (-h)) t :=
          (Real.hasDerivAt_exp _).comp t hlin
        have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-s₀) * (x * h))
            (Real.exp (-s₀) * (1 * h)) t :=
          ((hasDerivAt_id t).mul_const h).const_mul (Real.exp (-s₀))
        have h3 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * h ^ 2 * x ^ 2)
            ((1 / 2 : ℝ) * h ^ 2 * (2 * t)) t := by
          have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
            have hm := (hasDerivAt_id t).mul (hasDerivAt_id t)
            have hm' : HasDerivAt (fun x : ℝ ↦ x ^ 2) (1 * t + t * 1) t :=
              hm.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [sq])
            convert hm' using 1
            ring
          exact hsq.const_mul ((1 / 2 : ℝ) * h ^ 2)
        convert ((h1.sub_const (Real.exp (-s₀))).add h2).sub h3 using 1
        dsimp only [ψ']; ring
      have hderiv2 : ∀ t : ℝ, HasDerivAt ψ' (ψ'' t) t := fun t ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ -(s₀ + x * h)) (-h) t := by
          have h0 := (((hasDerivAt_id t).mul_const h).const_add s₀).fun_neg
          rwa [one_mul] at h0
        have h1 : HasDerivAt (fun x : ℝ ↦ -h * Real.exp (-(s₀ + x * h)))
            (-h * (Real.exp (-(s₀ + t * h)) * (-h))) t :=
          ((Real.hasDerivAt_exp _).comp t hlin).const_mul (-h)
        have h2 : HasDerivAt (fun x : ℝ ↦ h ^ 2 * x) (h ^ 2 * 1) t :=
          (hasDerivAt_id t).const_mul (h ^ 2)
        convert (h1.add_const (h * Real.exp (-s₀))).sub h2 using 1
        dsimp only [ψ'']; ring
      have hψ''_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ'' t ≤ 0 := fun t ht ↦ by
        have hnonneg : 0 ≤ s₀ + t * h := by
          have hlin : s₀ + t * h = (1 - t) * s₀ + t * (s₀ + h) := by ring
          rw [hlin]
          exact add_nonneg (mul_nonneg (by linarith [ht.2]) hs₀) (mul_nonneg ht.1 hs₁)
        have hexp_le : Real.exp (-(s₀ + t * h)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnonneg)
        dsimp only [ψ'']
        nlinarith [sq_nonneg h]
      have hψ'_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ' t ≤ 0 :=
        image_le_of_deriv_right_le_deriv_boundary
          (fun t _ ↦ (hderiv2 t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hderiv2 t).hasDerivWithinAt)
          (by simp [ψ'])
          continuousOn_const
          (fun t _ ↦ (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt)
          (fun t ht ↦ hψ''_nonpos t (Set.Ico_subset_Icc_self ht))
      have hψ_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ t ≤ 0 :=
        image_le_of_deriv_right_le_deriv_boundary
          (fun t _ ↦ (hderiv1 t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hderiv1 t).hasDerivWithinAt)
          (by simp [ψ])
          continuousOn_const
          (fun t _ ↦ (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt)
          (fun t ht ↦ hψ'_nonpos t (Set.Ico_subset_Icc_self ht))
      have hψ1 := hψ_nonpos 1 (Set.right_mem_Icc.mpr zero_le_one)
      dsimp only [ψ] at hψ1
      simp only [one_mul, one_pow, mul_one] at hψ1
      linarith
    have hmul := mul_le_mul_of_nonneg_left h_exp_taylor hI₀_pos.le
    linarith

end Papers.arxiv_2206_02908
