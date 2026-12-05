module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Abbaszadehpeivasti, Etienne de Klerk,
   Moslem Zamani, "Conditions for linear convergence of the gradient method for non-convex
   optimization", arXiv:2204.00647, https://arxiv.org/abs/2204.00647. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.FirstOrder.CurvatureSmoothness
public import PaperLib.Optimization.FirstOrder.PolyakLojasiewiczExtra
public import Papers.arxiv_2204_00647.Defs
public import Papers.arxiv_2204_00647.PLConvergence

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Relations Between Gradient Dominance, Growth Conditions, and Quasar-Convexity

This module formalizes Section 3 of `arXiv:2204.00647v5` under standard Lean axioms:

- Quadratic gradient growth implies the Polyak–Łojasiewicz (PŁ) inequality with constant
  $\mu_p = \mu_g^2 / L$, yielding the rate
  $\frac{2L^2 - 2\mu_g^2}{2L^2 + \mu_g^2}$ at $\mu = -L, t_1 = 1/L$
  (`quadraticGradientGrowth_implies_pl`, `quadraticGradientGrowth_pl_rate`).
- Relations between the PŁ inequality, quadratic functional growth, and quadratic gradient growth
  (`pl_implies_quadraticFunctionalGrowth`,
  `quadraticFunctionalGrowth_implies_quadraticGradientGrowth_weaklyConvex`,
  `quadraticFunctionalGrowth_implies_quadraticGradientGrowth_star`,
  `quadraticFunctionalGrowth_gd_rate_crQg`, `quadraticFunctionalGrowth_gd_rate_crQg_display`).
- Multi-step performance-estimation convergence rate for
  $f \in \mathcal{F}_{-L, L}(\mathbb{R}^n)$ satisfying quadratic functional growth with
  $\mu_q \in (0, L)$, together with the rate comparison inequality showing it improves on the
  composed bound for $\mu_q > L/2$ (`quadraticFunctionalGrowth_pep_rate`,
  `quadraticFunctionalGrowth_pep_rate_display`, `pep_qfg_rate_tighter_than_crQg`).
- Convergence of Algorithm 1 for $(\gamma, \mu_s)$-quasar-convex functions (`quasarConvex_gd_rate`)
  and exact implication equivalences between quasar-convexity, quadratic gradient growth, and the
  PŁ inequality on star-convex sublevel sets (`quasarConvex_implies_quadraticGradientGrowth`,
  `quadraticGradientGrowth_implies_quasarConvex`, `quasarConvex_implies_pl`,
  `quasarConvex_pep_gd_rate`).

## Main declarations

- `Papers.arxiv_2204_00647.quadraticGradientGrowth_implies_pl`,
  `Papers.arxiv_2204_00647.quadraticGradientGrowth_pl_rate`: Proposition 2 and
  eq. `\eqref{q_gr_bound1}`.
- `Papers.arxiv_2204_00647.pl_implies_quadraticFunctionalGrowth`
- `Papers.arxiv_2204_00647.quadraticFunctionalGrowth_implies_quadraticGradientGrowth_weaklyConvex`
- `Papers.arxiv_2204_00647.quadraticFunctionalGrowth_implies_quadraticGradientGrowth_star`
- `Papers.arxiv_2204_00647.quadraticFunctionalGrowth_gd_rate_crQg`
- `Papers.arxiv_2204_00647.quadraticFunctionalGrowth_gd_rate_crQg_display`: Theorem 6 and
  eq. `\eqref{CR_Qg}`.
- `Papers.arxiv_2204_00647.quadraticFunctionalGrowth_pep_rate`,
  `Papers.arxiv_2204_00647.quadraticFunctionalGrowth_pep_rate_display`,
  `Papers.arxiv_2204_00647.pep_qfg_rate_tighter_than_crQg`: Theorem 7 and rate comparison.
- `Papers.arxiv_2204_00647.quasarConvex_gd_rate`: Theorem 8.
- `Papers.arxiv_2204_00647.quasarConvex_implies_quadraticGradientGrowth`,
  `Papers.arxiv_2204_00647.quadraticGradientGrowth_implies_quasarConvex`,
  `Papers.arxiv_2204_00647.quasarConvex_implies_pl`,
  `Papers.arxiv_2204_00647.quasarConvex_pep_gd_rate`: Theorem 9 and
  sharpened rate.
- `Papers.arxiv_2204_00647.quadratic_function_classes_witness`: joint intended-domain non-vacuity
  witness on a strongly convex quadratic potential.

## Source correspondence

Formalizes all definitions, propositions, and theorems in Section 3 of `arXiv:2204.00647v5`
(`Linear_convergence_of_first_order_methods_for_non-convex_optimization_v5.tex`):
- Definition 2: `Optimization.HasQuadraticGradientGrowthOn`.
- Proposition 2 and eq. `\eqref{q_gr_bound1}`:
  `quadraticGradientGrowth_implies_pl`, `quadraticGradientGrowth_pl_rate`.
- Definition 3: `Optimization.HasQuadraticFunctionalGrowthOn`.
- Theorem 6 and eq. `\eqref{CR_Qg}`:
  `pl_implies_quadraticFunctionalGrowth`,
  `quadraticFunctionalGrowth_implies_quadraticGradientGrowth_weaklyConvex`,
  `quadraticFunctionalGrowth_implies_quadraticGradientGrowth_star`,
  `quadraticFunctionalGrowth_gd_rate_crQg`, `quadraticFunctionalGrowth_gd_rate_crQg_display`.
- Theorem 7 and eq. on line 728:
  `quadraticFunctionalGrowth_pep_rate`, `quadraticFunctionalGrowth_pep_rate_display`,
  `pep_qfg_rate_tighter_than_crQg`.
- Definition 4: `Optimization.IsStronglyQuasarConvexOn`.
- Theorem 8: `quasarConvex_gd_rate`.
- Theorem 9 and eq. on line 789:
  `quasarConvex_implies_quadraticGradientGrowth`, `quadraticGradientGrowth_implies_quasarConvex`,
  `quasarConvex_implies_pl`, `quasarConvex_pep_gd_rate`.

## Formalization Notes

- In eq. `\eqref{CR_Qg}` (line 678) and Theorem 7 eq. `\eqref{CR_Qg_pep}` (line 703), the display
  left-hand sides read $f(x^{N+1}) - f(x^1)$, whereas the proof of Theorem 7 (line 721)
  establishes the sharper bound $f(x^{N+1}) - f^\star \le \dots$; because Algorithm 1 is monotone
  ($f(x^{N+1}) \le f(x^1)$), both the sharp $f(x^{N+1}) - f^\star$ bound and the literal display
  bound hold and are formalized here.
- In Theorem 9(ii) (line 763), the proof uses the upper quadratic bound `\eqref{L_E1}` at line
  777, which requires $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^n)$;
  `quadraticGradientGrowth_implies_quasarConvex` carries this standing hypothesis explicitly.
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace RealInnerProductSpace Gradient intervalIntegral

namespace Papers.arxiv_2204_00647

/-! ### Helper Lemmas on Minimizer Sets, Nearest-Point Projections, and Iterates -/

private lemma exists_mem_metricProjSet_minimizerSet {n : ℕ} {μ L fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Optimization.HasCurvatureBounds μ L f (gradient f))
    (hne : (minimizerSet f fStar).Nonempty) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ xStar ∈ minimizerSet f fStar, dist x xStar = Metric.infDist x (minimizerSet f fStar) := by
  have hcont : Continuous f :=
    continuous_iff_continuousAt.mpr fun z ↦ (hf.hasFDerivAt z).continuousAt
  have hclosed : IsClosed (minimizerSet f fStar) := isClosed_singleton.preimage hcont
  obtain ⟨xStar, hxStar⟩ := hclosed.isProximinal hne x
  exact ⟨xStar, NormedSpace.mem_metricProjSet_iff.mp hxStar⟩

private lemma gradient_eq_zero_of_isGlobalMin {n : ℕ} {μ L fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Optimization.HasCurvatureBounds μ L f (gradient f))
    (hmin : ∀ z, fStar ≤ f z) {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : f xStar = fStar) :
    gradient f xStar = 0 := by
  have hsq := curvatureBounds_norm_grad_sq_le hf hmin xStar
  rw [hxStar, sub_self, mul_zero] at hsq
  have h0 : ‖gradient f xStar‖ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

private lemma gdIter_unitStep_mem_sublevelSet {n : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 : EuclideanSpace ℝ (Fin n)}
    (hf : Optimization.HasCurvatureBounds μ L f (gradient f)) (k : ℕ) :
    Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1 k ∈ Optimization.sublevelSet f x1 := by
  have hL := hf.pos_upper
  have ht0 : 0 ≤ 1 / L := one_div_nonneg.mpr hL.le
  have ht2 : 1 / L ≤ 2 / L := div_le_div_of_nonneg_right one_le_two hL.le
  induction k with
  | zero => exact Optimization.self_mem_sublevelSet f x1
  | succ k ih =>
    have hm1 := gradientDescent_step_mem_sublevelSet hf ht0 ht2
      (x1 := Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1 k)
    rw [Optimization.gdIter_succ]
    rw [gdIter_one, Optimization.mem_sublevelSet_iff] at hm1
    rw [Optimization.mem_sublevelSet_iff] at ih ⊢
    exact hm1.trans ih

/-! ### Proposition 2: Quadratic Gradient Growth Implies the PŁ Inequality -/

/-- **Quadratic gradient growth implies PŁ:** if $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^n)$
($0 < L$, $\mu < L$) with global minimum value $f^\star$ has quadratic gradient growth with
constant $\mu_g > 0$ on $X$ relative to $X^\star = \{x : f(x) = f^\star\}$, then $f$ satisfies the
Polyak–Łojasiewicz inequality on $X$ with constant $\mu_p = \mu_g^2 / L$. -/
theorem quadraticGradientGrowth_implies_pl {n : ℕ} {μ L μg fStar : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Optimization.HasCurvatureBounds μ L f (gradient f))
    (hmin : ∀ z, fStar ≤ f z)
    (hqg : Optimization.HasQuadraticGradientGrowthOn μg X (minimizerSet f fStar) (gradient f)) :
    Optimization.SatisfiesPolyakLojasiewiczOn (μg ^ 2 / L) X f (gradient f) fStar := by
  have hL := hf.pos_upper
  have hμg := hqg.pos
  refine ⟨div_pos (sq_pos_of_pos hμg) hL, fun x hx ↦ ?_⟩
  obtain ⟨xStar, hxStar, hdist, hbound⟩ := hqg.2 x hx
  rw [mem_minimizerSet_iff] at hxStar
  have hcs :
      ⟪gradient f x, x - xStar⟫_ℝ ≤ ‖gradient f x‖ * Metric.infDist x (minimizerSet f fStar) := by
    calc ⟪gradient f x, x - xStar⟫_ℝ
        ≤ ‖gradient f x‖ * ‖x - xStar‖ := real_inner_le_norm _ _
      _ = ‖gradient f x‖ * dist x xStar := by rw [dist_eq_norm]
      _ = ‖gradient f x‖ * Metric.infDist x (minimizerSet f fStar) := by rw [hdist]
  have hupper := hf.apply_le_add_inner_add_div_norm_sq xStar x
  have hg0 := gradient_eq_zero_of_isGlobalMin hf hmin hxStar
  rw [hxStar, hg0, inner_zero_left, add_zero, ← dist_eq_norm, hdist] at hupper
  rcases Metric.infDist_nonneg (x := x) (s := minimizerSet f fStar) |>.eq_or_lt with hd0 | hdpos
  · have hzero : Metric.infDist x (minimizerSet f fStar) = 0 := hd0.symm
    rw [hzero, sq, mul_zero, mul_zero] at hupper
    have hnn : 0 ≤ 1 / (2 * (μg ^ 2 / L)) * ‖gradient f x‖ ^ 2 :=
      mul_nonneg (one_div_nonneg.mpr (by positivity)) (sq_nonneg _)
    linarith
  · have hlin : μg * Metric.infDist x (minimizerSet f fStar) ≤ ‖gradient f x‖ := by
      have hsq : (μg * Metric.infDist x (minimizerSet f fStar)) *
          Metric.infDist x (minimizerSet f fStar) ≤
          ‖gradient f x‖ * Metric.infDist x (minimizerSet f fStar) := by
        calc (μg * Metric.infDist x (minimizerSet f fStar)) *
              Metric.infDist x (minimizerSet f fStar)
            = μg * Metric.infDist x (minimizerSet f fStar) ^ 2 := by ring
          _ ≤ ⟪gradient f x, x - xStar⟫_ℝ := hbound
          _ ≤ ‖gradient f x‖ * Metric.infDist x (minimizerSet f fStar) := hcs
      exact le_of_mul_le_mul_right hsq hdpos
    have hsq2 : μg ^ 2 * Metric.infDist x (minimizerSet f fStar) ^ 2 ≤ ‖gradient f x‖ ^ 2 := by
      have hm := mul_self_le_mul_self (mul_nonneg hμg.le hdpos.le) hlin
      linarith [show (μg * Metric.infDist x (minimizerSet f fStar)) *
          (μg * Metric.infDist x (minimizerSet f fStar)) =
        μg ^ 2 * Metric.infDist x (minimizerSet f fStar) ^ 2 by ring,
        show ‖gradient f x‖ * ‖gradient f x‖ = ‖gradient f x‖ ^ 2 by ring]
    have hcoeff :
        1 / (2 * (μg ^ 2 / L)) * (μg ^ 2 * Metric.infDist x (minimizerSet f fStar) ^ 2) =
          L / 2 * Metric.infDist x (minimizerSet f fStar) ^ 2 := by
      field_simp [hμg.ne', hL.ne']
    calc f x - fStar
        ≤ L / 2 * Metric.infDist x (minimizerSet f fStar) ^ 2 := by linarith
      _ = 1 / (2 * (μg ^ 2 / L)) * (μg ^ 2 * Metric.infDist x (minimizerSet f fStar) ^ 2) :=
        hcoeff.symm
      _ ≤ 1 / (2 * (μg ^ 2 / L)) * ‖gradient f x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq2 (one_div_nonneg.mpr (by positivity))

/-- Sharpened one-step convergence rate eq. `\eqref{q_gr_bound1}` for quadratic gradient growth
when $\mu = -L$ and $t_1 = 1/L$:
$f(x_2) - f^\star \le \frac{2L^2 - 2\mu_g^2}{2L^2 + \mu_g^2}(f(x_1) - f^\star)$. -/
theorem quadraticGradientGrowth_pl_rate {n : ℕ} {L μg fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 : EuclideanSpace ℝ (Fin n)}
    (hf : Optimization.HasCurvatureBounds (-L) L f (gradient f))
    (hmin : ∀ z, fStar ≤ f z)
    (hqg : Optimization.HasQuadraticGradientGrowthOn μg (Optimization.sublevelSet f x1)
      (minimizerSet f fStar) (gradient f)) :
    f (Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1 1) - fStar ≤
      ((2 * L ^ 2 - 2 * μg ^ 2) / (2 * L ^ 2 + μg ^ 2)) * (f x1 - fStar) := by
  have hL := hf.pos_upper
  have hμg := hqg.pos
  have hpl := quadraticGradientGrowth_implies_pl hf hmin hqg
  have hspec := pl_pep_bound_special hf hpl hmin
  have hden1 : 2 * L + μg ^ 2 / L ≠ 0 := by positivity
  have hden2 : 2 * L ^ 2 + μg ^ 2 ≠ 0 := by positivity
  have hcoeff : (2 * L - 2 * (μg ^ 2 / L)) / (2 * L + μg ^ 2 / L) =
      (2 * L ^ 2 - 2 * μg ^ 2) / (2 * L ^ 2 + μg ^ 2) := by
    field_simp [hL.ne', hden1, hden2]
  rwa [hcoeff] at hspec

/-! ### Theorem 6: Relations Between PŁ, Quadratic Functional Growth, and Gradient Growth -/

/-- **Theorem 6(i):** for $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^n)$ with global lower bound
$f^\star$, the Polyak–Łojasiewicz inequality with constant $\mu_p$ on $\{x : f(x) \le f(x_1)\}$
implies quadratic functional growth with constant $\mu_q = \mu_p$. -/
theorem pl_implies_quadraticFunctionalGrowth {n : ℕ} {μ L μp fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 : EuclideanSpace ℝ (Fin n)}
    (hf : Optimization.HasCurvatureBounds μ L f (gradient f))
    (hmin : ∀ z, fStar ≤ f z)
    (hpl : Optimization.SatisfiesPolyakLojasiewiczOn μp (Optimization.sublevelSet f x1) f
      (gradient f) fStar) :
    Optimization.HasQuadraticFunctionalGrowthOn μp (Optimization.sublevelSet f x1)
      (minimizerSet f fStar) f fStar := by
  let M : ℝ := max L |μ|
  have hM : 0 < M := lt_of_lt_of_le hf.pos_upper (le_max_left L |μ|)
  have hsmooth : TauCeti.HasLipschitzGrad M f (gradient f) := hf.hasLipschitzGrad
  rw [Optimization.sublevelSet_def] at hpl
  have hqfg := hpl.hasQuadraticFunctionalGrowthOn hsmooth hM hmin
  rw [Optimization.sublevelSet_def, minimizerSet_def]
  exact hqfg

/-- **Theorem 6(ii):** for $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^n)$ ($0 < L$, $\mu < L$) with
nonempty minimizer set, if $f$ has quadratic functional growth with constant
$\mu_q > \frac{-\mu L}{L - \mu}$ on $\{x : f(x) \le f(x_1)\}$, then $f$ has quadratic gradient
growth with constant $\mu_g = \frac{\mu_q}{2}(1 - \frac{\mu}{L}) + \frac{\mu}{2}$. -/
theorem quadraticFunctionalGrowth_implies_quadraticGradientGrowth_weaklyConvex
    {n : ℕ} {μ L μq fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 : EuclideanSpace ℝ (Fin n)}
    (hf : Optimization.HasCurvatureBounds μ L f (gradient f))
    (hne : (minimizerSet f fStar).Nonempty)
    (hmin : ∀ z, fStar ≤ f z)
    (hqfg : Optimization.HasQuadraticFunctionalGrowthOn μq (Optimization.sublevelSet f x1)
      (minimizerSet f fStar) f fStar)
    (hμq_gt : -μ * L / (L - μ) < μq) :
    Optimization.HasQuadraticGradientGrowthOn
      (μq / 2 * (1 - μ / L) + μ / 2) (Optimization.sublevelSet f x1)
      (minimizerSet f fStar) (gradient f) := by
  have hL := hf.pos_upper
  have hLμ : 0 < L - μ := sub_pos.mpr hf.lt
  have hLne : L ≠ 0 := hL.ne'
  have hLμne : L - μ ≠ 0 := hLμ.ne'
  have hμg_pos : 0 < μq / 2 * (1 - μ / L) + μ / 2 := by
    have hmul : -μ * L < μq * (L - μ) := (div_lt_iff₀ hLμ).mp hμq_gt
    have heq : μq / 2 * (1 - μ / L) + μ / 2 = (μq * (L - μ) + μ * L) / (2 * L) := by
      field_simp [hLne]
    rw [heq]
    exact div_pos (by linarith) (by linarith)
  refine ⟨hμg_pos, fun x hx ↦ ?_⟩
  obtain ⟨xStar, hxStar, hdist⟩ := exists_mem_metricProjSet_minimizerSet hf hne x
  refine ⟨xStar, hxStar, hdist, ?_⟩
  rw [mem_minimizerSet_iff] at hxStar
  have hg0 := gradient_eq_zero_of_isGlobalMin hf hmin hxStar
  have hsat := (Optimization.satisfiesCurvatureInterpolation_iff.mp
    (hf.satisfiesCurvatureInterpolation (![xStar, x]))) 0 1
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hxStar, hg0,
    sub_zero, zero_sub, norm_neg] at hsat
  have hnorm_rev : ‖xStar - x‖ ^ 2 = ‖x - xStar‖ ^ 2 := by rw [norm_sub_rev]
  have hin_rev : ⟪gradient f x, xStar - x⟫_ℝ = -⟪gradient f x, x - xStar⟫_ℝ := by
    rw [← neg_sub x xStar, inner_neg_right]
  rw [hnorm_rev, hin_rev] at hsat
  have h1μL : 1 - μ / L = (L - μ) / L := by field_simp [hLne]
  rw [h1μL] at hsat
  have hnn_grad : 0 ≤ 1 / (2 * ((L - μ) / L)) * ((1 / L) * ‖gradient f x‖ ^ 2) := by
    positivity
  have hquad_part :
      1 / (2 * ((L - μ) / L)) * (μ * ‖x - xStar‖ ^ 2 - 2 * μ / L * ⟪gradient f x, x - xStar⟫_ℝ) =
        μ * L / (2 * (L - μ)) * ‖x - xStar‖ ^ 2 - μ / (L - μ) * ⟪gradient f x, x - xStar⟫_ℝ := by
    field_simp [hLne, hLμne]
  have hexpand :
      1 / (2 * ((L - μ) / L)) *
          (1 / L * ‖gradient f x‖ ^ 2 + μ * ‖x - xStar‖ ^ 2 -
            2 * μ / L * ⟪gradient f x, x - xStar⟫_ℝ) =
        1 / (2 * ((L - μ) / L)) * ((1 / L) * ‖gradient f x‖ ^ 2) +
          1 / (2 * ((L - μ) / L)) *
            (μ * ‖x - xStar‖ ^ 2 - 2 * μ / L * ⟪gradient f x, x - xStar⟫_ℝ) := by
    ring
  rw [hexpand, hquad_part] at hsat
  have hupper_f :
      f x - fStar ≤ -μ * L / (2 * (L - μ)) * ‖x - xStar‖ ^ 2 +
        L / (L - μ) * ⟪gradient f x, x - xStar⟫_ℝ := by
    have h1 : 1 + μ / (L - μ) = L / (L - μ) := by
      field_simp [hLμne]
      ring
    have hneg : -μ * L / (2 * (L - μ)) * ‖x - xStar‖ ^ 2 =
        -(μ * L / (2 * (L - μ)) * ‖x - xStar‖ ^ 2) := by ring
    linarith [hneg, show (1 + μ / (L - μ)) * ⟪gradient f x, x - xStar⟫_ℝ =
      L / (L - μ) * ⟪gradient f x, x - xStar⟫_ℝ by rw [h1]]
  have hqfg_x := hqfg.bound hx
  rw [← hdist, dist_eq_norm] at hqfg_x
  have hcomb :
      (μq / 2 + μ * L / (2 * (L - μ))) * ‖x - xStar‖ ^ 2 ≤
        (L / (L - μ)) * ⟪gradient f x, x - xStar⟫_ℝ := by
    have hneg : -μ * L / (2 * (L - μ)) * ‖x - xStar‖ ^ 2 =
        -(μ * L / (2 * (L - μ)) * ‖x - xStar‖ ^ 2) := by ring
    linarith
  have hscale := mul_le_mul_of_nonneg_left hcomb (div_nonneg hLμ.le hL.le)
  have hleft_id :
      ((L - μ) / L) * ((μq / 2 + μ * L / (2 * (L - μ))) * ‖x - xStar‖ ^ 2) =
        (μq / 2 * (1 - μ / L) + μ / 2) * ‖x - xStar‖ ^ 2 := by
    field_simp [hLne, hLμne]
  have hright_id :
      ((L - μ) / L) * ((L / (L - μ)) * ⟪gradient f x, x - xStar⟫_ℝ) =
        ⟪gradient f x, x - xStar⟫_ℝ := by
    field_simp [hLne, hLμne]
  rw [hleft_id, hright_id, ← dist_eq_norm, hdist] at hscale
  exact hscale

/-- **Theorem 6(iii):** if $f$ has quadratic functional growth with constant $\mu_q > 0$ on
$X = \{x : f(x) \le f(x_1)\}$ and satisfies the star-secant inequality
$f(x) - f(x^\star) \le \langle \nabla f(x), x - x^\star \rangle$ for all $x \in X$ and some
$x^\star \in \Pi_{X^\star}(x)$, then $f$ has quadratic gradient growth on $X$ with constant
$\mu_g = \mu_q / 2$. -/
theorem quadraticFunctionalGrowth_implies_quadraticGradientGrowth_star
    {n : ℕ} {μq fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 : EuclideanSpace ℝ (Fin n)}
    (hqfg : Optimization.HasQuadraticFunctionalGrowthOn μq (Optimization.sublevelSet f x1)
      (minimizerSet f fStar) f fStar)
    (hsec : ∀ x ∈ Optimization.sublevelSet f x1,
      ∃ xStar ∈ NormedSpace.metricProjSet (minimizerSet f fStar) x,
        f x - f xStar ≤ ⟪gradient f x, x - xStar⟫_ℝ) :
    Optimization.HasQuadraticGradientGrowthOn (μq / 2) (Optimization.sublevelSet f x1)
      (minimizerSet f fStar) (gradient f) := by
  refine ⟨half_pos hqfg.pos, fun x hx ↦ ?_⟩
  obtain ⟨xStar, hxProj, hbound⟩ := hsec x hx
  rw [NormedSpace.mem_metricProjSet_iff, mem_minimizerSet_iff] at hxProj
  refine ⟨xStar, mem_minimizerSet_iff.mpr hxProj.1, hxProj.2, ?_⟩
  have hq := hqfg.bound hx
  rw [hxProj.1] at hbound
  linarith

/-- Composed linear convergence rate eq. `\eqref{CR_Qg}` for
$f \in \mathcal{F}_{-L, L}(\mathbb{R}^n)$ with quadratic functional growth $\mu_q \in (L/2, L)$ and
fixed step length $t_k = 1/L$:
$f(x_{N+1}) - f^\star \le \left(\frac{2L^2 - 2(\mu_q - L/2)^2}{2L^2 + (\mu_q - L/2)^2}\right)^N
(f(x_1) - f^\star)$. -/
theorem quadraticFunctionalGrowth_gd_rate_crQg {n : ℕ} {L μq fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 : EuclideanSpace ℝ (Fin n)}
    (hf : Optimization.HasCurvatureBounds (-L) L f (gradient f))
    (hne : (minimizerSet f fStar).Nonempty) (hmin : ∀ z, fStar ≤ f z)
    (hqfg : Optimization.HasQuadraticFunctionalGrowthOn μq (Optimization.sublevelSet f x1)
      (minimizerSet f fStar) f fStar)
    (hμq_gt : L / 2 < μq) (hμq_lt : μq < L) (N : ℕ) :
    f (Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1 N) - fStar ≤
      ((2 * L ^ 2 - 2 * (μq - L / 2) ^ 2) / (2 * L ^ 2 + (μq - L / 2) ^ 2)) ^ N *
        (f x1 - fStar) := by
  have hL := hf.pos_upper
  have hLne : L ≠ 0 := hL.ne'
  have hthr : -(-L) * L / (L - -L) < μq := by
    have heq : -(-L) * L / (L - -L) = L / 2 := by
      field_simp [hLne]
      ring
    linarith
  have hqg := quadraticFunctionalGrowth_implies_quadraticGradientGrowth_weaklyConvex
    hf hne hmin hqfg hthr
  have hμg_eq : μq / 2 * (1 - -L / L) + -L / 2 = μq - L / 2 := by
    field_simp [hLne]
    ring
  rw [hμg_eq] at hqg
  have hpl := quadraticGradientGrowth_implies_pl hf hmin hqg
  set q : ℝ := (2 * L ^ 2 - 2 * (μq - L / 2) ^ 2) / (2 * L ^ 2 + (μq - L / 2) ^ 2)
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    refine div_nonneg ?_ (by positivity)
    have h1 : 0 ≤ μq - L / 2 := by linarith
    have h2 : μq - L / 2 ≤ L := by linarith
    nlinarith
  induction N with
  | zero => simp
  | succ N ih =>
    have hmem := gdIter_unitStep_mem_sublevelSet hf (x1 := x1) N
    have hsub : Optimization.sublevelSet f
          (Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1 N) ⊆
        Optimization.sublevelSet f x1 := by
      intro z hz
      rw [Optimization.mem_sublevelSet_iff] at hmem hz ⊢
      exact hz.trans hmem
    have hstep := pl_pep_bound_special hf (hpl.mono_set hsub) hmin
      (x1 := Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1 N)
    rw [gdIter_one, ← Optimization.gdIter_succ] at hstep
    have hcoeff :
        (2 * L - 2 * ((μq - L / 2) ^ 2 / L)) / (2 * L + (μq - L / 2) ^ 2 / L) = q := by
      dsimp only [q]
      have hd1 : 2 * L + (μq - L / 2) ^ 2 / L ≠ 0 := by positivity
      have hd2 : 2 * L ^ 2 + (μq - L / 2) ^ 2 ≠ 0 := by positivity
      field_simp [hLne, hd1, hd2]
    rw [hcoeff] at hstep
    rw [pow_succ']
    calc f (Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1 (N + 1)) - fStar
        ≤ q * (f (Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1 N) - fStar) := hstep
      _ ≤ q * (q ^ N * (f x1 - fStar)) := mul_le_mul_of_nonneg_left ih hq_nn
      _ = q * q ^ N * (f x1 - fStar) := by ring

/-- Literal display form of eq. `\eqref{CR_Qg}` with $f(x_{N+1}) - f(x_1)$ on the left-hand side. -/
theorem quadraticFunctionalGrowth_gd_rate_crQg_display {n : ℕ} {L μq fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 : EuclideanSpace ℝ (Fin n)}
    (hf : Optimization.HasCurvatureBounds (-L) L f (gradient f))
    (hne : (minimizerSet f fStar).Nonempty) (hmin : ∀ z, fStar ≤ f z)
    (hqfg : Optimization.HasQuadraticFunctionalGrowthOn μq (Optimization.sublevelSet f x1)
      (minimizerSet f fStar) f fStar)
    (hμq_gt : L / 2 < μq) (hμq_lt : μq < L) (N : ℕ) :
    f (Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1 N) - f x1 ≤
      ((2 * L ^ 2 - 2 * (μq - L / 2) ^ 2) / (2 * L ^ 2 + (μq - L / 2) ^ 2)) ^ N *
        (f x1 - fStar) := by
  have h := quadraticFunctionalGrowth_gd_rate_crQg hf hne hmin hqfg hμq_gt hμq_lt N
  linarith [hmin x1]

/-! ### Theorem 7: Multi-Step PEP Convergence Rate under Quadratic Functional Growth -/

private lemma pep_qfg_interp_term {n : ℕ} {L fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Optimization.HasCurvatureBounds (-L) L f (gradient f))
    (hmin : ∀ z, fStar ≤ f z)
    {y x : EuclideanSpace ℝ (Fin n)} (hy : f y = fStar) :
    0 ≤ (fStar - f x) + L / 2 * ‖y - x‖ ^ 2 -
      L / 4 * ‖y - (x - (1 / L) • gradient f x)‖ ^ 2 := by
  have hL := hf.pos_upper
  have hLne : L ≠ 0 := hL.ne'
  have hg0 := gradient_eq_zero_of_isGlobalMin hf hmin hy
  have hsat := (Optimization.satisfiesCurvatureInterpolation_iff.mp
    (hf.satisfiesCurvatureInterpolation (![y, x]))) 0 1
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hy, hg0,
    sub_zero, zero_sub, norm_neg] at hsat
  have h1μL : 1 - -L / L = 2 := by
    field_simp [hLne]
    ring
  have hnext : y - (x - (1 / L) • gradient f x) = (y - x) + (1 / L) • gradient f x := by abel
  have hnorm_next :
      ‖y - (x - (1 / L) • gradient f x)‖ ^ 2 =
        ‖y - x‖ ^ 2 + 2 * (1 / L) * ⟪gradient f x, y - x⟫_ℝ +
          (1 / L) ^ 2 * ‖gradient f x‖ ^ 2 := by
    rw [hnext, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hL.le),
      real_inner_smul_right, real_inner_comm (y - x) (gradient f x), mul_pow, mul_assoc]
  rw [h1μL] at hsat
  rw [hnorm_next]
  have halg :
      (1 / (2 * 2)) *
          ((1 / L) * ‖gradient f x‖ ^ 2 + (-L) * ‖y - x‖ ^ 2 -
            2 * (-L) / L * ⟪gradient f x, x - y⟫_ℝ) =
        (fStar - f x - ⟪gradient f x, y - x⟫_ℝ) -
          ((fStar - f x) + L / 2 * ‖y - x‖ ^ 2 -
            L / 4 * (‖y - x‖ ^ 2 + 2 * (1 / L) * ⟪gradient f x, y - x⟫_ℝ +
              (1 / L) ^ 2 * ‖gradient f x‖ ^ 2)) := by
    have hin : ⟪gradient f x, x - y⟫_ℝ = -⟪gradient f x, y - x⟫_ℝ := by
      rw [← neg_sub y x, inner_neg_right]
    rw [hin]
    field_simp [hLne]
    ring
  rw [halg] at hsat
  linarith

private lemma pep_qfg_row_telescope {n : ℕ} {L fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (x1 : EuclideanSpace ℝ (Fin n))
    (hf : Optimization.HasCurvatureBounds (-L) L f (gradient f))
    (hmin : ∀ z, fStar ≤ f z)
    {y : EuclideanSpace ℝ (Fin n)} (hy : f y = fStar) (i N : ℕ) (hiN : i ≤ N) :
    0 ≤ ∑ j ∈ Finset.Icc i N,
      (2 : ℝ) ^ (N - j) *
        (fStar - f (Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1 j)) +
      (L / 4) * (2 : ℝ) ^ (N - i + 1) *
        ‖y - Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1 i‖ ^ 2 -
      (L / 4) *
        ‖y - Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1 (N + 1)‖ ^ 2 := by
  let x := Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1
  have hterm : ∀ j ∈ Finset.Icc i N,
      0 ≤ (2 : ℝ) ^ (N - j) * (fStar - f (x j)) +
        (L / 4) * ((2 : ℝ) ^ (N - j + 1) * ‖y - x j‖ ^ 2 -
          (2 : ℝ) ^ (N - j) * ‖y - x (j + 1)‖ ^ 2) := by
    intro j _
    have hp := pep_qfg_interp_term hf hmin hy (x := x j)
    have hpow : (2 : ℝ) ^ (N - j + 1) = (2 : ℝ) ^ (N - j) * 2 := pow_succ (2 : ℝ) (N - j)
    have hmul := mul_le_mul_of_nonneg_left hp (pow_nonneg zero_le_two (N - j))
    have hstep : x (j + 1) = x j - (1 / L) • gradient f (x j) :=
      Optimization.gdIter_succ _ _ _ j
    rw [hstep, hpow]
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have htele :
      ∑ j ∈ Finset.Icc i N,
        ((2 : ℝ) ^ (N - j + 1) * ‖y - x j‖ ^ 2 - (2 : ℝ) ^ (N - j) * ‖y - x (j + 1)‖ ^ 2) =
      (2 : ℝ) ^ (N - i + 1) * ‖y - x i‖ ^ 2 - ‖y - x (N + 1)‖ ^ 2 := by
    have hshift :
        Finset.Icc i N = (Finset.range (N + 1 - i)).image (fun k ↦ i + k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hij, hjN⟩
        exact ⟨j - i, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        omega
    rw [hshift, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
    let φ : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (N + 1 - (i + k)) * ‖y - x (i + k)‖ ^ 2
    have hsub_eq : ∀ k ∈ Finset.range (N + 1 - i),
        (2 : ℝ) ^ (N - (i + k) + 1) * ‖y - x (i + k)‖ ^ 2 -
          (2 : ℝ) ^ (N - (i + k)) * ‖y - x (i + k + 1)‖ ^ 2 = φ k - φ (k + 1) := by
      intro k hk
      rw [Finset.mem_range] at hk
      dsimp only [φ]
      have he1 : N - (i + k) + 1 = N + 1 - (i + k) := by omega
      have he2 : N - (i + k) = N + 1 - (i + (k + 1)) := by omega
      have he3 : i + k + 1 = i + (k + 1) := by omega
      rw [he1, he2, he3]
    rw [Finset.sum_congr rfl hsub_eq, Finset.sum_range_sub' φ (N + 1 - i)]
    dsimp only [φ]
    have h0 : i + 0 = i := by omega
    have h1 : N + 1 - i = N - i + 1 := by omega
    have h2 : i + (N + 1 - i) = N + 1 := by omega
    have h3 : N + 1 - (i + (N + 1 - i)) = 0 := by omega
    rw [h3, h2, h0, h1, pow_zero, one_mul]
  rw [htele, Finset.sum_const_zero] at hsum
  linarith

private lemma geom_prefix_identity {q : ℝ} (hq1 : q ≠ 1) (N m : ℕ) (hm : m < N) :
    q ^ (N - 1) + ∑ i ∈ Finset.Icc 1 m, (1 - q) * q ^ (N - 1 - i) = q ^ (N - 1 - m) := by
  have hshift : Finset.Icc 1 m = (Finset.range m).image (fun k ↦ m - k) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hi1, him⟩
      exact ⟨m - i, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [hshift, Finset.sum_image (fun a ha b hb hab ↦ by
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    omega)]
  have hrew : ∀ k ∈ Finset.range m,
      (1 - q) * q ^ (N - 1 - (m - k)) = (1 - q) * q ^ (N - 1 - m) * q ^ k := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hexp : N - 1 - (m - k) = (N - 1 - m) + k := by omega
    rw [hexp, pow_add]
    ring
  rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, geom_sum_eq hq1 m]
  have hmul : (1 - q) * q ^ (N - 1 - m) * ((q ^ m - 1) / (q - 1)) =
      q ^ (N - 1 - m) - q ^ (N - 1 - m) * q ^ m := by
    have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
    field_simp [hq1']
    ring
  rw [hmul, ← pow_add]
  have hexp2 : N - 1 - m + m = N - 1 := by omega
  rw [hexp2]
  ring

/-- **Multi-step PEP convergence rate under quadratic functional growth:**
if $f \in \mathcal{F}_{-L, L}(\mathbb{R}^n)$ ($0 < L$) has quadratic functional growth on
$\{x : f(x) \le f(x_1)\}$ with $\mu_q \in (0, L)$ (generalizing the paper's
$\mu_q \in (L/2, L)$ regime), then $N$ steps of Algorithm 1 with fixed step length $t_k = 1/L$
satisfy
$f(x_{N+1}) - f^\star \le \frac{L}{\mu_q}\left(2 - \frac{2\mu_q}{L}\right)^N (f(x_1) - f^\star)$. -/
theorem quadraticFunctionalGrowth_pep_rate {n : ℕ} {L μq fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 : EuclideanSpace ℝ (Fin n)}
    (hf : Optimization.HasCurvatureBounds (-L) L f (gradient f))
    (hne : (minimizerSet f fStar).Nonempty) (hmin : ∀ z, fStar ≤ f z)
    (hqfg : Optimization.HasQuadraticFunctionalGrowthOn μq (Optimization.sublevelSet f x1)
      (minimizerSet f fStar) f fStar)
    (hμq_lt : μq < L) (N : ℕ) :
    f (Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1 N) - fStar ≤
      (L / μq) * (2 - 2 * μq / L) ^ N * (f x1 - fStar) := by
  have hL := hf.pos_upper
  have hμq := hqfg.pos
  have hLne : L ≠ 0 := hL.ne'
  have hμqne : μq ≠ 0 := hμq.ne'
  cases N with
  | zero =>
    simp only [Optimization.gdIter_zero, pow_zero, mul_one]
    have h1_le : 1 ≤ L / μq := (one_le_div hμq).mpr hμq_lt.le
    nlinarith [sub_nonneg.mpr (hmin x1)]
  | succ M =>
    set N := M + 1
    let x := Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1
    have hy_ex : ∀ k : ℕ, ∃ y ∈ minimizerSet f fStar,
        dist (x k) y = Metric.infDist (x k) (minimizerSet f fStar) := fun k ↦
      exists_mem_metricProjSet_minimizerSet hf hne (x k)
    let y : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ Classical.choose (hy_ex k)
    have hy_mem : ∀ k : ℕ, f (y k) = fStar := fun k ↦
      mem_minimizerSet_iff.mp (Classical.choose_spec (hy_ex k)).1
    have hy_dist : ∀ k : ℕ, ‖y k - x k‖ ^ 2 = Metric.infDist (x k) (minimizerSet f fStar) ^ 2 := by
      intro k
      rw [← dist_eq_norm, dist_comm, (Classical.choose_spec (hy_ex k)).2]
    set q : ℝ := 1 - μq / L
    have hq_pos : 0 < q := by
      dsimp only [q]
      have : μq / L < 1 := (div_lt_one hL).mpr hμq_lt
      linarith
    have hq_ne1 : q ≠ 1 := by
      dsimp only [q]
      have : 0 < μq / L := div_pos hμq hL
      linarith
    have hqfg_k : ∀ k : ℕ, 0 ≤ f (x k) - fStar - μq / 2 * ‖y k - x k‖ ^ 2 := by
      intro k
      have hk_mem := gdIter_unitStep_mem_sublevelSet hf (x1 := x1) k
      have hb := hqfg.bound hk_mem
      rw [hy_dist k]
      linarith
    have hrow0 := pep_qfg_row_telescope x1 hf hmin (hy_mem 0) 0 N (Nat.zero_le N)
    have hrow0_w := mul_le_mul_of_nonneg_left hrow0 (pow_nonneg hq_pos.le (N - 1))
    have hrow_i : ∀ i ∈ Finset.Icc 1 (N - 1),
        0 ≤ (μq / L) * q ^ (N - 1 - i) *
          (∑ j ∈ Finset.Icc i N, (2 : ℝ) ^ (N - j) * (fStar - f (x j)) +
            (L / 4) * (2 : ℝ) ^ (N - i + 1) * ‖y i - x i‖ ^ 2 -
            (L / 4) * ‖y i - x (N + 1)‖ ^ 2) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      exact mul_nonneg
        (mul_nonneg (div_nonneg hμq.le hL.le) (pow_nonneg hq_pos.le _))
        (pep_qfg_row_telescope x1 hf hmin (hy_mem i) i N (by omega))
    have hsum_rows := Finset.sum_le_sum hrow_i
    have hqfg_mid : ∀ j ∈ Finset.Icc 1 (N - 1),
        0 ≤ (2 : ℝ) ^ (N - j) * q ^ (N - 1 - j) *
          (f (x j) - fStar - μq / 2 * ‖y j - x j‖ ^ 2) := fun j _ ↦
      mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (pow_nonneg hq_pos.le _)) (hqfg_k j)
    have hsum_qfg := Finset.sum_le_sum hqfg_mid
    have hqfg0 :
        0 ≤ ((2 : ℝ) ^ N * q ^ (N - 1) + (L / μq) * (2 * q) ^ N) *
          (f (x 0) - fStar - μq / 2 * ‖y 0 - x 0‖ ^ 2) :=
      mul_nonneg (add_nonneg (mul_nonneg (pow_nonneg zero_le_two _)
        (pow_nonneg hq_pos.le _)) (mul_nonneg (div_nonneg hL.le hμq.le)
        (pow_nonneg (by linarith) _))) (hqfg_k 0)
    have hsq_tail0 : 0 ≤ (L / 4) * q ^ (N - 1) * ‖y 0 - x (N + 1)‖ ^ 2 := by positivity
    have hsq_tail_i : 0 ≤ ∑ i ∈ Finset.Icc 1 (N - 1),
        (μq / 4) * q ^ (N - 1 - i) * ‖y i - x (N + 1)‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    have hdouble_swap :
        ∑ i ∈ Finset.Icc 1 (N - 1), (μq / L) * q ^ (N - 1 - i) *
          ∑ j ∈ Finset.Icc i N, (2 : ℝ) ^ (N - j) * (fStar - f (x j)) =
        ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (N - j) * (fStar - f (x j)) *
          ∑ i ∈ Finset.Icc 1 (min j (N - 1)), (μq / L) * q ^ (N - 1 - i) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
        omega
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
        omega
      · intro p _
        rfl
      · intro p _
        rfl
      · intro p _
        dsimp only
        ring
    have h1q_eq : 1 - q = μq / L := by
      dsimp only [q]
      ring
    have hcoeff_mid : ∀ j ∈ Finset.Icc 1 (N - 1),
        q ^ (N - 1) + ∑ i ∈ Finset.Icc 1 (min j (N - 1)), (μq / L) * q ^ (N - 1 - i) =
          q ^ (N - 1 - j) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hmin_eq : min j (N - 1) = j := Nat.min_eq_left hj.2
      rw [hmin_eq]
      simp_rw [← h1q_eq]
      exact geom_prefix_identity hq_ne1 N j (by omega)
    have hcoeff_last :
        q ^ (N - 1) + ∑ i ∈ Finset.Icc 1 (min N (N - 1)), (μq / L) * q ^ (N - 1 - i) = 1 := by
      have hmin_eq : min N (N - 1) = N - 1 := Nat.min_eq_right (Nat.sub_le N 1)
      rw [hmin_eq]
      simp_rw [← h1q_eq]
      have hid := geom_prefix_identity hq_ne1 N (N - 1) (by omega)
      have hzero : N - 1 - (N - 1) = 0 := by omega
      rwa [hzero, pow_zero] at hid
    have hsplit_Icc : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_mem : N ∉ Finset.Icc 1 (N - 1) := by
      simp only [Finset.mem_Icc]
      omega
    have hsplit_0 : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_mem0 : 0 ∉ Finset.Icc 1 N := by
      simp only [Finset.mem_Icc]
      omega
    have hrow0_split :
        q ^ (N - 1) * (∑ j ∈ Finset.Icc 0 N, (2 : ℝ) ^ (N - j) * (fStar - f (x j)) +
          (L / 4) * (2 : ℝ) ^ (N - 0 + 1) * ‖y 0 - x 0‖ ^ 2 -
          (L / 4) * ‖y 0 - x (N + 1)‖ ^ 2) =
        (2 : ℝ) ^ N * q ^ (N - 1) * (fStar - f (x 0)) +
          (2 : ℝ) ^ 0 * q ^ (N - 1) * (fStar - f (x N)) +
          (∑ j ∈ Finset.Icc 1 (N - 1), (2 : ℝ) ^ (N - j) * q ^ (N - 1) * (fStar - f (x j))) +
          (L / 4) * (2 : ℝ) ^ (N + 1) * q ^ (N - 1) * ‖y 0 - x 0‖ ^ 2 -
          (L / 4) * q ^ (N - 1) * ‖y 0 - x (N + 1)‖ ^ 2 := by
      rw [hsplit_0, Finset.sum_insert hnot_mem0, hsplit_Icc, Finset.sum_insert hnot_mem]
      simp only [Nat.sub_zero, Nat.sub_self]
      rw [mul_sub, mul_add, mul_add, mul_add, Finset.mul_sum]
      have hsum_congr :
          ∑ j ∈ Finset.Icc 1 (N - 1), q ^ (N - 1) * ((2 : ℝ) ^ (N - j) * (fStar - f (x j))) =
            ∑ j ∈ Finset.Icc 1 (N - 1), (2 : ℝ) ^ (N - j) * q ^ (N - 1) * (fStar - f (x j)) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_congr]
      ring
    have hsum_rows_split :
        ∑ i ∈ Finset.Icc 1 (N - 1), (μq / L) * q ^ (N - 1 - i) *
          (∑ j ∈ Finset.Icc i N, (2 : ℝ) ^ (N - j) * (fStar - f (x j)) +
            (L / 4) * (2 : ℝ) ^ (N - i + 1) * ‖y i - x i‖ ^ 2 -
            (L / 4) * ‖y i - x (N + 1)‖ ^ 2) =
        (2 : ℝ) ^ 0 * (∑ i ∈ Finset.Icc 1 (min N (N - 1)), (μq / L) * q ^ (N - 1 - i)) *
            (fStar - f (x N)) +
          (∑ j ∈ Finset.Icc 1 (N - 1), (2 : ℝ) ^ (N - j) *
            (∑ i ∈ Finset.Icc 1 (min j (N - 1)), (μq / L) * q ^ (N - 1 - i)) *
            (fStar - f (x j))) +
          (∑ i ∈ Finset.Icc 1 (N - 1),
            (μq / 4) * (2 : ℝ) ^ (N - i + 1) * q ^ (N - 1 - i) * ‖y i - x i‖ ^ 2) -
          (∑ i ∈ Finset.Icc 1 (N - 1), (μq / 4) * q ^ (N - 1 - i) * ‖y i - x (N + 1)‖ ^ 2) := by
      have hlin : ∀ i ∈ Finset.Icc 1 (N - 1),
          (μq / L) * q ^ (N - 1 - i) *
            (∑ j ∈ Finset.Icc i N, (2 : ℝ) ^ (N - j) * (fStar - f (x j)) +
              (L / 4) * (2 : ℝ) ^ (N - i + 1) * ‖y i - x i‖ ^ 2 -
              (L / 4) * ‖y i - x (N + 1)‖ ^ 2) =
          (μq / L) * q ^ (N - 1 - i) *
            (∑ j ∈ Finset.Icc i N, (2 : ℝ) ^ (N - j) * (fStar - f (x j))) +
          (μq / 4) * (2 : ℝ) ^ (N - i + 1) * q ^ (N - 1 - i) * ‖y i - x i‖ ^ 2 -
          (μq / 4) * q ^ (N - 1 - i) * ‖y i - x (N + 1)‖ ^ 2 := by
        intro i _
        field_simp [hLne]
      rw [Finset.sum_congr rfl hlin, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        hdouble_swap, hsplit_Icc, Finset.sum_insert hnot_mem]
      simp only [Nat.sub_self]
      have hsum_congr :
          ∑ j ∈ Finset.Icc 1 (N - 1),
              (2 : ℝ) ^ (N - j) * (fStar - f (x j)) *
                ∑ i ∈ Finset.Icc 1 (min j (N - 1)), (μq / L) * q ^ (N - 1 - i) =
            ∑ j ∈ Finset.Icc 1 (N - 1),
              (2 : ℝ) ^ (N - j) *
                (∑ i ∈ Finset.Icc 1 (min j (N - 1)), (μq / L) * q ^ (N - 1 - i)) *
                (fStar - f (x j)) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_congr]
      ring
    have hmid_cancel :
        (∑ j ∈ Finset.Icc 1 (N - 1), (2 : ℝ) ^ (N - j) * q ^ (N - 1) * (fStar - f (x j))) +
          (∑ j ∈ Finset.Icc 1 (N - 1), (2 : ℝ) ^ (N - j) *
            (∑ i ∈ Finset.Icc 1 (min j (N - 1)), (μq / L) * q ^ (N - 1 - i)) *
            (fStar - f (x j))) +
          (∑ i ∈ Finset.Icc 1 (N - 1),
            (μq / 4) * (2 : ℝ) ^ (N - i + 1) * q ^ (N - 1 - i) * ‖y i - x i‖ ^ 2) +
          (∑ j ∈ Finset.Icc 1 (N - 1),
            (2 : ℝ) ^ (N - j) * q ^ (N - 1 - j) *
              (f (x j) - fStar - μq / 2 * ‖y j - x j‖ ^ 2)) = 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hc := hcoeff_mid j hj
      have hpow : (2 : ℝ) ^ (N - j + 1) = (2 : ℝ) ^ (N - j) * 2 := pow_succ (2 : ℝ) (N - j)
      calc (2 : ℝ) ^ (N - j) * q ^ (N - 1) * (fStar - f (x j)) +
            (2 : ℝ) ^ (N - j) *
              (∑ i ∈ Finset.Icc 1 (min j (N - 1)), (μq / L) * q ^ (N - 1 - i)) *
              (fStar - f (x j)) +
            (μq / 4) * (2 : ℝ) ^ (N - j + 1) * q ^ (N - 1 - j) * ‖y j - x j‖ ^ 2 +
            (2 : ℝ) ^ (N - j) * q ^ (N - 1 - j) *
              (f (x j) - fStar - μq / 2 * ‖y j - x j‖ ^ 2)
          = (2 : ℝ) ^ (N - j) *
              (q ^ (N - 1) +
                ∑ i ∈ Finset.Icc 1 (min j (N - 1)), (μq / L) * q ^ (N - 1 - i)) *
              (fStar - f (x j)) +
            (μq / 4) * ((2 : ℝ) ^ (N - j) * 2) * q ^ (N - 1 - j) * ‖y j - x j‖ ^ 2 +
            (2 : ℝ) ^ (N - j) * q ^ (N - 1 - j) *
              (f (x j) - fStar - μq / 2 * ‖y j - x j‖ ^ 2) := by
            rw [hpow]
            ring
        _ = (2 : ℝ) ^ (N - j) * q ^ (N - 1 - j) * (fStar - f (x j)) +
            (μq / 4) * ((2 : ℝ) ^ (N - j) * 2) * q ^ (N - 1 - j) * ‖y j - x j‖ ^ 2 +
            (2 : ℝ) ^ (N - j) * q ^ (N - 1 - j) *
              (f (x j) - fStar - μq / 2 * ‖y j - x j‖ ^ 2) := by rw [hc]
        _ = 0 := by ring
    have hlast_cancel :
        (2 : ℝ) ^ 0 * q ^ (N - 1) * (fStar - f (x N)) +
          (2 : ℝ) ^ 0 * (∑ i ∈ Finset.Icc 1 (min N (N - 1)), (μq / L) * q ^ (N - 1 - i)) *
            (fStar - f (x N)) =
        fStar - f (x N) := by
      calc (2 : ℝ) ^ 0 * q ^ (N - 1) * (fStar - f (x N)) +
            (2 : ℝ) ^ 0 * (∑ i ∈ Finset.Icc 1 (min N (N - 1)), (μq / L) * q ^ (N - 1 - i)) *
              (fStar - f (x N))
          = (q ^ (N - 1) + ∑ i ∈ Finset.Icc 1 (min N (N - 1)), (μq / L) * q ^ (N - 1 - i)) *
              (fStar - f (x N)) := by simp only [pow_zero, one_mul]; ring
        _ = 1 * (fStar - f (x N)) := by rw [hcoeff_last]
        _ = fStar - f (x N) := one_mul _
    have h0_cancel :
        (2 : ℝ) ^ N * q ^ (N - 1) * (fStar - f (x 0)) +
          (L / 4) * (2 : ℝ) ^ (N + 1) * q ^ (N - 1) * ‖y 0 - x 0‖ ^ 2 +
          ((2 : ℝ) ^ N * q ^ (N - 1) + (L / μq) * (2 * q) ^ N) *
            (f (x 0) - fStar - μq / 2 * ‖y 0 - x 0‖ ^ 2) =
        (L / μq) * (2 * q) ^ N * (f (x 0) - fStar) := by
      have hN : N = (N - 1) + 1 := by omega
      have hpow2 : (2 : ℝ) ^ (N + 1) = (2 : ℝ) ^ N * 2 := pow_succ (2 : ℝ) N
      have hpowq : (2 * q) ^ N = (2 : ℝ) ^ N * (q ^ (N - 1) * q) := by
        calc (2 * q) ^ N = (2 : ℝ) ^ N * q ^ N := mul_pow 2 q N
          _ = (2 : ℝ) ^ N * q ^ ((N - 1) + 1) := by
              conv_lhs =>
                rhs
                rw [hN]
          _ = (2 : ℝ) ^ N * (q ^ (N - 1) * q) := by rw [pow_succ q (N - 1)]
      rw [hpow2, hpowq]
      dsimp only [q]
      field_simp [hLne, hμqne]
      ring
    have hupper_sum :
        0 ≤ q ^ (N - 1) * (∑ j ∈ Finset.Icc 0 N, (2 : ℝ) ^ (N - j) * (fStar - f (x j)) +
          (L / 4) * (2 : ℝ) ^ (N - 0 + 1) * ‖y 0 - x 0‖ ^ 2 -
          (L / 4) * ‖y 0 - x (N + 1)‖ ^ 2) +
        (∑ i ∈ Finset.Icc 1 (N - 1), (μq / L) * q ^ (N - 1 - i) *
          (∑ j ∈ Finset.Icc i N, (2 : ℝ) ^ (N - j) * (fStar - f (x j)) +
            (L / 4) * (2 : ℝ) ^ (N - i + 1) * ‖y i - x i‖ ^ 2 -
            (L / 4) * ‖y i - x (N + 1)‖ ^ 2)) := by
      have h0 : q ^ (N - 1) * 0 = 0 := mul_zero _
      have hs : ∑ i ∈ Finset.Icc 1 (N - 1), (0 : ℝ) = 0 := Finset.sum_const_zero
      linarith [hrow0_w, hsum_rows]
    rw [hrow0_split, hsum_rows_split] at hupper_sum
    have hqfg_sum :
        0 ≤ (∑ j ∈ Finset.Icc 1 (N - 1),
              (2 : ℝ) ^ (N - j) * q ^ (N - 1 - j) *
                (f (x j) - fStar - μq / 2 * ‖y j - x j‖ ^ 2)) +
            ((2 : ℝ) ^ N * q ^ (N - 1) + (L / μq) * (2 * q) ^ N) *
              (f (x 0) - fStar - μq / 2 * ‖y 0 - x 0‖ ^ 2) := by
      have hs : ∑ j ∈ Finset.Icc 1 (N - 1), (0 : ℝ) = 0 := Finset.sum_const_zero
      linarith [hsum_qfg, hqfg0]
    have h2q : 2 * q = 2 - 2 * μq / L := by
      dsimp only [q]
      ring
    have hx0 : x 0 = x1 := Optimization.gdIter_zero _ _ _
    have htot :
        0 ≤ (fStar - f (x N)) + (L / μq) * (2 * q) ^ N * (f (x 0) - fStar) -
          (L / 4) * q ^ (N - 1) * ‖y 0 - x (N + 1)‖ ^ 2 -
          (∑ i ∈ Finset.Icc 1 (N - 1), (μq / 4) * q ^ (N - 1 - i) * ‖y i - x (N + 1)‖ ^ 2) := by
      linarith [hupper_sum, hqfg_sum, hmid_cancel, hlast_cancel, h0_cancel]
    rw [h2q, hx0] at htot
    change f (x N) - fStar ≤ (L / μq) * (2 - 2 * μq / L) ^ N * (f x1 - fStar)
    linarith

/-- Literal display form of Theorem 7 eq. `\eqref{CR_Qg_pep}` with $f(x_{N+1}) - f(x_1)$ on the
left-hand side. -/
theorem quadraticFunctionalGrowth_pep_rate_display {n : ℕ} {L μq fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 : EuclideanSpace ℝ (Fin n)}
    (hf : Optimization.HasCurvatureBounds (-L) L f (gradient f))
    (hne : (minimizerSet f fStar).Nonempty) (hmin : ∀ z, fStar ≤ f z)
    (hqfg : Optimization.HasQuadraticFunctionalGrowthOn μq (Optimization.sublevelSet f x1)
      (minimizerSet f fStar) f fStar)
    (hμq_lt : μq < L) (N : ℕ) :
    f (Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1 N) - f x1 ≤
      (L / μq) * (2 - 2 * μq / L) ^ N * (f x1 - fStar) := by
  have h := quadraticFunctionalGrowth_pep_rate hf hne hmin hqfg hμq_lt N
  linarith [hmin x1]

/-- **Per-step base comparison inequality (line 728):** for $L > 0$ and $\mu_q > L/2$
(in particular $\mu_q \in (L/2, L)$),
$2 - \frac{2\mu_q}{L} \le \frac{2L^2 - 2(\mu_q - L/2)^2}{2L^2 + (\mu_q - L/2)^2}$. -/
theorem pep_qfg_rate_tighter_than_crQg {L μq : ℝ}
    (hL : 0 < L) (hμq_gt : L / 2 < μq) :
    2 - 2 * μq / L ≤
      (2 * L ^ 2 - 2 * (μq - L / 2) ^ 2) / (2 * L ^ 2 + (μq - L / 2) ^ 2) := by
  have hLne : L ≠ 0 := hL.ne'
  rw [le_div_iff₀ (by positivity)]
  have hdiff :
      (2 * L ^ 2 - 2 * (μq - L / 2) ^ 2) -
        (2 - 2 * μq / L) * (2 * L ^ 2 + (μq - L / 2) ^ 2) =
      (μq - L / 2) *
        ((2 * (μq - L / 2) - 3 * L) ^ 2 + 4 * (μq - L / 2) ^ 2 + 7 * L ^ 2) / (4 * L) := by
    field_simp [hLne]
    ring
  have hpos :
      0 ≤ (μq - L / 2) *
        ((2 * (μq - L / 2) - 3 * L) ^ 2 + 4 * (μq - L / 2) ^ 2 + 7 * L ^ 2) / (4 * L) := by
    have hu : 0 ≤ μq - L / 2 := by linarith
    positivity
  linarith

/-! ### Theorems 8 and 9: Quasar-Convexity and Equivalence on Star-Convex Sublevel Sets -/

/-- **Convergence of Algorithm 1 for $(\gamma, \mu_s)$-quasar-convex functions:**
if $f$ is $L$-smooth ($L > 0$) and $(\gamma, \mu_s)$-quasar-convex ($\mu_s \ge 0$) on
$\{x : f(x) \le f(x_1)\}$ with respect to $x^\star \in \{x : f(x) = f^\star\}$, then one gradient
step with $t_1 = 1/L$ satisfies
$f(x_2) - f^\star \le \left(1 - \frac{\gamma^2 \mu_s}{L}\right)(f(x_1) - f^\star)$. -/
theorem quasarConvex_gd_rate {n : ℕ} {L γ μs fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 xStar : EuclideanSpace ℝ (Fin n)}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hxStar : f xStar = fStar)
    (hqc : Optimization.IsStronglyQuasarConvexOn γ μs
      (Optimization.sublevelSet f x1) xStar f (gradient f)) :
    f (Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1 1) - fStar ≤
      (1 - γ ^ 2 * μs / L) * (f x1 - fStar) := by
  rcases eq_or_lt_of_le hqc.2.2.1 with rfl | hμs
  · have hLne : L ≠ 0 := hL.ne'
    have hstep := hsmooth.apply_le_add_inner_add_div_norm_sq x1
      (x1 - (1 / L) • gradient f x1)
    have hsub : (x1 - (1 / L) • gradient f x1) - x1 = -(1 / L) • gradient f x1 := by module
    rw [hsub, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hL), mul_pow] at hstep
    have hquad : -(1 / L) * ‖gradient f x1‖ ^ 2 + L / 2 * ((1 / L) ^ 2 * ‖gradient f x1‖ ^ 2) =
        -(1 / (2 * L)) * ‖gradient f x1‖ ^ 2 := by
      field_simp [hLne]
      ring
    have hpos : 0 ≤ (1 / (2 * L)) * ‖gradient f x1‖ ^ 2 := by positivity
    simp only [gdIter_one, mul_zero, zero_div, sub_zero, one_mul]
    linarith
  · have hpl := hqc.satisfiesPolyakLojasiewiczOn hμs
    rw [hxStar] at hpl
    have h := polyak_pl_convergence_unit_step hsmooth hL hpl
    have hcomm : μs * γ ^ 2 / L = γ ^ 2 * μs / L := by ring
    rwa [hcomm] at h

/-- **Theorem 9(i):** if $x^\star$ is the unique global minimizer of
$f \in \mathcal{F}_{\mu, L}(\mathbb{R}^n)$ and $\{x : f(x) \le f(x_1)\}$ is star convex at
$x^\star$, then $(\gamma, \mu_s)$-quasar-convexity ($\mu_s > 0$) implies quadratic gradient growth
with constant $\mu_g = \frac{\mu_s \gamma}{2} + \frac{\mu_s \gamma^2}{4}$. -/
theorem quasarConvex_implies_quadraticGradientGrowth {n : ℕ} {μ L γ μs fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 xStar : EuclideanSpace ℝ (Fin n)}
    (hf : Optimization.HasCurvatureBounds μ L f (gradient f))
    (huniq : minimizerSet f fStar = {xStar})
    (hmin : ∀ z, fStar ≤ f z)
    (hstar : StarConvex ℝ xStar (Optimization.sublevelSet f x1))
    (hμs : 0 < μs)
    (hqc : Optimization.IsStronglyQuasarConvexOn γ μs
      (Optimization.sublevelSet f x1) xStar f (gradient f)) :
    Optimization.HasQuadraticGradientGrowthOn
      (μs * γ / 2 + μs * γ ^ 2 / 4) (Optimization.sublevelSet f x1)
      (minimizerSet f fStar) (gradient f) := by
  obtain ⟨hγ0, _, _, hqc_bound⟩ := hqc
  have hxStar : f xStar = fStar := by
    have hmem : xStar ∈ minimizerSet f fStar := by rw [huniq]; exact mem_singleton xStar
    exact mem_minimizerSet_iff.mp hmem
  have hμg_pos : 0 < μs * γ / 2 + μs * γ ^ 2 / 4 := by positivity
  refine ⟨hμg_pos, fun x hx ↦ ?_⟩
  have hinf_eq : Metric.infDist x (minimizerSet f fStar) = ‖x - xStar‖ := by
    rw [huniq, Metric.infDist_singleton, dist_eq_norm]
  refine ⟨xStar, by rw [huniq]; exact mem_singleton xStar, by rw [hinf_eq, dist_eq_norm], ?_⟩
  rw [hinf_eq]
  rcases eq_or_ne x xStar with rfl | hne
  · simp
  have hd_pos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let z : ℝ → EuclideanSpace ℝ (Fin n) := fun lam ↦ lam • x + (1 - lam) • xStar
  let φ : ℝ → ℝ := fun lam ↦ f (z lam)
  let φ' : ℝ → ℝ := fun lam ↦ ⟪gradient f (z lam), x - xStar⟫_ℝ
  have hz_deriv : ∀ lam : ℝ, HasDerivAt z (x - xStar) lam := by
    intro lam
    have h1 : HasDerivAt (fun s : ℝ ↦ s • x) ((1 : ℝ) • x) lam :=
      HasDerivAt.smul_const (hasDerivAt_id' lam) x
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) • xStar) ((-1 : ℝ) • xStar) lam := by
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) lam :=
        ((hasDerivAt_const lam (1 : ℝ)).sub (hasDerivAt_id' lam)).congr_deriv (by ring)
      exact HasDerivAt.smul_const hsub xStar
    convert h1.add h2 using 1
    module
  have hφ_deriv : ∀ lam : ℝ, HasDerivAt φ (φ' lam) lam := by
    intro lam
    have hcomp := (hf.hasFDerivAt (z lam)).comp_hasDerivAt lam (hz_deriv lam)
    refine hcomp.congr_deriv ?_
    simp [φ', innerSL_apply_apply]
  have hφ'_cont : Continuous φ' := by
    have hg_cont : Continuous (gradient f) := hf.hasLipschitzGrad.continuous_grad
    have hz_cont : Continuous z := by
      dsimp only [z]
      fun_prop
    dsimp only [φ']
    exact (hg_cont.comp hz_cont).inner continuous_const
  have hftc : ∫ lam in (0 : ℝ)..1, φ' lam = f x - f xStar := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun lam _ ↦ hφ_deriv lam) (hφ'_cont.intervalIntegrable 0 1)
    have hz0 : z 0 = xStar := by simp [z]
    have hz1 : z 1 = x := by simp [z]
    dsimp only [φ] at hint
    rw [hz1, hz0] at hint
    exact hint
  have hlower_int : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      (γ * μs / 2 * ‖x - xStar‖ ^ 2) * lam ≤ φ' lam := by
    intro lam hlam
    rcases hlam.1.eq_or_lt with rfl | hlam_pos
    · have hz0 : z 0 = xStar := by simp [z]
      have hg0 := gradient_eq_zero_of_isGlobalMin hf hmin hxStar
      dsimp only [φ']
      rw [hz0, hg0, inner_zero_left]
      simp
    · have hz_mem : z lam ∈ Optimization.sublevelSet f x1 := by
        have hmem := hstar hx (sub_nonneg.mpr hlam.2) hlam.1 (sub_add_cancel 1 lam)
        dsimp only [z]
        rwa [add_comm]
      have hqc_z := hqc_bound (z lam) hz_mem
      have hz_sub : z lam - xStar = lam • (x - xStar) := by
        dsimp only [z]
        module
      have hz_sub' : xStar - z lam = (-lam) • (x - xStar) := by
        dsimp only [z]
        module
      have hnorm_z : ‖xStar - z lam‖ ^ 2 = lam ^ 2 * ‖x - xStar‖ ^ 2 := by
        rw [hz_sub', norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
      have hin_z : ⟪gradient f (z lam), xStar - z lam⟫_ℝ = -lam * φ' lam := by
        dsimp only [φ']
        rw [hz_sub', real_inner_smul_right]
      rw [hnorm_z, hin_z] at hqc_z
      have hfz_ge : f xStar ≤ f (z lam) := by
        rw [hxStar]
        exact hmin (z lam)
      have h1 : (μs / 2) * (lam ^ 2 * ‖x - xStar‖ ^ 2) ≤ (1 / γ) * (lam * φ' lam) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left h1 hγ0.le
      have hcancel : γ * ((1 / γ) * (lam * φ' lam)) = lam * φ' lam := by
        field_simp [hγ0.ne']
      rw [hcancel] at hmul
      have hfactor :
          (γ * μs / 2 * ‖x - xStar‖ ^ 2 * lam) * lam ≤ φ' lam * lam := by
        linarith [show (γ * μs / 2 * ‖x - xStar‖ ^ 2 * lam) * lam =
          γ * ((μs / 2) * (lam ^ 2 * ‖x - xStar‖ ^ 2)) by ring,
          show φ' lam * lam = lam * φ' lam by ring]
      exact le_of_mul_le_mul_right hfactor hlam_pos
  have hlin_int :
      IntervalIntegrable (fun lam : ℝ ↦ (γ * μs / 2 * ‖x - xStar‖ ^ 2) * lam) volume 0 1 :=
    (show Continuous (fun lam : ℝ ↦ (γ * μs / 2 * ‖x - xStar‖ ^ 2) * lam) by
      fun_prop).intervalIntegrable 0 1
  have hint_mono := intervalIntegral.integral_mono_on zero_le_one
    hlin_int (hφ'_cont.intervalIntegrable 0 1) hlower_int
  have hid01 : ∫ lam : ℝ in (0 : ℝ)..1, lam = 1 / 2 := by
    rw [integral_id]
    norm_num
  rw [intervalIntegral.integral_const_mul, hid01, hftc] at hint_mono
  have hid_val : (γ * μs / 2 * ‖x - xStar‖ ^ 2) * (1 / 2) =
      (γ * μs / 4) * ‖x - xStar‖ ^ 2 := by ring
  rw [hid_val] at hint_mono
  have hqc_x := hqc_bound x hx
  have hin_x : ⟪gradient f x, xStar - x⟫_ℝ = -⟪gradient f x, x - xStar⟫_ℝ := by
    rw [← neg_sub x xStar, inner_neg_right]
  rw [norm_sub_rev, hin_x] at hqc_x
  have hcomb : (μs / 2 + γ * μs / 4) * ‖x - xStar‖ ^ 2 ≤
      (1 / γ) * ⟪gradient f x, x - xStar⟫_ℝ := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb hγ0.le
  have hcancel : γ * ((1 / γ) * ⟪gradient f x, x - xStar⟫_ℝ) = ⟪gradient f x, x - xStar⟫_ℝ := by
    field_simp [hγ0.ne']
  rw [hcancel] at hmul
  linarith [show γ * ((μs / 2 + γ * μs / 4) * ‖x - xStar‖ ^ 2) =
    (μs * γ / 2 + μs * γ ^ 2 / 4) * ‖x - xStar‖ ^ 2 by ring]

/-- **Theorem 9(ii):** if $x^\star$ is the unique global minimizer of
$f \in \mathcal{F}_{\mu, L}(\mathbb{R}^n)$ ($\forall z, f^\star \le f(z)$ and
$\{z : f(z) = f^\star\} = \{x^\star\}$) and $f$ has quadratic gradient growth with constant
$\mu_g > 0$ on $\{x : f(x) \le f(x_1)\}$, then for every $\ell > \max(L/2, \mu_g)$, $f$ is
$(\mu_g / \ell, \ell - L/2)$-quasar-convex on $\{x : f(x) \le f(x_1)\}$ with respect to
$x^\star$. -/
theorem quadraticGradientGrowth_implies_quasarConvex {n : ℕ} {μ L μg ℓ fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 xStar : EuclideanSpace ℝ (Fin n)}
    (hf : Optimization.HasCurvatureBounds μ L f (gradient f))
    (huniq : minimizerSet f fStar = {xStar})
    (hmin : ∀ z, fStar ≤ f z)
    (hqg : Optimization.HasQuadraticGradientGrowthOn μg (Optimization.sublevelSet f x1)
      (minimizerSet f fStar) (gradient f))
    (hℓ : max (L / 2) μg < ℓ) :
    Optimization.IsStronglyQuasarConvexOn (μg / ℓ) (ℓ - L / 2)
      (Optimization.sublevelSet f x1) xStar f (gradient f) := by
  have hμg := hqg.pos
  have hℓ_gt_half : L / 2 < ℓ := lt_of_le_of_lt (le_max_left _ _) hℓ
  have hℓ_gt_μg : μg < ℓ := lt_of_le_of_lt (le_max_right _ _) hℓ
  have hℓ_pos : 0 < ℓ := lt_trans hμg hℓ_gt_μg
  have hxStar : f xStar = fStar := by
    have hmem : xStar ∈ minimizerSet f fStar := by rw [huniq]; exact mem_singleton xStar
    exact mem_minimizerSet_iff.mp hmem
  have hg0 := gradient_eq_zero_of_isGlobalMin hf hmin hxStar
  refine ⟨div_pos hμg hℓ_pos, (div_le_one hℓ_pos).mpr hℓ_gt_μg.le, by linarith, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, _, hbound⟩ := hqg.2 x hx
  rw [huniq, mem_singleton_iff] at hy
  subst hy
  rw [huniq, Metric.infDist_singleton, dist_eq_norm] at hbound
  have hupper := hf.apply_le_add_inner_add_div_norm_sq y x
  rw [hg0, inner_zero_left, add_zero] at hupper
  have hinv : 1 / (μg / ℓ) = ℓ / μg := one_div_div μg ℓ
  have hin_rev : ⟪gradient f x, y - x⟫_ℝ = -⟪gradient f x, x - y⟫_ℝ := by
    rw [← neg_sub x y, inner_neg_right]
  rw [hinv, hin_rev, norm_sub_rev]
  have hscale : (ℓ / μg) * (μg * ‖x - y‖ ^ 2) ≤
      (ℓ / μg) * ⟪gradient f x, x - y⟫_ℝ :=
    mul_le_mul_of_nonneg_left hbound (div_nonneg hℓ_pos.le hμg.le)
  have hcancel : (ℓ / μg) * (μg * ‖x - y‖ ^ 2) = ℓ * ‖x - y‖ ^ 2 := by
    field_simp [hμg.ne']
  rw [hcancel] at hscale
  nlinarith [sq_nonneg ‖x - y‖]

/-- **Theorem 9(iii):** any $(\gamma, \mu_s)$-quasar-convex function ($\mu_s > 0$) on
$\{x : f(x) \le f(x_1)\}$ with respect to $x^\star$ satisfies the Polyak–Łojasiewicz inequality
with constant $\mu_p = \mu_s \gamma^2$ relative to $f(x^\star)$. -/
theorem quasarConvex_implies_pl {n : ℕ} {γ μs fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : f xStar = fStar) (hμs : 0 < μs)
    (hqc : Optimization.IsStronglyQuasarConvexOn γ μs
      (Optimization.sublevelSet f x1) xStar f (gradient f)) :
    Optimization.SatisfiesPolyakLojasiewiczOn (μs * γ ^ 2) (Optimization.sublevelSet f x1)
      f (gradient f) fStar := by
  have hpl := hqc.satisfiesPolyakLojasiewiczOn hμs
  rwa [hxStar] at hpl

/-- **Sharpened convergence rate for quasar-convex functions (line 789):**
combining Theorem 3 (`pl_pep_bound_special`) and Theorem 9(iii) (`quasarConvex_implies_pl`),
for $f \in \mathcal{F}_{-L, L}(\mathbb{R}^n)$ that is $(\gamma, \mu_s)$-quasar-convex
($\mu_s \ge 0$) on $\{x : f(x) \le f(x_1)\}$, one step with $t_1 = 1/L$ satisfies
$f(x_2) - f^\star \le \frac{2L - 2\mu_s \gamma^2}{2L + \mu_s \gamma^2}(f(x_1) - f^\star)$. -/
theorem quasarConvex_pep_gd_rate {n : ℕ} {L γ μs fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 xStar : EuclideanSpace ℝ (Fin n)}
    (hf : Optimization.HasCurvatureBounds (-L) L f (gradient f))
    (hxStar : f xStar = fStar) (hmin : ∀ z, fStar ≤ f z)
    (hqc : Optimization.IsStronglyQuasarConvexOn γ μs
      (Optimization.sublevelSet f x1) xStar f (gradient f)) :
    f (Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1 1) - fStar ≤
      ((2 * L - 2 * μs * γ ^ 2) / (2 * L + μs * γ ^ 2)) * (f x1 - fStar) := by
  rcases eq_or_lt_of_le hqc.2.2.1 with rfl | hμs
  · have hL := hf.pos_upper
    have hLne : L ≠ 0 := hL.ne'
    have hcoeff : (2 * L - 2 * 0 * γ ^ 2) / (2 * L + 0 * γ ^ 2) = 1 := by
      field_simp [hLne]
      ring
    have hmem := gdIter_unitStep_mem_sublevelSet hf (x1 := x1) 1
    rw [Optimization.mem_sublevelSet_iff] at hmem
    rw [hcoeff]
    linarith
  · have hpl := quasarConvex_implies_pl hxStar hμs hqc
    have hspec := pl_pep_bound_special hf hpl hmin
    have hmul : 2 * (μs * γ ^ 2) = 2 * μs * γ ^ 2 := by ring
    rwa [hmul] at hspec

/-! ### Non-Vacuity Witness on a Concrete Quadratic Objective -/

private lemma half_normSq_hasGradientAt {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ x) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hd' : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      ((1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ x)) x :=
    HasFDerivAt.const_mul hd (1 / 2 : ℝ)
  refine hd'.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, two_smul]
  ring

/-- **Intended-domain non-vacuity witness:** on $\mathbb{R}^n$, the quadratic potential
$f(x) = \frac{1}{2}\|x\|^2$ lies in $\mathcal{F}_{-1, 1}(\mathbb{R}^n)$, attains its unique
global minimum $f^\star = 0$ at $x^\star = 0$, has star-convex sublevel sets at $0$, and
simultaneously satisfies the Polyak–Łojasiewicz inequality ($\mu_p = 1$), quadratic functional
growth ($\mu_q = 1$), quadratic gradient growth ($\mu_g = 1$), and $(1, 1)$-quasar-convexity
on every sublevel set $\{x : f(x) \le f(x_1)\}$. -/
theorem quadratic_function_classes_witness {n : ℕ} (x1 : EuclideanSpace ℝ (Fin n)) :
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    Optimization.HasCurvatureBounds (-1) 1 f (gradient f) ∧
      minimizerSet f 0 = {0} ∧
      StarConvex ℝ 0 (Optimization.sublevelSet f x1) ∧
      Optimization.SatisfiesPolyakLojasiewiczOn 1
        (Optimization.sublevelSet f x1) f (gradient f) 0 ∧
      Optimization.HasQuadraticFunctionalGrowthOn 1
        (Optimization.sublevelSet f x1) (minimizerSet f 0) f 0 ∧
      Optimization.HasQuadraticGradientGrowthOn 1
        (Optimization.sublevelSet f x1) (minimizerSet f 0) (gradient f) ∧
      Optimization.IsStronglyQuasarConvexOn 1 1
        (Optimization.sublevelSet f x1) 0 f (gradient f) := by
  intro f
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin n), gradient f z = z := fun z ↦
    (half_normSq_hasGradientAt z).gradient
  have hcurv01 : Optimization.HasCurvatureBounds 0 1 f (gradient f) := by
    rw [Optimization.hasCurvatureBounds_iff]
    refine ⟨zero_lt_one, zero_lt_one,
      fun z ↦ by rw [hgrad z]; exact (half_normSq_hasGradientAt z).hasFDerivAt, ?_, ?_⟩
    · have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ f z - 0 / 2 * ‖z‖ ^ 2) =
          (1 / 2 : ℝ) • (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) := by
        ext z
        dsimp only [f, Pi.smul_apply, smul_eq_mul]
        ring
      rw [heq]
      have hconv_sq : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) := by
        have h := strongConvexOn_zero.1
          ((TauCeti.strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin n)) 2).mono
            zero_le_two)
        convert h using 1
        ext z
        ring
      exact hconv_sq.smul (by norm_num)
    · have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ 1 / 2 * ‖z‖ ^ 2 - f z) = fun _ ↦ 0 := by
        ext z
        dsimp only [f]
        ring
      rw [heq]
      exact convexOn_const 0 convex_univ
  have hcurv : Optimization.HasCurvatureBounds (-1) 1 f (gradient f) :=
    hcurv01.mono (by norm_num) le_rfl (by norm_num)
  have huniq : minimizerSet f 0 = {0} := by
    ext z
    simp only [mem_minimizerSet_iff, mem_singleton_iff, f, mul_eq_zero, one_div, inv_eq_zero,
      OfNat.ofNat_ne_zero, false_or, ne_eq, not_false_eq_true, pow_eq_zero_iff, norm_eq_zero]
  have hstar : StarConvex ℝ 0 (Optimization.sublevelSet f x1) := by
    intro x hx a b _ hb hab
    rw [Optimization.mem_sublevelSet_iff] at hx ⊢
    dsimp only [f] at hx ⊢
    rw [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hb, mul_pow]
    have hb1 : b ≤ 1 := by linarith
    have hb_sq : b ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ‖x‖]
  have hpl : Optimization.SatisfiesPolyakLojasiewiczOn 1
      (Optimization.sublevelSet f x1) f (gradient f) 0 := by
    refine ⟨zero_lt_one, fun x _ ↦ ?_⟩
    rw [hgrad x]
    dsimp only [f]
    linarith
  have hqfg : Optimization.HasQuadraticFunctionalGrowthOn 1 (Optimization.sublevelSet f x1)
      (minimizerSet f 0) f 0 := by
    refine ⟨zero_lt_one, fun x _ ↦ ?_⟩
    rw [huniq, Metric.infDist_singleton, dist_zero_right]
    dsimp only [f]
    linarith
  have hqg : Optimization.HasQuadraticGradientGrowthOn 1 (Optimization.sublevelSet f x1)
      (minimizerSet f 0) (gradient f) := by
    refine ⟨zero_lt_one, fun x _ ↦ ?_⟩
    refine ⟨0, by rw [huniq]; exact mem_singleton 0, ?_, ?_⟩
    · rw [huniq, Metric.infDist_singleton, dist_zero_right]
    · rw [huniq, Metric.infDist_singleton, dist_zero_right, hgrad x, sub_zero,
        real_inner_self_eq_norm_sq]
      linarith
  have hqc : Optimization.IsStronglyQuasarConvexOn 1 1
      (Optimization.sublevelSet f x1) 0 f (gradient f) := by
    refine ⟨zero_lt_one, le_rfl, zero_le_one, fun x _ ↦ ?_⟩
    rw [hgrad x]
    dsimp only [f]
    rw [zero_sub, inner_neg_right, real_inner_self_eq_norm_sq, norm_neg, norm_zero]
    linarith
  exact ⟨hcurv, huniq, hstar, hpl, hqfg, hqg, hqc⟩

end Papers.arxiv_2204_00647

end
