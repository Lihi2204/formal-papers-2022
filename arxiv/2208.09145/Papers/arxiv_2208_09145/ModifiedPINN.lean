module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gung-Min Gie, Youngjoon Hong, Chang-Yeol
   Jung, "Semi-analytic PINN methods for singularly perturbed boundary value problems",
   arXiv:2208.09145, https://arxiv.org/abs/2208.09145v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Modified Two-Layer Sigmoid PINNs and Regular 1D Boundary Value Problems

This module formalizes the introductory framework and regular benchmark equations of Gie, Hong,
and Jung, *Semi-analytic PINN methods for singularly perturbed boundary value problems*
(`arXiv:2208.09145`), in Lean with standard axioms.

It develops:

1. **Canonical $L^2(0, 1)$ norm and boundary-layer exponential bounds**:
   the Lebesgue measure restricted to $(0, 1)$, the real-valued $L^2(0, 1)$ seminorm
   `l2NormUnit`, $L^2$ membership and uniform domination for continuous functions on $[0, 1]$,
   Minkowski triangle inequalities, homogeneity, interval-integral representation of squared
   $L^2(0, 1)$ norms, and sharp $L^2(0, 1)$ and pointwise tail estimates for exponential layer
   profiles $e^{-x/\varepsilon}$ and $e^{-(1-x)/\varepsilon}$.
2. **General 1D second-order elliptic model and $L$-layer PINNs**:
   the nonlinear differential operator $F(x; u, u_x, \varepsilon u_{xx})$, classical Dirichlet
   solutions on $[0, 1]$, smooth $1\mathrm{D} \to 1\mathrm{D}$ realizations of general feedforward
   networks `NeuralNetwork.ANN`, and weighted interior/boundary collocation losses with exact
   zero-loss characterizations on nonempty finite collocation grids.
3. **Modified two-layer sigmoid PINNs and AD-free analytical derivatives**:
   parameter bundles `TwoLayerParams N₁`, exact bridge `TwoLayerParams.toANN` to
   `NeuralNetwork.ANN.singleHiddenLayer1D`, raw network output $\hat{u}(x;\theta)$, boundary-factor
   ansatz $\overline{u}(x;\theta) = x(x-1)\hat{u}(x;\theta)$, closed-form first and second
   derivatives bypassing automatic differentiation, automatic satisfaction of homogeneous Dirichlet
   boundary conditions, and Cybenko universal approximation on $[0, 1]$.
4. **Regular 1D linear elliptic and hyperbolic equations**:
   the constant-coefficient operator $-a u_{xx} - b u_x + c u = f$ with homogeneous two-point
   Dirichlet boundary values:
   - *Hyperbolic case* $(a, b, c) = (0, -1, 0)$: necessary and sufficient compatibility condition
     $\int_0^1 f(x)\,dx = 0$ for existence of a two-point Dirichlet solution, explicit
     nonexistence for $f \equiv 1$ paired with the universal residual lower bound
     $\|\overline{u}_x - 1\|_{L^2(0,1)} \ge 1$ for every modified two-layer PINN, and unique
     classical solvability of the single-boundary inflow problem $u_x = f$, $u(0) = 0$.
   - *Regular convection-diffusion case* $(a, b, c) = (1, 1, 0)$ with $f \equiv 1$: explicit
     classical solution $u(x) = \frac{1 - e^{-x}}{1 - e^{-1}} - x$.
   - *Regular reaction-diffusion case* $(a, b, c) = (1, 0, 1)$ with $f \equiv 1$: explicit
     classical solution $u(x) = 1 - \frac{e^{-x} + e^{-(1-x)}}{1 + e^{-1}}$.

## Main declarations

- `Papers.arxiv_2208_09145.unitIntervalMeasure`, `Papers.arxiv_2208_09145.l2NormUnit`:
  Lebesgue measure on $(0, 1)$ and real-valued $L^2(0, 1)$ norm, with `l2NormUnit_add_le`,
  `l2NormUnit_sub_le`, `l2NormUnit_sq_eq_intervalIntegral`, `l2NormUnit_exp_neg_div_le`,
  `l2NormUnit_exp_neg_one_sub_div_le`, `exp_neg_inv_le`, and `exp_neg_inv_sqrt_le_two_mul`.
- `Papers.arxiv_2208_09145.ellipticGenOp`, `Papers.arxiv_2208_09145.IsEllipticDirichletSol`,
  `Papers.arxiv_2208_09145.isEllipticDirichletSol_regConvDiffConstOneSol`,
  `Papers.arxiv_2208_09145.annScalar1D`, `Papers.arxiv_2208_09145.generalPinnLoss`:
  general 1D second-order Dirichlet problem and $L$-layer PINN collocation loss.
- `Papers.arxiv_2208_09145.TwoLayerParams`, `Papers.arxiv_2208_09145.twoLayerRaw`,
  `Papers.arxiv_2208_09145.modifiedPINN`, `Papers.arxiv_2208_09145.deriv_twoLayerRaw`,
  `Papers.arxiv_2208_09145.iteratedDeriv_two_twoLayerRaw`,
  `Papers.arxiv_2208_09145.deriv_modifiedPINN`,
  `Papers.arxiv_2208_09145.iteratedDeriv_two_modifiedPINN`,
  `Papers.arxiv_2208_09145.exists_twoLayerRaw_approx_Icc`,
  `Papers.arxiv_2208_09145.exists_modifiedPINN_approx_of_factor`:
  modified two-layer sigmoid PINN, AD-free derivative formulas, and universal approximation.
- `Papers.arxiv_2208_09145.linearBVPOp`, `Papers.arxiv_2208_09145.IsLinearBVPSol`,
  `Papers.arxiv_2208_09145.exists_hyperbolic_twoPoint_sol_iff`,
  `Papers.arxiv_2208_09145.not_exists_linearBVPSol_hyperbolic_const_one`,
  `Papers.arxiv_2208_09145.one_le_l2NormUnit_hyperbolic_modifiedPINN_const_one`,
  `Papers.arxiv_2208_09145.existsUnique_hyperbolic_inflow_sol`,
  `Papers.arxiv_2208_09145.isLinearBVPSol_regConvDiffConstOneSol`,
  `Papers.arxiv_2208_09145.isLinearBVPSol_regReacDiffConstOneSol`:
  regular linear hyperbolic, convection-diffusion, and reaction-diffusion benchmark theorems.

## Source correspondence

From `ML_GHJ22.tex` (Section 1 and Subsection 1.1, lines 195–628):

- Equations `(1.1)`–`(1.2)`:
  `ellipticGenOp`, `IsEllipticDirichletSol`, `isEllipticDirichletSol_regConvDiffConstOneSol`.
- Equations `(1.3)`–`(1.5)`: `annScalar1D`, `generalPinnInteriorLoss`,
  `generalPinnBoundaryLoss`, `generalPinnLoss`, `generalPinnLoss_eq_zero_iff`.
- Equations `(1.6)`–`(1.12)`: `TwoLayerParams`,
  `TwoLayerParams.toANN`, `twoLayerRaw`, `modifiedPINN`, `modifiedPINN_zero`, `modifiedPINN_one`,
  `sigmoid_eq_one_div`, `deriv_sigmoid_eq`, `iteratedDeriv_two_sigmoid_eq_poly`,
  `deriv_twoLayerRaw`, `iteratedDeriv_two_twoLayerRaw`, `deriv_modifiedPINN`,
  `iteratedDeriv_two_modifiedPINN`, `modifiedPinnLoss`,
  `dirichletBoundaryLoss_modifiedPINN_eq_zero`.
- Equation `(1.13)` and Figure 1.1:
  `linearBVPOp`, `IsLinearBVPSol`, `exists_hyperbolic_twoPoint_sol_iff`,
  `not_exists_linearBVPSol_hyperbolic_const_one`,
  `one_le_l2NormUnit_hyperbolic_modifiedPINN_const_one`,
  `existsUnique_hyperbolic_inflow_sol`, `linearBVPOp_hyperbolic_id`, `regConvDiffConstOneSol`,
  `isLinearBVPSol_regConvDiffConstOneSol`, `regReacDiffConstOneSol`,
  `isLinearBVPSol_regReacDiffConstOneSol`.

## Formalization notes

In Subsection 1.1, Equation `(1.13)` imposes both boundary
conditions $u(0) = 0$ and $u(1) = 0$, and Figure 1.1(A) sets $(a, b, c) = (0, -1, 0)$ with
$f(x) = 1$, i.e. $u_x = 1$ on $(0, 1)$ with $u(0) = u(1) = 0$. No $C^1([0, 1])$ function satisfies
this overdetermined first-order two-point problem (`not_exists_linearBVPSol_hyperbolic_const_one`),
and every modified two-layer PINN $\overline{u}(x;\theta) = x(x-1)\hat{u}(x;\theta)$ satisfies
$\|\overline{u}_x - 1\|_{L^2(0,1)} \ge 1$ (`one_le_l2NormUnit_hyperbolic_modifiedPINN_const_one`).
A two-point solution exists if and only if $\int_0^1 f(x)\,dx = 0$
(`exists_hyperbolic_twoPoint_sol_iff`), whereas imposing only the inflow condition $u(0) = 0$
yields the unique classical solution $u(x) = \int_0^x f(t)\,dt$ (equal to $x$ when $f \equiv 1$,
`existsUnique_hyperbolic_inflow_sol`). See `Papers/arxiv_2208_09145/README.md`
(`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2208_09145

open scoped BigOperators ENNReal ContDiff

/-! ### 1. Canonical $L^2(0, 1)$ Norm and Exponential Layer Bounds -/

/-- Lebesgue measure restricted to the open unit interval $(0, 1)$. -/
noncomputable def unitIntervalMeasure : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- Definitional unfolding of `unitIntervalMeasure`. -/
lemma unitIntervalMeasure_def :
    unitIntervalMeasure = MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1) := rfl

private instance instIsFiniteMeasureUnitInterval :
    MeasureTheory.IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact MeasureTheory.isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])

private lemma unitIntervalMeasure_univ : unitIntervalMeasure Set.univ = 1 := by
  rw [unitIntervalMeasure_def, MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

/-- Real-valued $L^2(0, 1)$ seminorm $\|g\|_{L^2(0,1)}$ with respect to Lebesgue measure on
$(0, 1)$. -/
noncomputable def l2NormUnit (g : ℝ → ℝ) : ℝ :=
  (MeasureTheory.eLpNorm g 2 unitIntervalMeasure).toReal

/-- Definitional unfolding of `l2NormUnit`. -/
lemma l2NormUnit_def (g : ℝ → ℝ) :
    l2NormUnit g = (MeasureTheory.eLpNorm g 2 unitIntervalMeasure).toReal := rfl

private lemma l2NormUnit_eq_lpNorm (g : ℝ → ℝ) :
    l2NormUnit g = MeasureTheory.lpNorm g 2 unitIntervalMeasure := rfl

/-- The $L^2(0, 1)$ seminorm `l2NormUnit g` is always nonnegative. -/
theorem l2NormUnit_nonneg (g : ℝ → ℝ) : 0 ≤ l2NormUnit g :=
  ENNReal.toReal_nonneg

/-- Every function continuous on the compact unit interval $[0, 1]$ belongs to $L^2(0, 1)$. -/
theorem memLp_unitInterval_of_continuousOn {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1)) :
    MeasureTheory.MemLp g 2 unitIntervalMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hmeas : MeasureTheory.AEStronglyMeasurable g unitIntervalMeasure :=
    (hg.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  refine MeasureTheory.MemLp.of_bound hmeas C ?_
  rw [unitIntervalMeasure_def]
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Set.Ioo_subset_Icc_self hx)

/-- Pointwise uniform bound to $L^2(0, 1)$ bound: if $g$ is continuous on $[0, 1]$ and
$|g(x)| \le M$ on $[0, 1]$ with $M \ge 0$, then $\|g\|_{L^2(0,1)} \le M$. -/
theorem l2NormUnit_le_of_forall_abs_le {g : ℝ → ℝ} {M : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) (hM : 0 ≤ M)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ M) :
    l2NormUnit g ≤ M := by
  have hmeas : MeasureTheory.AEStronglyMeasurable g unitIntervalMeasure :=
    (memLp_unitInterval_of_continuousOn hg).aestronglyMeasurable
  have hae : ∀ᵐ x ∂unitIntervalMeasure, ‖g x‖ ≤ M := by
    rw [unitIntervalMeasure_def]
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with x hx
    simpa [Real.norm_eq_abs] using hb x (Set.Ioo_subset_Icc_self hx)
  have hle := MeasureTheory.eLpNorm_le_of_ae_bound (p := 2) hmeas hae
  rw [unitIntervalMeasure_univ, ENNReal.one_rpow, one_mul] at hle
  rw [l2NormUnit_def, ← ENNReal.toReal_ofReal hM]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- Minkowski triangle inequality for `l2NormUnit` on $L^2(0, 1)$. -/
theorem l2NormUnit_add_le {f g : ℝ → ℝ}
    (hf : MeasureTheory.MemLp f 2 unitIntervalMeasure)
    (hg : MeasureTheory.MemLp g 2 unitIntervalMeasure) :
    l2NormUnit (f + g) ≤ l2NormUnit f + l2NormUnit g := by
  rw [l2NormUnit_def, l2NormUnit_def, l2NormUnit_def,
    ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (MeasureTheory.eLpNorm_add_le (by norm_num))

/-- Minkowski difference inequality for `l2NormUnit` on $L^2(0, 1)$. -/
theorem l2NormUnit_sub_le {f g : ℝ → ℝ}
    (hf : MeasureTheory.MemLp f 2 unitIntervalMeasure)
    (hg : MeasureTheory.MemLp g 2 unitIntervalMeasure) :
    l2NormUnit (f - g) ≤ l2NormUnit f + l2NormUnit g := by
  rw [l2NormUnit_def, l2NormUnit_def, l2NormUnit_def,
    ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (MeasureTheory.eLpNorm_sub_le (by norm_num))

/-- Absolute homogeneity of `l2NormUnit` under scalar multiplication. -/
theorem l2NormUnit_const_mul (c : ℝ) (g : ℝ → ℝ) :
    l2NormUnit (fun x ↦ c * g x) = |c| * l2NormUnit g := by
  change MeasureTheory.lpNorm (c • g) 2 unitIntervalMeasure = |c| * l2NormUnit g
  rw [MeasureTheory.lpNorm_const_smul, l2NormUnit_eq_lpNorm, coe_nnNorm, Real.norm_eq_abs]

/-- For a function $g$ continuous on $[0, 1]$, its squared $L^2(0, 1)$ norm equals the interval
integral $\int_0^1 g(x)^2\,dx$. -/
theorem l2NormUnit_sq_eq_intervalIntegral {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) :
    l2NormUnit g ^ 2 = ∫ x in (0 : ℝ)..1, g x ^ 2 := by
  have hmeas : MeasureTheory.AEStronglyMeasurable g unitIntervalMeasure :=
    (memLp_unitInterval_of_continuousOn hg).aestronglyMeasurable
  rw [l2NormUnit_eq_lpNorm,
    MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hmeas]
  simp only [ENNReal.toReal_ofNat]
  have hint_nonneg : 0 ≤ ∫ x, ‖g x‖ ^ (2 : ℝ) ∂unitIntervalMeasure :=
    MeasureTheory.integral_nonneg fun x ↦ by positivity
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hint_nonneg]
  norm_num only
  rw [Real.rpow_one, unitIntervalMeasure_def, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards with x
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- Left boundary-layer $L^2(0, 1)$ bound: for $\varepsilon > 0$,
$\|e^{-x/\varepsilon}\|_{L^2(0,1)} \le \sqrt{\varepsilon / 2}$. -/
theorem l2NormUnit_exp_neg_div_le {ε : ℝ} (hε : 0 < ε) :
    l2NormUnit (fun x ↦ Real.exp (-x / ε)) ≤ Real.sqrt (ε / 2) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-x / ε)
  have hg : Continuous g := by fun_prop
  have hsq : l2NormUnit g ^ 2 ≤ ε / 2 := by
    rw [l2NormUnit_sq_eq_intervalIntegral hg.continuousOn]
    let G : ℝ → ℝ := fun x ↦ -(ε / 2) * Real.exp (-(2 * x / ε))
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (g x ^ 2) x := fun x _ ↦ by
      have inner : HasDerivAt (fun y : ℝ ↦ -(2 * y / ε)) (-(2 / ε)) x := by
        convert (((hasDerivAt_id' x).const_mul 2).div_const ε).neg using 1
        ring
      convert inner.exp.const_mul (-(ε / 2)) using 1
      dsimp [g]
      rw [← Real.exp_nat_mul]
      have hne : ε ≠ 0 := hε.ne'
      have harg : (2 : ℕ) * (-x / ε) = -(2 * x / ε) := by push_cast; ring
      rw [harg]
      field_simp [hne]
    have hint : IntervalIntegrable (fun x ↦ g x ^ 2) MeasureTheory.volume 0 1 :=
      (hg.pow 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [G]
    have hpos : 0 < Real.exp (-(2 * 1 / ε)) := Real.exp_pos _
    simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    nlinarith
  rw [← Real.sqrt_sq (l2NormUnit_nonneg g)]
  exact Real.sqrt_le_sqrt hsq

/-- Right boundary-layer $L^2(0, 1)$ bound: for $\varepsilon > 0$,
$\|e^{-(1-x)/\varepsilon}\|_{L^2(0,1)} \le \sqrt{\varepsilon / 2}$. -/
theorem l2NormUnit_exp_neg_one_sub_div_le {ε : ℝ} (hε : 0 < ε) :
    l2NormUnit (fun x ↦ Real.exp (-(1 - x) / ε)) ≤ Real.sqrt (ε / 2) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-(1 - x) / ε)
  have hg : Continuous g := by fun_prop
  have hsq : l2NormUnit g ^ 2 ≤ ε / 2 := by
    rw [l2NormUnit_sq_eq_intervalIntegral hg.continuousOn]
    let G : ℝ → ℝ := fun x ↦ (ε / 2) * Real.exp (-(2 * (1 - x) / ε))
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (g x ^ 2) x := fun x _ ↦ by
      have inner : HasDerivAt (fun y : ℝ ↦ -(2 * (1 - y) / ε)) (2 / ε) x := by
        have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
          simpa using (hasDerivAt_id' x).const_sub 1
        convert ((hsub.const_mul 2).div_const ε).neg using 1
        ring
      convert inner.exp.const_mul (ε / 2) using 1
      dsimp [g]
      rw [← Real.exp_nat_mul]
      have hne : ε ≠ 0 := hε.ne'
      have harg : (2 : ℕ) * (-(1 - x) / ε) = -(2 * (1 - x) / ε) := by push_cast; ring
      rw [harg]
      field_simp [hne]
    have hint : IntervalIntegrable (fun x ↦ g x ^ 2) MeasureTheory.volume 0 1 :=
      (hg.pow 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [G]
    have hpos : 0 < Real.exp (-(2 * (1 - 0) / ε)) := Real.exp_pos _
    simp only [sub_self, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    nlinarith
  rw [← Real.sqrt_sq (l2NormUnit_nonneg g)]
  exact Real.sqrt_le_sqrt hsq

/-- Pointwise exponential tail bound $e^{-1/\varepsilon} \le \varepsilon$ for $\varepsilon > 0$. -/
theorem exp_neg_inv_le {ε : ℝ} (hε : 0 < ε) : Real.exp (-1 / ε) ≤ ε := by
  rw [neg_div, one_div, Real.exp_neg]
  have h1 : ε⁻¹ ≤ Real.exp ε⁻¹ := by linarith [Real.add_one_le_exp ε⁻¹]
  exact (inv_le_inv₀ (Real.exp_pos _) (inv_pos.mpr hε)).mpr h1 |>.trans_eq (inv_inv ε)

/-- Pointwise reaction-diffusion exponential tail bound
$e^{-1/\sqrt{\varepsilon}} \le 2\varepsilon$ for $\varepsilon > 0$. -/
theorem exp_neg_inv_sqrt_le_two_mul {ε : ℝ} (hε : 0 < ε) :
    Real.exp (-1 / Real.sqrt ε) ≤ 2 * ε := by
  let y : ℝ := (Real.sqrt ε)⁻¹
  have hy : 0 < y := inv_pos.mpr (Real.sqrt_pos.mpr hε)
  have hsum := Real.sum_le_exp_of_nonneg hy.le 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial,
    Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul, Nat.cast_one, div_one, pow_zero, pow_one,
    Nat.cast_ofNat] at hsum
  have hy2 : y ^ 2 / 2 ≤ Real.exp y := by linarith
  have hy_sq : y ^ 2 = ε⁻¹ := by
    dsimp [y]
    rw [inv_pow, Real.sq_sqrt hε.le]
  have hhalf : (2 * ε)⁻¹ ≤ Real.exp y := by
    calc
      (2 * ε)⁻¹ = ε⁻¹ / 2 := by ring
      _ = y ^ 2 / 2 := by rw [hy_sq]
      _ ≤ Real.exp y := hy2
  have harg : -1 / Real.sqrt ε = -y := by
    dsimp [y]
    ring
  rw [harg, Real.exp_neg]
  exact (inv_le_inv₀ (Real.exp_pos y) (by positivity)).mpr hhalf |>.trans_eq (inv_inv (2 * ε))

/-! ### 2. General 1D Elliptic Model and General $L$-Layer PINN -/

/-- General 1D second-order differential operator $F(x; u(x), u_x(x), \varepsilon u_{xx}(x))$. -/
noncomputable def ellipticGenOp (F : ℝ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  F x (u x) (deriv u x) (ε * iteratedDeriv 2 u x)

/-- Definitional unfolding of `ellipticGenOp`. -/
lemma ellipticGenOp_def (F : ℝ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    ellipticGenOp F ε u x = F x (u x) (deriv u x) (ε * iteratedDeriv 2 u x) := rfl

/-- Pointwise evaluation of `ellipticGenOp`. -/
@[simp, grind =]
lemma ellipticGenOp_apply (F : ℝ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    ellipticGenOp F ε u x = F x (u x) (deriv u x) (ε * iteratedDeriv 2 u x) := rfl

/-- Classical $C^2([0, 1])$ solution predicate for the general 1D Dirichlet boundary value problem
$F(x; u, u_x, \varepsilon u_{xx}) = f(x)$ on $(0, 1)$ with $u(0) = u(1) = 0$. -/
def IsEllipticDirichletSol (F : ℝ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (f u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, ellipticGenOp F ε u x = f x) ∧
    u 0 = 0 ∧ u 1 = 0

/-- Definitional unfolding of `IsEllipticDirichletSol`. -/
lemma isEllipticDirichletSol_def (F : ℝ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (f u : ℝ → ℝ) :
    IsEllipticDirichletSol F ε f u ↔
      ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, ellipticGenOp F ε u x = f x) ∧
        u 0 = 0 ∧ u 1 = 0 := Iff.rfl

/-- Logical characterization of `IsEllipticDirichletSol`. -/
@[simp, grind =]
lemma isEllipticDirichletSol_iff (F : ℝ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (f u : ℝ → ℝ) :
    IsEllipticDirichletSol F ε f u ↔
      ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, ellipticGenOp F ε u x = f x) ∧
        u 0 = 0 ∧ u 1 = 0 := Iff.rfl

/-- Scalar $1\mathrm{D} \to 1\mathrm{D}$ realization $\hat{u}(x;\theta)$ of an $L$-layer
feedforward network `Φ : NeuralNetwork.ANN` with `Φ.inDim = 1` and `Φ.outDim = 1`. -/
def annScalar1D (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) (x : ℝ) : ℝ :=
  Φ.realizeAt σ hin hout (fun _ ↦ x) 0

/-- Definitional unfolding of `annScalar1D`. -/
lemma annScalar1D_def (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) (x : ℝ) :
    annScalar1D Φ σ hin hout x = Φ.realizeAt σ hin hout (fun _ ↦ x) 0 := rfl

/-- Pointwise evaluation of `annScalar1D`. -/
@[simp, grind =]
lemma annScalar1D_apply (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) (x : ℝ) :
    annScalar1D Φ σ hin hout x = Φ.realizeAt σ hin hout (fun _ ↦ x) 0 := rfl

/-- If the activation $\sigma : \mathbb{R} \to \mathbb{R}$ is smooth ($C^\infty$), then the scalar
1D realization `annScalar1D Φ σ hin hout` of any $L$-layer network `Φ` is smooth ($C^\infty$). -/
theorem contDiff_annScalar1D (Φ : NeuralNetwork.ANN) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ⊤ σ)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) :
    ContDiff ℝ ⊤ (annScalar1D Φ σ hin hout) := by
  have h1 : ContDiff ℝ ⊤ (fun x : ℝ ↦ (fun _ : Fin 1 ↦ x)) :=
    contDiff_pi.mpr fun _ ↦ contDiff_id
  have h2 : ContDiff ℝ ⊤ (Φ.realizeAt σ hin hout) :=
    Φ.contDiff_realizeAt hσ hin hout
  have h3 : ContDiff ℝ ⊤ (fun v : Fin 1 → ℝ ↦ v 0) :=
    contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0
  exact h3.comp (h2.comp h1)

/-- Every `Real.sigmoid`-activated 1D scalar feedforward network realization is $C^\infty$. -/
theorem contDiff_annScalar1D_sigmoid (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) :
    ContDiff ℝ ⊤ (annScalar1D Φ Real.sigmoid hin hout) :=
  contDiff_annScalar1D Φ NeuralNetwork.contDiff_sigmoid' hin hout

/-- Interior collocation loss $\mathcal{L}_I(\theta, \mathcal{T}_I)$ for a candidate profile $u$
applied to the general 1D operator `ellipticGenOp F ε`. -/
noncomputable def generalPinnInteriorLoss {ι_I : Type*} [Fintype ι_I]
    (F : ℝ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ) (pts_I : ι_I → ℝ) (u : ℝ → ℝ) : ℝ :=
  NeuralNetwork.physicsLoss (ellipticGenOp F ε) f pts_I u

/-- Definitional unfolding of `generalPinnInteriorLoss`. -/
lemma generalPinnInteriorLoss_def {ι_I : Type*} [Fintype ι_I]
    (F : ℝ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ) (pts_I : ι_I → ℝ) (u : ℝ → ℝ) :
    generalPinnInteriorLoss F ε f pts_I u =
      NeuralNetwork.physicsLoss (ellipticGenOp F ε) f pts_I u := rfl

/-- Homogeneous Dirichlet boundary collocation loss $\mathcal{L}_B(\theta, \mathcal{T}_B)$ on a
finite boundary sample `pts_B`. -/
noncomputable def generalPinnBoundaryLoss {ι_B : Type*} [Fintype ι_B]
    (pts_B : ι_B → ℝ) (u : ℝ → ℝ) : ℝ :=
  NeuralNetwork.dirichletBoundaryLoss (fun _ ↦ (0 : ℝ)) pts_B u

/-- Definitional unfolding of `generalPinnBoundaryLoss`. -/
lemma generalPinnBoundaryLoss_def {ι_B : Type*} [Fintype ι_B]
    (pts_B : ι_B → ℝ) (u : ℝ → ℝ) :
    generalPinnBoundaryLoss pts_B u =
      NeuralNetwork.dirichletBoundaryLoss (fun _ ↦ (0 : ℝ)) pts_B u := rfl

/-- Total weighted PINN collocation loss
$\mathcal{L}(\theta, \mathcal{T}) = w_I \mathcal{L}_I + w_B \mathcal{L}_B$ for the general 1D
Dirichlet problem. -/
noncomputable def generalPinnLoss {ι_I ι_B : Type*} [Fintype ι_I] [Fintype ι_B]
    (w_I w_B : ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ)
    (pts_I : ι_I → ℝ) (pts_B : ι_B → ℝ) (u : ℝ → ℝ) : ℝ :=
  NeuralNetwork.pinnLoss w_I w_B (ellipticGenOp F ε) f id (fun _ ↦ (0 : ℝ)) pts_I pts_B u

/-- Definitional unfolding of `generalPinnLoss`. -/
lemma generalPinnLoss_def {ι_I ι_B : Type*} [Fintype ι_I] [Fintype ι_B]
    (w_I w_B : ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ)
    (pts_I : ι_I → ℝ) (pts_B : ι_B → ℝ) (u : ℝ → ℝ) :
    generalPinnLoss w_I w_B F ε f pts_I pts_B u =
      NeuralNetwork.pinnLoss w_I w_B (ellipticGenOp F ε) f id (fun _ ↦ (0 : ℝ)) pts_I pts_B u :=
  rfl

/-- Decomposition of `generalPinnLoss` into `w_I * generalPinnInteriorLoss` plus
`w_B * generalPinnBoundaryLoss`. -/
theorem generalPinnLoss_eq_weighted_sum {ι_I ι_B : Type*} [Fintype ι_I] [Fintype ι_B]
    (w_I w_B : ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ)
    (pts_I : ι_I → ℝ) (pts_B : ι_B → ℝ) (u : ℝ → ℝ) :
    generalPinnLoss w_I w_B F ε f pts_I pts_B u =
      w_I * generalPinnInteriorLoss F ε f pts_I u + w_B * generalPinnBoundaryLoss pts_B u := by
  rw [generalPinnLoss_def, NeuralNetwork.pinnLoss_def, generalPinnInteriorLoss_def,
    generalPinnBoundaryLoss_def, NeuralNetwork.dirichletBoundaryLoss_def]

/-- `generalPinnInteriorLoss` is always nonnegative. -/
theorem generalPinnInteriorLoss_nonneg {ι_I : Type*} [Fintype ι_I]
    (F : ℝ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ) (pts_I : ι_I → ℝ) (u : ℝ → ℝ) :
    0 ≤ generalPinnInteriorLoss F ε f pts_I u :=
  NeuralNetwork.physicsLoss_nonneg (ellipticGenOp F ε) f pts_I u

/-- `generalPinnBoundaryLoss` is always nonnegative. -/
theorem generalPinnBoundaryLoss_nonneg {ι_B : Type*} [Fintype ι_B]
    (pts_B : ι_B → ℝ) (u : ℝ → ℝ) :
    0 ≤ generalPinnBoundaryLoss pts_B u :=
  NeuralNetwork.dirichletBoundaryLoss_nonneg (fun _ ↦ (0 : ℝ)) pts_B u

/-- `generalPinnLoss` is nonnegative whenever the weights $w_I, w_B$ are nonnegative. -/
theorem generalPinnLoss_nonneg {ι_I ι_B : Type*} [Fintype ι_I] [Fintype ι_B]
    {w_I w_B : ℝ} (hwI : 0 ≤ w_I) (hwB : 0 ≤ w_B)
    (F : ℝ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ)
    (pts_I : ι_I → ℝ) (pts_B : ι_B → ℝ) (u : ℝ → ℝ) :
    0 ≤ generalPinnLoss w_I w_B F ε f pts_I pts_B u :=
  NeuralNetwork.pinnLoss_nonneg hwI hwB (ellipticGenOp F ε) f id (fun _ ↦ (0 : ℝ)) pts_I pts_B u

/-- Exact zero-loss characterization for `generalPinnLoss` on nonempty finite interior and
boundary collocation sets with strictly positive weights $w_I, w_B > 0$. -/
theorem generalPinnLoss_eq_zero_iff {ι_I ι_B : Type*} [Fintype ι_I] [Nonempty ι_I]
    [Fintype ι_B] [Nonempty ι_B] {w_I w_B : ℝ} (hwI : 0 < w_I) (hwB : 0 < w_B)
    (F : ℝ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ)
    (pts_I : ι_I → ℝ) (pts_B : ι_B → ℝ) (u : ℝ → ℝ) :
    generalPinnLoss w_I w_B F ε f pts_I pts_B u = 0 ↔
      (∀ i, ellipticGenOp F ε u (pts_I i) = f (pts_I i)) ∧ (∀ j, u (pts_B j) = 0) := by
  rw [generalPinnLoss_def, NeuralNetwork.pinnLoss_eq_zero_iff hwI hwB]
  rfl

/-! ### 3. Two-Layer Modified Sigmoid PINN and AD-Free Analytical Derivatives -/

/-- Trainable parameter bundle $\theta = (W^1, W^2, b^1) \in \mathbb{R}^{N_1} \times
\mathbb{R}^{N_1} \times \mathbb{R}^{N_1}$ of a bias-free-output two-layer 1D neural network with
$N_1$ hidden neurons. -/
@[ext]
structure TwoLayerParams (N₁ : ℕ) where
  /-- Input-to-hidden weights $W^1_j$ for $1 \le j \le N_1$. -/
  w₁ : Fin N₁ → ℝ
  /-- Hidden-to-output weights $W^2_j$ for $1 \le j \le N_1$. -/
  w₂ : Fin N₁ → ℝ
  /-- Hidden biases $b^1_j$ for $1 \le j \le N_1$. -/
  b₁ : Fin N₁ → ℝ

/-- Canonical embedding of `TwoLayerParams N₁` into `NeuralNetwork.ANN` as a single-hidden-layer
1D network with zero output bias. -/
def TwoLayerParams.toANN {N₁ : ℕ} (θ : TwoLayerParams N₁) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.singleHiddenLayer1D θ.w₁ θ.b₁ θ.w₂ 0

/-- Definitional unfolding of `TwoLayerParams.toANN`. -/
lemma TwoLayerParams.toANN_def {N₁ : ℕ} (θ : TwoLayerParams N₁) :
    θ.toANN = NeuralNetwork.ANN.singleHiddenLayer1D θ.w₁ θ.b₁ θ.w₂ 0 := rfl

/-- Input dimension of `θ.toANN` is `1`. -/
@[simp, grind =]
lemma TwoLayerParams.inDim_toANN {N₁ : ℕ} (θ : TwoLayerParams N₁) :
    θ.toANN.inDim = 1 := rfl

/-- Output dimension of `θ.toANN` is `1`. -/
@[simp, grind =]
lemma TwoLayerParams.outDim_toANN {N₁ : ℕ} (θ : TwoLayerParams N₁) :
    θ.toANN.outDim = 1 := rfl

/-- Input dimension of `θ.toANN` is nonzero (`1 ≠ 0`), enabling `0` indexing. -/
instance TwoLayerParams.instNeZeroInDimToANN {N₁ : ℕ} (θ : TwoLayerParams N₁) :
    NeZero θ.toANN.inDim := ⟨Nat.one_ne_zero⟩

/-- Output dimension of `θ.toANN` is nonzero (`1 ≠ 0`), enabling `0` indexing. -/
instance TwoLayerParams.instNeZeroOutDimToANN {N₁ : ℕ} (θ : TwoLayerParams N₁) :
    NeZero θ.toANN.outDim := ⟨Nat.one_ne_zero⟩

/-- Raw two-layer sigmoid network output
$\hat{u}(x;\theta) = \sum_{j=1}^{N_1} W^2_j \sigma(W^1_j x + b^1_j)$. -/
noncomputable def twoLayerRaw {N₁ : ℕ} (θ : TwoLayerParams N₁) (x : ℝ) : ℝ :=
  ∑ j : Fin N₁, θ.w₂ j * Real.sigmoid (θ.w₁ j * x + θ.b₁ j)

/-- Definitional unfolding of `twoLayerRaw`. -/
lemma twoLayerRaw_def {N₁ : ℕ} (θ : TwoLayerParams N₁) (x : ℝ) :
    twoLayerRaw θ x = ∑ j : Fin N₁, θ.w₂ j * Real.sigmoid (θ.w₁ j * x + θ.b₁ j) := rfl

/-- Pointwise evaluation of `twoLayerRaw`. -/
@[simp, grind =]
lemma twoLayerRaw_apply {N₁ : ℕ} (θ : TwoLayerParams N₁) (x : ℝ) :
    twoLayerRaw θ x = ∑ j : Fin N₁, θ.w₂ j * Real.sigmoid (θ.w₁ j * x + θ.b₁ j) := rfl

/-- Exact agreement between `twoLayerRaw θ` and the `Real.sigmoid` realization of `θ.toANN`. -/
theorem twoLayerRaw_eq_realize_toANN {N₁ : ℕ} (θ : TwoLayerParams N₁) (x : ℝ) :
    twoLayerRaw θ x = θ.toANN.realize Real.sigmoid (fun _ ↦ x) 0 := by
  change twoLayerRaw θ x =
    (NeuralNetwork.ANN.singleHiddenLayer1D θ.w₁ θ.b₁ θ.w₂ 0).realize
      Real.sigmoid (fun _ ↦ x) 0
  rw [NeuralNetwork.ANN.realize_singleHiddenLayer1D, add_zero, twoLayerRaw_def]

/-- For every parameter bundle `θ : TwoLayerParams N₁`, `twoLayerRaw θ` is $C^\infty$ on
$\mathbb{R}$. -/
theorem contDiff_twoLayerRaw {N₁ : ℕ} (θ : TwoLayerParams N₁) :
    ContDiff ℝ ⊤ (twoLayerRaw θ) := by
  have hfun : twoLayerRaw θ = annScalar1D θ.toANN Real.sigmoid
      θ.inDim_toANN θ.outDim_toANN := by
    ext x
    rw [twoLayerRaw_eq_realize_toANN, annScalar1D_apply]
    rfl
  rw [hfun]
  exact contDiff_annScalar1D_sigmoid _ _ _

/-- Logistic sigmoid division formula $\sigma(x) = 1 / (1 + e^{-x})$. -/
theorem sigmoid_eq_one_div (x : ℝ) : Real.sigmoid x = 1 / (1 + Real.exp (-x)) := by
  rw [Real.sigmoid_def, one_div]

/-- First derivative of the logistic sigmoid: $\sigma'(x) = \sigma(x)(1 - \sigma(x))$. -/
theorem deriv_sigmoid_eq (x : ℝ) :
    deriv Real.sigmoid x = Real.sigmoid x * (1 - Real.sigmoid x) :=
  Real.deriv_sigmoid_apply x

/-- Second derivative of the logistic sigmoid:
$\sigma''(x) = \sigma(x)(1 - \sigma(x))(1 - 2\sigma(x))$. -/
theorem iteratedDeriv_two_sigmoid_eq_poly (x : ℝ) :
    iteratedDeriv 2 Real.sigmoid x =
      Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x) :=
  Real.iteratedDeriv_two_sigmoid_eq x

private lemma hasDerivAt_affine_sigmoid (w b x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sigmoid (w * y + b))
      (w * (Real.sigmoid (w * x + b) * (1 - Real.sigmoid (w * x + b)))) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ w * y + b) w x := by
    simpa using ((hasDerivAt_id' x).const_mul w).add_const b
  simpa only [Function.comp_def, smul_eq_mul] using
    (Real.hasDerivAt_sigmoid (w * x + b)).scomp x hlin

private lemma hasDerivAt_twoLayerRaw {N₁ : ℕ} (θ : TwoLayerParams N₁) (x : ℝ) :
    HasDerivAt (twoLayerRaw θ)
      (∑ j : Fin N₁, θ.w₂ j * θ.w₁ j * Real.sigmoid (θ.w₁ j * x + θ.b₁ j) *
        (1 - Real.sigmoid (θ.w₁ j * x + θ.b₁ j))) x := by
  have hsum : HasDerivAt
      (fun y : ℝ ↦ ∑ j : Fin N₁, θ.w₂ j * Real.sigmoid (θ.w₁ j * y + θ.b₁ j))
      (∑ j : Fin N₁, θ.w₂ j * θ.w₁ j * Real.sigmoid (θ.w₁ j * x + θ.b₁ j) *
        (1 - Real.sigmoid (θ.w₁ j * x + θ.b₁ j))) x := by
    convert HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
      (hasDerivAt_affine_sigmoid (θ.w₁ j) (θ.b₁ j) x).const_mul (θ.w₂ j) using 1
    · ext y; simp
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  exact hsum

/-- Closed-form first derivative of the raw two-layer sigmoid network $\hat{u}(x;\theta)$:
$\frac{d}{dx}\hat{u}(x;\theta) = \sum_{j=1}^{N_1} W^2_j W^1_j \sigma(W^1_j x + b^1_j)
(1 - \sigma(W^1_j x + b^1_j))$. -/
theorem deriv_twoLayerRaw {N₁ : ℕ} (θ : TwoLayerParams N₁) (x : ℝ) :
    deriv (twoLayerRaw θ) x =
      ∑ j : Fin N₁, θ.w₂ j * θ.w₁ j * Real.sigmoid (θ.w₁ j * x + θ.b₁ j) *
        (1 - Real.sigmoid (θ.w₁ j * x + θ.b₁ j)) :=
  (hasDerivAt_twoLayerRaw θ x).deriv

private lemma hasDerivAt_deriv_twoLayerRaw {N₁ : ℕ} (θ : TwoLayerParams N₁) (x : ℝ) :
    HasDerivAt (deriv (twoLayerRaw θ))
      (∑ j : Fin N₁, θ.w₂ j * (θ.w₁ j) ^ 2 * Real.sigmoid (θ.w₁ j * x + θ.b₁ j) *
        (1 - Real.sigmoid (θ.w₁ j * x + θ.b₁ j)) *
        (1 - 2 * Real.sigmoid (θ.w₁ j * x + θ.b₁ j))) x := by
  rw [funext (deriv_twoLayerRaw θ)]
  have hterm : ∀ j : Fin N₁, HasDerivAt
      (fun y : ℝ ↦ θ.w₂ j * θ.w₁ j * Real.sigmoid (θ.w₁ j * y + θ.b₁ j) *
        (1 - Real.sigmoid (θ.w₁ j * y + θ.b₁ j)))
      (θ.w₂ j * (θ.w₁ j) ^ 2 * Real.sigmoid (θ.w₁ j * x + θ.b₁ j) *
        (1 - Real.sigmoid (θ.w₁ j * x + θ.b₁ j)) *
        (1 - 2 * Real.sigmoid (θ.w₁ j * x + θ.b₁ j))) x := fun j ↦ by
    have hs := hasDerivAt_affine_sigmoid (θ.w₁ j) (θ.b₁ j) x
    have h1 : HasDerivAt
        (fun y : ℝ ↦ θ.w₂ j * θ.w₁ j * Real.sigmoid (θ.w₁ j * y + θ.b₁ j))
        (θ.w₂ j * θ.w₁ j * (θ.w₁ j * (Real.sigmoid (θ.w₁ j * x + θ.b₁ j) *
          (1 - Real.sigmoid (θ.w₁ j * x + θ.b₁ j))))) x :=
      hs.const_mul (θ.w₂ j * θ.w₁ j)
    have h2 : HasDerivAt
        (fun y : ℝ ↦ 1 - Real.sigmoid (θ.w₁ j * y + θ.b₁ j))
        (-(θ.w₁ j * (Real.sigmoid (θ.w₁ j * x + θ.b₁ j) *
          (1 - Real.sigmoid (θ.w₁ j * x + θ.b₁ j))))) x :=
      hs.const_sub 1
    convert h1.mul h2 using 1
    ring
  convert HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hterm j using 1
  ext y; simp

/-- Closed-form second derivative of the raw two-layer sigmoid network $\hat{u}(x;\theta)$:
$\frac{d^2}{dx^2}\hat{u}(x;\theta) = \sum_{j=1}^{N_1} W^2_j (W^1_j)^2 \sigma(W^1_j x + b^1_j)
(1 - \sigma(W^1_j x + b^1_j))(1 - 2\sigma(W^1_j x + b^1_j))$. -/
theorem iteratedDeriv_two_twoLayerRaw {N₁ : ℕ} (θ : TwoLayerParams N₁) (x : ℝ) :
    iteratedDeriv 2 (twoLayerRaw θ) x =
      ∑ j : Fin N₁, θ.w₂ j * (θ.w₁ j) ^ 2 * Real.sigmoid (θ.w₁ j * x + θ.b₁ j) *
        (1 - Real.sigmoid (θ.w₁ j * x + θ.b₁ j)) *
        (1 - 2 * Real.sigmoid (θ.w₁ j * x + θ.b₁ j)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_twoLayerRaw θ x).deriv

/-- Boundary-enforcing modified two-layer PINN ansatz
$\overline{u}(x;\theta) = x(x - 1)\hat{u}(x;\theta)$. -/
noncomputable def modifiedPINN {N₁ : ℕ} (θ : TwoLayerParams N₁) (x : ℝ) : ℝ :=
  x * (x - 1) * twoLayerRaw θ x

/-- Definitional unfolding of `modifiedPINN`. -/
lemma modifiedPINN_def {N₁ : ℕ} (θ : TwoLayerParams N₁) (x : ℝ) :
    modifiedPINN θ x = x * (x - 1) * twoLayerRaw θ x := rfl

/-- Pointwise evaluation of `modifiedPINN`. -/
@[simp, grind =]
lemma modifiedPINN_apply {N₁ : ℕ} (θ : TwoLayerParams N₁) (x : ℝ) :
    modifiedPINN θ x = x * (x - 1) * twoLayerRaw θ x := rfl

/-- Every modified two-layer PINN `modifiedPINN θ` is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_modifiedPINN {N₁ : ℕ} (θ : TwoLayerParams N₁) :
    ContDiff ℝ ⊤ (modifiedPINN θ) := by
  have hpoly : ContDiff ℝ ⊤ (fun x : ℝ ↦ x * (x - 1)) :=
    contDiff_id.mul (contDiff_id.sub contDiff_const)
  exact hpoly.mul (contDiff_twoLayerRaw θ)

/-- Exact left Dirichlet boundary condition $\overline{u}(0;\theta) = 0$. -/
@[grind =]
theorem modifiedPINN_zero {N₁ : ℕ} (θ : TwoLayerParams N₁) : modifiedPINN θ 0 = 0 := by
  simp

/-- Exact right Dirichlet boundary condition $\overline{u}(1;\theta) = 0$. -/
@[grind =]
theorem modifiedPINN_one {N₁ : ℕ} (θ : TwoLayerParams N₁) : modifiedPINN θ 1 = 0 := by
  simp

private lemma hasDerivAt_poly_factor (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y * (y - 1)) (2 * x - 1) x := by
  have hmul : HasDerivAt (fun y : ℝ ↦ y * (y - 1)) (1 * (x - 1) + x * 1) x :=
    (hasDerivAt_id' x).mul ((hasDerivAt_id' x).sub_const 1)
  convert hmul using 1
  ring

private lemma hasDerivAt_modifiedPINN {N₁ : ℕ} (θ : TwoLayerParams N₁) (x : ℝ) :
    HasDerivAt (modifiedPINN θ)
      ((2 * x - 1) * twoLayerRaw θ x + x * (x - 1) * deriv (twoLayerRaw θ) x) x := by
  have hu : DifferentiableAt ℝ (twoLayerRaw θ) x :=
    ((contDiff_twoLayerRaw θ).of_le le_top).differentiable_one x
  exact (hasDerivAt_poly_factor x).mul hu.hasDerivAt

/-- Explicit AD-free first derivative of `modifiedPINN`:
$\overline{u}_x(x;\theta) = (2x - 1)\hat{u}(x;\theta) + x(x - 1)\hat{u}_x(x;\theta)$. -/
theorem deriv_modifiedPINN {N₁ : ℕ} (θ : TwoLayerParams N₁) (x : ℝ) :
    deriv (modifiedPINN θ) x =
      (2 * x - 1) * twoLayerRaw θ x + x * (x - 1) * deriv (twoLayerRaw θ) x :=
  (hasDerivAt_modifiedPINN θ x).deriv

/-- Explicit AD-free second derivative of `modifiedPINN`:
$\overline{u}_{xx}(x;\theta) = 2\hat{u}(x;\theta) + 2(2x - 1)\hat{u}_x(x;\theta) +
x(x - 1)\hat{u}_{xx}(x;\theta)$. -/
theorem iteratedDeriv_two_modifiedPINN {N₁ : ℕ} (θ : TwoLayerParams N₁) (x : ℝ) :
    iteratedDeriv 2 (modifiedPINN θ) x =
      2 * twoLayerRaw θ x + 2 * (2 * x - 1) * deriv (twoLayerRaw θ) x +
        x * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (deriv_modifiedPINN θ)]
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * y - 1) 2 x := by
    simpa using ((hasDerivAt_id' x).const_mul 2).sub_const 1
  have hu : HasDerivAt (twoLayerRaw θ) (deriv (twoLayerRaw θ) x) x :=
    (((contDiff_twoLayerRaw θ).of_le le_top).differentiable_one x).hasDerivAt
  have hdu : HasDerivAt (deriv (twoLayerRaw θ)) (iteratedDeriv 2 (twoLayerRaw θ) x) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((contDiff_twoLayerRaw θ).of_le (by norm_num : (2 : ℕ∞ω) ≤ ⊤)
      |>.differentiable_deriv_two x).hasDerivAt
  have hpart1 : HasDerivAt (fun y : ℝ ↦ (2 * y - 1) * twoLayerRaw θ y)
      (2 * twoLayerRaw θ x + (2 * x - 1) * deriv (twoLayerRaw θ) x) x := hlin.mul hu
  have hpart2 : HasDerivAt (fun y : ℝ ↦ y * (y - 1) * deriv (twoLayerRaw θ) y)
      ((2 * x - 1) * deriv (twoLayerRaw θ) x +
        x * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x) x :=
    (hasDerivAt_poly_factor x).mul hdu
  convert (hpart1.add hpart2).deriv using 1
  ring

/-- Interior physics collocation loss $\mathcal{L}(\theta, \mathcal{T})$ of the modified two-layer
PINN `modifiedPINN θ` on a finite interior point set `pts`. -/
noncomputable def modifiedPinnLoss {ι : Type*} [Fintype ι] {N₁ : ℕ}
    (F : ℝ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (θ : TwoLayerParams N₁) : ℝ :=
  NeuralNetwork.physicsLoss (ellipticGenOp F ε) f pts (modifiedPINN θ)

/-- Definitional unfolding of `modifiedPinnLoss`. -/
lemma modifiedPinnLoss_def {ι : Type*} [Fintype ι] {N₁ : ℕ}
    (F : ℝ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (θ : TwoLayerParams N₁) :
    modifiedPinnLoss F ε f pts θ =
      NeuralNetwork.physicsLoss (ellipticGenOp F ε) f pts (modifiedPINN θ) := rfl

/-- `modifiedPinnLoss` is always nonnegative. -/
theorem modifiedPinnLoss_nonneg {ι : Type*} [Fintype ι] {N₁ : ℕ}
    (F : ℝ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (θ : TwoLayerParams N₁) :
    0 ≤ modifiedPinnLoss F ε f pts θ :=
  NeuralNetwork.physicsLoss_nonneg (ellipticGenOp F ε) f pts (modifiedPINN θ)

/-- On a nonempty finite collocation set, `modifiedPinnLoss` vanishes if and only if the residual
of `modifiedPINN θ` vanishes at every collocation point. -/
theorem modifiedPinnLoss_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι] {N₁ : ℕ}
    (F : ℝ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (θ : TwoLayerParams N₁) :
    modifiedPinnLoss F ε f pts θ = 0 ↔
      ∀ i, ellipticGenOp F ε (modifiedPINN θ) (pts i) = f (pts i) :=
  NeuralNetwork.physicsLoss_eq_zero_iff (ellipticGenOp F ε) f pts (modifiedPINN θ)

/-- Because `modifiedPINN θ` embeds the boundary factor $x(x - 1)$, its homogeneous Dirichlet
boundary loss vanishes identically on any boundary sample `pts_b` taking values in $\{0, 1\}$. -/
theorem dirichletBoundaryLoss_modifiedPINN_eq_zero {ι_b : Type*} [Fintype ι_b] {N₁ : ℕ}
    {pts_b : ι_b → ℝ} (hb : ∀ j, pts_b j = 0 ∨ pts_b j = 1) (θ : TwoLayerParams N₁) :
    NeuralNetwork.dirichletBoundaryLoss (fun _ ↦ (0 : ℝ)) pts_b (modifiedPINN θ) = 0 := by
  rw [NeuralNetwork.dirichletBoundaryLoss_def]
  refine NeuralNetwork.boundaryLoss_eq_zero_of_exact id (fun _ ↦ (0 : ℝ)) pts_b fun j ↦ ?_
  rcases hb j with h0 | h1
  · simp [h0]
  · simp [h1]

/-- **Cybenko Universal Approximation for `twoLayerRaw` on $[0, 1]$**: every continuous function
$g : \mathbb{R} \to \mathbb{R}$ on $[0, 1]$ can be uniformly approximated within any $\delta > 0$
by a bias-free-output two-layer sigmoid network `twoLayerRaw θ`. -/
theorem exists_twoLayerRaw_approx_Icc {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N₁ : ℕ) (θ : TwoLayerParams N₁),
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |twoLayerRaw θ x - g x| < δ := by
  obtain ⟨N, w₁, b₁, w₂, b₂, happrox⟩ :=
    NeuralNetwork.exists_singleHiddenLayer1D_sigmoid_approx_Icc hg hδ
  let θ : TwoLayerParams (N + 1) :=
    { w₁ := Fin.snoc w₁ 0
      w₂ := Fin.snoc w₂ (2 * b₂)
      b₁ := Fin.snoc b₁ 0 }
  refine ⟨N + 1, θ, fun x hx ↦ ?_⟩
  have heq : twoLayerRaw θ x =
      (NeuralNetwork.ANN.singleHiddenLayer1D w₁ b₁ w₂ b₂).realize
        Real.sigmoid (fun _ ↦ x) 0 := by
    rw [twoLayerRaw_def, Fin.sum_univ_castSucc, NeuralNetwork.ANN.realize_singleHiddenLayer1D]
    simp only [θ, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero, Real.sigmoid_zero]
    ring
  rw [heq]
  exact happrox x hx

/-- **Universal Approximation for `modifiedPINN` on Factored Dirichlet Profiles**: for every
profile $u(x) = x(x - 1)g(x)$ with $g$ continuous on $[0, 1]$ and every $\delta > 0$, there exist
$N_1$ and $\theta : \mathrm{TwoLayerParams}\;N_1$ with $|\overline{u}(x;\theta) - u(x)| < \delta$
uniformly on $[0, 1]$. -/
theorem exists_modifiedPINN_approx_of_factor {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N₁ : ℕ) (θ : TwoLayerParams N₁),
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |modifiedPINN θ x - x * (x - 1) * g x| < δ := by
  obtain ⟨N₁, θ, hθ⟩ := exists_twoLayerRaw_approx_Icc hg hδ
  refine ⟨N₁, θ, fun x hx ↦ ?_⟩
  have hfac : |x * (x - 1)| ≤ 1 := by
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx.1 (sub_nonpos.mpr hx.2))]
    nlinarith [hx.1, hx.2]
  calc
    |modifiedPINN θ x - x * (x - 1) * g x|
        = |x * (x - 1)| * |twoLayerRaw θ x - g x| := by
          rw [modifiedPINN_def, ← mul_sub, abs_mul]
    _ ≤ 1 * |twoLayerRaw θ x - g x| :=
          mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
    _ < δ := by rw [one_mul]; exact hθ x hx

/-! ### 4. Subsection 1.1: Regular Linear Elliptic and Hyperbolic Equations -/

/-- Constant-coefficient 1D second-order linear differential operator
$L_{a,b,c} u(x) = -a u_{xx}(x) - b u_x(x) + c u(x)$. -/
noncomputable def linearBVPOp (a b c : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -a * iteratedDeriv 2 u x - b * deriv u x + c * u x

/-- Definitional unfolding of `linearBVPOp`. -/
lemma linearBVPOp_def (a b c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    linearBVPOp a b c u x = -a * iteratedDeriv 2 u x - b * deriv u x + c * u x := rfl

/-- Pointwise evaluation of `linearBVPOp`. -/
@[simp, grind =]
lemma linearBVPOp_apply (a b c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    linearBVPOp a b c u x = -a * iteratedDeriv 2 u x - b * deriv u x + c * u x := rfl

/-- Classical $C^2([0, 1])$ solution predicate for the linear two-point Dirichlet boundary value
problem $-a u_{xx} - b u_x + c u = f(x)$ on $(0, 1)$ with $u(0) = u(1) = 0$. -/
def IsLinearBVPSol (a b c : ℝ) (f u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, linearBVPOp a b c u x = f x) ∧
    u 0 = 0 ∧ u 1 = 0

/-- Definitional unfolding of `IsLinearBVPSol`. -/
lemma isLinearBVPSol_def (a b c : ℝ) (f u : ℝ → ℝ) :
    IsLinearBVPSol a b c f u ↔
      ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, linearBVPOp a b c u x = f x) ∧
        u 0 = 0 ∧ u 1 = 0 := Iff.rfl

/-- Logical characterization of `IsLinearBVPSol`. -/
@[simp, grind =]
lemma isLinearBVPSol_iff (a b c : ℝ) (f u : ℝ → ℝ) :
    IsLinearBVPSol a b c f u ↔
      ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, linearBVPOp a b c u x = f x) ∧
        u 0 = 0 ∧ u 1 = 0 := Iff.rfl

/-! #### Case 1: First-Order Hyperbolic Problem $(a, b, c) = (0, -1, 0)$ -/

private lemma exists_continuous_ext_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = f x := by
  let proj : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  have hproj_cont : Continuous proj := continuous_const.max (continuous_const.min continuous_id)
  have hproj_mem : ∀ x, proj x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hproj_id : ∀ x ∈ Set.Icc (0 : ℝ) 1, proj x = x := fun x hx ↦ by
    dsimp [proj]
    rw [min_eq_right hx.2, max_eq_right hx.1]
  refine ⟨fun x ↦ f (proj x), hf.comp_continuous hproj_cont hproj_mem, fun x hx ↦ ?_⟩
  exact congrArg f (hproj_id x hx)

/-- **Sharp Compatibility Characterization for the Two-Point Hyperbolic Problem**: for $f$
continuous on $[0, 1]$, the first-order equation $-0 \cdot u_{xx} - (-1) u_x + 0 \cdot u = f(x)$
on $(0, 1)$ with two-point Dirichlet conditions $u(0) = u(1) = 0$ admits a $C^1([0, 1])$ solution
if and only if $\int_0^1 f(x)\,dx = 0$. -/
theorem exists_hyperbolic_twoPoint_sol_iff {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    (∃ u : ℝ → ℝ, ContDiffOn ℝ 1 u (Set.Icc 0 1) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, -0 * iteratedDeriv 2 u x - (-1) * deriv u x + 0 * u x = f x) ∧
      u 0 = 0 ∧ u 1 = 0) ↔
      ∫ x in (0 : ℝ)..1, f x = 0 := by
  constructor
  · rintro ⟨u, huC1, hode, hu0, hu1⟩
    have hderiv_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u (f x) x := fun x hx ↦ by
      have hdiff : DifferentiableAt ℝ u x :=
        (huC1.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hx.1 hx.2)
      have heq : deriv u x = f x := by linarith [hode x hx]
      exact heq ▸ hdiff.hasDerivAt
    have hint : IntervalIntegrable f MeasureTheory.volume 0 1 :=
      hf.intervalIntegrable_of_Icc zero_le_one
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one huC1.continuousOn
      hderiv_Ioo hint, hu1, hu0, sub_self]
  · intro hint0
    obtain ⟨g, hg_cont, hg_eq⟩ := exists_continuous_ext_Icc hf
    let u : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g t
    have hu_deriv : ∀ x, HasDerivAt u (g x) x := fun x ↦
      (hg_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
    have hu_diff : Differentiable ℝ u := fun x ↦ (hu_deriv x).differentiableAt
    have hderiv_eq : deriv u = g := funext fun x ↦ (hu_deriv x).deriv
    have hu_C1 : ContDiff ℝ 1 u :=
      contDiff_one_iff_deriv.mpr ⟨hu_diff, hderiv_eq ▸ hg_cont⟩
    refine ⟨u, hu_C1.contDiffOn, fun x hx ↦ ?_, ?_, ?_⟩
    · have hgx : g x = f x := hg_eq x (Set.Ioo_subset_Icc_self hx)
      rw [hderiv_eq, hgx]
      ring
    · simp [u]
    · dsimp [u]
      have hcongr : ∫ t in (0 : ℝ)..1, g t = ∫ t in (0 : ℝ)..1, f t :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le zero_le_one] at ht
          exact hg_eq t ht
      rw [hcongr, hint0]

/-- **Nonexistence for the Two-Point Hyperbolic Benchmark with $f \equiv 1$**: no classical
solution $u$ satisfies `IsLinearBVPSol 0 (-1) 0 (fun _ ↦ 1) u`. -/
theorem not_exists_linearBVPSol_hyperbolic_const_one :
    ¬ ∃ u : ℝ → ℝ, IsLinearBVPSol 0 (-1) 0 (fun _ ↦ 1) u := by
  rintro ⟨u, huC2, hode, hu0, hu1⟩
  have hex : ∃ v : ℝ → ℝ, ContDiffOn ℝ 1 v (Set.Icc 0 1) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, -0 * iteratedDeriv 2 v x - (-1) * deriv v x + 0 * v x = 1) ∧
      v 0 = 0 ∧ v 1 = 0 :=
    ⟨u, huC2.of_le (by norm_num), hode, hu0, hu1⟩
  have hint := (exists_hyperbolic_twoPoint_sol_iff continuousOn_const).mp hex
  simp at hint

/-- **Universal $L^2(0, 1)$ Residual Lower Bound for `modifiedPINN` on the Hyperbolic Problem**:
for every hidden width $N_1$ and parameter bundle $\theta : \mathrm{TwoLayerParams}\;N_1$,
$\|L_{0,-1,0}(\overline{u}(\cdot;\theta)) - 1\|_{L^2(0,1)} \ge 1$. -/
theorem one_le_l2NormUnit_hyperbolic_modifiedPINN_const_one {N₁ : ℕ} (θ : TwoLayerParams N₁) :
    1 ≤ l2NormUnit (fun x ↦ linearBVPOp 0 (-1) 0 (modifiedPINN θ) x - 1) := by
  let r : ℝ → ℝ := fun x ↦ deriv (modifiedPINN θ) x - 1
  have hr_eq : (fun x ↦ linearBVPOp 0 (-1) 0 (modifiedPINN θ) x - 1) = r := by
    ext x; dsimp [r, linearBVPOp]; ring
  rw [hr_eq]
  have hcont_d : Continuous (deriv (modifiedPINN θ)) :=
    (contDiff_modifiedPINN θ).continuous_deriv le_top
  have hr_cont : Continuous r := hcont_d.sub continuous_const
  have hint_d : ∫ x in (0 : ℝ)..1, deriv (modifiedPINN θ) x = 0 := by
    have hdiff : ∀ x ∈ Set.uIcc (0 : ℝ) 1, DifferentiableAt ℝ (modifiedPINN θ) x := fun x _ ↦
      ((contDiff_modifiedPINN θ).of_le le_top).differentiable_one x
    rw [intervalIntegral.integral_deriv_eq_sub hdiff (hcont_d.intervalIntegrable 0 1),
      modifiedPINN_one, modifiedPINN_zero, sub_self]
  have hsq_int : (∫ x in (0 : ℝ)..1, (deriv (modifiedPINN θ) x) ^ 2) + 1 =
      ∫ x in (0 : ℝ)..1, r x ^ 2 := by
    have h1 : IntervalIntegrable (fun x ↦ (deriv (modifiedPINN θ) x) ^ 2)
        MeasureTheory.volume 0 1 := (hcont_d.pow 2).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun x ↦ 2 * deriv (modifiedPINN θ) x)
        MeasureTheory.volume 0 1 := (continuous_const.mul hcont_d).intervalIntegrable 0 1
    have h3 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) MeasureTheory.volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    have hexpand : (fun x ↦ r x ^ 2) =
        fun x ↦ ((deriv (modifiedPINN θ) x) ^ 2 - 2 * deriv (modifiedPINN θ) x) + 1 := by
      ext x; dsimp [r]; ring
    rw [hexpand, intervalIntegral.integral_add (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul, hint_d]
    simp
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..1, (deriv (modifiedPINN θ) x) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _
  have hsq_ge : 1 ≤ l2NormUnit r ^ 2 := by
    rw [l2NormUnit_sq_eq_intervalIntegral hr_cont.continuousOn, ← hsq_int]
    linarith
  nlinarith [l2NormUnit_nonneg r]

/-- **Unique Solvability of the Single-Boundary Hyperbolic Inflow Problem**: for $f$ continuous on
$[0, 1]$, the initial/inflow problem $u'(x) = f(x)$ on $(0, 1)$ with $u(0) = 0$ has a unique
$C^1([0, 1])$ solution on $[0, 1]$ (up to equality on $[0, 1]$), given by
$u(x) = \int_0^x f(t)\,dt$. -/
theorem existsUnique_hyperbolic_inflow_sol {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    (ContDiffOn ℝ 1 (fun x ↦ ∫ t in (0 : ℝ)..x, f t) (Set.Icc 0 1) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (fun y ↦ ∫ t in (0 : ℝ)..y, f t) x = f x) ∧
      (∫ t in (0 : ℝ)..(0 : ℝ), f t) = 0) ∧
    ∀ u : ℝ → ℝ, ContDiffOn ℝ 1 u (Set.Icc 0 1) →
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv u x = f x) → u 0 = 0 →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, u x = ∫ t in (0 : ℝ)..x, f t := by
  obtain ⟨g, hg_cont, hg_eq⟩ := exists_continuous_ext_Icc hf
  let U : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g t
  let u₀ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, f t
  have hU_deriv : ∀ x, HasDerivAt U (g x) x := fun x ↦
    (hg_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hU_C1 : ContDiff ℝ 1 U :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hU_deriv x).differentiableAt,
      (funext fun x ↦ (hU_deriv x).deriv) ▸ hg_cont⟩
  have hu₀_eq_Icc : ∀ x ∈ Set.Icc (0 : ℝ) 1, u₀ x = U x := fun x hx ↦ by
    dsimp [u₀, U]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx.1] at ht
    exact (hg_eq t ⟨ht.1, ht.2.trans hx.2⟩).symm
  refine ⟨⟨hU_C1.contDiffOn.congr hu₀_eq_Icc, fun x hx ↦ ?_, by simp⟩,
    fun u huC1 hode hu0 x hx ↦ ?_⟩
  · have hev : u₀ =ᶠ[nhds x] U := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact hu₀_eq_Icc y (Set.Ioo_subset_Icc_self hy)
    rw [hev.deriv_eq, (hU_deriv x).deriv, hg_eq x (Set.Ioo_subset_Icc_self hx)]
  · rcases hx.1.eq_or_lt with rfl | hx_pos
    · simp [hu0]
    · have hderiv_sub : ∀ y ∈ Set.Ioo 0 x, HasDerivAt u (f y) y := fun y hy ↦ by
        have hy01 : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_le hx.2⟩
        have hdiff : DifferentiableAt ℝ u y :=
          (huC1.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hy01.1 hy01.2)
        exact hode y hy01 ▸ hdiff.hasDerivAt
      have hcont_sub : ContinuousOn u (Set.Icc 0 x) :=
        huC1.continuousOn.mono (Set.Icc_subset_Icc_right hx.2)
      have hint_sub : IntervalIntegrable f MeasureTheory.volume 0 x :=
        (hf.mono (Set.Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hcont_sub
        hderiv_sub hint_sub
      linarith

/-- Explicit inflow solution for $(a, b, c) = (0, -1, 0)$ and $f \equiv 1$: the identity profile
$u(x) = x$ satisfies $u(0) = 0$ and $\mathrm{linearBVPOp}\;0\;(-1)\;0\;\mathrm{id}\;x = 1$. -/
theorem linearBVPOp_hyperbolic_id (x : ℝ) :
    linearBVPOp 0 (-1) 0 id x = 1 := by
  simp

/-! #### Case 2: Regular Convection-Diffusion $(a, b, c) = (1, 1, 0)$ with $f \equiv 1$ -/

/-- Exact classical solution $u(x) = \frac{1 - e^{-x}}{1 - e^{-1}} - x$ of the regular
convection-diffusion Dirichlet problem $-u_{xx} - u_x = 1$ on $(0, 1)$ with $u(0) = u(1) = 0$. -/
noncomputable def regConvDiffConstOneSol (x : ℝ) : ℝ :=
  (1 - Real.exp (-x)) / (1 - Real.exp (-1)) - x

/-- Definitional unfolding of `regConvDiffConstOneSol`. -/
lemma regConvDiffConstOneSol_def (x : ℝ) :
    regConvDiffConstOneSol x = (1 - Real.exp (-x)) / (1 - Real.exp (-1)) - x := rfl

private lemma one_sub_exp_neg_one_ne_zero : 1 - Real.exp (-1) ≠ 0 := by
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

private lemma hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
  have hneg : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := hasDerivAt_neg' x
  convert hneg.exp using 1
  ring

private lemma hasDerivAt_exp_neg_one_sub (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-(1 - y))) (Real.exp (-(1 - x))) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ -(1 - y)) 1 x := by
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub 1
    convert hsub.neg using 1
    ring
  convert hlin.exp using 1
  ring

private lemma hasDerivAt_regConvDiffConstOneSol (x : ℝ) :
    HasDerivAt regConvDiffConstOneSol
      (Real.exp (-x) / (1 - Real.exp (-1)) - 1) x := by
  have hnum : HasDerivAt (fun y : ℝ ↦ (1 - Real.exp (-y)) / (1 - Real.exp (-1)))
      (Real.exp (-x) / (1 - Real.exp (-1))) x := by
    convert ((hasDerivAt_exp_neg x).const_sub 1).div_const (1 - Real.exp (-1)) using 1
    ring
  exact hnum.sub (hasDerivAt_id' x)

private lemma hasDerivAt_deriv_regConvDiffConstOneSol (x : ℝ) :
    HasDerivAt (deriv regConvDiffConstOneSol)
      (-Real.exp (-x) / (1 - Real.exp (-1))) x := by
  have hfun : deriv regConvDiffConstOneSol =
      fun y ↦ Real.exp (-y) / (1 - Real.exp (-1)) - 1 :=
    funext fun y ↦ (hasDerivAt_regConvDiffConstOneSol y).deriv
  rw [hfun]
  simpa using ((hasDerivAt_exp_neg x).div_const (1 - Real.exp (-1))).sub_const 1

/-- Non-vacuous classical solution verification for regular convection-diffusion:
`regConvDiffConstOneSol` solves $-u_{xx} - u_x = 1$ on $(0, 1)$ with $u(0) = u(1) = 0$. -/
theorem isLinearBVPSol_regConvDiffConstOneSol :
    IsLinearBVPSol 1 1 0 (fun _ ↦ 1) regConvDiffConstOneSol := by
  have hsmooth : ContDiff ℝ ⊤ regConvDiffConstOneSol := by
    rw [funext regConvDiffConstOneSol_def]
    fun_prop
  refine ⟨(hsmooth.of_le le_top).contDiffOn, fun x _ ↦ ?_, ?_, ?_⟩
  · rw [linearBVPOp_apply, (hasDerivAt_regConvDiffConstOneSol x).deriv,
      iteratedDeriv_succ, iteratedDeriv_one,
      (hasDerivAt_deriv_regConvDiffConstOneSol x).deriv]
    ring
  · simp [regConvDiffConstOneSol_def]
  · rw [regConvDiffConstOneSol_def, div_self one_sub_exp_neg_one_ne_zero, sub_self]

/-- Non-vacuity witness for `IsEllipticDirichletSol`: `regConvDiffConstOneSol` is a classical
Dirichlet solution of the general second-order operator
$F(x; u, u_x, \varepsilon u_{xx}) = -\varepsilon u_{xx} - u_x$ at $\varepsilon = 1$ with
$f \equiv 1$. -/
theorem isEllipticDirichletSol_regConvDiffConstOneSol :
    IsEllipticDirichletSol (fun _ _ u' u'' ↦ -u'' - u') 1 (fun _ ↦ 1)
      regConvDiffConstOneSol := by
  obtain ⟨hC2, hode, hu0, hu1⟩ := isLinearBVPSol_regConvDiffConstOneSol
  refine ⟨hC2, fun x hx ↦ ?_, hu0, hu1⟩
  have h := hode x hx
  rw [linearBVPOp_apply] at h
  rw [ellipticGenOp_apply]
  linarith

/-! #### Case 3: Regular Reaction-Diffusion $(a, b, c) = (1, 0, 1)$ with $f \equiv 1$ -/

/-- Exact classical solution $u(x) = 1 - \frac{e^{-x} + e^{-(1 - x)}}{1 + e^{-1}}$ of the regular
reaction-diffusion Dirichlet problem $-u_{xx} + u = 1$ on $(0, 1)$ with $u(0) = u(1) = 0$. -/
noncomputable def regReacDiffConstOneSol (x : ℝ) : ℝ :=
  1 - (Real.exp (-x) + Real.exp (-(1 - x))) / (1 + Real.exp (-1))

/-- Definitional unfolding of `regReacDiffConstOneSol`. -/
lemma regReacDiffConstOneSol_def (x : ℝ) :
    regReacDiffConstOneSol x =
      1 - (Real.exp (-x) + Real.exp (-(1 - x))) / (1 + Real.exp (-1)) := rfl

private lemma one_add_exp_neg_one_ne_zero : 1 + Real.exp (-1) ≠ 0 := by
  positivity

private lemma hasDerivAt_regReacDiffConstOneSol (x : ℝ) :
    HasDerivAt regReacDiffConstOneSol
      ((Real.exp (-x) - Real.exp (-(1 - x))) / (1 + Real.exp (-1))) x := by
  rw [funext regReacDiffConstOneSol_def]
  have hsum : HasDerivAt (fun y : ℝ ↦ Real.exp (-y) + Real.exp (-(1 - y)))
      (-Real.exp (-x) + Real.exp (-(1 - x))) x :=
    (hasDerivAt_exp_neg x).add (hasDerivAt_exp_neg_one_sub x)
  have hquot : HasDerivAt
      (fun y : ℝ ↦ 1 - (Real.exp (-y) + Real.exp (-(1 - y))) / (1 + Real.exp (-1)))
      (-((-Real.exp (-x) + Real.exp (-(1 - x))) / (1 + Real.exp (-1)))) x :=
    (hsum.div_const (1 + Real.exp (-1))).const_sub 1
  convert hquot using 1
  ring

private lemma hasDerivAt_deriv_regReacDiffConstOneSol (x : ℝ) :
    HasDerivAt (deriv regReacDiffConstOneSol)
      (-(Real.exp (-x) + Real.exp (-(1 - x))) / (1 + Real.exp (-1))) x := by
  have hfun : deriv regReacDiffConstOneSol =
      fun y ↦ (Real.exp (-y) - Real.exp (-(1 - y))) / (1 + Real.exp (-1)) :=
    funext fun y ↦ (hasDerivAt_regReacDiffConstOneSol y).deriv
  rw [hfun]
  have hdiff : HasDerivAt (fun y : ℝ ↦ Real.exp (-y) - Real.exp (-(1 - y)))
      (-Real.exp (-x) - Real.exp (-(1 - x))) x :=
    (hasDerivAt_exp_neg x).sub (hasDerivAt_exp_neg_one_sub x)
  have hquot : HasDerivAt
      (fun y : ℝ ↦ (Real.exp (-y) - Real.exp (-(1 - y))) / (1 + Real.exp (-1)))
      ((-Real.exp (-x) - Real.exp (-(1 - x))) / (1 + Real.exp (-1))) x :=
    hdiff.div_const (1 + Real.exp (-1))
  convert hquot using 1
  ring

/-- Non-vacuous classical solution verification for regular reaction-diffusion:
`regReacDiffConstOneSol` solves $-u_{xx} + u = 1$ on $(0, 1)$ with $u(0) = u(1) = 0$. -/
theorem isLinearBVPSol_regReacDiffConstOneSol :
    IsLinearBVPSol 1 0 1 (fun _ ↦ 1) regReacDiffConstOneSol := by
  have hsmooth : ContDiff ℝ ⊤ regReacDiffConstOneSol := by
    rw [funext regReacDiffConstOneSol_def]
    fun_prop
  refine ⟨(hsmooth.of_le le_top).contDiffOn, fun x _ ↦ ?_, ?_, ?_⟩
  · rw [linearBVPOp_apply, iteratedDeriv_succ, iteratedDeriv_one,
      (hasDerivAt_deriv_regReacDiffConstOneSol x).deriv, regReacDiffConstOneSol_def]
    ring
  · rw [regReacDiffConstOneSol_def]
    simp only [neg_zero, Real.exp_zero, sub_zero, div_self one_add_exp_neg_one_ne_zero, sub_self]
  · rw [regReacDiffConstOneSol_def]
    simp only [sub_self, neg_zero, Real.exp_zero]
    rw [add_comm (Real.exp (-1)) 1, div_self one_add_exp_neg_one_ne_zero, sub_self]

end Papers.arxiv_2208_09145
