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

public import Papers.arxiv_2208_09145.StationaryBurgers

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Stationary 1D Viscous Burgers' Equation: Boundary-Layer $L^2(0, 1)$ Convergence

This module establishes the boundary-layer $L^\infty$ and $L^2(0, 1)$ convergence theory in
Subsection 3.2 of Gie, Hong, and Jung, *Semi-analytic PINN methods for singularly perturbed
boundary value problems* (`arXiv:2208.09145`), in Lean with standard axioms.

It proves:

1. **Volterra integrating-factor contraction and nonlinear remainder bounds**:
   constructing the nonlinear remainder $w^\varepsilon = u^\varepsilon - (u^0 + \varphi)$ via
   an integrating-factor Volterra fixed point on $C([0, 1])$ for small $\varepsilon$, coupled with
   global uniqueness and large-viscosity $L^1$ bounds across all $\varepsilon > 0$.
2. **Sharp $O(\varepsilon)$ corrector accuracy and $O(\varepsilon^{1/2})$ vanishing-viscosity
limit**:
   $\|u^\varepsilon - (u^0 + \varphi)\|_{L^2(0,1)} \le \kappa\varepsilon$ and
   $\|u^\varepsilon - u^0\|_{L^2(0,1)} \le \kappa\varepsilon^{1/2}$, small-viscosity strict
   negativity $u^\varepsilon < 0$ on $[0, 1]$, and concrete instantiation on the benchmark
   $f \equiv -1$.

## Main declarations

- `Papers.arxiv_2208_09145.mul_inv_eps_exp_le`:
  sharp bound $x \varepsilon^{-1} e^{c_0 x / \varepsilon} \le ((-c_0) e)^{-1}$ for $c_0 < 0$.
- `Papers.arxiv_2208_09145.exists_burgers_l2_convergence`,
  `Papers.arxiv_2208_09145.exists_burgersExactSol_l2_convergence`:
  $O(\varepsilon)$ boundary-layer $L^2(0, 1)$ convergence and $O(\varepsilon^{1/2})$
  vanishing-viscosity limit `(3.16)`–`(3.17)`.
- `Papers.arxiv_2208_09145.exists_burgersSol_neg_of_small_eps`:
  strict negativity $u^\varepsilon(x) < 0$ on $[0, 1]$ for small viscosity.
- `Papers.arxiv_2208_09145.contDiff_burgersBenchmarkSource`,
  `Papers.arxiv_2208_09145.burgers_inflow_cond_const_neg_one`,
  `Papers.arxiv_2208_09145.burgersLimitSol_const_neg_one_zero`,
  `Papers.arxiv_2208_09145.burgersLimitSol_const_neg_one_zero_ne_neg_one`,
  `Papers.arxiv_2208_09145.exists_burgers_l2_convergence_const_neg_one`:
  concrete instantiation on the paper's constant benchmark $f \equiv -1$.

## Source correspondence

From `ML_GHJ22.tex` (Subsection 3.2, lines 1435–1452, and
Figures 3.2–3.3 at lines 1649–1663):

- Equations `(3.16)`–`(3.17)` and Figures 3.2–3.3: `mul_inv_eps_exp_le`,
  `exists_burgers_l2_convergence`, `exists_burgersExactSol_l2_convergence`,
  `exists_burgersSol_neg_of_small_eps`, `contDiff_burgersBenchmarkSource`,
  `burgers_inflow_cond_const_neg_one`, `burgersLimitSol_const_neg_one_zero`,
  `burgersLimitSol_const_neg_one_zero_ne_neg_one`,
  `exists_burgers_l2_convergence_const_neg_one`.
-/

@[expose] public section

namespace Papers.arxiv_2208_09145

open scoped BigOperators ContDiff Topology

/-! ### Private Calculus and Interval-Integral Helpers on $[0, 1]$ -/

private def clampUnitB (x : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (min x 1), le_max_left 0 (min x 1), max_le zero_le_one (min_le_right x 1)⟩

private lemma continuous_clampUnitB : Continuous clampUnitB :=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

private lemma clampUnitB_coe_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (clampUnitB x : ℝ) = x := by simp [clampUnitB, min_eq_left hx.2, max_eq_right hx.1]

private lemma clampUnitB_eq_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    clampUnitB x = ⟨x, hx⟩ := Subtype.ext (clampUnitB_coe_of_mem hx)

private lemma continuous_comp_clampUnitB {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1)) :
    Continuous (fun s : ℝ ↦ g (clampUnitB s)) :=
  (hg.comp_continuous continuous_subtype_val fun t ↦ t.2).comp continuous_clampUnitB

private lemma hasDerivAt_intervalIntegral_of_continuousB {g : ℝ → ℝ} (hg : Continuous g)
    (a x : ℝ) : HasDerivAt (fun y ↦ ∫ s in a..y, g s) (g x) x :=
  (intervalIntegral.integral_hasStrictDerivAt_right (hg.intervalIntegrable a x)
    (hg.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x)) hg.continuousAt).hasDerivAt

private lemma hasDerivWithinAt_intervalIntegral_IccB {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun y ↦ ∫ s in a..y, g s) (g x) (Set.Icc 0 1) x := by
  let gExt : ℝ → ℝ := fun s ↦ g (clampUnitB s)
  have hgExt : Continuous gExt := continuous_comp_clampUnitB hg
  have hd : HasDerivWithinAt (fun y ↦ ∫ s in a..y, gExt s) (g x) (Set.Icc 0 1) x := by
    simpa [gExt, clampUnitB_coe_of_mem hx] using
      (hasDerivAt_intervalIntegral_of_continuousB hgExt a x).hasDerivWithinAt
  have hcongr : ∀ y ∈ Set.Icc (0 : ℝ) 1, (∫ s in a..y, g s) = ∫ s in a..y, gExt s :=
    fun y hy ↦ intervalIntegral.integral_congr fun s hs ↦ by
      simp [gExt, clampUnitB_coe_of_mem (Set.uIcc_subset_Icc ha hy hs)]
  exact hd.congr hcongr (hcongr x hx)

private lemma contDiffOn_two_Icc_of_hasDerivWithinAtB {u u' u'' : ℝ → ℝ}
    (hu : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt u (u' x) (Set.Icc 0 1) x)
    (hu' : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt u' (u'' x) (Set.Icc 0 1) x)
    (hu'' : ContinuousOn u'' (Set.Icc 0 1)) :
    ContDiffOn ℝ 2 u (Set.Icc 0 1) := by
  have hud := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  have hcd1 : ContDiffOn ℝ 1 u' (Set.Icc 0 1) :=
    (contDiffOn_one_iff_derivWithin hud).mpr
      ⟨fun _ hx ↦ (hu' _ hx).differentiableWithinAt,
       hu''.congr fun _ hx ↦ (hu' _ hx).derivWithin (hud _ hx)⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
  exact ⟨fun _ hx ↦ (hu _ hx).differentiableWithinAt, fun htop ↦ by simp at htop,
    hcd1.congr fun _ hx ↦ (hu _ hx).derivWithin (hud _ hx)⟩

private lemma deriv_and_iteratedDeriv_two_Ioo_of_hasDerivWithinAtB {u u' u'' : ℝ → ℝ}
    (hu : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt u (u' x) (Set.Icc 0 1) x)
    (hu' : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt u' (u'' x) (Set.Icc 0 1) x)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv u x = u' x ∧ iteratedDeriv 2 u x = u'' x := by
  have h1 : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u (u' y) y := fun y hy ↦
    (hu y (Set.Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)
  have hev : deriv u =ᶠ[nhds x] u' :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ (h1 y hy).deriv
  refine ⟨(h1 x hx).deriv, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
  exact ((hu' x (Set.Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv

private lemma hasDerivAt_and_deriv2_of_contDiffOn_twoB {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 1)) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (iteratedDeriv 2 u x) x := by
  have hd1 := ((hu.differentiableOn (by decide)).differentiableAt
    (Icc_mem_nhds hx.1 hx.2)).hasDerivAt
  have hd2 := ((((hu.mono Set.Ioo_subset_Icc_self).deriv_of_isOpen (m := 1) isOpen_Ioo
    (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ⟨hd1, hd2⟩

private lemma hasDerivWithinAt_burgersLimitSolB {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hf_int : ∀ x ∈ Set.Icc (0 : ℝ) 1, -(1 / 2 : ℝ) < ∫ s in (1 : ℝ)..x, f s)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (burgersLimitSol f) (f x / burgersLimitSol f x) (Set.Icc 0 1) x := by
  have hrad := ((hasDerivWithinAt_intervalIntegral_IccB hf ⟨zero_le_one, le_rfl⟩ hx).const_mul
    2).add_const 1
  have hpos : 0 < 2 * (∫ s in (1 : ℝ)..x, f s) + 1 := by linarith [hf_int x hx]
  have hsqrt : HasDerivWithinAt (fun y ↦ Real.sqrt (2 * (∫ s in (1 : ℝ)..y, f s) + 1))
      (1 / (2 * Real.sqrt (2 * (∫ s in (1 : ℝ)..x, f s) + 1)) * (2 * f x)) (Set.Icc 0 1) x :=
    (Real.hasDerivAt_sqrt hpos.ne').comp_hasDerivWithinAt x hrad
  have hneg : HasDerivWithinAt (burgersLimitSol f)
      (-(1 / (2 * Real.sqrt (2 * (∫ s in (1 : ℝ)..x, f s) + 1)) * (2 * f x))) (Set.Icc 0 1) x :=
    hsqrt.neg
  convert hneg using 1
  rw [burgersLimitSol_def]
  have hne : Real.sqrt (2 * (∫ s in (1 : ℝ)..x, f s) + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]

/-! ### 1. Nonlinear Boundary-Layer $L^2(0, 1)$ Convergence and Vanishing-Viscosity Limit -/

private lemma exp_neg_le_inv {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 1 / y := by
  have h : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hy h

/-- Uniform singular-perturbation bound $x \varepsilon^{-1} e^{c_0 x / \varepsilon} \le
(-c_0 e)^{-1}$ for $c_0 < 0$, $\varepsilon > 0$, and $x \in \mathbb{R}$. -/
theorem mul_inv_eps_exp_le {c₀ ε x : ℝ} (hc₀ : c₀ < 0) (hε : 0 < ε) :
    x * (1 / ε) * Real.exp (c₀ * x / ε) ≤ 1 / ((-c₀) * Real.exp 1) := by
  have hpos_c : 0 < -c₀ := neg_pos.mpr hc₀
  let z : ℝ := (-c₀) * x / ε
  have hz1 : z ≤ Real.exp (z - 1) := by linarith [Real.add_one_le_exp (z - 1)]
  have hz2 : z * Real.exp (-z) ≤ Real.exp (-1) := by
    calc
      z * Real.exp (-z) ≤ Real.exp (z - 1) * Real.exp (-z) :=
        mul_le_mul_of_nonneg_right hz1 (Real.exp_pos _).le
      _ = Real.exp ((z - 1) + (-z)) := (Real.exp_add _ _).symm
      _ = Real.exp (-1) := by ring_nf
  have hz2' : z * (Real.exp z)⁻¹ ≤ (Real.exp 1)⁻¹ := by
    simpa [Real.exp_neg] using hz2
  have heq : x * (1 / ε) * Real.exp (c₀ * x / ε) = (z * (Real.exp z)⁻¹) / (-c₀) := by
    have harg : c₀ * x / ε = -z := by dsimp [z]; ring
    rw [harg, Real.exp_neg]
    dsimp only [z]
    field_simp [hε.ne', hc₀.ne]
  rw [heq]
  refine (div_le_div_of_nonneg_right hz2' hpos_c.le).trans_eq ?_
  rw [div_eq_mul_inv, one_div, mul_inv, mul_comm]

private lemma integral_exp_sub_eq {a x ε : ℝ} (ha : a ≠ 0) (hε : ε ≠ 0) :
    (∫ t in (0 : ℝ)..x, Real.exp (-a * (x - t) / ε)) =
      (ε / a) * (1 - Real.exp (-a * x / ε)) := by
  let F : ℝ → ℝ := fun t ↦ (ε / a) * Real.exp (-a * (x - t) / ε)
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt F (Real.exp (-a * (x - t) / ε)) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -a * (x - s) / ε) (a / ε) t := by
      convert ((((hasDerivAt_id' t).const_sub x).const_mul (-a)).div_const ε) using 1; ring
    convert hlin.exp.const_mul (ε / a) using 1
    field_simp [ha, hε]
  have hint : IntervalIntegrable (fun t ↦ Real.exp (-a * (x - t) / ε))
      MeasureTheory.volume 0 x :=
    (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_const.sub continuous_id)).div_const ε)).intervalIntegrable
        0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  dsimp [F]; rw [sub_self, mul_zero, zero_div, Real.exp_zero, sub_zero]; ring

private lemma integral_exp_neg_rate_le {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    (∫ s in (0 : ℝ)..1, Real.exp (-k * s / ε)) ≤ ε / k := by
  let F : ℝ → ℝ := fun s ↦ -(ε / k) * Real.exp (-k * s / ε)
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.exp (-k * s / ε)) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ -k * y / ε) (-k / ε) s := by
      convert (((hasDerivAt_id' s).const_mul (-k)).div_const ε) using 1; ring
    convert hlin.exp.const_mul (-(ε / k)) using 1
    field_simp [hk.ne', hε.ne']
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-k * s / ε)) MeasureTheory.volume 0 1 :=
    (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).div_const ε)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  dsimp [F]; rw [mul_zero, zero_div, Real.exp_zero]
  have hpos : 0 < (ε / k) * Real.exp (-k * 1 / ε) := mul_pos (div_pos hε hk) (Real.exp_pos _)
  linarith

private lemma integral_mul_exp_neg_rate_le {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    (∫ s in (0 : ℝ)..1, (s / ε) * Real.exp (-k * s / ε)) ≤ ε / k ^ 2 := by
  let F : ℝ → ℝ := fun s ↦ -(s / k + ε / k ^ 2) * Real.exp (-k * s / ε)
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((s / ε) * Real.exp (-k * s / ε)) s :=
    fun s _ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ -(y / k + ε / k ^ 2)) (-(1 / k)) s := by
        convert (((hasDerivAt_id' s).div_const k).add_const (ε / k ^ 2)).neg using 1
      have hlin : HasDerivAt (fun y : ℝ ↦ -k * y / ε) (-k / ε) s := by
        convert (((hasDerivAt_id' s).const_mul (-k)).div_const ε) using 1; ring
      convert h1.mul hlin.exp using 1
      field_simp [hk.ne', hε.ne']; ring
  have hint : IntervalIntegrable (fun s ↦ (s / ε) * Real.exp (-k * s / ε))
      MeasureTheory.volume 0 1 :=
    ((continuous_id.div_const ε).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).div_const ε))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  dsimp [F]; rw [zero_div, zero_add, mul_zero, zero_div, Real.exp_zero]
  have hpos : 0 < (1 / k + ε / k ^ 2) * Real.exp (-k * 1 / ε) := by positivity
  linarith

private lemma exists_volterra_remainder_sol {ε ε₀ η MU : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ ε₀) (hη : 0 < η) (hηM : η ≤ MU)
    {U d₁U Rfn rfn : ℝ → ℝ}
    (hU_d1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt U (d₁U x) (Set.Icc 0 1) x)
    (hd₁U_cont : ContinuousOn d₁U (Set.Icc 0 1))
    (hU_lu : ∀ x ∈ Set.Icc (0 : ℝ) 1, -MU ≤ U x ∧ U x ≤ -η)
    (hR_d1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Rfn (-rfn x) (Set.Icc 0 1) x)
    (hr_cont : ContinuousOn rfn (Set.Icc 0 1))
    {b r₀ b₀ : ℝ} (hr₀_nn : 0 ≤ r₀) (hb₀_nn : 0 ≤ b₀)
    (hR_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |Rfn x| ≤ r₀) (hb_bd : |b| ≤ b₀) :
    let cStar := (1 - Real.exp (-MU / ε₀)) / MU
    let LT := (1 / η) * (1 + 1 / (cStar * η))
    let BT := 1 / (cStar * η)
    let rBall := 2 * (LT * r₀ + BT * b₀)
    LT * rBall ≤ 1 / 2 →
      ∃ w : ℝ → ℝ, ContDiffOn ℝ 2 w (Set.Icc 0 1) ∧ w 0 = 0 ∧ w 1 = b ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, |w x| ≤ rBall) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1,
          -ε * iteratedDeriv 2 w x + d₁U x * w x + (U x + w x) * deriv w x = -rfn x) := by
  intro cStar LT BT rBall hsmall
  have hMU_pos : 0 < MU := lt_of_lt_of_le hη hηM
  have hε₀_pos : 0 < ε₀ := lt_of_lt_of_le hε hε_le
  have hexp_lt : Real.exp (-MU / ε₀) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hMU_pos) hε₀_pos)
  have hcStar_pos : 0 < cStar := div_pos (sub_pos.mpr hexp_lt) hMU_pos
  have hLT_pos : 0 < LT := by positivity
  have hBT_pos : 0 < BT := by positivity
  have hrBall_nn : 0 ≤ rBall := by positivity
  have hU_cont : ContinuousOn U (Set.Icc 0 1) := fun x hx ↦ (hU_d1 x hx).continuousWithinAt
  let UExt : ℝ → ℝ := fun s ↦ U (clampUnitB s)
  have hUExt : Continuous UExt := continuous_comp_clampUnitB hU_cont
  let A : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, UExt s
  have hA_d : ∀ x : ℝ, HasDerivAt A (UExt x) x :=
    fun x ↦ hasDerivAt_intervalIntegral_of_continuousB hUExt 0 x
  have hA_cont : Continuous A := continuous_iff_continuousAt.mpr fun x ↦ (hA_d x).continuousAt
  have hA_diff_lu : ∀ {t x : ℝ}, 0 ≤ t → t ≤ x → x ≤ 1 →
      -MU * (x - t) ≤ A x - A t ∧ A x - A t ≤ -η * (x - t) := fun {t x} ht htx hx1 ↦ by
    have hadj : (∫ s in (0 : ℝ)..t, UExt s) + (∫ s in t..x, UExt s) = A x :=
      intervalIntegral.integral_add_adjacent_intervals
        (hUExt.intervalIntegrable 0 t) (hUExt.intervalIntegrable t x)
    have hdiff : A x - A t = ∫ s in t..x, UExt s := by dsimp [A]; linarith
    rw [hdiff]
    have hlo : (∫ _ in t..x, (-MU)) ≤ ∫ s in t..x, UExt s :=
      intervalIntegral.integral_mono_on htx (continuous_const.intervalIntegrable t x)
        (hUExt.intervalIntegrable t x) fun s hs ↦ by
          have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.trans hs.1, hs.2.trans hx1⟩
          simpa [UExt, clampUnitB_coe_of_mem hs'] using (hU_lu s hs').1
    have hhi : (∫ s in t..x, UExt s) ≤ ∫ _ in t..x, (-η) :=
      intervalIntegral.integral_mono_on htx (hUExt.intervalIntegrable t x)
        (continuous_const.intervalIntegrable t x) fun s hs ↦ by
          have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.trans hs.1, hs.2.trans hx1⟩
          simpa [UExt, clampUnitB_coe_of_mem hs'] using (hU_lu s hs').2
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  let Kfn : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ → ℝ := fun h x ↦
    -(1 / ε) * Real.exp (A x / ε) * ∫ t in (0 : ℝ)..x, Real.exp (-A t / ε) * h (clampUnitB t)
  have hK_d : ∀ h x,
      HasDerivAt (Kfn h) ((UExt x / ε) * Kfn h x - (1 / ε) * h (clampUnitB x)) x := fun h x ↦ by
    have hexp_d : HasDerivAt (fun y ↦ -(1 / ε) * Real.exp (A y / ε))
        (-(1 / ε) * ((UExt x / ε) * Real.exp (A x / ε))) x := by
      convert (((hA_d x).div_const ε).exp).const_mul (-(1 / ε)) using 1; ring
    have hint_cont : Continuous (fun t ↦ Real.exp (-A t / ε) * h (clampUnitB t)) :=
      (Real.continuous_exp.comp ((hA_cont.neg).div_const ε)).mul
        (h.continuous.comp continuous_clampUnitB)
    have hint_d := hasDerivAt_intervalIntegral_of_continuousB hint_cont 0 x
    convert hexp_d.mul hint_d using 1
    dsimp [Kfn]
    have hexp_cancel : Real.exp (A x / ε) * Real.exp (-A x / ε) = 1 := by
      rw [← Real.exp_add]; simp [neg_div]
    calc
      (UExt x / ε) * (-(1 / ε) * Real.exp (A x / ε) *
          ∫ t in (0 : ℝ)..x, Real.exp (-A t / ε) * h (clampUnitB t)) -
          (1 / ε) * h (clampUnitB x)
        = -(1 / ε) * (UExt x / ε * Real.exp (A x / ε)) *
            (∫ t in (0 : ℝ)..x, Real.exp (-A t / ε) * h (clampUnitB t)) +
            (-(1 / ε) * (Real.exp (A x / ε) * Real.exp (-A x / ε)) * h (clampUnitB x)) := by
            rw [hexp_cancel, mul_one]; ring
      _ = _ := by ring
  have hK_cont : ∀ h, Continuous (Kfn h) :=
    fun h ↦ continuous_iff_continuousAt.mpr fun x ↦ (hK_d h x).continuousAt
  have hK0 : ∀ h, Kfn h 0 = 0 := fun h ↦ by simp [Kfn]
  have hK_sub : ∀ h₁ h₂ x, Kfn h₁ x - Kfn h₂ x = Kfn (h₁ - h₂) x := fun h₁ h₂ x ↦ by
    dsimp [Kfn]; rw [← mul_sub]
    congr 1
    have hi : ∀ h : C(Set.Icc (0 : ℝ) 1, ℝ),
        IntervalIntegrable (fun t ↦ Real.exp (-A t / ε) * h (clampUnitB t))
          MeasureTheory.volume 0 x := fun h ↦
      ((Real.continuous_exp.comp ((hA_cont.neg).div_const ε)).mul
        (h.continuous.comp continuous_clampUnitB)).intervalIntegrable 0 x
    rw [← intervalIntegral.integral_sub (hi h₁) (hi h₂)]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp [mul_sub]
  have hK_eq_int : ∀ h x, Kfn h x =
      -(1 / ε) * ∫ t in (0 : ℝ)..x, Real.exp ((A x - A t) / ε) * h (clampUnitB t) := fun h x ↦ by
    dsimp [Kfn]
    rw [mul_assoc, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hK_bd : ∀ h, ∀ x ∈ Set.Icc (0 : ℝ) 1, |Kfn h x| ≤ (1 / η) * ‖h‖ := fun h x hx ↦ by
    rw [hK_eq_int, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hε)]
    have hint_le : |∫ t in (0 : ℝ)..x, Real.exp ((A x - A t) / ε) * h (clampUnitB t)| ≤
        (ε / η) * ‖h‖ := by
      refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans ?_
      have hdom : ∀ t ∈ Set.Icc (0 : ℝ) x,
          |Real.exp ((A x - A t) / ε) * h (clampUnitB t)| ≤
            Real.exp (-η * (x - t) / ε) * ‖h‖ := fun t ht ↦ by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp_le : Real.exp ((A x - A t) / ε) ≤ Real.exp (-η * (x - t) / ε) :=
          Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right hε).mpr
            (hA_diff_lu ht.1 ht.2 hx.2).2)
        have hh_le : |h (clampUnitB t)| ≤ ‖h‖ := by
          rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm h (clampUnitB t)
        exact mul_le_mul hexp_le hh_le (abs_nonneg _) (Real.exp_pos _).le
      have hi_lhs : IntervalIntegrable
          (fun t ↦ |Real.exp ((A x - A t) / ε) * h (clampUnitB t)|) MeasureTheory.volume 0 x :=
        (((Real.continuous_exp.comp ((continuous_const.sub hA_cont).div_const ε)).mul
          (h.continuous.comp continuous_clampUnitB)).abs).intervalIntegrable 0 x
      have hi_rhs : IntervalIntegrable (fun t ↦ Real.exp (-η * (x - t) / ε) * ‖h‖)
          MeasureTheory.volume 0 x :=
        ((Real.continuous_exp.comp
          (((continuous_const.mul (continuous_const.sub continuous_id))).div_const ε)).mul
            continuous_const).intervalIntegrable 0 x
      refine (intervalIntegral.integral_mono_on hx.1 hi_lhs hi_rhs hdom).trans ?_
      rw [intervalIntegral.integral_mul_const, integral_exp_sub_eq hη.ne' hε.ne']
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
      have hexp_pos : 0 < (ε / η) * Real.exp (-η * x / ε) :=
        mul_pos (div_pos hε hη) (Real.exp_pos _)
      linarith
    exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq
      (by field_simp [hε.ne', hη.ne'])
  let oneC : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ 1
  have honeC_norm : ‖oneC‖ ≤ 1 :=
    (ContinuousMap.norm_le oneC zero_le_one).mpr fun _ ↦ by simp [oneC]
  have hK1_lb : cStar ≤ -Kfn oneC 1 := by
    rw [hK_eq_int]
    simp only [oneC, ContinuousMap.const_apply, mul_one, neg_mul, neg_neg]
    have hint_ge : (∫ t in (0 : ℝ)..1, Real.exp (-MU * (1 - t) / ε)) ≤
        ∫ t in (0 : ℝ)..1, Real.exp ((A 1 - A t) / ε) :=
      intervalIntegral.integral_mono_on zero_le_one
        ((Real.continuous_exp.comp
          (((continuous_const.mul (continuous_const.sub continuous_id))).div_const ε))
            |>.intervalIntegrable 0 1)
        ((Real.continuous_exp.comp ((continuous_const.sub hA_cont).div_const ε))
          |>.intervalIntegrable 0 1)
        fun t ht ↦ Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right hε).mpr
          (hA_diff_lu ht.1 ht.2 le_rfl).1)
    rw [integral_exp_sub_eq hMU_pos.ne' hε.ne'] at hint_ge
    have hexp_mono : Real.exp (-MU * 1 / ε) ≤ Real.exp (-MU / ε₀) := by
      rw [mul_one, neg_div, neg_div]
      exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left hMU_pos.le hε hε_le))
    have hstep : (1 - Real.exp (-MU / ε₀)) / MU ≤
        (1 / ε) * ((ε / MU) * (1 - Real.exp (-MU * 1 / ε))) := by
      have heq : (1 / ε) * ((ε / MU) * (1 - Real.exp (-MU * 1 / ε))) =
          (1 - Real.exp (-MU * 1 / ε)) / MU := by field_simp [hε.ne', hMU_pos.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith) hMU_pos.le
    exact hstep.trans (mul_le_mul_of_nonneg_left hint_ge (by positivity))
  have hK1_ne : Kfn oneC 1 ≠ 0 := by linarith
  have hK1_abs : cStar ≤ |Kfn oneC 1| := by
    rw [abs_of_neg (by linarith : Kfn oneC 1 < 0)]; exact hK1_lb
  let γ : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ → ℝ := fun h b' ↦ (b' - Kfn h 1) / Kfn oneC 1
  let Tfn : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ → ℝ → ℝ :=
    fun h b' x ↦ Kfn h x + γ h b' * Kfn oneC x
  let Tc : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun h b' ↦
    ⟨fun t ↦ Tfn h b' t.1,
      ((hK_cont h).add (continuous_const.mul (hK_cont oneC))).comp continuous_subtype_val⟩
  have hTc_bd : ∀ h b', ‖Tc h b'‖ ≤ LT * ‖h‖ + BT * |b'| := fun h b' ↦ by
    refine (ContinuousMap.norm_le (Tc h b') (by positivity)).mpr fun t ↦ ?_
    rw [Real.norm_eq_abs]
    have hKh := hK_bd h t.1 t.2
    have hγ_le : |γ h b'| ≤ (|b'| + (1 / η) * ‖h‖) / cStar := by
      dsimp [γ]; rw [abs_div]
      have hnum : |b' - Kfn h 1| ≤ |b'| + (1 / η) * ‖h‖ := by
        linarith [abs_sub b' (Kfn h 1), hK_bd h 1 ⟨zero_le_one, le_rfl⟩]
      exact (div_le_div_of_nonneg_left (abs_nonneg _) hcStar_pos hK1_abs).trans
        (div_le_div_of_nonneg_right hnum hcStar_pos.le)
    have hK1_t : |Kfn oneC t.1| ≤ 1 / η :=
      (hK_bd oneC t.1 t.2).trans (mul_le_of_le_one_right (by positivity) honeC_norm)
    have htri : |Kfn h t.1 + γ h b' * Kfn oneC t.1| ≤
        |Kfn h t.1| + |γ h b'| * |Kfn oneC t.1| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul (γ h b')])
    have hprod : |γ h b'| * |Kfn oneC t.1| ≤ ((|b'| + (1 / η) * ‖h‖) / cStar) * (1 / η) :=
      mul_le_mul hγ_le hK1_t (abs_nonneg _) (by positivity)
    have halg : (1 / η) * ‖h‖ + ((|b'| + (1 / η) * ‖h‖) / cStar) * (1 / η) =
        LT * ‖h‖ + BT * |b'| := by dsimp [LT, BT]; field_simp [hη.ne', hcStar_pos.ne']; ring
    exact htri.trans ((add_le_add hKh hprod).trans_eq halg)
  have hTc_sub : ∀ h₁ h₂, Tc h₁ b - Tc h₂ b = Tc (h₁ - h₂) 0 := fun h₁ h₂ ↦ by
    ext t
    change Tfn h₁ b t.1 - Tfn h₂ b t.1 = Tfn (h₁ - h₂) 0 t.1
    dsimp [Tfn, γ]
    rw [← hK_sub h₁ h₂ t.1, ← hK_sub h₁ h₂ 1]
    field_simp [hK1_ne]; ring
  have hR_cont : ContinuousOn Rfn (Set.Icc 0 1) := fun x hx ↦ (hR_d1 x hx).continuousWithinAt
  let Rc : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ Rfn t.1, hR_cont.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  have hRc_norm : ‖Rc‖ ≤ r₀ := (ContinuousMap.norm_le Rc hr₀_nn).mpr fun t ↦ by
    rw [Real.norm_eq_abs]; exact hR_bd t.1 t.2
  let nl : C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ) :=
    fun w ↦ Rc - (1 / 2 : ℝ) • (w * w)
  let Φw : C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ) := fun w ↦ Tc (nl w) b
  let sBall : Set C(Set.Icc (0 : ℝ) 1, ℝ) := Metric.closedBall 0 rBall
  have hmaps : Set.MapsTo Φw sBall sBall := fun w hw ↦ by
    have hw_le : ‖w‖ ≤ rBall := mem_closedBall_zero_iff.mp hw
    have hnl_le : ‖nl w‖ ≤ r₀ + (1 / 2 : ℝ) * rBall ^ 2 := by
      refine (ContinuousMap.norm_le (nl w) (by positivity)).mpr fun t ↦ ?_
      change |Rfn t.1 - (1 / 2 : ℝ) * (w t * w t)| ≤ r₀ + (1 / 2 : ℝ) * rBall ^ 2
      have hwt : |w t| ≤ rBall := by
        rw [← Real.norm_eq_abs]; exact (ContinuousMap.norm_coe_le_norm w t).trans hw_le
      have hsq : w t * w t ≤ rBall ^ 2 := by
        have hp := pow_le_pow_left₀ (abs_nonneg _) hwt 2; rw [sq_abs] at hp; linarith
      have htri := abs_sub (Rfn t.1) ((1 / 2 : ℝ) * (w t * w t))
      rw [abs_of_nonneg (mul_nonneg (by norm_num) (mul_self_nonneg (w t)))] at htri
      linarith [hR_bd t.1 t.2]
    rw [mem_closedBall_zero_iff]
    have h1 := (hTc_bd (nl w) b).trans
      (add_le_add (mul_le_mul_of_nonneg_left hnl_le hLT_pos.le)
        (mul_le_mul_of_nonneg_left hb_bd hBT_pos.le))
    have h2 : LT * (r₀ + (1 / 2 : ℝ) * rBall ^ 2) + BT * b₀ =
        rBall / 2 + (1 / 2 : ℝ) * (LT * rBall) * rBall := by dsimp [rBall]; ring
    nlinarith
  have hcontract : ContractingWith (1 / 2) (hmaps.restrict Φw sBall sBall) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    change ‖Tc (nl w₁.1) b - Tc (nl w₂.1) b‖ ≤ (1 / 2 : ℝ) * ‖w₁.1 - w₂.1‖
    rw [hTc_sub]
    have h0 := hTc_bd (nl w₁.1 - nl w₂.1) 0
    rw [abs_zero, mul_zero, add_zero] at h0
    have hnl_diff : ‖nl w₁.1 - nl w₂.1‖ ≤ rBall * ‖w₁.1 - w₂.1‖ := by
      refine (ContinuousMap.norm_le _ (mul_nonneg hrBall_nn (norm_nonneg _))).mpr fun t ↦ ?_
      change |(Rfn t.1 - (1 / 2 : ℝ) * (w₁.1 t * w₁.1 t)) -
          (Rfn t.1 - (1 / 2 : ℝ) * (w₂.1 t * w₂.1 t))| ≤ rBall * ‖w₁.1 - w₂.1‖
      have halg : (Rfn t.1 - (1 / 2 : ℝ) * (w₁.1 t * w₁.1 t)) -
          (Rfn t.1 - (1 / 2 : ℝ) * (w₂.1 t * w₂.1 t)) =
          -(1 / 2 : ℝ) * (w₁.1 t + w₂.1 t) * (w₁.1 t - w₂.1 t) := by ring
      rw [halg, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hw1 : |w₁.1 t| ≤ rBall := by
        rw [← Real.norm_eq_abs]
        exact (ContinuousMap.norm_coe_le_norm w₁.1 t).trans (mem_closedBall_zero_iff.mp w₁.2)
      have hw2 : |w₂.1 t| ≤ rBall := by
        rw [← Real.norm_eq_abs]
        exact (ContinuousMap.norm_coe_le_norm w₂.1 t).trans (mem_closedBall_zero_iff.mp w₂.2)
      have hd : |w₁.1 t - w₂.1 t| ≤ ‖w₁.1 - w₂.1‖ := by
        rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm (w₁.1 - w₂.1) t
      have hsum : (1 / 2 : ℝ) * |w₁.1 t + w₂.1 t| ≤ rBall := by
        linarith [abs_add_le (w₁.1 t) (w₂.1 t)]
      exact mul_le_mul hsum hd (abs_nonneg _) hrBall_nn
    have hstep := h0.trans (mul_le_mul_of_nonneg_left hnl_diff hLT_pos.le)
    rw [← mul_assoc] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
  obtain ⟨wc, hwc_mem, hwc_fp, -, -⟩ :=
    hcontract.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps
      (Metric.mem_closedBall_self hrBall_nn) (edist_ne_top 0 _)
  let γ₀ : ℝ := γ (nl wc) b
  let w : ℝ → ℝ := Tfn (nl wc) b
  have hw_eq : ∀ x (hx : x ∈ Set.Icc (0 : ℝ) 1), w x = wc ⟨x, hx⟩ := fun x hx ↦ by
    change (Φw wc) ⟨x, hx⟩ = wc ⟨x, hx⟩
    exact ContinuousMap.congr_fun hwc_fp ⟨x, hx⟩
  have hw0 : w 0 = 0 := by simp [w, Tfn, hK0]
  have hw1 : w 1 = b := by
    dsimp [w, Tfn, γ]; field_simp [hK1_ne]; ring
  let w' : ℝ → ℝ := fun x ↦ (1 / ε) * (U x * w x + (1 / 2 : ℝ) * (w x) ^ 2 - Rfn x - γ₀)
  have hw_d1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt w (w' x) (Set.Icc 0 1) x :=
    fun x hx ↦ by
      have hd_global := (hK_d (nl wc) x).add ((hK_d oneC x).const_mul γ₀)
      convert hd_global.hasDerivWithinAt using 1
      have hU_eq : UExt x = U x := by simp [UExt, clampUnitB_coe_of_mem hx]
      have hnl_eq : nl wc (clampUnitB x) = Rfn x - (1 / 2 : ℝ) * (w x) ^ 2 := by
        rw [clampUnitB_eq_of_mem hx, hw_eq x hx]; dsimp [nl, Rc]; ring
      have hone_eq : oneC (clampUnitB x) = 1 := rfl
      dsimp [w', w, Tfn]
      rw [hU_eq, hnl_eq, hone_eq]; ring
  let w'' : ℝ → ℝ := fun x ↦ (1 / ε) * (d₁U x * w x + (U x + w x) * w' x + rfn x)
  have hw'_d1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt w' (w'' x) (Set.Icc 0 1) x :=
    fun x hx ↦ by
      have hprod := (hU_d1 x hx).mul (hw_d1 x hx)
      have hsq : HasDerivWithinAt (fun y ↦ (1 / 2 : ℝ) * (w y) ^ 2) (w x * w' x)
          (Set.Icc 0 1) x := by
        convert (((hw_d1 x hx).pow 2).const_mul (1 / 2 : ℝ)) using 1; ring
      convert (((hprod.add hsq).sub (hR_d1 x hx)).sub_const γ₀).const_mul (1 / ε) using 1
      dsimp [w'']; ring
  have hw_cont : ContinuousOn w (Set.Icc 0 1) :=
    ((hK_cont (nl wc)).add (continuous_const.mul (hK_cont oneC))).continuousOn
  have hw'_cont : ContinuousOn w' (Set.Icc 0 1) :=
    continuousOn_const.mul
      ((((hU_cont.mul hw_cont).add (continuousOn_const.mul (hw_cont.pow 2))).sub
        (fun x hx ↦ (hR_d1 x hx).continuousWithinAt)).sub continuousOn_const)
  have hw''_cont : ContinuousOn w'' (Set.Icc 0 1) :=
    continuousOn_const.mul
      (((hd₁U_cont.mul hw_cont).add ((hU_cont.add hw_cont).mul hw'_cont)).add hr_cont)
  refine ⟨w, contDiffOn_two_Icc_of_hasDerivWithinAtB hw_d1 hw'_d1 hw''_cont, hw0, hw1,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hw_eq x hx, ← Real.norm_eq_abs]
    exact (ContinuousMap.norm_coe_le_norm wc ⟨x, hx⟩).trans (mem_closedBall_zero_iff.mp hwc_mem)
  · obtain ⟨hd1_eq, hd2_eq⟩ := deriv_and_iteratedDeriv_two_Ioo_of_hasDerivWithinAtB hw_d1 hw'_d1 hx
    rw [hd1_eq, hd2_eq]; dsimp [w'']; field_simp [hε.ne']; ring

private lemma exists_burgers_linfty_convergence {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    (hf_int : ∀ x ∈ Set.Icc (0 : ℝ) 1, -(1 / 2 : ℝ) < ∫ s in (1 : ℝ)..x, f s) :
    ∃ κ₁ > 0, ∃ ε₀ > 0, ∃ η > 0,
      (∀ {ε : ℝ}, ε ∈ Set.Ioc 0 ε₀ → ∀ x ∈ Set.Icc (0 : ℝ) 1,
        burgersLimitSol f x + burgersCorrector ε f x ≤ -η) ∧
      (∀ {ε : ℝ}, 0 < ε → ∀ {u : ℝ → ℝ}, IsBurgersSol ε f u →
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          |u x - (burgersLimitSol f x + burgersCorrector ε f x)| ≤ κ₁ * ε) := by
  let u₀ := burgersLimitSol f
  let c₀ := u₀ 0
  have hc₀ : c₀ < 0 := burgersLimitSol_neg hf_int ⟨le_rfl, zero_le_one⟩
  have hu₀_cd2 : ContDiffOn ℝ 2 u₀ (Set.Icc 0 1) := contDiffOn_two_burgersLimitSol hf hf_int
  have hu₀_cont : ContinuousOn u₀ (Set.Icc 0 1) := hu₀_cd2.continuousOn
  obtain ⟨xMax, hxMax, hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hu₀_cont
  let δ₁ : ℝ := -u₀ xMax / 2
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; linarith [burgersLimitSol_neg hf_int hxMax]
  have hu₀_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, u₀ x ≤ -2 * δ₁ := fun x hx ↦ by
    have hm : u₀ x ≤ u₀ xMax := hMax hx
    dsimp only [δ₁]
    linarith
  let δ₂ : ℝ := (-c₀) / (2 * (1 - 2 * c₀))
  have hδ₂_pos : 0 < δ₂ := div_pos (neg_pos.mpr hc₀) (by linarith)
  have hc₀_add_φ_le : ∀ {ε x : ℝ}, 0 < ε → 0 ≤ x →
      c₀ + burgersCorrector ε f x ≤ -2 * δ₂ := fun {ε x} hε hx ↦ by
    let E := Real.exp (c₀ * x / ε)
    have hE_pos : 0 < E := Real.exp_pos _
    have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc₀.le hx) hε.le)
    obtain ⟨hden_lb, hmin_pos⟩ := min_le_burgersCorrector_denom hε hc₀ hx
    have hden_pos : 0 < 1 - c₀ - (1 + c₀) * E := lt_of_lt_of_le hmin_pos hden_lb
    have hden_ub : 1 - c₀ - (1 + c₀) * E ≤ 1 - 2 * c₀ := by
      have hid : 1 - c₀ - (1 + c₀) * E = (1 - E) * (1 - c₀) + E * (-2 * c₀) := by ring
      rw [hid]; nlinarith
    have hnum_lb : 1 ≤ (1 - c₀) + (1 + c₀) * E := by
      have hid : (1 - c₀) + (1 + c₀) * E = (1 - E) * (1 - c₀) + 2 * E := by ring
      rw [hid]; nlinarith
    have halg : c₀ + burgersCorrector ε f x = c₀ * ((1 - c₀) + (1 + c₀) * E) /
        (1 - c₀ - (1 + c₀) * E) := by
      rw [burgersCorrector_def]
      change c₀ + (have c₀' := burgersLimitSol f 0; 2 * c₀' * (1 + c₀') * E /
        (1 - c₀' - (1 + c₀') * E)) = c₀ * ((1 - c₀) + (1 + c₀) * E) / (1 - c₀ - (1 + c₀) * E)
      dsimp only
      change c₀ + 2 * c₀ * (1 + c₀) * E / (1 - c₀ - (1 + c₀) * E) =
        c₀ * ((1 - c₀) + (1 + c₀) * E) / (1 - c₀ - (1 + c₀) * E)
      field_simp [hden_pos.ne']; ring
    rw [halg]
    have hquot_ge : 1 / (1 - 2 * c₀) ≤ ((1 - c₀) + (1 + c₀) * E) / (1 - c₀ - (1 + c₀) * E) :=
      (div_le_div_of_nonneg_left zero_le_one hden_pos hden_ub).trans
        (div_le_div_of_nonneg_right hnum_lb hden_pos.le)
    have hmul := mul_le_mul_of_nonpos_left hquot_ge hc₀.le
    rw [mul_div_assoc]
    refine hmul.trans_eq ?_
    dsimp only [δ₂]
    field_simp [(by linarith : (1 : ℝ) - 2 * c₀ ≠ 0)]
  let d₁u₀ : ℝ → ℝ := fun x ↦ f x / u₀ x
  have hd₁u₀_cd1 : ContDiffOn ℝ 1 d₁u₀ (Set.Icc 0 1) :=
    hf.div (contDiffOn_one_burgersLimitSol hf.continuousOn hf_int)
      fun _ hx ↦ (burgersLimitSol_neg hf_int hx).ne
  have hd₁u₀_cont : ContinuousOn d₁u₀ (Set.Icc 0 1) := hd₁u₀_cd1.continuousOn
  let d₂u₀ : ℝ → ℝ := derivWithin d₁u₀ (Set.Icc 0 1)
  have hd₂u₀_cont : ContinuousOn d₂u₀ (Set.Icc 0 1) :=
    hd₁u₀_cd1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨L₀', hL₀'⟩ := isCompact_Icc.exists_bound_of_continuousOn hd₁u₀_cont
  let L₀ : ℝ := max L₀' 0
  have hL₀_nn : 0 ≤ L₀ := le_max_right _ _
  have hd₁u₀_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |d₁u₀ x| ≤ L₀ := fun x hx ↦ by
    have h1 : |d₁u₀ x| ≤ L₀' := by simpa [Real.norm_eq_abs] using hL₀' x hx
    exact h1.trans (le_max_left _ _)
  have hu₀_lip : ∀ x ∈ Set.Icc (0 : ℝ) 1, |u₀ x - c₀| ≤ L₀ * x := fun x hx ↦ by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := u₀) (f' := d₁u₀) (C := L₀)
      (fun s hs ↦ hasDerivWithinAt_burgersLimitSolB hf.continuousOn hf_int hs)
      (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hd₁u₀_bd s hs)
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ hx
    simpa [Real.norm_eq_abs, c₀, abs_of_nonneg hx.1] using hmv
  obtain ⟨Mu₀', hMu₀'⟩ := isCompact_Icc.exists_bound_of_continuousOn hu₀_cont
  let Mu₀ : ℝ := max Mu₀' 1
  have hu₀_abs : ∀ x ∈ Set.Icc (0 : ℝ) 1, |u₀ x| ≤ Mu₀ := fun x hx ↦ by
    have h1 : |u₀ x| ≤ Mu₀' := by simpa [Real.norm_eq_abs] using hMu₀' x hx
    exact h1.trans (le_max_left _ _)
  obtain ⟨M₂', hM₂'⟩ := isCompact_Icc.exists_bound_of_continuousOn hd₂u₀_cont
  let M₂ : ℝ := max M₂' 0
  have hM₂_nn : 0 ≤ M₂ := le_max_right _ _
  have hd₂u₀_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |d₂u₀ x| ≤ M₂ := fun x hx ↦ by
    have h1 : |d₂u₀ x| ≤ M₂' := by simpa [Real.norm_eq_abs] using hM₂' x hx
    exact h1.trans (le_max_left _ _)
  let Cφ : ℝ := |2 * c₀ * (1 + c₀)| / min (1 - c₀) (-2 * c₀)
  have hCφ_nn : 0 ≤ Cφ :=
    div_nonneg (abs_nonneg _) (lt_min (by linarith) (by linarith)).le
  let C'φ : ℝ := |c₀| * Cφ + (1 / 2 : ℝ) * Cφ ^ 2
  let xStar : ℝ := min (1 / 2) (δ₂ / (L₀ + 1))
  have hxStar_pos : 0 < xStar := lt_min (by norm_num) (div_pos hδ₂_pos (by positivity))
  let k : ℝ := -c₀
  have hk_pos : 0 < k := neg_pos.mpr hc₀
  let ε₀ : ℝ := (δ₁ * k * xStar) / (Cφ + 1)
  have hε₀_pos : 0 < ε₀ := by positivity
  let η : ℝ := min δ₁ δ₂
  have hη_pos : 0 < η := lt_min hδ₁_pos hδ₂_pos
  have hU_neg : ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 ε₀ → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      u₀ x + burgersCorrector ε f x ≤ -η := fun {ε} hε x hx ↦ by
    by_cases hle : x ≤ xStar
    · have h1 : c₀ + burgersCorrector ε f x ≤ -2 * δ₂ := hc₀_add_φ_le hε.1 hx.1
      have h2 : |u₀ x - c₀| ≤ δ₂ := by
        have hx1 : L₀ * x ≤ L₀ * (δ₂ / (L₀ + 1)) :=
          mul_le_mul_of_nonneg_left (hle.trans (min_le_right _ _)) hL₀_nn
        have hx2 : L₀ * (δ₂ / (L₀ + 1)) ≤ δ₂ := by
          rw [mul_div_left_comm]; exact mul_le_of_le_one_right hδ₂_pos.le
            ((div_le_one (by positivity)).mpr (by linarith))
        exact (hu₀_lip x hx).trans (hx1.trans hx2)
      have h2' : u₀ x - c₀ ≤ δ₂ := (abs_le.mp h2).2
      have h3 : -δ₂ ≤ -η := neg_le_neg (by dsimp only [η]; exact min_le_right δ₁ δ₂)
      linarith
    · push Not at hle
      have hφ_le : |burgersCorrector ε f x| ≤ δ₁ := by
        have hexp1 : Real.exp (c₀ * x / ε) ≤ Real.exp (-(k * xStar / ε)) := by
          apply Real.exp_le_exp.mpr
          rw [← neg_div]
          exact div_le_div_of_nonneg_right (by dsimp only [k]; nlinarith) hε.1.le
        have hexp2 : Real.exp (-(k * xStar / ε)) ≤ ε / (k * xStar) := by
          simpa [one_div_div] using exp_neg_le_inv (div_pos (mul_pos hk_pos hxStar_pos) hε.1)
        have hstep : Cφ * (ε / (k * xStar)) ≤ δ₁ := by
          have heps : ε ≤ (δ₁ * (k * xStar)) / (Cφ + 1) := by
            simpa [ε₀, mul_assoc] using hε.2
          have hmul := mul_le_mul_of_nonneg_left
            ((div_le_div_iff_of_pos_right (mul_pos hk_pos hxStar_pos)).mpr heps) hCφ_nn
          have hdiv : Cφ * ((δ₁ * (k * xStar) / (Cφ + 1)) / (k * xStar)) =
              δ₁ * (Cφ / (Cφ + 1)) := by
            field_simp [(mul_pos hk_pos hxStar_pos).ne', (by positivity : Cφ + 1 ≠ 0)]
          rw [hdiv] at hmul
          exact hmul.trans (mul_le_of_le_one_right hδ₁_pos.le
            ((div_le_one (by positivity)).mpr (by linarith)))
        exact (abs_burgersCorrector_le hε.1 hc₀ hx.1).trans
          ((mul_le_mul_of_nonneg_left (hexp1.trans hexp2) hCφ_nn).trans hstep)
      have hφ' : burgersCorrector ε f x ≤ δ₁ := (abs_le.mp hφ_le).2
      have h3 : -δ₁ ≤ -η := neg_le_neg (by dsimp only [η]; exact min_le_left δ₁ δ₂)
      linarith [hu₀_le x hx]
  let MU : ℝ := Mu₀ + Cφ + η
  have hηM : η ≤ MU := by
    have hMu₀_nn : 0 ≤ Mu₀ := (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_right Mu₀' 1)
    dsimp only [MU]; linarith [hCφ_nn]
  have hU_abs_all : ∀ {ε : ℝ}, 0 < ε → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |u₀ x + burgersCorrector ε f x| ≤ MU := fun {ε} hε x hx ↦ by
    have hE_le : Real.exp (c₀ * x / ε) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc₀.le hx.1) hε.le)
    have hφ_le : |burgersCorrector ε f x| ≤ Cφ :=
      (abs_burgersCorrector_le hε hc₀ hx.1).trans (mul_le_of_le_one_right hCφ_nn hE_le)
    dsimp [MU]; linarith [abs_add_le (u₀ x) (burgersCorrector ε f x), hu₀_abs x hx]
  let CR : ℝ := M₂ + L₀ * C'φ / k ^ 2 + L₀ * Cφ / k
  have hCR_nn : 0 ≤ CR := by positivity
  let Cb : ℝ := Cφ / k
  have hCb_nn : 0 ≤ Cb := by positivity
  have hb_all : ∀ {ε : ℝ}, 0 < ε → |-burgersCorrector ε f 1| ≤ Cb * ε := fun {ε} hε ↦ by
    rw [abs_neg]
    have hexp : Real.exp (c₀ * 1 / ε) ≤ ε / k := by
      rw [show c₀ * 1 / ε = -(k / ε) by dsimp [k]; ring]
      simpa [one_div_div] using exp_neg_le_inv (div_pos hk_pos hε)
    exact (abs_burgersCorrector_le hε hc₀ zero_le_one).trans
      ((mul_le_mul_of_nonneg_left hexp hCφ_nn).trans_eq (by dsimp [Cb]; ring))
  let cStar := (1 - Real.exp (-MU / ε₀)) / MU
  have hMU_pos : 0 < MU := lt_of_lt_of_le hη_pos hηM
  have hcStar_pos : 0 < cStar := div_pos (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hMU_pos) hε₀_pos))) hMU_pos
  let LT := (1 / η) * (1 + 1 / (cStar * η))
  let BT := 1 / (cStar * η)
  have hLT_pos : 0 < LT := by positivity
  let Cw : ℝ := 2 * (LT * CR + BT * Cb) + 1
  have hCw_pos : 0 < Cw := by positivity
  let ε₁ : ℝ := min ε₀ (1 / (2 * LT * Cw))
  have hε₁_pos : 0 < ε₁ := lt_min hε₀_pos (by positivity)
  let If : ℝ := ∫ s in (0 : ℝ)..1, |f s|
  have hIf_nn : 0 ≤ If := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  let κ₁ : ℝ := max Cw ((1 + If / ε₁ + MU) / ε₁)
  refine ⟨κ₁, lt_max_of_lt_left hCw_pos, ε₀, hε₀_pos, η, hη_pos, hU_neg, fun {ε} hε {u} hu ↦ ?_⟩
  let φ := burgersCorrector ε f
  let U : ℝ → ℝ := fun x ↦ u₀ x + φ x
  change ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x - U x| ≤ κ₁ * ε
  by_cases hle : ε ≤ ε₁
  · have hε_ε₀ : ε ≤ ε₀ := hle.trans (min_le_left _ _)
    let d₁U : ℝ → ℝ := fun x ↦ d₁u₀ x + deriv φ x
    have hφ_d1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt φ (deriv φ x) (Set.Icc 0 1) x :=
      fun x hx ↦ (((contDiffAt_burgersCorrector hε hc₀ hx.1).differentiableAt
        (by simp)).hasDerivAt).hasDerivWithinAt
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
      fun x hx ↦ (contDiffAt_burgersCorrector hε hc₀ hx.1).continuousAt.continuousWithinAt
    have hφ'_eq : Set.EqOn (deriv φ)
        (fun y ↦ (1 / ε) * (c₀ * φ y + (1 / 2 : ℝ) * (φ y) ^ 2)) (Set.Icc 0 1) := fun y hy ↦ by
      have hode := burgersCorrector_firstOrder_ode hε hc₀ hy.1
      field_simp [hε.ne']; linarith
    have hφ'_cont : ContinuousOn (deriv φ) (Set.Icc 0 1) :=
      (continuousOn_const.mul
        ((continuousOn_const.mul hφ_cont).add (continuousOn_const.mul (hφ_cont.pow 2)))).congr
        hφ'_eq
    have hU_d1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt U (d₁U x) (Set.Icc 0 1) x :=
      fun x hx ↦ (hasDerivWithinAt_burgersLimitSolB hf.continuousOn hf_int hx).add (hφ_d1 x hx)
    let rfn : ℝ → ℝ :=
      fun s ↦ -ε * d₂u₀ s + (u₀ s - c₀) * deriv φ s + φ s * d₁u₀ s
    have hr_cont : ContinuousOn rfn (Set.Icc 0 1) :=
      (((continuousOn_const.mul hd₂u₀_cont).add
        ((hu₀_cont.sub continuousOn_const).mul hφ'_cont)).add (hφ_cont.mul hd₁u₀_cont))
    let Rfn : ℝ → ℝ := fun x ↦ -∫ s in (1 : ℝ)..x, rfn s
    have hR_d1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Rfn (-rfn x) (Set.Icc 0 1) x :=
      fun x hx ↦ (hasDerivWithinAt_intervalIntegral_IccB hr_cont ⟨zero_le_one, le_rfl⟩ hx).neg
    have hR_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |Rfn x| ≤ CR * ε := fun x hx ↦ by
      have hrev : Rfn x = ∫ s in x..1, rfn s := (intervalIntegral.integral_symm 1 x).symm
      rw [hrev]
      have habs1 : |∫ s in x..1, rfn s| ≤ ∫ s in x..1, |rfn s| :=
        intervalIntegral.abs_integral_le_integral_abs hx.2
      have habs2 : (∫ s in x..1, |rfn s|) ≤ ∫ s in (0 : ℝ)..1, |rfn s| := by
        have hadj : (∫ s in (0 : ℝ)..x, |rfn s|) + (∫ s in x..1, |rfn s|) =
            ∫ s in (0 : ℝ)..1, |rfn s| :=
          intervalIntegral.integral_add_adjacent_intervals
            ((hr_cont.abs.mono (Set.uIcc_of_le hx.1 ▸ Set.Icc_subset_Icc_right hx.2))
              |>.intervalIntegrable)
            ((hr_cont.abs.mono (Set.uIcc_of_le hx.2 ▸ Set.Icc_subset_Icc_left hx.1))
              |>.intervalIntegrable)
        have hnn : 0 ≤ ∫ s in (0 : ℝ)..x, |rfn s| :=
          intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ abs_nonneg _
        linarith
      let gDom : ℝ → ℝ := fun s ↦ M₂ * ε + (L₀ * C'φ) * ((s / ε) * Real.exp (-k * s / ε)) +
        (L₀ * Cφ) * Real.exp (-k * s / ε)
      have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1, |rfn s| ≤ gDom s := fun s hs ↦ by
        have ht1 : |-ε * d₂u₀ s| ≤ M₂ * ε := by
          rw [abs_mul, abs_neg, abs_of_pos hε, mul_comm]; exact mul_le_mul_of_nonneg_right
            (hd₂u₀_bd s hs) hε.le
        have ht2 : |(u₀ s - c₀) * deriv φ s| ≤
            (L₀ * C'φ) * ((s / ε) * Real.exp (-k * s / ε)) := by
          rw [abs_mul]
          have hdφ : |deriv φ s| ≤ (C'φ / ε) * Real.exp (-k * s / ε) := by
            simpa [φ, c₀, u₀, Cφ, C'φ, k, neg_mul] using abs_deriv_burgersCorrector_le hε hc₀ hs.1
          exact (mul_le_mul (hu₀_lip s hs) hdφ (abs_nonneg _)
            (mul_nonneg hL₀_nn hs.1)).trans_eq (by ring)
        have ht3 : |φ s * d₁u₀ s| ≤ (L₀ * Cφ) * Real.exp (-k * s / ε) := by
          rw [abs_mul]
          have hφs : |φ s| ≤ Cφ * Real.exp (-k * s / ε) := by
            simpa [φ, c₀, u₀, Cφ, k, neg_mul] using abs_burgersCorrector_le hε hc₀ hs.1
          exact (mul_le_mul hφs (hd₁u₀_bd s hs) (abs_nonneg _)
            (mul_nonneg hCφ_nn (Real.exp_pos _).le)).trans_eq (by ring)
        have htri1 := abs_add_le (-ε * d₂u₀ s + (u₀ s - c₀) * deriv φ s) (φ s * d₁u₀ s)
        have htri2 := abs_add_le (-ε * d₂u₀ s) ((u₀ s - c₀) * deriv φ s)
        dsimp [rfn, gDom]; linarith
      have hi_g1 : IntervalIntegrable (fun _ : ℝ ↦ M₂ * ε) MeasureTheory.volume 0 1 :=
        continuous_const.intervalIntegrable 0 1
      have hi_g2 : IntervalIntegrable
          (fun s : ℝ ↦ (L₀ * C'φ) * ((s / ε) * Real.exp (-k * s / ε)))
          MeasureTheory.volume 0 1 :=
        (continuous_const.mul ((continuous_id.div_const ε).mul
          (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const ε))))
            |>.intervalIntegrable 0 1
      have hi_g3 : IntervalIntegrable (fun s : ℝ ↦ (L₀ * Cφ) * Real.exp (-k * s / ε))
          MeasureTheory.volume 0 1 :=
        (continuous_const.mul (Real.continuous_exp.comp
          ((continuous_const.mul continuous_id).div_const ε))).intervalIntegrable 0 1
      have hint_dom : (∫ s in (0 : ℝ)..1, |rfn s|) ≤ ∫ s in (0 : ℝ)..1, gDom s :=
        intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
          ((hr_cont.abs.mono (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
            Set.Subset.rfl)).intervalIntegrable)
          ((hi_g1.add hi_g2).add hi_g3) hpt
      have hg_eval : (∫ s in (0 : ℝ)..1, gDom s) ≤ CR * ε := by
        have hsplit1 := intervalIntegral.integral_add (hi_g1.add hi_g2) hi_g3
        have hsplit2 := intervalIntegral.integral_add hi_g1 hi_g2
        have hc1 : (∫ _ in (0 : ℝ)..1, M₂ * ε) = M₂ * ε := by simp
        have hc2 : (∫ s in (0 : ℝ)..1, (L₀ * C'φ) * ((s / ε) * Real.exp (-k * s / ε))) ≤
            (L₀ * C'φ) * (ε / k ^ 2) := by
          rw [intervalIntegral.integral_const_mul]
          exact mul_le_mul_of_nonneg_left (integral_mul_exp_neg_rate_le hk_pos hε) (by positivity)
        have hc3 : (∫ s in (0 : ℝ)..1, (L₀ * Cφ) * Real.exp (-k * s / ε)) ≤
            (L₀ * Cφ) * (ε / k) := by
          rw [intervalIntegral.integral_const_mul]
          exact mul_le_mul_of_nonneg_left (integral_exp_neg_rate_le hk_pos hε) (by positivity)
        have hhalg : M₂ * ε + (L₀ * C'φ) * (ε / k ^ 2) + (L₀ * Cφ) * (ε / k) = CR * ε := by
          dsimp [CR]; ring
        change (∫ s in (0 : ℝ)..1, ((M₂ * ε + (L₀ * C'φ) * ((s / ε) * Real.exp (-k * s / ε))) +
          (L₀ * Cφ) * Real.exp (-k * s / ε))) ≤ CR * ε
        linarith
      have h12 : |∫ s in x..1, rfn s| ≤ ∫ s in (0 : ℝ)..1, |rfn s| := habs1.trans habs2
      exact h12.trans (LE.le.trans hint_dom hg_eval)
    have hsmall : LT * (2 * (LT * (CR * ε) + BT * (Cb * ε))) ≤ 1 / 2 := by
      have h1 : 2 * (LT * (CR * ε) + BT * (Cb * ε)) ≤ Cw * ε := by dsimp [Cw]; linarith
      have h2 : LT * (Cw * ε) ≤ 1 / 2 := by
        have he1 : ε ≤ 1 / (2 * LT * Cw) := hle.trans (min_le_right _ _)
        calc
          LT * (Cw * ε) = (LT * Cw) * ε := by ring
          _ ≤ (LT * Cw) * (1 / (2 * LT * Cw)) :=
            mul_le_mul_of_nonneg_left he1 (mul_pos hLT_pos hCw_pos).le
          _ = 1 / 2 := by field_simp [hLT_pos.ne', hCw_pos.ne']
      exact (mul_le_mul_of_nonneg_left h1 hLT_pos.le).trans h2
    obtain ⟨w, hw_cd2, hw0, hw1, hw_bd, hw_ode⟩ := exists_volterra_remainder_sol
      hε hε_ε₀ hη_pos hηM hU_d1 (hd₁u₀_cont.add hφ'_cont)
      (fun x hx ↦ ⟨(abs_le.mp (hU_abs_all hε x hx)).1, hU_neg ⟨hε, hε_ε₀⟩ x hx⟩)
      hR_d1 hr_cont (mul_nonneg hCR_nn hε.le) (mul_nonneg hCb_nn hε.le)
      hR_bd (hb_all hε) hsmall
    have hUw_sol : IsBurgersSol ε f (fun x ↦ U x + w x) := by
      have hφ_cd2 : ContDiffOn ℝ 2 φ (Set.Icc 0 1) := fun x hx ↦
        ((contDiffAt_burgersCorrector hε hc₀ hx.1).of_le le_top).contDiffWithinAt
      have hU_cd2 : ContDiffOn ℝ 2 U (Set.Icc 0 1) := hu₀_cd2.add hφ_cd2
      rw [isBurgersSol_iff, isBurgersGeneralSol_iff]
      refine ⟨hU_cd2.add hw_cd2, fun x hx ↦ ?_, ?_, ?_⟩
      · obtain ⟨hdu₀, hddu₀⟩ := hasDerivAt_and_deriv2_of_contDiffOn_twoB hu₀_cd2 hx
        obtain ⟨hdφ, hddφ⟩ := hasDerivAt_and_deriv2_of_contDiffOn_twoB hφ_cd2 hx
        obtain ⟨hdw, hddw⟩ := hasDerivAt_and_deriv2_of_contDiffOn_twoB hw_cd2 hx
        have hd_sum : deriv (fun y ↦ U y + w y) x = deriv u₀ x + deriv φ x + deriv w x := by
          have h := ((hdu₀.fun_add hdφ).fun_add hdw).deriv
          simpa [U, add_assoc] using h
        have hdd_sum : iteratedDeriv 2 (fun y ↦ U y + w y) x =
            iteratedDeriv 2 u₀ x + iteratedDeriv 2 φ x + iteratedDeriv 2 w x := by
          have hev : deriv (fun y ↦ U y + w y) =ᶠ[nhds x]
              fun y ↦ (deriv u₀ y + deriv φ y) + deriv w y :=
            Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ by
              obtain ⟨h1, -⟩ := hasDerivAt_and_deriv2_of_contDiffOn_twoB hu₀_cd2 hy
              obtain ⟨h2, -⟩ := hasDerivAt_and_deriv2_of_contDiffOn_twoB hφ_cd2 hy
              obtain ⟨h3, -⟩ := hasDerivAt_and_deriv2_of_contDiffOn_twoB hw_cd2 hy
              exact ((h1.fun_add h2).fun_add h3).deriv
          rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
          exact ((hddu₀.fun_add hddφ).fun_add hddw).deriv
        have hd₁_eq : d₁u₀ x = deriv u₀ x :=
          ((hasDerivWithinAt_burgersLimitSolB hf.continuousOn hf_int
            (Set.Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv.symm
        have hd₂_eq : d₂u₀ x = iteratedDeriv 2 u₀ x := by
          dsimp only [d₂u₀]
          rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
          have hev1 : d₁u₀ =ᶠ[nhds x] deriv u₀ :=
            Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦
              ((hasDerivWithinAt_burgersLimitSolB hf.continuousOn hf_int
                (Set.Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)).deriv.symm
          rw [hev1.deriv_eq]
          exact hddu₀.deriv
        have hu₀_ode := burgersLimitSol_inviscid_ode hf.continuousOn hf_int hx
        have hφ_ode := burgersCorrector_secondOrder_ode hε hc₀ hx.1.le
        have hw_eq_ode := hw_ode x hx
        rw [burgersOp_apply, hd_sum, hdd_sum]
        dsimp only [d₁U, rfn, U, φ] at hw_eq_ode ⊢
        rw [hd₁_eq, hd₂_eq] at hw_eq_ode
        linarith
      · dsimp only [U, φ]
        rw [burgersCorrector_zero ε hc₀.ne, hw0]
        dsimp only [c₀, u₀]
        ring
      · dsimp only [U, φ]
        change burgersLimitSol f 1 + burgersCorrector ε f 1 + w 1 = -1
        rw [burgersLimitSol_one, hw1]
        ring
    have heq_u := eqOn_of_isBurgersGeneralSol hε hu hUw_sol
    intro x hx
    rw [heq_u x hx]
    have hsub : U x + w x - U x = w x := by ring
    change |U x + w x - U x| ≤ κ₁ * ε
    rw [hsub]
    have hw_le : |w x| ≤ Cw * ε :=
      (hw_bd x hx).trans (by dsimp [Cw]; linarith)
    exact hw_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le)
  · push Not at hle
    have heq_ex := eqOn_of_isBurgersGeneralSol hε hu
      (isBurgersSol_burgersExactSol hε hf.continuousOn)
    intro x hx
    rw [heq_ex x hx]
    have hex_bd : |burgersExactSol ε f x + 1| ≤ If / ε₁ :=
      (burgersExactSol_bound hε hf.continuousOn hx).trans
        (div_le_div_of_nonneg_left hIf_nn hε₁_pos hle.le)
    have hu_abs : |burgersExactSol ε f x| ≤ 1 + If / ε₁ := by
      have htri := abs_sub (burgersExactSol ε f x + 1) 1
      norm_num at htri; linarith
    have hdiff_abs : |burgersExactSol ε f x - (u₀ x + burgersCorrector ε f x)| ≤
        1 + If / ε₁ + MU := by
      linarith [abs_sub (burgersExactSol ε f x) (u₀ x + burgersCorrector ε f x),
        hU_abs_all hε x hx]
    have hscale : 1 + If / ε₁ + MU ≤ ((1 + If / ε₁ + MU) / ε₁) * ε := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hε₁_pos]
      exact mul_le_mul_of_nonneg_left hle.le (by positivity)
    exact hdiff_abs.trans (hscale.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le))

/-- **Nonlinear Boundary-Layer $L^2(0, 1)$ Convergence and Vanishing-Viscosity Limit**: for any
$f \in C^1([0, 1])$ satisfying $\int_1^x f(s)\,ds > -1/2$ on $[0, 1]$, there exists $\kappa > 0$
independent of $\varepsilon$ such that for every $\varepsilon > 0$ and every classical solution
$u^\varepsilon$ of `IsBurgersSol ε f u`,
$\|u^\varepsilon - (u^0 + \varphi)\|_{L^2(0,1)} \le \kappa\varepsilon$ and
$\|u^\varepsilon - u^0\|_{L^2(0,1)} \le \kappa\varepsilon^{1/2}$. -/
theorem exists_burgers_l2_convergence {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    (hf_int : ∀ x ∈ Set.Icc (0 : ℝ) 1, -(1 / 2 : ℝ) < ∫ s in (1 : ℝ)..x, f s) :
    ∃ κ > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {u : ℝ → ℝ}, IsBurgersSol ε f u →
      l2NormUnit (fun x ↦ u x - (burgersLimitSol f x + burgersCorrector ε f x)) ≤ κ * ε ∧
        l2NormUnit (fun x ↦ u x - burgersLimitSol f x) ≤ κ * ε ^ ((1 : ℝ) / 2) := by
  obtain ⟨κ₁, hκ₁_pos, -, -, -, -, -, hlinf⟩ := exists_burgers_linfty_convergence hf hf_int
  let u₀ := burgersLimitSol f
  let c₀ := u₀ 0
  have hc₀ : c₀ < 0 := burgersLimitSol_neg hf_int ⟨le_rfl, zero_le_one⟩
  have hu₀_cont : ContinuousOn u₀ (Set.Icc 0 1) :=
    (contDiffOn_one_burgersLimitSol hf.continuousOn hf_int).continuousOn
  obtain ⟨Mu₀', hMu₀'⟩ := isCompact_Icc.exists_bound_of_continuousOn hu₀_cont
  let Mu₀ : ℝ := max Mu₀' 0
  have hu₀_abs : ∀ x ∈ Set.Icc (0 : ℝ) 1, |u₀ x| ≤ Mu₀ := fun x hx ↦ by
    have h1 : |u₀ x| ≤ Mu₀' := by simpa [Real.norm_eq_abs] using hMu₀' x hx
    exact h1.trans (le_max_left _ _)
  let k : ℝ := -c₀
  have hk_pos : 0 < k := neg_pos.mpr hc₀
  let Cφ : ℝ := |2 * c₀ * (1 + c₀)| / min (1 - c₀) (-2 * c₀)
  have hCφ_nn : 0 ≤ Cφ :=
    div_nonneg (abs_nonneg _) (lt_min (by linarith) (by linarith)).le
  let C₂ : ℝ := Cφ / Real.sqrt (2 * k)
  let If : ℝ := ∫ s in (0 : ℝ)..1, |f s|
  have hIf_nn : 0 ≤ If := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  let Mbig : ℝ := 1 + If + Mu₀
  let κ : ℝ := max κ₁ (max (κ₁ + C₂) Mbig)
  refine ⟨κ, lt_max_of_lt_left hκ₁_pos, fun {ε} hε {u} hu ↦ ?_⟩
  have hu_cont : ContinuousOn u (Set.Icc 0 1) := hu.1.continuousOn
  have hφ_cont : ContinuousOn (burgersCorrector ε f) (Set.Icc 0 1) := fun x hx ↦
    (contDiffAt_burgersCorrector hε hc₀ hx.1).continuousAt.continuousWithinAt
  have hl2_corr : l2NormUnit (fun x ↦ u x - (u₀ x + burgersCorrector ε f x)) ≤ κ * ε := by
    refine (l2NormUnit_le_of_forall_abs_le (hu_cont.sub (hu₀_cont.add hφ_cont))
      (mul_nonneg hκ₁_pos.le hε.le) (hlinf hε hu)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le
  refine ⟨hl2_corr, ?_⟩
  by_cases hε1 : ε ≤ 1
  · have hφ_l2 : l2NormUnit (burgersCorrector ε f) ≤ C₂ * ε ^ ((1 : ℝ) / 2) := by
      have hsq : l2NormUnit (burgersCorrector ε f) ^ 2 ≤ (C₂ * ε ^ ((1 : ℝ) / 2)) ^ 2 := by
        rw [l2NormUnit_sq_eq_intervalIntegral hφ_cont]
        have hdom : ∀ x ∈ Set.Icc (0 : ℝ) 1,
            (burgersCorrector ε f x) ^ 2 ≤ Cφ ^ 2 * Real.exp (-((2 * k) * x / ε)) := fun x hx ↦ by
          have hp := pow_le_pow_left₀ (abs_nonneg _) (abs_burgersCorrector_le hε hc₀ hx.1) 2
          rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at hp
          have harg : (2 : ℕ) * (c₀ * x / ε) = -((2 * k) * x / ε) := by
            push_cast; dsimp [k]; ring
          rwa [harg] at hp
        have hi_rhs : IntervalIntegrable (fun x : ℝ ↦ Cφ ^ 2 * Real.exp (-((2 * k) * x / ε)))
            MeasureTheory.volume 0 1 :=
          (continuous_const.mul (Real.continuous_exp.comp
            (((continuous_const.mul continuous_id).div_const ε).neg))).intervalIntegrable 0 1
        have hint : (∫ x in (0 : ℝ)..1, (burgersCorrector ε f x) ^ 2) ≤
            Cφ ^ 2 * (ε / (2 * k)) := by
          refine (intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
            (((hφ_cont.pow 2).mono (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
              Set.Subset.rfl)).intervalIntegrable)
            hi_rhs
            (fun x hx ↦ by simpa [neg_div] using hdom x hx)).trans ?_
          rw [intervalIntegral.integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg Cφ)
          simpa [neg_mul, neg_div] using integral_exp_neg_rate_le (by linarith : 0 < 2 * k) hε
        have hrhs : Cφ ^ 2 * (ε / (2 * k)) = (C₂ * ε ^ ((1 : ℝ) / 2)) ^ 2 := by
          dsimp only [C₂]
          rw [mul_pow (Cφ / Real.sqrt (2 * k)), div_pow Cφ,
            Real.sq_sqrt (by linarith : 0 ≤ 2 * k),
            ← Real.rpow_natCast (ε ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hε.le]
          norm_num; ring
        exact hint.trans_eq hrhs
      rw [← Real.sqrt_sq (l2NormUnit_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ C₂ * _)]
      exact Real.sqrt_le_sqrt hsq
    have htri := l2NormUnit_add_le
      (memLp_unitInterval_of_continuousOn (hu_cont.sub (hu₀_cont.add hφ_cont)))
      (memLp_unitInterval_of_continuousOn hφ_cont)
    have htri' : l2NormUnit (fun x ↦ u x - u₀ x) ≤
        l2NormUnit (fun x ↦ u x - (u₀ x + burgersCorrector ε f x)) +
          l2NormUnit (burgersCorrector ε f) := by
      convert htri using 2
      ext x; dsimp [Pi.add_apply, Pi.sub_apply]; ring
    have hε_rpow : ε ≤ ε ^ ((1 : ℝ) / 2) := by
      have h1 := Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num : (1 : ℝ) / 2 ≤ 1)
      simpa using h1
    have hl2_corr1 : l2NormUnit (fun x ↦ u x - (u₀ x + burgersCorrector ε f x)) ≤
        κ₁ * ε ^ ((1 : ℝ) / 2) :=
      (l2NormUnit_le_of_forall_abs_le (hu_cont.sub (hu₀_cont.add hφ_cont))
        (mul_nonneg hκ₁_pos.le hε.le) (hlinf hε hu)).trans
        (mul_le_mul_of_nonneg_left hε_rpow hκ₁_pos.le)
    have hsum : κ₁ * ε ^ ((1 : ℝ) / 2) + C₂ * ε ^ ((1 : ℝ) / 2) ≤ κ * ε ^ ((1 : ℝ) / 2) := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hε.le _)
    exact htri'.trans ((add_le_add hl2_corr1 hφ_l2).trans hsum)
  · push Not at hε1
    have heq_ex := eqOn_of_isBurgersGeneralSol hε hu
      (isBurgersSol_burgersExactSol hε hf.continuousOn)
    have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x - u₀ x| ≤ Mbig := fun x hx ↦ by
      rw [heq_ex x hx]
      have hex_bd : |burgersExactSol ε f x + 1| ≤ If :=
        (burgersExactSol_bound hε hf.continuousOn hx).trans
          ((div_le_self hIf_nn hε1.le))
      have hu_abs : |burgersExactSol ε f x| ≤ 1 + If := by
        have htri := abs_sub (burgersExactSol ε f x + 1) 1
        norm_num at htri; linarith
      dsimp [Mbig]; linarith [abs_sub (burgersExactSol ε f x) (u₀ x), hu₀_abs x hx]
    have h1_le_rpow : 1 ≤ ε ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow hε1.le (by norm_num)
    have hl2_le : l2NormUnit (fun x ↦ u x - u₀ x) ≤ Mbig :=
      l2NormUnit_le_of_forall_abs_le (hu_cont.sub hu₀_cont) (by dsimp [Mbig]; positivity) hpt
    have hM_le_κ : Mbig ≤ κ := (le_max_right _ _).trans (le_max_right _ _)
    exact hl2_le.trans ((le_mul_of_one_le_right (by dsimp [Mbig]; positivity) h1_le_rpow).trans
      (mul_le_mul_of_nonneg_right hM_le_κ (Real.rpow_nonneg hε.le _)))

/-- Boundary-layer $L^2(0, 1)$ convergence and vanishing-viscosity limit specialized to the
canonical classical solution selector `burgersExactSol ε f`. -/
theorem exists_burgersExactSol_l2_convergence {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    (hf_int : ∀ x ∈ Set.Icc (0 : ℝ) 1, -(1 / 2 : ℝ) < ∫ s in (1 : ℝ)..x, f s) :
    ∃ κ > 0, ∀ {ε : ℝ}, 0 < ε →
      l2NormUnit (fun x ↦ burgersExactSol ε f x -
        (burgersLimitSol f x + burgersCorrector ε f x)) ≤ κ * ε ∧
      l2NormUnit (fun x ↦ burgersExactSol ε f x - burgersLimitSol f x) ≤
        κ * ε ^ ((1 : ℝ) / 2) := by
  obtain ⟨κ, hκ, hconv⟩ := exists_burgers_l2_convergence hf hf_int
  exact ⟨κ, hκ, fun hε ↦ hconv hε (isBurgersSol_burgersExactSol hε hf.continuousOn)⟩

/-- **Small-Viscosity Strict Negativity**: under $\int_1^x f(s)\,ds > -1/2$ on $[0, 1]$ for
$f \in C^1([0, 1])$, there exists $\varepsilon_0 > 0$ such that for all
$\varepsilon \in (0, \varepsilon_0]$ and $x \in [0, 1]$, `burgersExactSol ε f x < 0`. -/
theorem exists_burgersSol_neg_of_small_eps {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    (hf_int : ∀ x ∈ Set.Icc (0 : ℝ) 1, -(1 / 2 : ℝ) < ∫ s in (1 : ℝ)..x, f s) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc 0 ε₀, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      burgersExactSol ε f x < 0 := by
  obtain ⟨κ₁, hκ₁, ε₀, hε₀, η, hη, hU_neg, hlinf⟩ :=
    exists_burgers_linfty_convergence hf hf_int
  let εNeg : ℝ := min ε₀ (η / (2 * κ₁))
  refine ⟨εNeg, lt_min hε₀ (div_pos hη (by positivity)), fun ε hε x hx ↦ ?_⟩
  have h1 : burgersLimitSol f x + burgersCorrector ε f x ≤ -η :=
    hU_neg ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ x hx
  have h2 : |burgersExactSol ε f x - (burgersLimitSol f x + burgersCorrector ε f x)| ≤ κ₁ * ε :=
    hlinf hε.1 (isBurgersSol_burgersExactSol hε.1 hf.continuousOn) x hx
  have h3 : κ₁ * ε ≤ η / 2 := by
    have he := hε.2.trans (min_le_right _ _)
    calc
      κ₁ * ε ≤ κ₁ * (η / (2 * κ₁)) := mul_le_mul_of_nonneg_left he hκ₁.le
      _ = η / 2 := by field_simp [hκ₁.ne']
  linarith [(abs_le.mp h2).2]

/-- Smoothness (`ContDiff ℝ ⊤`) of the constant benchmark source $f \equiv -1$. -/
theorem contDiff_burgersBenchmarkSource : ContDiff ℝ ⊤ (fun _ : ℝ ↦ (-1 : ℝ)) :=
  contDiff_const

/-- Satisfaction of the inflow integral condition $\int_1^x (-1)\,ds = 1 - x > -1/2$ on $[0, 1]$
by the constant benchmark source $f \equiv -1$. -/
theorem burgers_inflow_cond_const_neg_one :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, -(1 / 2 : ℝ) < ∫ _ in (1 : ℝ)..x, (-1 : ℝ) := by
  intro x hx
  rw [intervalIntegral.integral_const, smul_eq_mul]
  linarith [hx.2]

/-- Explicit left inviscid value $u^0(0) = -\sqrt{3}$ for the constant benchmark $f \equiv -1$. -/
theorem burgersLimitSol_const_neg_one_zero :
    burgersLimitSol (fun _ : ℝ ↦ (-1 : ℝ)) 0 = -Real.sqrt 3 := by
  rw [burgersLimitSol_apply, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- Nondegeneracy $u^0(0) = -\sqrt{3} \ne -1$ of the boundary layer for $f \equiv -1$. -/
theorem burgersLimitSol_const_neg_one_zero_ne_neg_one :
    burgersLimitSol (fun _ : ℝ ↦ (-1 : ℝ)) 0 ≠ -1 := by
  rw [burgersLimitSol_const_neg_one_zero]
  intro h
  have hsq : (Real.sqrt 3) ^ 2 = (1 : ℝ) ^ 2 := by congr 1; linarith
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hsq
  norm_num at hsq

/-- Concrete instantiation of `exists_burgersExactSol_l2_convergence` on the constant benchmark
$f \equiv -1$. -/
theorem exists_burgers_l2_convergence_const_neg_one :
    ∃ κ > 0, ∀ {ε : ℝ}, 0 < ε →
      l2NormUnit (fun x ↦ burgersExactSol ε (fun _ ↦ -1) x -
        (burgersLimitSol (fun _ ↦ -1) x + burgersCorrector ε (fun _ ↦ -1) x)) ≤ κ * ε ∧
      l2NormUnit (fun x ↦ burgersExactSol ε (fun _ ↦ -1) x -
        burgersLimitSol (fun _ ↦ -1) x) ≤ κ * ε ^ ((1 : ℝ) / 2) :=
  exists_burgersExactSol_l2_convergence
    (contDiff_burgersBenchmarkSource.of_le le_top).contDiffOn
    burgers_inflow_cond_const_neg_one

end Papers.arxiv_2208_09145
