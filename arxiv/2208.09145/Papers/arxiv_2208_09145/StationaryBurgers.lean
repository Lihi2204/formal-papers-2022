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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2208_09145.ModifiedPINN

import PaperLib.Analysis.FixedPoint.SchaeferRetraction
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Stationary 1D Viscous Burgers' Equation: Well-Posedness and Boundary-Layer Corrector

This module formalizes the boundary-value problem, inviscid inflow limit, and nonlinear Riccati
boundary-layer corrector analysis for the stationary 1D viscous Burgers' equation in Subsection 3.2
of Gie, Hong, and Jung, *Semi-analytic PINN methods for singularly perturbed boundary value
problems* (`arXiv:2208.09145`), in Lean with standard axioms.

It establishes:

1. **Classical existence and global uniqueness for the stationary 1D viscous Burgers' BVP**:
   the nonlinear convection-diffusion operator `burgersOp` ($-\varepsilon u_{xx} + u u_x$), general
   two-point Dirichlet solution predicate `IsBurgersGeneralSol` ($u(0) = -\alpha$, $u(1) = -\beta$),
   symmetric unit negative boundary-value specialization `IsBurgersSol` ($u(0) = u(1) = -1$),
   unconditional global uniqueness `eqOn_of_isBurgersGeneralSol` for all $\varepsilon > 0$ and
   $\alpha, \beta \in \mathbb{R}$, and unconditional classical existence `exists_isBurgersSol`
   (together with canonical selector `burgersExactSol`) via Schaefer's fixed-point theorem and
   Arzelà–Ascoli compactness on $C([0, 1], \mathbb{R})$.
2. **Inviscid inflow limit and nonlinear Riccati boundary-layer corrector**:
   the explicit inviscid limit `burgersLimitSol` solving $u^0 u^0_x = f$ with $u^0(1) = -1$ under
   $\int_1^x f(s)\,ds > -1/2$ on $[0, 1]$, strict negativity `burgersLimitSol_neg`, $C^1$/$C^2$
   regularity (`contDiffOn_one_burgersLimitSol`, `contDiffOn_two_burgersLimitSol`), global
   uniqueness of the inviscid inflow problem (`eqOn_burgersLimitSol_of_inviscid_ode`), and the
   closed-form nonlinear boundary-layer corrector `burgersCorrector` solving both the first-order
   Riccati ODE (`burgersCorrector_firstOrder_ode`) and the second-order boundary-layer ODE
   (`burgersCorrector_secondOrder_ode`) on $[0, \infty)$ with exponential decay as $x \to \infty$.

## Main declarations

- `Papers.arxiv_2208_09145.burgersOp`, `Papers.arxiv_2208_09145.IsBurgersGeneralSol`,
  `Papers.arxiv_2208_09145.IsBurgersSol`, `Papers.arxiv_2208_09145.eqOn_of_isBurgersGeneralSol`,
  `Papers.arxiv_2208_09145.exists_isBurgersSol`, `Papers.arxiv_2208_09145.burgersExactSol`,
  `Papers.arxiv_2208_09145.isBurgersSol_burgersExactSol`,
  `Papers.arxiv_2208_09145.burgersExactSol_bound`:
  viscous Burgers' operator, classical Dirichlet BVP, global uniqueness, and Schaefer existence.
- `Papers.arxiv_2208_09145.burgersLimitSol`, `Papers.arxiv_2208_09145.burgersLimitSol_neg`,
  `Papers.arxiv_2208_09145.burgersLimitSol_one`,
  `Papers.arxiv_2208_09145.contDiffOn_one_burgersLimitSol`,
  `Papers.arxiv_2208_09145.contDiffOn_two_burgersLimitSol`,
  `Papers.arxiv_2208_09145.burgersLimitSol_inviscid_ode`,
  `Papers.arxiv_2208_09145.eqOn_burgersLimitSol_of_inviscid_ode`:
  inviscid inflow limit solution, regularity, and uniqueness.
- `Papers.arxiv_2208_09145.burgersCorrector`,
  `Papers.arxiv_2208_09145.min_le_burgersCorrector_denom`,
  `Papers.arxiv_2208_09145.contDiffAt_burgersCorrector`,
  `Papers.arxiv_2208_09145.burgersCorrector_zero`,
  `Papers.arxiv_2208_09145.burgersCorrector_firstOrder_ode`,
  `Papers.arxiv_2208_09145.burgersCorrector_secondOrder_ode`,
  `Papers.arxiv_2208_09145.tendsto_burgersCorrector_atTop`,
  `Papers.arxiv_2208_09145.abs_burgersCorrector_le`,
  `Papers.arxiv_2208_09145.abs_deriv_burgersCorrector_le`:
  nonlinear Riccati boundary-layer corrector, ODE identities, and exponential decay bounds.

## Source correspondence

From `ML_GHJ22.tex` (Subsection 3.2, lines 1299–1435):

- Equation `(3.8)`: `burgersOp`, `IsBurgersGeneralSol`, `IsBurgersSol`,
  `eqOn_of_isBurgersGeneralSol`, `exists_isBurgersSol`, `burgersExactSol`,
  `isBurgersSol_burgersExactSol`, `burgersExactSol_bound`.
- Equations `(3.9)`–`(3.12)`: `burgersLimitSol`, `burgersLimitSol_neg`,
  `burgersLimitSol_one`, `contDiffOn_one_burgersLimitSol`, `contDiffOn_two_burgersLimitSol`,
  `burgersLimitSol_inviscid_ode`, `eqOn_burgersLimitSol_of_inviscid_ode`.
- Equations `(3.13)`–`(3.15)`: `burgersCorrector`, `min_le_burgersCorrector_denom`,
  `contDiffAt_burgersCorrector`, `burgersCorrector_zero`, `burgersCorrector_firstOrder_ode`,
  `burgersCorrector_secondOrder_ode`, `tendsto_burgersCorrector_atTop`, `abs_burgersCorrector_le`,
  `abs_deriv_burgersCorrector_le`.

## Formalization notes

None in Equations `(3.8)`–`(3.15)` (see `Papers/arxiv_2208_09145/StationaryBurgersPINN.lean` and
`Papers/arxiv_2208_09145/README.md` `## Formalization Notes` for Equation `(3.26)`).
-/

@[expose] public section

namespace Papers.arxiv_2208_09145

open scoped BigOperators ContDiff Topology

/-! ### Private Calculus and Interval-Integral Helpers on $[0, 1]$ -/

private def clampUnit (x : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (min x 1), le_max_left 0 (min x 1), max_le zero_le_one (min_le_right x 1)⟩

private lemma continuous_clampUnit : Continuous clampUnit :=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

private lemma clampUnit_coe_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (clampUnit x : ℝ) = x := by simp [clampUnit, min_eq_left hx.2, max_eq_right hx.1]

private lemma clampUnit_eq_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    clampUnit x = ⟨x, hx⟩ := Subtype.ext (clampUnit_coe_of_mem hx)

private lemma continuous_comp_clampUnit {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1)) :
    Continuous (fun s : ℝ ↦ g (clampUnit s)) :=
  (hg.comp_continuous continuous_subtype_val fun t ↦ t.2).comp continuous_clampUnit

private lemma hasDerivAt_intervalIntegral_of_continuous {g : ℝ → ℝ} (hg : Continuous g)
    (a x : ℝ) : HasDerivAt (fun y ↦ ∫ s in a..y, g s) (g x) x :=
  (intervalIntegral.integral_hasStrictDerivAt_right (hg.intervalIntegrable a x)
    (hg.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x)) hg.continuousAt).hasDerivAt

private lemma hasDerivWithinAt_intervalIntegral_Icc {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun y ↦ ∫ s in a..y, g s) (g x) (Set.Icc 0 1) x := by
  let gExt : ℝ → ℝ := fun s ↦ g (clampUnit s)
  have hgExt : Continuous gExt := continuous_comp_clampUnit hg
  have hd : HasDerivWithinAt (fun y ↦ ∫ s in a..y, gExt s) (g x) (Set.Icc 0 1) x := by
    simpa [gExt, clampUnit_coe_of_mem hx] using
      (hasDerivAt_intervalIntegral_of_continuous hgExt a x).hasDerivWithinAt
  have hcongr : ∀ y ∈ Set.Icc (0 : ℝ) 1, (∫ s in a..y, g s) = ∫ s in a..y, gExt s :=
    fun y hy ↦ intervalIntegral.integral_congr fun s hs ↦ by
      simp [gExt, clampUnit_coe_of_mem (Set.uIcc_subset_Icc ha hy hs)]
  exact hd.congr hcongr (hcongr x hx)

private lemma contDiffOn_two_Icc_of_hasDerivWithinAt {u u' u'' : ℝ → ℝ}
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

private lemma deriv_and_iteratedDeriv_two_Ioo_of_hasDerivWithinAt {u u' u'' : ℝ → ℝ}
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

private lemma eq_left_of_hasDerivAt_zero_Ioo {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ 0 x) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    φ x = φ 0 := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos; · rfl
  obtain ⟨ξ, -, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) hx_pos
    (hcont.mono (Set.Icc_subset_Icc_right hx.2))
    (fun y hy ↦ hd y ⟨hy.1, lt_of_lt_of_le hy.2 hx.2⟩)
  rw [sub_zero, eq_comm, div_eq_zero_iff] at hslope
  exact sub_eq_zero.mp (hslope.resolve_right hx_pos.ne')

private lemma eq_right_of_hasDerivAt_zero_Ioo {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ 0 x) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    φ x = φ 1 := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt; · rfl
  obtain ⟨ξ, -, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) hx_lt
    (hcont.mono (Set.Icc_subset_Icc_left hx.1))
    (fun y hy ↦ hd y ⟨lt_of_le_of_lt hx.1 hy.1, hy.2⟩)
  rw [eq_comm, div_eq_zero_iff] at hslope
  exact (sub_eq_zero.mp (hslope.resolve_right (sub_ne_zero.mpr hx_lt.ne'))).symm

private lemma hasDerivAt_and_deriv2_of_contDiffOn_two {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 1)) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (iteratedDeriv 2 u x) x := by
  have hd1 := ((hu.differentiableOn (by decide)).differentiableAt
    (Icc_mem_nhds hx.1 hx.2)).hasDerivAt
  have hd2 := ((((hu.mono Set.Ioo_subset_Icc_self).deriv_of_isOpen (m := 1) isOpen_Ioo
    (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ⟨hd1, hd2⟩

/-! ### 1. Stationary 1D Viscous Burgers' Equation: Existence and Global Uniqueness -/

/-- Stationary 1D viscous Burgers differential operator
$-\varepsilon u_{xx}(x) + u(x) u_x(x)$. -/
noncomputable def burgersOp (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -ε * iteratedDeriv 2 u x + u x * deriv u x

/-- Definitional unfolding of `burgersOp`. -/
lemma burgersOp_def (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    burgersOp ε u x = -ε * iteratedDeriv 2 u x + u x * deriv u x := rfl

/-- Pointwise evaluation of `burgersOp`. -/
@[simp, grind =]
lemma burgersOp_apply (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    burgersOp ε u x = -ε * iteratedDeriv 2 u x + u x * deriv u x := rfl

/-- Classical $C^2([0, 1])$ solution predicate for the general stationary 1D viscous Burgers'
boundary value problem $-\varepsilon u_{xx} + u u_x = f$ on $(0, 1)$ with $u(0) = -\alpha$ and
$u(1) = -\beta$. -/
def IsBurgersGeneralSol (ε α β : ℝ) (f u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, burgersOp ε u x = f x) ∧
    u 0 = -α ∧ u 1 = -β

/-- Definitional unfolding of `IsBurgersGeneralSol`. -/
lemma isBurgersGeneralSol_def (ε α β : ℝ) (f u : ℝ → ℝ) :
    IsBurgersGeneralSol ε α β f u ↔
      ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, burgersOp ε u x = f x) ∧
        u 0 = -α ∧ u 1 = -β := Iff.rfl

/-- Logical characterization of `IsBurgersGeneralSol`. -/
@[simp, grind =]
lemma isBurgersGeneralSol_iff (ε α β : ℝ) (f u : ℝ → ℝ) :
    IsBurgersGeneralSol ε α β f u ↔
      ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, burgersOp ε u x = f x) ∧
        u 0 = -α ∧ u 1 = -β := Iff.rfl

/-- Classical $C^2([0, 1])$ solution predicate for the stationary 1D viscous Burgers' boundary
value problem with symmetric unit negative boundary values $\alpha = \beta = 1$, i.e.
$u(0) = u(1) = -1$. -/
def IsBurgersSol (ε : ℝ) (f u : ℝ → ℝ) : Prop :=
  IsBurgersGeneralSol ε 1 1 f u

/-- Definitional unfolding of `IsBurgersSol`. -/
lemma isBurgersSol_def (ε : ℝ) (f u : ℝ → ℝ) :
    IsBurgersSol ε f u ↔ IsBurgersGeneralSol ε 1 1 f u := Iff.rfl

/-- Logical characterization of `IsBurgersSol`. -/
@[simp, grind =]
lemma isBurgersSol_iff (ε : ℝ) (f u : ℝ → ℝ) :
    IsBurgersSol ε f u ↔ IsBurgersGeneralSol ε 1 1 f u := Iff.rfl

/-- **Global Uniqueness for the Stationary 1D Viscous Burgers' BVP**: for any $\varepsilon > 0$,
$\alpha, \beta \in \mathbb{R}$, and $f : \mathbb{R} \to \mathbb{R}$, any two classical solutions
$u_1, u_2$ of `IsBurgersGeneralSol ε α β f` agree identically on $[0, 1]$. -/
theorem eqOn_of_isBurgersGeneralSol {ε α β : ℝ} (hε : 0 < ε) {f u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsBurgersGeneralSol ε α β f u₁) (hu₂ : IsBurgersGeneralSol ε α β f u₂) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, u₁ x = u₂ x := by
  rcases hu₁ with ⟨hcd₁, hode₁, h0₁, h1₁⟩
  rcases hu₂ with ⟨hcd₂, hode₂, h0₂, h1₂⟩
  let z : ℝ → ℝ := fun x ↦ u₁ x - u₂ x
  let m : ℝ → ℝ := fun x ↦ (u₁ x + u₂ x) / 2
  have hz_cd : ContDiffOn ℝ 2 z (Set.Icc 0 1) := hcd₁.sub hcd₂
  have hm_cont : ContinuousOn m (Set.Icc 0 1) :=
    (hcd₁.continuousOn.add hcd₂.continuousOn).div_const 2
  let dz : ℝ → ℝ := derivWithin z (Set.Icc 0 1)
  have hdz_cont : ContinuousOn dz (Set.Icc 0 1) :=
    hz_cd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one)
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  let Φ : ℝ → ℝ := fun x ↦ -ε * dz x + m x * z x
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 1) :=
    (continuousOn_const.mul hdz_cont).add (hm_cont.mul hz_cd.continuousOn)
  have hΦ_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Φ 0 x := fun x hx ↦ by
    obtain ⟨hd₁, hdd₁⟩ := hasDerivAt_and_deriv2_of_contDiffOn_two hcd₁ hx
    obtain ⟨hd₂, hdd₂⟩ := hasDerivAt_and_deriv2_of_contDiffOn_two hcd₂ hx
    have hev_dz : dz =ᶠ[nhds x] fun y ↦ deriv u₁ y - deriv u₂ y :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ by
        obtain ⟨hdy₁, -⟩ := hasDerivAt_and_deriv2_of_contDiffOn_two hcd₁ hy
        obtain ⟨hdy₂, -⟩ := hasDerivAt_and_deriv2_of_contDiffOn_two hcd₂ hy
        dsimp only [dz]
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2), (hdy₁.fun_sub hdy₂).deriv]
    have hd_dz := (hdd₁.fun_sub hdd₂).congr_of_eventuallyEq hev_dz
    convert ((hd_dz.const_mul (-ε)).add
      (((hd₁.fun_add hd₂).div_const 2).mul (hd₁.fun_sub hd₂))) using 1
    have eq1 := hode₁ x hx; have eq2 := hode₂ x hx
    simp only [burgersOp_apply] at eq1 eq2
    linarith
  let C : ℝ := Φ 0
  have hΦ_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, Φ x = C :=
    fun x hx ↦ eq_left_of_hasDerivAt_zero_Ioo hΦ_cont hΦ_deriv hx
  let mExt : ℝ → ℝ := fun s ↦ m (clampUnit s)
  have hmExt : Continuous mExt := continuous_comp_clampUnit hm_cont
  let E : ℝ → ℝ := fun x ↦ Real.exp (-(∫ s in (0 : ℝ)..x, mExt s) / ε)
  have hE_deriv : ∀ x : ℝ, HasDerivAt E (-(mExt x / ε) * E x) x := fun x ↦ by
    convert (((hasDerivAt_intervalIntegral_of_continuous hmExt 0 x).neg).div_const ε).exp using 1
    dsimp [E]; ring
  have hE_cont : Continuous E := continuous_iff_continuousAt.mpr fun x ↦ (hE_deriv x).continuousAt
  let ψ : ℝ → ℝ := fun x ↦ E x * z x + (C / ε) * ∫ s in (0 : ℝ)..x, E s
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
    (hE_cont.continuousOn.mul hz_cd.continuousOn).add (continuousOn_const.mul fun x _ ↦
      (hasDerivAt_intervalIntegral_of_continuous hE_cont 0 x).continuousAt.continuousWithinAt)
  have hψ_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ 0 x := fun x hx ↦ by
    have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
    obtain ⟨hd₁, -⟩ := hasDerivAt_and_deriv2_of_contDiffOn_two hcd₁ hx
    obtain ⟨hd₂, -⟩ := hasDerivAt_and_deriv2_of_contDiffOn_two hcd₂ hx
    have hd_z : HasDerivAt z (dz x) x := by
      dsimp only [dz]
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), (hd₁.fun_sub hd₂).deriv]
      exact hd₁.fun_sub hd₂
    convert (((hE_deriv x).mul hd_z).add
      ((hasDerivAt_intervalIntegral_of_continuous hE_cont 0 x).const_mul (C / ε))) using 1
    have hΦx : -ε * dz x + m x * z x = C := hΦ_eq x hx_Icc
    have hm_eq : mExt x = m x := by simp [mExt, clampUnit_coe_of_mem hx_Icc]
    have hlin : -(m x * z x) + ε * dz x + C = 0 := by linarith
    rw [hm_eq]
    calc
      (0 : ℝ) = (E x / ε) * (-(m x * z x) + ε * dz x + C) := by rw [hlin, mul_zero]
      _ = -(m x / ε) * E x * z x + E x * dz x + C / ε * E x := by field_simp [hε.ne']
  have hz0 : z 0 = 0 := by dsimp [z]; rw [h0₁, h0₂, sub_self]
  have hz1 : z 1 = 0 := by dsimp [z]; rw [h1₁, h1₂, sub_self]
  have hψ_all : ∀ x ∈ Set.Icc (0 : ℝ) 1, ψ x = 0 := fun x hx ↦
    (eq_left_of_hasDerivAt_zero_Ioo hψ_cont hψ_deriv hx).trans (by simp [ψ, hz0])
  have hψ1 : (C / ε) * ∫ s in (0 : ℝ)..1, E s = 0 := by
    simpa [ψ, hz1] using hψ_all 1 ⟨zero_le_one, le_rfl⟩
  have hE_int_pos : 0 < ∫ s in (0 : ℝ)..1, E s :=
    intervalIntegral.integral_pos zero_lt_one hE_cont.continuousOn
      (fun _ _ ↦ (Real.exp_pos _).le) ⟨0, ⟨le_rfl, zero_le_one⟩, Real.exp_pos _⟩
  have hC0 : C / ε = 0 := (mul_eq_zero.mp hψ1).resolve_right hE_int_pos.ne'
  intro x hx
  have hEz : E x * z x = 0 := by simpa [ψ, hC0] using hψ_all x hx
  exact sub_eq_zero.mp ((mul_eq_zero.mp hEz).resolve_left (Real.exp_pos _).ne')

private lemma sq_integral_abs_le_integral_sq {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ s in (0 : ℝ)..1, |g s|) ^ 2 ≤ ∫ s in (0 : ℝ)..1, (g s) ^ 2 := by
  let A : ℝ := ∫ s in (0 : ℝ)..1, |g s|
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..1, (|g s| - A) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hfun : (fun s : ℝ ↦ (|g s| - A) ^ 2) = fun s ↦ ((g s) ^ 2 - 2 * A * |g s|) + A ^ 2 := by
    ext s; have hs : |g s| ^ 2 = (g s) ^ 2 := sq_abs (g s); ring_nf; linarith
  have hi1 : IntervalIntegrable (fun s ↦ (g s) ^ 2) MeasureTheory.volume 0 1 :=
    (hg.pow 2).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun s ↦ 2 * A * |g s|) MeasureTheory.volume 0 1 :=
    (continuous_const.mul hg.abs).intervalIntegrable 0 1
  have hadd := intervalIntegral.integral_add (hi1.sub hi2)
    (continuous_const.intervalIntegrable 0 1 :
      IntervalIntegrable (fun _ ↦ A ^ 2) MeasureTheory.volume 0 1)
  have hsub := intervalIntegral.integral_sub hi1 hi2
  have hcm : (∫ s in (0 : ℝ)..1, 2 * A * |g s|) = 2 * A * ∫ s in (0 : ℝ)..1, |g s| :=
    intervalIntegral.integral_const_mul (2 * A) _
  have hcst : (∫ _ in (0 : ℝ)..1, A ^ 2) = A ^ 2 := by simp
  rw [hfun] at hnonneg
  change 0 ≤ ∫ s in (0 : ℝ)..1, (((g s) ^ 2 - 2 * A * |g s|) + A ^ 2) at hnonneg
  nlinarith [show A = ∫ s in (0 : ℝ)..1, |g s| from rfl]

/-- **Global Classical Existence for the Stationary 1D Viscous Burgers' BVP**: for every
$\varepsilon > 0$ and $f$ continuous on $[0, 1]$, there exists a classical solution $u$ of
`IsBurgersSol ε f u` satisfying the uniform $L^1$-data estimate
$|u(x) + 1| \le \frac{1}{\varepsilon}\int_0^1 |f(s)|\,ds$ on $[0, 1]$. -/
theorem exists_isBurgersSol {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ u : ℝ → ℝ, IsBurgersSol ε f u ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x + 1| ≤ (∫ s in (0 : ℝ)..1, |f s|) / ε := by
  let fExt : ℝ → ℝ := fun s ↦ f (clampUnit s)
  have hfExt : Continuous fExt := continuous_comp_clampUnit hf
  let If : ℝ := ∫ s in (0 : ℝ)..1, |f s|
  have hIf_eq : If = ∫ s in (0 : ℝ)..1, |fExt s| :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs; simp [fExt, clampUnit_coe_of_mem hs]
  have hIf_nn : 0 ≤ If := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  let R : ℝ := If / ε
  have hR_nn : 0 ≤ R := div_nonneg hIf_nn hε.le
  let G : ℝ → ℝ := fun x ↦ -∫ s in (0 : ℝ)..x, fExt s
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (-fExt x) x :=
    fun x ↦ (hasDerivAt_intervalIntegral_of_continuous hfExt 0 x).neg
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun x ↦ (hG_deriv x).continuousAt
  have hG_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |G x| ≤ If := fun x hx ↦ by
    dsimp [G]; rw [abs_neg, hIf_eq]
    have h1 : |∫ s in (0 : ℝ)..x, fExt s| ≤ ∫ s in (0 : ℝ)..x, |fExt s| :=
      intervalIntegral.abs_integral_le_integral_abs hx.1
    have hadj : (∫ s in (0 : ℝ)..x, |fExt s|) + (∫ s in x..1, |fExt s|) =
        ∫ s in (0 : ℝ)..1, |fExt s| :=
      intervalIntegral.integral_add_adjacent_intervals
        (hfExt.abs.intervalIntegrable 0 x) (hfExt.abs.intervalIntegrable x 1)
    have hrem : 0 ≤ ∫ s in x..1, |fExt s| :=
      intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ abs_nonneg _
    linarith
  let q : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ → ℝ :=
    fun v s ↦ (1 / 2 : ℝ) * (v (clampUnit s) - 1) ^ 2 + G s
  have hq_cont : ∀ v, Continuous (q v) := fun v ↦
    (continuous_const.mul
      (((v.continuous.comp continuous_clampUnit).sub continuous_const).pow 2)).add hG_cont
  let mBar : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ := fun v ↦ ∫ τ in (0 : ℝ)..1, q v τ
  let W : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ → ℝ :=
    fun v x ↦ (1 / ε) * ∫ s in (0 : ℝ)..x, (q v s - mBar v)
  have hW_deriv : ∀ v x, HasDerivAt (W v) ((1 / ε) * (q v x - mBar v)) x := fun v x ↦
    (hasDerivAt_intervalIntegral_of_continuous ((hq_cont v).sub continuous_const) 0 x).const_mul _
  have hW_cont : ∀ v, Continuous (W v) := fun v ↦
    continuous_iff_continuousAt.mpr fun x ↦ (hW_deriv v x).continuousAt
  have hW0 : ∀ v, W v 0 = 0 := fun v ↦ by simp [W]
  have hW1 : ∀ v, W v 1 = 0 := fun v ↦ by
    dsimp [W]
    rw [intervalIntegral.integral_sub ((hq_cont v).intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1), intervalIntegral.integral_const]
    simp [mBar]
  let V : C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ) :=
    fun v ↦ ⟨fun t ↦ W v t.1, (hW_cont v).comp continuous_subtype_val⟩
  have hS : SchaeferBounded V R := by
    rw [schaeferBounded_iff]
    intro v θ hθ0 hθ1 hv
    let w : ℝ → ℝ := fun x ↦ θ * W v x
    let dw : ℝ → ℝ := fun x ↦ (θ / ε) * (q v x - mBar v)
    have hw_deriv : ∀ x : ℝ, HasDerivAt w (dw x) x := fun x ↦ by
      convert (hW_deriv v x).const_mul θ using 1; dsimp [dw]; ring
    have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun x ↦ (hw_deriv x).continuousAt
    have hdw_cont : Continuous dw := continuous_const.mul ((hq_cont v).sub continuous_const)
    have hw0 : w 0 = 0 := by simp [w, hW0]
    have hw1 : w 1 = 0 := by simp [w, hW1]
    have hv_eq : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) 1), v ⟨s, hs⟩ = w s := fun s hs ↦
      congrArg (fun g : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ g ⟨s, hs⟩) hv
    let dwSm : ℝ → ℝ := fun x ↦ (θ / ε) * ((1 / 2 : ℝ) * (w x - 1) ^ 2 + G x - mBar v)
    have hdwSm_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, dwSm s = dw s := fun s hs ↦ by
      dsimp [dwSm, dw, q]; rw [clampUnit_eq_of_mem hs, hv_eq s hs]
    have hdwSm_deriv : ∀ x : ℝ,
        HasDerivAt dwSm ((θ / ε) * ((w x - 1) * dw x - fExt x)) x := fun x ↦ by
      have hsq : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * (w y - 1) ^ 2) ((w x - 1) * dw x) x := by
        convert (((hw_deriv x).sub_const 1).pow 2).const_mul (1 / 2 : ℝ) using 1; ring
      exact ((hsq.add (hG_deriv x)).sub_const (mBar v)).const_mul (θ / ε)
    let H : ℝ → ℝ := fun x ↦ -ε * dwSm x * w x + θ * ((w x) ^ 3 / 3 - (w x) ^ 2 / 2)
    have hH_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt H (-ε * (dw x) ^ 2 + θ * fExt x * w x) x := fun x hx ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hx
      have h1 := ((hdwSm_deriv x).const_mul (-ε)).mul (hw_deriv x)
      have hp3 : HasDerivAt (fun y ↦ (w y) ^ 3 / 3) ((w x) ^ 2 * dw x) x := by
        convert ((hw_deriv x).pow 3).div_const 3 using 1; ring
      have hp2 : HasDerivAt (fun y ↦ (w y) ^ 2 / 2) (w x * dw x) x := by
        convert ((hw_deriv x).pow 2).div_const 2 using 1; ring
      convert h1.add ((hp3.sub hp2).const_mul θ) using 1
      rw [hdwSm_eq x hx]; field_simp [hε.ne']; ring
    have hi_dw2 : IntervalIntegrable (fun s ↦ (-ε) * (dw s) ^ 2) MeasureTheory.volume 0 1 :=
      (continuous_const.mul (hdw_cont.pow 2)).intervalIntegrable 0 1
    have hi_fw : IntervalIntegrable (fun s ↦ θ * fExt s * w s) MeasureTheory.volume 0 1 :=
      ((continuous_const.mul hfExt).mul hw_cont).intervalIntegrable 0 1
    have hH_int : (∫ s in (0 : ℝ)..1, ((-ε) * (dw s) ^ 2 + θ * fExt s * w s)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (hi_dw2.add hi_fw)]
      simp [H, hw0, hw1]
    have henergy : ε * (∫ s in (0 : ℝ)..1, (dw s) ^ 2) =
        ∫ s in (0 : ℝ)..1, θ * fExt s * w s := by
      have hsplit := intervalIntegral.integral_add hi_dw2 hi_fw
      have hcm : (∫ s in (0 : ℝ)..1, (-ε) * (dw s) ^ 2) = (-ε) * ∫ s in (0 : ℝ)..1, (dw s) ^ 2 :=
        intervalIntegral.integral_const_mul (-ε) _
      linarith
    have hrhs_le : (∫ s in (0 : ℝ)..1, θ * fExt s * w s) ≤ If * ‖v‖ := by
      rw [hIf_eq, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on zero_le_one
        (((continuous_const.mul hfExt).mul hw_cont).intervalIntegrable 0 1)
        ((hfExt.abs.mul continuous_const).intervalIntegrable 0 1) fun s hs ↦ ?_
      have hws : |w s| ≤ ‖v‖ := by
        rw [← hv_eq s hs, ← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm v ⟨s, hs⟩
      have hprod : θ * fExt s * w s ≤ |fExt s| * |w s| := by
        calc
          θ * fExt s * w s ≤ |θ * fExt s * w s| := le_abs_self _
          _ = θ * (|fExt s| * |w s|) := by rw [abs_mul, abs_mul, abs_of_nonneg hθ0, mul_assoc]
          _ ≤ 1 * (|fExt s| * |w s|) :=
            mul_le_mul_of_nonneg_right hθ1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = |fExt s| * |w s| := one_mul _
      exact hprod.trans (mul_le_mul_of_nonneg_left hws (abs_nonneg _))
    let A : ℝ := ∫ s in (0 : ℝ)..1, |dw s|
    have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
    have hv_le_A : ‖v‖ ≤ A := by
      refine (ContinuousMap.norm_le v hA_nn).mpr fun t ↦ ?_
      rw [Real.norm_eq_abs, hv_eq t.1 t.2]
      have hftc : w t.1 = ∫ s in (0 : ℝ)..t.1, dw s := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ hw_deriv s) (hdw_cont.intervalIntegrable 0 t.1)
        linarith [hw0]
      rw [hftc]
      have h1 : |∫ s in (0 : ℝ)..t.1, dw s| ≤ ∫ s in (0 : ℝ)..t.1, |dw s| :=
        intervalIntegral.abs_integral_le_integral_abs t.2.1
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hdw_cont.abs.intervalIntegrable 0 t.1) (hdw_cont.abs.intervalIntegrable t.1 1)
      have hrem : 0 ≤ ∫ s in t.1..1, |dw s| :=
        intervalIntegral.integral_nonneg t.2.2 fun _ _ ↦ abs_nonneg _
      dsimp [A]; linarith
    have hv_sq : ‖v‖ ^ 2 ≤ ∫ s in (0 : ℝ)..1, (dw s) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg v) hv_le_A 2).trans (sq_integral_abs_le_integral_sq hdw_cont)
    have hsq_bound : ε * ‖v‖ ^ 2 ≤ If * ‖v‖ := by
      linarith [mul_le_mul_of_nonneg_left hv_sq hε.le]
    have hdiv : ‖v‖ ^ 2 ≤ R * ‖v‖ := by
      dsimp [R]; rw [div_mul_eq_mul_div, le_div_iff₀ hε]; linarith
    by_contra hlt; push Not at hlt; nlinarith [norm_nonneg v]
  have hV_cont : Continuous V := by
    rw [Metric.continuous_iff]
    intro v₀ δ hδ
    let C₀ : ℝ := (2 * ‖v₀‖ + 3) / ε + 1
    have hC₀_pos : 0 < C₀ := by positivity
    refine ⟨min 1 (δ / C₀), lt_min zero_lt_one (div_pos hδ hC₀_pos), fun v hv ↦ ?_⟩
    have hv1 : dist v v₀ < 1 := lt_of_lt_of_le hv (min_le_left _ _)
    have hv2 : dist v v₀ < δ / C₀ := lt_of_lt_of_le hv (min_le_right _ _)
    have hv_norm : ‖v‖ ≤ ‖v₀‖ + 1 := by
      have hd : ‖v - v₀‖ < 1 := by rwa [← dist_eq_norm]
      have htri := norm_add_le (v - v₀) v₀; rw [sub_add_cancel] at htri; linarith
    have hq_diff : ∀ s : ℝ, |q v s - q v₀ s| ≤ ((2 * ‖v₀‖ + 3) / 2) * dist v v₀ := fun s ↦ by
      have hpt : |v (clampUnit s) - v₀ (clampUnit s)| ≤ dist v v₀ := by
        rw [dist_eq_norm, ← Real.norm_eq_abs]
        exact ContinuousMap.norm_coe_le_norm (v - v₀) (clampUnit s)
      have hsum : |v (clampUnit s) + v₀ (clampUnit s) - 2| ≤ 2 * ‖v₀‖ + 3 := by
        have h1 : |v (clampUnit s)| ≤ ‖v‖ := by
          rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm v (clampUnit s)
        have h2 : |v₀ (clampUnit s)| ≤ ‖v₀‖ := by
          rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm v₀ (clampUnit s)
        have htri1 := abs_sub (v (clampUnit s) + v₀ (clampUnit s)) 2
        have htri2 := abs_add_le (v (clampUnit s)) (v₀ (clampUnit s))
        norm_num at htri1; linarith
      have hid : q v s - q v₀ s =
          (1 / 2 : ℝ) * (v (clampUnit s) + v₀ (clampUnit s) - 2) *
            (v (clampUnit s) - v₀ (clampUnit s)) := by dsimp [q]; ring
      rw [hid, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc
        (1 / 2 : ℝ) * |v (clampUnit s) + v₀ (clampUnit s) - 2| *
            |v (clampUnit s) - v₀ (clampUnit s)|
          ≤ (1 / 2 : ℝ) * (2 * ‖v₀‖ + 3) * dist v v₀ := by gcongr
        _ = ((2 * ‖v₀‖ + 3) / 2) * dist v v₀ := by ring
    have hm_diff : |mBar v - mBar v₀| ≤ ((2 * ‖v₀‖ + 3) / 2) * dist v v₀ := by
      dsimp [mBar]
      rw [← intervalIntegral.integral_sub ((hq_cont v).intervalIntegrable 0 1)
        ((hq_cont v₀).intervalIntegrable 0 1)]
      exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
        ((intervalIntegral.integral_mono_on zero_le_one
          (((hq_cont v).sub (hq_cont v₀)).abs.intervalIntegrable 0 1)
          (continuous_const.intervalIntegrable 0 1) fun s _ ↦ hq_diff s).trans (by simp))
    rw [dist_eq_norm]
    have hV_le : ‖V v - V v₀‖ ≤ ((2 * ‖v₀‖ + 3) / ε) * dist v v₀ := by
      refine (ContinuousMap.norm_le (V v - V v₀) (by positivity)).mpr fun t ↦ ?_
      change |W v t.1 - W v₀ t.1| ≤ ((2 * ‖v₀‖ + 3) / ε) * dist v v₀
      have hsub_W : W v t.1 - W v₀ t.1 =
          (1 / ε) * ∫ s in (0 : ℝ)..t.1, ((q v s - mBar v) - (q v₀ s - mBar v₀)) := by
        dsimp [W]; rw [← mul_sub]; congr 1
        exact (intervalIntegral.integral_sub
          (((hq_cont v).sub continuous_const).intervalIntegrable 0 t.1)
          (((hq_cont v₀).sub continuous_const).intervalIntegrable 0 t.1)).symm
      rw [hsub_W, abs_mul, abs_of_pos (one_div_pos.mpr hε)]
      have hstep : ∀ s, |(q v s - mBar v) - (q v₀ s - mBar v₀)| ≤
          (2 * ‖v₀‖ + 3) * dist v v₀ := fun s ↦ by
        have heq : (q v s - mBar v) - (q v₀ s - mBar v₀) =
            (q v s - q v₀ s) - (mBar v - mBar v₀) := by ring
        rw [heq]; linarith [abs_sub (q v s - q v₀ s) (mBar v - mBar v₀), hq_diff s]
      have hint_le : |∫ s in (0 : ℝ)..t.1, ((q v s - mBar v) - (q v₀ s - mBar v₀))| ≤
          (2 * ‖v₀‖ + 3) * dist v v₀ :=
        (intervalIntegral.abs_integral_le_integral_abs t.2.1).trans
          ((intervalIntegral.integral_mono_on t.2.1
            ((((hq_cont v).sub continuous_const).sub
              ((hq_cont v₀).sub continuous_const)).abs.intervalIntegrable 0 t.1)
            (continuous_const.intervalIntegrable 0 t.1) fun s _ ↦ hstep s).trans <| by
              rw [intervalIntegral.integral_const, smul_eq_mul]
              exact mul_le_of_le_one_left (by positivity) (by linarith [t.2.2]))
      calc
        (1 / ε) * |∫ s in (0 : ℝ)..t.1, ((q v s - mBar v) - (q v₀ s - mBar v₀))|
          ≤ (1 / ε) * ((2 * ‖v₀‖ + 3) * dist v v₀) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = ((2 * ‖v₀‖ + 3) / ε) * dist v v₀ := by ring
    exact (hV_le.trans (mul_le_mul_of_nonneg_right (by dsimp [C₀]; linarith) dist_nonneg)).trans_lt
      ((lt_div_iff₀' hC₀_pos).mp hv2)
  let B : Set C(Set.Icc (0 : ℝ) 1, ℝ) := Metric.closedBall 0 (R + 1)
  let Mq : ℝ := (1 / 2 : ℝ) * (R + 2) ^ 2 + If
  have hMq_nn : 0 ≤ Mq := by positivity
  have hq_B : ∀ v ∈ B, ∀ s ∈ Set.Icc (0 : ℝ) 1, |q v s| ≤ Mq := fun v hv s hs ↦ by
    have hv_le : ‖v‖ ≤ R + 1 := mem_closedBall_zero_iff.mp hv
    have h1 : |v (clampUnit s)| ≤ ‖v‖ := by
      rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm v (clampUnit s)
    have hvs : |v (clampUnit s) - 1| ≤ R + 2 := by
      have htri := abs_sub (v (clampUnit s)) 1; norm_num at htri; linarith
    have hsq : (v (clampUnit s) - 1) ^ 2 ≤ (R + 2) ^ 2 := by
      rw [← sq_abs (v (clampUnit s) - 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hvs 2
    have htri := abs_add_le ((1 / 2 : ℝ) * (v (clampUnit s) - 1) ^ 2) (G s)
    rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * (v (clampUnit s) - 1) ^ 2)] at htri
    dsimp [q, Mq]; linarith [hG_bound s hs]
  let LV : ℝ := (2 * Mq) / ε
  have hLV_nn : 0 ≤ LV := by positivity
  have hW'_B : ∀ v ∈ B, ∀ s ∈ Set.Icc (0 : ℝ) 1, |(1 / ε) * (q v s - mBar v)| ≤ LV :=
    fun v hv s hs ↦ by
      have hm_le : |mBar v| ≤ Mq :=
        (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
          ((intervalIntegral.integral_mono_on zero_le_one ((hq_cont v).abs.intervalIntegrable 0 1)
            (continuous_const.intervalIntegrable 0 1) fun τ hτ ↦ hq_B v hv τ hτ).trans (by simp))
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hε)]
      have hsum : |q v s - mBar v| ≤ 2 * Mq := by
        linarith [abs_sub (q v s) (mBar v), hq_B v hv s hs]
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by dsimp [LV]; ring)
  let Kl : NNReal := ⟨LV, hLV_nn⟩
  have hLip : ∀ v : B, LipschitzWith Kl (V v.1) := fun v ↦
    LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
      rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := W v.1) (f' := fun s ↦ (1 / ε) * (q v.1 s - mBar v.1)) (C := LV)
        (fun s _ ↦ (hW_deriv v.1 s).hasDerivWithinAt)
        (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hW'_B v.1 v.2 s hs)
        (convex_Icc 0 1) t₂.2 t₁.2
      rw [Real.norm_eq_abs] at hmv
      exact hmv
  have hV_pt_B : ∀ v : B, ∀ t : Set.Icc (0 : ℝ) 1, |V v.1 t| ≤ LV := fun v t ↦ by
    have hd := (hLip v).dist_le_mul t ⟨0, le_rfl, zero_le_one⟩
    have h0 : V v.1 ⟨0, le_rfl, zero_le_one⟩ = 0 := hW0 v.1
    rw [Real.dist_eq, h0, sub_zero, Subtype.dist_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg t.2.1] at hd
    exact hd.trans (mul_le_of_le_one_right hLV_nn t.2.2)
  have hK : IsCompact (closure (Set.range fun v : B ↦ V v.1)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous
      (LipschitzWith.uniformEquicontinuous (fun v : B ↦ ⇑(V v.1)) Kl hLip).equicontinuous
      fun t ↦ ⟨Metric.closedBall 0 LV, isCompact_closedBall 0 LV, fun v ↦
        mem_closedBall_zero_iff.mpr (by rw [Real.norm_eq_abs]; exact hV_pt_B v t)⟩
  obtain ⟨v, hv_mem, hv_fp⟩ := exists_fixed_point_of_schaeferBounded hR_nn hS hV_cont hK
    fun v hv ↦ subset_closure ⟨⟨v, hv⟩, rfl⟩
  let u : ℝ → ℝ := fun x ↦ W v x - 1
  have hu_eq_v : ∀ x (hx : x ∈ Set.Icc (0 : ℝ) 1), u x + 1 = v ⟨x, hx⟩ := fun x hx ↦ by
    have hpt : W v x = v ⟨x, hx⟩ := congrArg (fun g : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ g ⟨x, hx⟩) hv_fp
    dsimp [u]; linarith
  let u' : ℝ → ℝ := fun x ↦ (1 / ε) * ((1 / 2 : ℝ) * (u x) ^ 2 + G x - mBar v)
  have hu_d1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (u' x) x := fun x hx ↦ by
    have hq_eq : q v x = (1 / 2 : ℝ) * (u x) ^ 2 + G x := by
      dsimp [q]; rw [clampUnit_eq_of_mem hx, ← hu_eq_v x hx]; ring
    convert (hW_deriv v x).sub_const 1 using 1; dsimp [u']; rw [hq_eq]
  let u'' : ℝ → ℝ := fun x ↦ (1 / ε) * (u x * u' x - f x)
  have hu'_d1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt u' (u'' x) (Set.Icc 0 1) x :=
    fun x hx ↦ by
      have hsq : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * (u y) ^ 2) (u x * u' x) x := by
        convert (((hu_d1 x hx).pow 2).const_mul (1 / 2 : ℝ)) using 1; ring
      have hd_g := (((hsq.add (hG_deriv x)).sub_const (mBar v)).const_mul (1 / ε))
      have hf_eq : fExt x = f x := by simp [fExt, clampUnit_coe_of_mem hx]
      convert hd_g.hasDerivWithinAt using 1; dsimp [u'']; rw [hf_eq]; ring
  have hu''_cont : ContinuousOn u'' (Set.Icc 0 1) := by
    have hu_cont : Continuous u := (hW_cont v).sub continuous_const
    have hu'_cont : Continuous u' :=
      continuous_const.mul
        (((continuous_const.mul (hu_cont.pow 2)).add hG_cont).sub continuous_const)
    exact continuousOn_const.mul ((hu_cont.continuousOn.mul hu'_cont.continuousOn).sub hf)
  refine ⟨u, ?_, fun x hx ↦ ?_⟩
  · rw [isBurgersSol_iff, isBurgersGeneralSol_iff]
    refine ⟨contDiffOn_two_Icc_of_hasDerivWithinAt
      (fun x hx ↦ (hu_d1 x hx).hasDerivWithinAt) hu'_d1 hu''_cont,
      fun x hx ↦ ?_, by simp [u, hW0], by simp [u, hW1]⟩
    obtain ⟨hd1_eq, hd2_eq⟩ := deriv_and_iteratedDeriv_two_Ioo_of_hasDerivWithinAt
      (fun y hy ↦ (hu_d1 y hy).hasDerivWithinAt) hu'_d1 hx
    rw [burgersOp_apply, hd1_eq, hd2_eq]; dsimp [u'']; field_simp [hε.ne']; ring
  · rw [hu_eq_v x hx, ← Real.norm_eq_abs]
    exact (ContinuousMap.norm_coe_le_norm v ⟨x, hx⟩).trans (mem_closedBall_zero_iff.mp hv_mem)

/-- Canonical classical solution selector $u^\varepsilon$ for the stationary 1D viscous Burgers'
boundary value problem `IsBurgersSol ε f`, returning the unique classical solution when
$\varepsilon > 0$ and $f$ is continuous on $[0, 1]$, and `0` outside that domain. -/
noncomputable def burgersExactSol (ε : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  @dite _ (0 < ε ∧ ContinuousOn f (Set.Icc 0 1)) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_isBurgersSol h.1 h.2)) (fun _ ↦ 0)

/-- Definitional unfolding of `burgersExactSol`. -/
lemma burgersExactSol_def (ε : ℝ) (f : ℝ → ℝ) :
    burgersExactSol ε f =
      @dite _ (0 < ε ∧ ContinuousOn f (Set.Icc 0 1)) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (exists_isBurgersSol h.1 h.2)) (fun _ ↦ 0) := rfl

/-- For $\varepsilon > 0$ and $f$ continuous on $[0, 1]$, `burgersExactSol ε f` is a classical
solution satisfying `IsBurgersSol ε f (burgersExactSol ε f)`. -/
theorem isBurgersSol_burgersExactSol {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    IsBurgersSol ε f (burgersExactSol ε f) := by
  classical
  rw [burgersExactSol_def]
  split_ifs with h
  · exact (Classical.choose_spec (exists_isBurgersSol h.1 h.2)).1
  · exact absurd ⟨hε, hf⟩ h

/-- Uniform $L^1$-data bound $|u^\varepsilon(x) + 1| \le \frac{1}{\varepsilon}\int_0^1 |f(s)|\,ds$
on $[0, 1]$ for `burgersExactSol ε f`. -/
theorem burgersExactSol_bound {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |burgersExactSol ε f x + 1| ≤ (∫ s in (0 : ℝ)..1, |f s|) / ε := by
  classical
  rw [burgersExactSol_def]
  split_ifs with h
  · exact (Classical.choose_spec (exists_isBurgersSol h.1 h.2)).2 x hx
  · exact absurd ⟨hε, hf⟩ h

/-! ### 2. Inviscid Inflow Limit and Nonlinear Riccati Boundary-Layer Corrector -/

/-- Explicit inviscid limit solution
$u^0(x) = -\sqrt{2\int_1^x f(s)\,ds + 1}$ with inflow value $u^0(1) = -1$. -/
noncomputable def burgersLimitSol (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -Real.sqrt (2 * (∫ s in (1 : ℝ)..x, f s) + 1)

/-- Definitional unfolding of `burgersLimitSol`. -/
lemma burgersLimitSol_def (f : ℝ → ℝ) (x : ℝ) :
    burgersLimitSol f x = -Real.sqrt (2 * (∫ s in (1 : ℝ)..x, f s) + 1) := rfl

/-- Pointwise evaluation of `burgersLimitSol`. -/
@[simp, grind =]
lemma burgersLimitSol_apply (f : ℝ → ℝ) (x : ℝ) :
    burgersLimitSol f x = -Real.sqrt (2 * (∫ s in (1 : ℝ)..x, f s) + 1) := rfl

/-- Right inflow boundary value $u^0(1) = -1$ for `burgersLimitSol`. -/
@[grind =]
theorem burgersLimitSol_one (f : ℝ → ℝ) : burgersLimitSol f 1 = -1 := by simp

/-- Under the inflow data condition $\int_1^x f(s)\,ds > -1/2$ on $[0, 1]$, the inviscid limit
`burgersLimitSol f` is strictly negative at every $x \in [0, 1]$. -/
theorem burgersLimitSol_neg {f : ℝ → ℝ}
    (hf_int : ∀ x ∈ Set.Icc (0 : ℝ) 1, -(1 / 2 : ℝ) < ∫ s in (1 : ℝ)..x, f s)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    burgersLimitSol f x < 0 := by
  have hpos : 0 < 2 * (∫ s in (1 : ℝ)..x, f s) + 1 := by linarith [hf_int x hx]
  simpa using Real.sqrt_pos.mpr hpos

private lemma hasDerivWithinAt_burgersLimitSol {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hf_int : ∀ x ∈ Set.Icc (0 : ℝ) 1, -(1 / 2 : ℝ) < ∫ s in (1 : ℝ)..x, f s)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (burgersLimitSol f) (f x / burgersLimitSol f x) (Set.Icc 0 1) x := by
  have hrad := ((hasDerivWithinAt_intervalIntegral_Icc hf ⟨zero_le_one, le_rfl⟩ hx).const_mul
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

/-- If $f$ is continuous on $[0, 1]$ and satisfies $\int_1^x f(s)\,ds > -1/2$ on $[0, 1]$, then
`burgersLimitSol f` belongs to $C^1([0, 1])$. -/
theorem contDiffOn_one_burgersLimitSol {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hf_int : ∀ x ∈ Set.Icc (0 : ℝ) 1, -(1 / 2 : ℝ) < ∫ s in (1 : ℝ)..x, f s) :
    ContDiffOn ℝ 1 (burgersLimitSol f) (Set.Icc 0 1) := by
  have hud := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  have hu0_cont : ContinuousOn (burgersLimitSol f) (Set.Icc 0 1) :=
    fun _ hx ↦ (hasDerivWithinAt_burgersLimitSol hf hf_int hx).continuousWithinAt
  have hq_cont := hf.div hu0_cont fun _ hx ↦ (burgersLimitSol_neg hf_int hx).ne
  exact (contDiffOn_one_iff_derivWithin hud).mpr
    ⟨fun _ hx ↦ (hasDerivWithinAt_burgersLimitSol hf hf_int hx).differentiableWithinAt,
     hq_cont.congr fun x hx ↦
       (hasDerivWithinAt_burgersLimitSol hf hf_int hx).derivWithin (hud x hx)⟩

/-- If $f \in C^1([0, 1])$ satisfies $\int_1^x f(s)\,ds > -1/2$ on $[0, 1]$, then
`burgersLimitSol f` belongs to $C^2([0, 1])$. -/
theorem contDiffOn_two_burgersLimitSol {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    (hf_int : ∀ x ∈ Set.Icc (0 : ℝ) 1, -(1 / 2 : ℝ) < ∫ s in (1 : ℝ)..x, f s) :
    ContDiffOn ℝ 2 (burgersLimitSol f) (Set.Icc 0 1) := by
  have hud := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  have hq_cd1 := hf.div (contDiffOn_one_burgersLimitSol hf.continuousOn hf_int)
    fun _ hx ↦ (burgersLimitSol_neg hf_int hx).ne
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
  exact ⟨fun _ hx ↦
      (hasDerivWithinAt_burgersLimitSol hf.continuousOn hf_int hx).differentiableWithinAt,
    fun htop ↦ by simp at htop,
    hq_cd1.congr fun x hx ↦
      (hasDerivWithinAt_burgersLimitSol hf.continuousOn hf_int hx).derivWithin (hud x hx)⟩

/-- For continuous $f$ on $[0, 1]$ satisfying $\int_1^x f(s)\,ds > -1/2$ on $[0, 1]$,
`burgersLimitSol f` solves the inviscid Burgers equation $u^0(x) u^0_x(x) = f(x)$ on $(0, 1)$. -/
theorem burgersLimitSol_inviscid_ode {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hf_int : ∀ x ∈ Set.Icc (0 : ℝ) 1, -(1 / 2 : ℝ) < ∫ s in (1 : ℝ)..x, f s)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    burgersLimitSol f x * deriv (burgersLimitSol f) x = f x := by
  have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  rw [((hasDerivWithinAt_burgersLimitSol hf hf_int hx_Icc).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)).deriv]
  exact mul_div_cancel₀ (f x) (burgersLimitSol_neg hf_int hx_Icc).ne

/-- **Uniqueness of the Inviscid Burgers Inflow Solution**: under $\int_1^x f(s)\,ds > -1/2$ on
$[0, 1]$ for continuous $f$, any function $v$ continuous on $[0, 1]$ and differentiable on $(0, 1)$
satisfying $v(x) v_x(x) = f(x)$ on $(0, 1)$ and $v(1) = -1$ coincides with `burgersLimitSol f` on
$[0, 1]$. -/
theorem eqOn_burgersLimitSol_of_inviscid_ode {f v : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hf_int : ∀ x ∈ Set.Icc (0 : ℝ) 1, -(1 / 2 : ℝ) < ∫ s in (1 : ℝ)..x, f s)
    (hv_cont : ContinuousOn v (Set.Icc 0 1)) (hv_diff : DifferentiableOn ℝ v (Set.Ioo 0 1))
    (hv_ode : ∀ x ∈ Set.Ioo (0 : ℝ) 1, v x * deriv v x = f x) (hv1 : v 1 = -1) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, v x = burgersLimitSol f x := by
  have hu0_cont := (contDiffOn_one_burgersLimitSol hf hf_int).continuousOn
  let d : ℝ → ℝ := fun y ↦ (v y) ^ 2 - (burgersLimitSol f y) ^ 2
  have hd_cont : ContinuousOn d (Set.Icc 0 1) := (hv_cont.pow 2).sub (hu0_cont.pow 2)
  have hd_deriv : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt d 0 y := fun y hy ↦ by
    have hvd := ((hv_diff y hy).differentiableAt (isOpen_Ioo.mem_nhds hy)).hasDerivAt
    have hu0d := (hasDerivWithinAt_burgersLimitSol hf hf_int
      (Set.Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)
    convert (hvd.pow 2).sub (hu0d.pow 2) using 1
    have hvy := hv_ode y hy
    have hu0y := mul_div_cancel₀ (f y) (burgersLimitSol_neg hf_int (Set.Ioo_subset_Icc_self hy)).ne
    linarith
  have hsq_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, (v x) ^ 2 = (burgersLimitSol f x) ^ 2 := fun x hx ↦
    sub_eq_zero.mp ((eq_right_of_hasDerivAt_zero_Ioo hd_cont hd_deriv hx).trans (by simp [d, hv1]))
  have hv_ne : ∀ x ∈ Set.Icc (0 : ℝ) 1, v x ≠ 0 := fun x hx h0 ↦ by
    have hsq := hsq_eq x hx; rw [h0, zero_pow two_ne_zero] at hsq
    nlinarith [burgersLimitSol_neg hf_int hx]
  intro x hx
  have hv_neg : v x < 0 := by
    by_contra hge; push Not at hge
    have hv_pos : 0 < v x := lt_of_le_of_ne hge (hv_ne x hx).symm
    obtain ⟨ξ, hξ, hvξ⟩ := intermediate_value_Icc' hx.2
      (hv_cont.mono (Set.Icc_subset_Icc_left hx.1)) ⟨by linarith [hv1], hv_pos.le⟩
    exact hv_ne ξ ⟨hx.1.trans hξ.1, hξ.2⟩ hvξ
  have hfac : (v x - burgersLimitSol f x) * (v x + burgersLimitSol f x) = 0 := by
    nlinarith [hsq_eq x hx]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right
    (by linarith [burgersLimitSol_neg hf_int hx]))

/-- Closed-form nonlinear boundary-layer corrector
$\varphi(x) = \frac{2 c_0 (1 + c_0) e^{c_0 x / \varepsilon}}{1 - c_0 -
(1 + c_0) e^{c_0 x / \varepsilon}}$, where $c_0 = u^0(0)$. -/
noncomputable def burgersCorrector (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let c₀ := burgersLimitSol f 0
  2 * c₀ * (1 + c₀) * Real.exp (c₀ * x / ε) /
    (1 - c₀ - (1 + c₀) * Real.exp (c₀ * x / ε))

/-- Definitional unfolding of `burgersCorrector`. -/
lemma burgersCorrector_def (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    burgersCorrector ε f x =
      let c₀ := burgersLimitSol f 0
      2 * c₀ * (1 + c₀) * Real.exp (c₀ * x / ε) /
        (1 - c₀ - (1 + c₀) * Real.exp (c₀ * x / ε)) := rfl

private noncomputable def burgersCorrectorDenom (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 - burgersLimitSol f 0 - (1 + burgersLimitSol f 0) * Real.exp (burgersLimitSol f 0 * x / ε)

/-- Uniform positive lower bound on the denominator of `burgersCorrector` on $[0, \infty)$ when
$\varepsilon > 0$ and $c_0 = u^0(0) < 0$:
$1 - c_0 - (1 + c_0) e^{c_0 x / \varepsilon} \ge \min(1 - c_0, -2 c_0) > 0$. -/
theorem min_le_burgersCorrector_denom {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hc₀ : burgersLimitSol f 0 < 0) {x : ℝ} (hx : 0 ≤ x) :
    min (1 - burgersLimitSol f 0) (-2 * burgersLimitSol f 0) ≤
      1 - burgersLimitSol f 0 -
        (1 + burgersLimitSol f 0) * Real.exp (burgersLimitSol f 0 * x / ε) ∧
      0 < min (1 - burgersLimitSol f 0) (-2 * burgersLimitSol f 0) := by
  let c₀ := burgersLimitSol f 0
  let E := Real.exp (c₀ * x / ε)
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc₀.le hx) hε.le)
  have hconv : 1 - c₀ - (1 + c₀) * E = (1 - E) * (1 - c₀) + E * (-2 * c₀) := by ring
  refine ⟨?_, lt_min (by linarith) (by linarith)⟩
  change min (1 - c₀) (-2 * c₀) ≤ 1 - c₀ - (1 + c₀) * E
  rw [hconv]
  nlinarith [min_le_left (1 - c₀) (-2 * c₀), min_le_right (1 - c₀) (-2 * c₀)]

/-- Smoothness (`ContDiffAt ℝ ⊤`) of `burgersCorrector ε f` at every $x \ge 0$ (including $x = 0$)
when $\varepsilon > 0$ and $u^0(0) < 0$. -/
theorem contDiffAt_burgersCorrector {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hc₀ : burgersLimitSol f 0 < 0) {x : ℝ} (hx : 0 ≤ x) :
    ContDiffAt ℝ ⊤ (burgersCorrector ε f) x := by
  let c₀ := burgersLimitSol f 0
  have hexp : ContDiff ℝ ⊤ (fun y : ℝ ↦ Real.exp (c₀ * y / ε)) :=
    Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).div_const ε)
  obtain ⟨hle, hpos⟩ := min_le_burgersCorrector_denom hε hc₀ hx
  exact (contDiff_const.mul hexp).contDiffAt.div
    (contDiff_const.sub (contDiff_const.mul hexp)).contDiffAt (lt_of_lt_of_le hpos hle).ne'

/-- Left boundary value $\varphi(0) = -1 - u^0(0)$ of `burgersCorrector` whenever $u^0(0) \ne 0$. -/
theorem burgersCorrector_zero (ε : ℝ) {f : ℝ → ℝ} (hc₀ : burgersLimitSol f 0 ≠ 0) :
    burgersCorrector ε f 0 = -1 - burgersLimitSol f 0 := by
  rw [burgersCorrector_def]
  dsimp only
  rw [mul_zero, zero_div, Real.exp_zero, mul_one, mul_one]
  have hden : 1 - burgersLimitSol f 0 - (1 + burgersLimitSol f 0) =
      -2 * burgersLimitSol f 0 := by ring
  rw [hden]; field_simp [hc₀]; ring

private lemma hasDerivAt_burgersCorrector_of_denom_ne {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ)
    {y : ℝ} (hden : burgersCorrectorDenom ε f y ≠ 0) :
    HasDerivAt (burgersCorrector ε f)
      ((1 / ε) * (burgersLimitSol f 0 * burgersCorrector ε f y +
        (1 / 2 : ℝ) * (burgersCorrector ε f y) ^ 2)) y := by
  let c₀ := burgersLimitSol f 0
  let E : ℝ → ℝ := fun z ↦ Real.exp (c₀ * z / ε)
  have hE_d : HasDerivAt E ((c₀ / ε) * E y) y := by
    have hlin : HasDerivAt (fun z : ℝ ↦ c₀ * z / ε) (c₀ / ε) y := by
      convert (((hasDerivAt_id' y).const_mul c₀).div_const ε) using 1; ring
    convert hlin.exp using 1; dsimp [E]; ring
  let N : ℝ → ℝ := fun z ↦ 2 * c₀ * (1 + c₀) * E z
  let D : ℝ → ℝ := fun z ↦ 1 - c₀ - (1 + c₀) * E z
  have hquot : HasDerivAt (burgersCorrector ε f)
      ((2 * c₀ * (1 + c₀) * ((c₀ / ε) * E y) * D y -
        N y * (-((1 + c₀) * ((c₀ / ε) * E y)))) / (D y) ^ 2) y :=
    (hE_d.const_mul (2 * c₀ * (1 + c₀))).div
      (by simpa using (hE_d.const_mul (1 + c₀)).const_sub (1 - c₀) :
        HasDerivAt D (-((1 + c₀) * ((c₀ / ε) * E y))) y) hden
  convert hquot using 1
  rw [burgersCorrector_def]
  dsimp only [N, D, E, c₀, burgersCorrectorDenom] at hden ⊢
  field_simp [hε.ne', hden]; ring

/-- **First-Order Riccati Corrector ODE**: for $\varepsilon > 0$, $u^0(0) < 0$, and $x \ge 0$,
`burgersCorrector ε f` satisfies
$-\varepsilon \varphi_x(x) + u^0(0)\varphi(x) + \frac{1}{2}\varphi(x)^2 = 0$. -/
theorem burgersCorrector_firstOrder_ode {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hc₀ : burgersLimitSol f 0 < 0) {x : ℝ} (hx : 0 ≤ x) :
    -ε * deriv (burgersCorrector ε f) x + burgersLimitSol f 0 * burgersCorrector ε f x +
      (1 / 2 : ℝ) * (burgersCorrector ε f x) ^ 2 = 0 := by
  obtain ⟨hle, hpos⟩ := min_le_burgersCorrector_denom hε hc₀ hx
  rw [(hasDerivAt_burgersCorrector_of_denom_ne hε f (lt_of_lt_of_le hpos hle).ne').deriv]
  field_simp [hε.ne']; ring

/-- **Second-Order Boundary-Layer Corrector ODE**: for $\varepsilon > 0$, $u^0(0) < 0$, and
$x \ge 0$, `burgersCorrector ε f` satisfies
$-\varepsilon \varphi_{xx}(x) + (u^0(0) + \varphi(x))\varphi_x(x) = 0$. -/
theorem burgersCorrector_secondOrder_ode {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hc₀ : burgersLimitSol f 0 < 0) {x : ℝ} (hx : 0 ≤ x) :
    -ε * iteratedDeriv 2 (burgersCorrector ε f) x +
      (burgersLimitSol f 0 + burgersCorrector ε f x) * deriv (burgersCorrector ε f) x = 0 := by
  obtain ⟨hle, hpos⟩ := min_le_burgersCorrector_denom hε hc₀ hx
  have hden_x : burgersCorrectorDenom ε f x ≠ 0 := (lt_of_lt_of_le hpos hle).ne'
  have hden_cont : Continuous (burgersCorrectorDenom ε f) :=
    continuous_const.sub (continuous_const.mul
      (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const ε)))
  let φ := burgersCorrector ε f
  let c₀ := burgersLimitSol f 0
  have hev_deriv : deriv φ =ᶠ[nhds x]
      fun y ↦ (1 / ε) * (c₀ * φ y + (1 / 2 : ℝ) * (φ y) ^ 2) :=
    (hden_cont.continuousAt.eventually_ne hden_x).mono
      fun _ hy ↦ (hasDerivAt_burgersCorrector_of_denom_ne hε f hy).deriv
  have hφ_d : HasDerivAt φ (deriv φ x) x :=
    ((contDiffAt_burgersCorrector hε hc₀ hx).differentiableAt (by simp)).hasDerivAt
  have hsq : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * (φ y) ^ 2) (φ x * deriv φ x) x := by
    convert ((hφ_d.pow 2).const_mul (1 / 2 : ℝ)) using 1; ring
  have hrhs_d : HasDerivAt (fun y ↦ (1 / ε) * (c₀ * φ y + (1 / 2 : ℝ) * (φ y) ^ 2))
      ((1 / ε) * ((c₀ + φ x) * deriv φ x)) x := by
    convert ((hφ_d.const_mul c₀).add hsq).const_mul (1 / ε) using 1; ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev_deriv.deriv_eq, hrhs_d.deriv]
  field_simp [hε.ne']; ring

/-- Far-field decay $\lim_{x \to +\infty} \varphi(x) = 0$ of `burgersCorrector ε f` for
$\varepsilon > 0$ and $u^0(0) < 0$. -/
theorem tendsto_burgersCorrector_atTop {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hc₀ : burgersLimitSol f 0 < 0) :
    Filter.Tendsto (burgersCorrector ε f) Filter.atTop (nhds 0) := by
  let c₀ := burgersLimitSol f 0
  have hlin : Filter.Tendsto (fun x : ℝ ↦ c₀ * x / ε) Filter.atTop Filter.atBot := by
    rw [show (fun x : ℝ ↦ c₀ * x / ε) = fun x : ℝ ↦ x * (c₀ / ε) by ext x; ring]
    exact Filter.tendsto_id.atTop_mul_const_of_neg (div_neg_of_neg_of_pos hc₀ hε)
  have hexp : Filter.Tendsto (fun x : ℝ ↦ Real.exp (c₀ * x / ε)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hnum : Filter.Tendsto (fun x : ℝ ↦ 2 * c₀ * (1 + c₀) * Real.exp (c₀ * x / ε))
      Filter.atTop (nhds 0) := by simpa using hexp.const_mul (2 * c₀ * (1 + c₀))
  have hden : Filter.Tendsto (fun x : ℝ ↦ 1 - c₀ - (1 + c₀) * Real.exp (c₀ * x / ε))
      Filter.atTop (nhds (1 - c₀)) := by
    simpa using tendsto_const_nhds.sub (hexp.const_mul (1 + c₀))
  have hdiv := hnum.div hden (by linarith : 1 - c₀ ≠ 0)
  rw [zero_div] at hdiv
  exact hdiv

/-- Exponential decay bound $|\varphi(x)| \le C e^{u^0(0)x/\varepsilon}$ on $[0, \infty)$ with a
constant $C \ge 0$ independent of $\varepsilon > 0$. -/
theorem abs_burgersCorrector_le {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hc₀ : burgersLimitSol f 0 < 0) {x : ℝ} (hx : 0 ≤ x) :
    |burgersCorrector ε f x| ≤
      (|2 * burgersLimitSol f 0 * (1 + burgersLimitSol f 0)| /
        min (1 - burgersLimitSol f 0) (-2 * burgersLimitSol f 0)) *
        Real.exp (burgersLimitSol f 0 * x / ε) := by
  obtain ⟨hle, hpos⟩ := min_le_burgersCorrector_denom hε hc₀ hx
  rw [burgersCorrector_def]; dsimp only
  rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (lt_of_lt_of_le hpos hle),
    mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (abs_nonneg _) hpos hle)
    (Real.exp_pos _).le

/-- Exponential derivative decay bound
$|\varphi_x(x)| \le (C' / \varepsilon) e^{u^0(0)x/\varepsilon}$ on $[0, \infty)$ with a constant
$C' \ge 0$ independent of $\varepsilon > 0$. -/
theorem abs_deriv_burgersCorrector_le {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hc₀ : burgersLimitSol f 0 < 0) {x : ℝ} (hx : 0 ≤ x) :
    let c₀ := burgersLimitSol f 0
    let Cφ := |2 * c₀ * (1 + c₀)| / min (1 - c₀) (-2 * c₀)
    |deriv (burgersCorrector ε f) x| ≤
      ((|c₀| * Cφ + (1 / 2 : ℝ) * Cφ ^ 2) / ε) * Real.exp (c₀ * x / ε) := by
  intro c₀ Cφ
  have hCφ_nn : 0 ≤ Cφ := div_nonneg (abs_nonneg _) (min_le_burgersCorrector_denom hε hc₀ hx).2.le
  have hφ_le : |burgersCorrector ε f x| ≤ Cφ * Real.exp (c₀ * x / ε) :=
    abs_burgersCorrector_le hε hc₀ hx
  have hder_eq : deriv (burgersCorrector ε f) x =
      (1 / ε) * (c₀ * burgersCorrector ε f x + (1 / 2 : ℝ) * (burgersCorrector ε f x) ^ 2) := by
    have hode := burgersCorrector_firstOrder_ode hε hc₀ hx
    field_simp [hε.ne']; linarith
  let E := Real.exp (c₀ * x / ε)
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc₀.le hx) hε.le)
  rw [hder_eq, abs_mul, abs_of_pos (one_div_pos.mpr hε)]
  have htri := abs_add_le (c₀ * burgersCorrector ε f x) ((1 / 2 : ℝ) * (burgersCorrector ε f x) ^ 2)
  have h2abs : |(1 / 2 : ℝ) * (burgersCorrector ε f x) ^ 2| =
      (1 / 2 : ℝ) * (burgersCorrector ε f x) ^ 2 :=
    abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
  rw [abs_mul, h2abs] at htri
  have h1 : |c₀| * |burgersCorrector ε f x| ≤ |c₀| * Cφ * E := by
    linarith [mul_le_mul_of_nonneg_left hφ_le (abs_nonneg c₀)]
  have hsq : (burgersCorrector ε f x) ^ 2 ≤ Cφ ^ 2 * E ^ 2 := by
    have hp := pow_le_pow_left₀ (abs_nonneg _) hφ_le 2; rw [sq_abs] at hp; linarith
  have h2 : (1 / 2 : ℝ) * (burgersCorrector ε f x) ^ 2 ≤ (1 / 2 : ℝ) * Cφ ^ 2 * E := by
    nlinarith [sq_nonneg Cφ]
  have hsum : |c₀ * burgersCorrector ε f x + (1 / 2 : ℝ) * (burgersCorrector ε f x) ^ 2| ≤
      (|c₀| * Cφ + (1 / 2 : ℝ) * Cφ ^ 2) * E := by linarith
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

end Papers.arxiv_2208_09145
