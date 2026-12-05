module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Calamai, Gennaro Infante, "On
   fourth order retarded equations with functional boundary conditions: a unified approach",
   arXiv:2209.04619, https://arxiv.org/abs/2209.04619, DOI:
   https://doi.org/10.3934/dcdss.2023006. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04619.Existence
public import Papers.arxiv_2209_04619.ThreeLag

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Example 4.1: Three-Lag Fourth-Order DDE, Erratum 3 Disproof, and Uncountable Solutions

This module formalizes Example 4.1 of A. Calamai and G. Infante, *On fourth order retarded
equations with functional boundary conditions: a unified approach* (`arXiv:2209.04619`):
$$u^{(4)}(t) + \lambda t e^{u(t) + (u''(t - 1/3))^2}
  \bigl(1 + (u'(t))^2 + (u(t - 1/2))^2 + (u''(t - 1/4))^2\bigr) = 0, \quad t \in [0, 1],$$
with initial condition $u(t) = 1 - \cos t$ on $[-1/2, 0]$ and boundary condition
$u'''(1) = \lambda B[u]$ ($j = 3$).

## Main declarations

* `exampleProlongedInitialDatum`, `exampleProlongedInitialDatum_apply_of_nonpos`,
  `exampleProlongedInitialDatum_apply_of_nonneg`, `norm_exampleProlongedInitialDatum_eq_one`:
  the prolonged initial datum $\widehat\psi_3 \in C^2([-1/2, 1], \mathbb{R})$ and its norm $1$.
* `exampleLowerDelta`, `exampleLowerDeltaExp`,
  `exampleLowerDelta_le_exampleNonlinearity_of_mem_relClosure`,
  `exampleLowerDeltaExp_le_exampleNonlinearity`: lower minorants $\underline{\delta}(t) = t$
  (on functions with $u(t) \ge 0$) and $\underline{\delta}_{\exp, \rho}(t) = t e^{-(\rho + 1)}$
  (globally on $\|\phi\| \le \rho + 1$).
* `integral_greenKernel_three_one_mul_id`, `example_cond_c_holds`: explicit Green's integral
  $\int_0^1 k_3(1, s) s\,ds = 3/40$ and verification of condition `(c)`.
* `not_forall_exampleBoundaryFunctional_ge_one_div_one_add_sq`: compiling disproof of Erratum 3
  (`main.tex` lines 602, 613), constructing $\rho > 0$ and $u \in \partial K_{\widehat\psi_3, \rho}$
  with $B[u] < 0 < \frac{1}{1 + \rho^2}$.
* `exists_pos_classical_example41_verbatim`, `uncountable_solutions_example41_verbatim`,
  `exists_pos_classical_example41_repaired`, `uncountable_solutions_example41_repaired`:
  existence and uncountable multiplicity of classical positive solution pairs
  $(\lambda_\rho, u_\rho)$ for the verbatim Example 4.1 functional $B[u]$ on $\rho \in (0, 3/4]$ and
  for the repaired functional $B_{\mathrm{rep}}[u]$ (with $|t|^3$) across all
  $\rho \in (0, +\infty)$.

## Source correspondence

Corresponds to `main.tex`, Section 4, Example 4.1 (lines 584–623).

## Formalization Notes

* **Erratum 3** (`main.tex` lines 602, 613): $B[u] = \frac{1}{1 + (u(1/2))^2} +
  \int_{-1/2}^1 t^3 (u''(t))^2\,dt$ can take negative values on $\partial K_{\widehat\psi_3, \rho}$
  when $\rho$ is large (`not_forall_exampleBoundaryFunctional_ge_one_div_one_add_sq`), whereas
  $B[u] \ge \frac{1}{1 + (1/8 + \rho)^2} - \frac{1}{64} > 0$ holds for all $\rho \in (0, 3/4]$
  (`exists_pos_classical_example41_verbatim`), and replacing $t^3$ by $|t|^3$ restores solvability
  for every $\rho \in (0, +\infty)$ (`exists_pos_classical_example41_repaired`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2209_04619

/-! ### Prolonged initial datum $\widehat\psi_3$ and lower minorants -/

section ExampleSetup

private lemma one_half_pos : (0 : ℝ) < 1 / 2 := by norm_num

/-- The prolonged initial datum $\widehat\psi_3 \in C^2([-1/2, 1], \mathbb{R})$ of Example 4.1:
$\widehat\psi_3(t) = 1 - \cos t$ on $[-1/2, 0]$ and $\widehat\psi_3(t) = \frac{1}{2} t^2$ on
$[0, 1]$. -/
noncomputable def exampleProlongedInitialDatum : ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ :=
  prolongInitialDatum 3 one_half_pos exampleInitialDatum

/-- On $[-1/2, 0]$, `exampleProlongedInitialDatum` evaluates to $1 - \cos t$. -/
theorem exampleProlongedInitialDatum_apply_of_nonpos {x : Set.Icc (-(1 / 2 : ℝ)) 1}
    (hx : x.1 ≤ 0) :
    exampleProlongedInitialDatum x = 1 - Real.cos x.1 := by
  rw [exampleProlongedInitialDatum, prolongInitialDatum_apply_of_nonpos 3 one_half_pos _ hx,
    exampleInitialDatum_apply]

/-- On $[0, 1]$, `exampleProlongedInitialDatum` evaluates to $\frac{1}{2} t^2$. -/
theorem exampleProlongedInitialDatum_apply_of_nonneg {x : Set.Icc (-(1 / 2 : ℝ)) 1}
    (hx : 0 ≤ x.1) :
    exampleProlongedInitialDatum x = x.1 ^ 2 / 2 := by
  rw [exampleProlongedInitialDatum, prolongInitialDatum_apply_of_nonneg 3 one_half_pos _ hx,
    exampleInitialDatum_zero, exampleInitialDatum_derivMap_one_zero,
    exampleInitialDatum_derivMap_two_zero, boundaryPoly_three_two]
  ring

private lemma iteratedDeriv_two_boundaryPoly_three_two (t : ℝ) :
    iteratedDeriv 2 (boundaryPoly 3 2) t = 1 := by
  have hfn : boundaryPoly 3 2 = fun s : ℝ ↦ s ^ 2 / 2 := funext boundaryPoly_three_two
  have hd1 : deriv (boundaryPoly 3 2) = id := by
    ext s
    rw [hfn, id_eq]
    exact (((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_id]

/-- The $C^2([-1/2, 1], \mathbb{R})$ norm of `exampleProlongedInitialDatum` equals $1$. -/
theorem norm_exampleProlongedInitialDatum_eq_one :
    ‖exampleProlongedInitialDatum‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [ContDiffIcc.norm_eq_pi_norm, pi_norm_le_iff_of_nonneg zero_le_one]
    intro m
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro x
    rw [Real.norm_eq_abs]
    by_cases hx : x.1 ≤ 0
    · let y : Set.Icc (-(1 / 2 : ℝ)) 0 := ⟨x.1, ⟨x.2.1, hx⟩⟩
      have heq : exampleProlongedInitialDatum.derivMap m x =
          exampleInitialDatum.derivMap m y :=
        prolongInitialDatum_derivMap_apply_of_nonpos 3 one_half_pos exampleInitialDatum m hx
      calc |exampleProlongedInitialDatum.derivMap m x|
          = |exampleInitialDatum.derivMap m y| := by rw [heq]
        _ ≤ ‖exampleInitialDatum‖ := by
          simpa only [Real.norm_eq_abs] using exampleInitialDatum.norm_derivMap_apply_le m y
        _ = 1 := norm_exampleInitialDatum_eq_one
    · have hx0 : 0 ≤ x.1 := (not_le.mp hx).le
      rw [exampleProlongedInitialDatum,
        prolongInitialDatum_derivMap_apply_of_nonneg 3 one_half_pos exampleInitialDatum m hx0,
        exampleInitialDatum_zero, exampleInitialDatum_derivMap_one_zero,
        exampleInitialDatum_derivMap_two_zero]
      have hx1 : x.1 ≤ 1 := x.2.2
      fin_cases m
      · simp only [iteratedDeriv_zero, boundaryPoly_three_two]
        have hsq_nn : 0 ≤ x.1 ^ 2 / 2 := by positivity
        rw [abs_of_nonneg (by linarith)]
        nlinarith
      · simp only [iteratedDeriv_one]
        have hfn : boundaryPoly 3 2 = fun s : ℝ ↦ s ^ 2 / 2 := funext boundaryPoly_three_two
        have hd1 : deriv (boundaryPoly 3 2) x.1 = x.1 := by
          rw [hfn]
          exact (((hasDerivAt_pow 2 x.1).div_const 2).congr_deriv (by ring)).deriv
        rw [hd1]
        simp only [mul_zero, zero_add, mul_one, abs_of_nonneg hx0]
        exact hx1
      · simp only [iteratedDeriv_two_boundaryPoly_three_two]
        norm_num
  · have hle := exampleProlongedInitialDatum.norm_derivMap_apply_le 2
      ⟨0, ⟨by norm_num, zero_le_one⟩⟩
    rw [exampleProlongedInitialDatum,
      prolongInitialDatum_derivMap_apply_of_nonpos 3 one_half_pos exampleInitialDatum 2 le_rfl,
      exampleInitialDatum_derivMap_two_zero, norm_one] at hle
    exact hle

/-- The linear minorant $\underline{\delta}(t) = t$ on $[0, 1]$. -/
def exampleLowerDelta : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ t.1, continuous_subtype_val⟩

/-- Nonnegativity of `exampleLowerDelta` on $[0, 1]$. -/
theorem exampleLowerDelta_nonneg (t : Set.Icc (0 : ℝ) 1) : 0 ≤ exampleLowerDelta t := t.2.1

/-- For every $\rho > 0$ and every $u \in \overline{K}_{\widehat\psi_3, \rho}$, the history
segment $u_t$ satisfies $u_t(0) = u(t) \ge 0$, so $t \le F(t, u_t)$ on $[0, 1]$. -/
theorem exampleLowerDelta_le_exampleNonlinearity_of_mem_relClosure {ρ : ℝ}
    {u : ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ}
    (hu : u ∈ relClosure (coneTranslate exampleProlongedInitialDatum (delayZeroCone (1 / 2)))
      (delayAffineConeBall one_half_pos exampleProlongedInitialDatum ρ))
    (t : Set.Icc (0 : ℝ) 1) :
    exampleLowerDelta t ≤ exampleNonlinearity t (retardedSegment one_half_pos u t) := by
  have hu_Kψ : u ∈ coneTranslate exampleProlongedInitialDatum (delayZeroCone (1 / 2)) :=
    relClosure_subset_left _ _ hu
  rw [mem_coneTranslate_iff, mem_delayZeroCone_iff] at hu_Kψ
  have hu_nn : ∀ x : Set.Icc (-(1 / 2 : ℝ)) 1, 0 ≤ u x := fun x ↦ by
    have hsub := hu_Kψ.1 x
    rw [ContDiffIcc.sub_apply] at hsub
    have hψ_nn : 0 ≤ exampleProlongedInitialDatum x :=
      prolongInitialDatum_nonneg 3 isAdmissibleInitialDatum_exampleInitialDatum x
    linarith
  refine exampleNonlinearity_ge_of_nonneg t (retardedSegment one_half_pos u t) ?_
  rw [retardedSegment_apply]
  exact hu_nn _

/-- The unconditionally valid minorant $\underline{\delta}_{\exp, \rho}(t) = t e^{-(\rho + 1)}$
on $[0, 1]$, which bounds `exampleNonlinearity t ϕ` from below across the entire norm ball
$\|\phi\| \le \rho + \|\widehat\psi_3\| = \rho + 1$. -/
noncomputable def exampleLowerDeltaExp (ρ : ℝ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ t.1 * Real.exp (-(ρ + 1)), continuous_subtype_val.mul continuous_const⟩

/-- Nonnegativity of `exampleLowerDeltaExp ρ` on $[0, 1]$. -/
theorem exampleLowerDeltaExp_nonneg (ρ : ℝ) (t : Set.Icc (0 : ℝ) 1) :
    0 ≤ exampleLowerDeltaExp ρ t :=
  mul_nonneg t.2.1 (Real.exp_pos _).le

/-- Global norm-ball lower bound $\underline{\delta}_{\exp, \rho}(t) \le F(t, \phi)$ for all
$\|\phi\| \le \rho + \|\widehat\psi_3\|$. -/
theorem exampleLowerDeltaExp_le_exampleNonlinearity (ρ : ℝ) (t : Set.Icc (0 : ℝ) 1)
    (ϕ : ContDiffIcc 2 (-(1 / 2 : ℝ)) 0 ℝ)
    (hϕ : ‖ϕ‖ ≤ ρ + ‖exampleProlongedInitialDatum‖) :
    exampleLowerDeltaExp ρ t ≤ exampleNonlinearity t ϕ := by
  rw [norm_exampleProlongedInitialDatum_eq_one] at hϕ
  exact exampleNonlinearity_ge_mul_exp_neg (ρ + 1) t ϕ hϕ

end ExampleSetup

/-! ### Explicit Green's integral and condition `(c)` -/

section ConditionC

/-- Exact Green's integral $\int_0^1 k_3(1, s) s\,ds = \frac{3}{40}$. -/
theorem integral_greenKernel_three_one_mul_id :
    (∫ s : Set.Icc (0 : ℝ) 1, greenKernel 3 1 s.1 * exampleLowerDelta s) = 3 / 40 := by
  have heq : (fun s : Set.Icc (0 : ℝ) 1 ↦ greenKernel 3 1 s.1 * exampleLowerDelta s) =
      fun s : Set.Icc (0 : ℝ) 1 ↦ (3 * s.1 ^ 2 - 3 * s.1 ^ 3 + s.1 ^ 4) / 6 := by
    ext s
    rw [greenKernel_three, ite_eq_right_iff.mpr (fun hle ↦ by
      have h1 : s.1 = 1 := le_antisymm s.2.2 hle
      rw [h1]; norm_num)]
    simp only [exampleLowerDelta, ContinuousMap.coe_mk]
    ring
  rw [heq, integral_subtype measurableSet_Icc
      (fun s : ℝ ↦ (3 * s ^ 2 - 3 * s ^ 3 + s ^ 4) / 6),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let F : ℝ → ℝ := fun s ↦ (s ^ 3 - 3 * s ^ 4 / 4 + s ^ 5 / 5) / 6
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (f' := fun s : ℝ ↦ (3 * s ^ 2 - 3 * s ^ 3 + s ^ 4) / 6) (fun s _ ↦ by
      refine (((((hasDerivAt_pow 3 s).sub (((hasDerivAt_pow 4 s).const_mul 3).div_const 4)).add
        ((hasDerivAt_pow 5 s).div_const 5)).div_const 6)).congr_deriv ?_
      ring)
    ((by fun_prop : Continuous fun s : ℝ ↦ (3 * s ^ 2 - 3 * s ^ 3 + s ^ 4) / 6).intervalIntegrable
      0 1)]
  norm_num [F]

/-- Strict positivity of the Green's integral at $t = 1$ for `exampleLowerDeltaExp ρ`. -/
theorem integral_greenKernel_three_one_mul_deltaExp_pos (ρ : ℝ) :
    0 < ∫ s : Set.Icc (0 : ℝ) 1, greenKernel 3 1 s.1 * exampleLowerDeltaExp ρ s := by
  have heq : (fun s : Set.Icc (0 : ℝ) 1 ↦ greenKernel 3 1 s.1 * exampleLowerDeltaExp ρ s) =
      fun s : Set.Icc (0 : ℝ) 1 ↦
        Real.exp (-(ρ + 1)) * (greenKernel 3 1 s.1 * exampleLowerDelta s) := by
    ext s
    simp only [exampleLowerDeltaExp, exampleLowerDelta, ContinuousMap.coe_mk]
    ring
  rw [heq, integral_const_mul, integral_greenKernel_three_one_mul_id]
  positivity

/-- Verification of condition `(c)` for Example 4.1 from any strictly positive
boundary lower bound $\eta_\rho > 0$. -/
theorem example_cond_c_holds_of_pos {ρ η_ρ : ℝ} (hη : 0 < η_ρ) :
    0 < ⨆ t : Set.Icc (0 : ℝ) 1,
      (boundaryPoly 3 3 t.1 * η_ρ +
        ∫ s : Set.Icc (0 : ℝ) 1, greenKernel 3 t.1 s.1 * exampleLowerDeltaExp ρ s) := by
  let h1m : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  have hbdd : BddAbove (Set.range fun t : Set.Icc (0 : ℝ) 1 ↦
      boundaryPoly 3 3 t.1 * η_ρ +
        ∫ s : Set.Icc (0 : ℝ) 1, greenKernel 3 t.1 s.1 * exampleLowerDeltaExp ρ s) := by
    refine ⟨η_ρ + ∫ s : Set.Icc (0 : ℝ) 1, exampleLowerDeltaExp ρ s, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hb_le : boundaryPoly 3 3 t.1 ≤ 1 := by
      have ht1 : t.1 ^ 3 ≤ 1 := pow_le_one₀ t.2.1 t.2.2
      have ht0 : 0 ≤ t.1 ^ 3 := pow_nonneg t.2.1 3
      rw [boundaryPoly_three_three]; linarith
    have hk_cont : Continuous (fun s : ℝ ↦ greenKernel 3 t.1 s) :=
      (continuous_greenKernel 3).comp (continuous_const.prodMk continuous_id)
    have hδ_int : Integrable (fun s : Set.Icc (0 : ℝ) 1 ↦ exampleLowerDeltaExp ρ s) volume :=
      (exampleLowerDeltaExp ρ).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    obtain ⟨C, hC⟩ := (isCompact_univ (X := Set.Icc (0 : ℝ) 1)).exists_isMaxOn
      Set.univ_nonempty (hk_cont.comp continuous_subtype_val).norm.continuousOn
    have hk_int := hδ_int.bdd_mul (hk_cont.comp continuous_subtype_val).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ hC.2 (Set.mem_univ s))
    have hk_le_one : ∀ s : Set.Icc (0 : ℝ) 1, greenKernel 3 t.1 s.1 ≤ 1 := fun s ↦ by
      rw [greenKernel_eq_sub_max_pow, boundaryCoeff_three, mul_one]
      have hmax_nn : 0 ≤ max (t.1 - s.1) 0 ^ 3 := pow_nonneg (le_max_right _ 0) 3
      have ht3_le : t.1 ^ 3 ≤ 1 := pow_le_one₀ t.2.1 t.2.2
      linarith
    have hint_le : (∫ s : Set.Icc (0 : ℝ) 1, greenKernel 3 t.1 s.1 * exampleLowerDeltaExp ρ s) ≤
        ∫ s : Set.Icc (0 : ℝ) 1, exampleLowerDeltaExp ρ s :=
      integral_mono hk_int hδ_int fun s ↦
        mul_le_of_le_one_left (exampleLowerDeltaExp_nonneg ρ s) (hk_le_one s)
    nlinarith [boundaryPoly_nonneg 3 3 t.2]
  have hval1 : 0 < boundaryPoly 3 3 h1m.1 * η_ρ +
      ∫ s : Set.Icc (0 : ℝ) 1, greenKernel 3 h1m.1 s.1 * exampleLowerDeltaExp ρ s := by
    have hb1 : boundaryPoly 3 3 1 = 1 / 6 := by rw [boundaryPoly_three_three]; norm_num
    have hint_pos := integral_greenKernel_three_one_mul_deltaExp_pos ρ
    dsimp [h1m]
    rw [hb1]
    positivity
  exact lt_of_lt_of_le hval1 (le_ciSup hbdd h1m)

/-- Verification of condition `(c)` for Example 4.1: for any $\rho > 0$ and
$\eta_\rho \ge \frac{1}{1 + \rho^2}$, the supremum on $[0, 1]$ is strictly positive. -/
theorem example_cond_c_holds {ρ η_ρ : ℝ} (_hρ : 0 < ρ) (hη : 1 / (1 + ρ ^ 2) ≤ η_ρ) :
    0 < ⨆ t : Set.Icc (0 : ℝ) 1,
      (boundaryPoly 3 3 t.1 * η_ρ +
        ∫ s : Set.Icc (0 : ℝ) 1, greenKernel 3 t.1 s.1 * exampleLowerDeltaExp ρ s) :=
  example_cond_c_holds_of_pos (lt_of_lt_of_le (by positivity) hη)

end ConditionC

/-! ### Erratum 3 disproof (, `main.tex` lines 602, 613) -/

section ErratumThreeDisproof

private noncomputable def erratumSplineDelta : ℝ := 1 / 2000
private noncomputable def erratumSplineAmp : ℝ := 1920000000000

private noncomputable def erratumSplineLeft (t : ℝ) : ℝ :=
  erratumSplineAmp * (erratumSplineDelta / 6 * t ^ 3 - t ^ 4 / 12) -
    t ^ 3 / (6 * erratumSplineDelta)

private noncomputable def erratumSplineLeftDeriv1 (t : ℝ) : ℝ :=
  erratumSplineAmp * (erratumSplineDelta / 2 * t ^ 2 - t ^ 3 / 3) -
    t ^ 2 / (2 * erratumSplineDelta)

private noncomputable def erratumSplineLeftDeriv2 (t : ℝ) : ℝ :=
  erratumSplineAmp * (erratumSplineDelta * t - t ^ 2) - t / erratumSplineDelta

private noncomputable def erratumSplineRight (t : ℝ) : ℝ :=
  erratumSplineLeft erratumSplineDelta +
    erratumSplineLeftDeriv1 erratumSplineDelta * (t - erratumSplineDelta) -
    (t - erratumSplineDelta) ^ 2 / 2

private noncomputable def erratumSplineRightDeriv1 (t : ℝ) : ℝ :=
  erratumSplineLeftDeriv1 erratumSplineDelta - (t - erratumSplineDelta)

private noncomputable def erratumSplineJet : ℕ → ℝ → ℝ
  | 0, t => if t ≤ erratumSplineDelta then erratumSplineLeft t else erratumSplineRight t
  | 1, t => if t ≤ erratumSplineDelta then erratumSplineLeftDeriv1 t else erratumSplineRightDeriv1 t
  | 2, t => if t ≤ erratumSplineDelta then erratumSplineLeftDeriv2 t else -1
  | _ + 3, _ => 0

private lemma erratumSpline_junction_values :
    erratumSplineLeft erratumSplineDelta = erratumSplineRight erratumSplineDelta ∧
    erratumSplineLeftDeriv1 erratumSplineDelta = erratumSplineRightDeriv1 erratumSplineDelta ∧
    erratumSplineLeftDeriv2 erratumSplineDelta = -1 := by
  dsimp [erratumSplineRight, erratumSplineRightDeriv1, erratumSplineLeftDeriv2,
    erratumSplineDelta, erratumSplineAmp]
  norm_num

private noncomputable def erratumSplineRightPiece : ContDiffIcc 2 0 1 ℝ :=
  ContDiffIcc.ofJet (J := erratumSplineJet) zero_lt_one
    (by
      obtain ⟨hj0, hj1, hj2⟩ := erratumSpline_junction_values
      rintro (_ | _ | _ | m) hm
      · have heq : erratumSplineJet 0 = fun t ↦
            if t ≤ erratumSplineDelta then erratumSplineLeft t else erratumSplineRight t := rfl
        rw [heq]
        refine Continuous.continuousOn (continuous_if_le continuous_id continuous_const
          (by unfold erratumSplineLeft; fun_prop) (by unfold erratumSplineRight; fun_prop)
          fun t ht ↦ by simp [ht, hj0])
      · have heq : erratumSplineJet 1 = fun t ↦
            if t ≤ erratumSplineDelta then erratumSplineLeftDeriv1 t
            else erratumSplineRightDeriv1 t := rfl
        rw [heq]
        refine Continuous.continuousOn (continuous_if_le continuous_id continuous_const
          (by unfold erratumSplineLeftDeriv1; fun_prop)
          (by unfold erratumSplineRightDeriv1; fun_prop)
          fun t ht ↦ by simp [ht, hj1])
      · have heq : erratumSplineJet 2 = fun t ↦
            if t ≤ erratumSplineDelta then erratumSplineLeftDeriv2 t else (-1 : ℝ) := rfl
        rw [heq]
        refine Continuous.continuousOn (continuous_if_le continuous_id continuous_const
          (by unfold erratumSplineLeftDeriv2; fun_prop) continuous_const.continuousOn
          fun t ht ↦ by simp [ht, hj2])
      · omega)
    (by
      obtain ⟨hj0, hj1, hj2⟩ := erratumSpline_junction_values
      have hL0 (t : ℝ) : HasDerivAt erratumSplineLeft (erratumSplineLeftDeriv1 t) t := by
        unfold erratumSplineLeft erratumSplineLeftDeriv1
        refine (((((hasDerivAt_pow 3 t).const_mul _).sub
          ((hasDerivAt_pow 4 t).div_const 12)).const_mul _).sub
          ((hasDerivAt_pow 3 t).div_const _)).congr_deriv ?_
        ring
      have hR0 (t : ℝ) : HasDerivAt erratumSplineRight (erratumSplineRightDeriv1 t) t := by
        unfold erratumSplineRight erratumSplineRightDeriv1
        refine (((hasDerivAt_const t _).add
          (((hasDerivAt_id t).sub_const _).const_mul _)).sub
          ((((hasDerivAt_id t).sub_const _).pow 2).div_const 2)).congr_deriv ?_
        simp only [id_eq]
        ring
      have hL1 (t : ℝ) : HasDerivAt erratumSplineLeftDeriv1 (erratumSplineLeftDeriv2 t) t := by
        unfold erratumSplineLeftDeriv1 erratumSplineLeftDeriv2
        refine (((((hasDerivAt_pow 2 t).const_mul _).sub
          ((hasDerivAt_pow 3 t).div_const 3)).const_mul _).sub
          ((hasDerivAt_pow 2 t).div_const _)).congr_deriv ?_
        ring
      have hR1 (t : ℝ) : HasDerivAt erratumSplineRightDeriv1 (-1) t := by
        unfold erratumSplineRightDeriv1
        refine ((hasDerivAt_const t _).sub ((hasDerivAt_id t).sub_const _)).congr_deriv ?_
        ring
      rintro (_ | _ | m) hm t _
      · change HasDerivAt
            (fun τ ↦ if τ ≤ erratumSplineDelta then erratumSplineLeft τ else erratumSplineRight τ)
            (if t ≤ erratumSplineDelta then erratumSplineLeftDeriv1 t
              else erratumSplineRightDeriv1 t) t
        rcases lt_trichotomy t erratumSplineDelta with hlt | rfl | hgt
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt.le))]
          exact (hL0 t).congr_of_eventuallyEq <| by
            filter_upwards [Iio_mem_nhds hlt] with τ hτ
            exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h hτ.le))
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl))]
          have hleft : HasDerivWithinAt
              (fun τ ↦ if τ ≤ erratumSplineDelta then erratumSplineLeft τ else erratumSplineRight τ)
              (erratumSplineLeftDeriv1 erratumSplineDelta) (Set.Iic erratumSplineDelta)
              erratumSplineDelta :=
            (hL0 _).hasDerivWithinAt.congr
              (fun τ hτ ↦ ite_eq_left_iff.mpr (fun h ↦ False.elim (h hτ)))
              (ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl)))
          have hright : HasDerivWithinAt
              (fun τ ↦ if τ ≤ erratumSplineDelta then erratumSplineLeft τ else erratumSplineRight τ)
              (erratumSplineLeftDeriv1 erratumSplineDelta) (Set.Ici erratumSplineDelta)
              erratumSplineDelta := by
            rw [hj1]
            exact (hR0 _).hasDerivWithinAt.congr
              (fun τ hτ ↦ by
                rcases eq_or_lt_of_le (Set.mem_Ici.mp hτ) with rfl | hlt
                · simp [hj0]
                · exact ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le.mpr hlt) h)))
              (by simp [hj0])
          simpa [hasDerivWithinAt_univ, Set.Iic_union_Ici] using hleft.union hright
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le.mpr hgt) h))]
          exact (hR0 t).congr_of_eventuallyEq <| by
            filter_upwards [Ioi_mem_nhds hgt] with τ hτ
            exact ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le.mpr hτ) h))
      · change HasDerivAt
            (fun τ ↦ if τ ≤ erratumSplineDelta then erratumSplineLeftDeriv1 τ
              else erratumSplineRightDeriv1 τ)
            (if t ≤ erratumSplineDelta then erratumSplineLeftDeriv2 t else (-1 : ℝ)) t
        rcases lt_trichotomy t erratumSplineDelta with hlt | rfl | hgt
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt.le))]
          exact (hL1 t).congr_of_eventuallyEq <| by
            filter_upwards [Iio_mem_nhds hlt] with τ hτ
            exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h hτ.le))
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl))]
          have hleft : HasDerivWithinAt
              (fun τ ↦ if τ ≤ erratumSplineDelta then erratumSplineLeftDeriv1 τ
                else erratumSplineRightDeriv1 τ)
              (erratumSplineLeftDeriv2 erratumSplineDelta) (Set.Iic erratumSplineDelta)
              erratumSplineDelta :=
            (hL1 _).hasDerivWithinAt.congr
              (fun τ hτ ↦ ite_eq_left_iff.mpr (fun h ↦ False.elim (h hτ)))
              (ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl)))
          have hright : HasDerivWithinAt
              (fun τ ↦ if τ ≤ erratumSplineDelta then erratumSplineLeftDeriv1 τ
                else erratumSplineRightDeriv1 τ)
              (erratumSplineLeftDeriv2 erratumSplineDelta) (Set.Ici erratumSplineDelta)
              erratumSplineDelta := by
            rw [hj2]
            exact (hR1 _).hasDerivWithinAt.congr
              (fun τ hτ ↦ by
                rcases eq_or_lt_of_le (Set.mem_Ici.mp hτ) with rfl | hlt
                · simp [hj1]
                · exact ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le.mpr hlt) h)))
              (by simp [hj1])
          simpa [hasDerivWithinAt_univ, Set.Iic_union_Ici] using hleft.union hright
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le.mpr hgt) h))]
          exact (hR1 t).congr_of_eventuallyEq <| by
            filter_upwards [Ioi_mem_nhds hgt] with τ hτ
            exact ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le.mpr hτ) h))
      · omega)

private lemma erratumSplineRightPiece_match (m : Fin 3) :
    (0 : ContDiffIcc 2 (-(1 / 2 : ℝ)) 0 ℝ).derivMap m ⟨0, ⟨by norm_num, le_rfl⟩⟩ =
      erratumSplineRightPiece.derivMap m ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
  rw [ContDiffIcc.derivMap_zero, ContinuousMap.zero_apply, erratumSplineRightPiece,
    ContDiffIcc.ofJet_derivMap_apply]
  fin_cases m <;> simp [erratumSplineJet, erratumSplineDelta, erratumSplineLeft,
    erratumSplineLeftDeriv1, erratumSplineLeftDeriv2]

private noncomputable def erratumSplinePerturbation : ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ :=
  ContDiffIcc.glue (by norm_num : -(1 / 2 : ℝ) < 0) zero_lt_one 0 erratumSplineRightPiece
    erratumSplineRightPiece_match

private lemma erratumSplinePerturbation_mem_delayZeroCone :
    erratumSplinePerturbation ∈ delayZeroCone (1 / 2) := by
  rw [mem_delayZeroCone_iff_restrict_eq_zero one_half_pos]
  refine ⟨fun x ↦ ?_, ContDiffIcc.restrictCLM_glue_left _ _ _ _ _⟩
  by_cases hx : x.1 ≤ 0
  · rw [erratumSplinePerturbation, ContDiffIcc.glue_apply_left _ _ _ _ _ x hx,
      ContDiffIcc.zero_apply]
  · have hx0 : 0 ≤ x.1 := (not_le.mp hx).le
    rw [erratumSplinePerturbation, ContDiffIcc.glue_apply_right _ _ _ _ _ x hx0,
      erratumSplineRightPiece, ContDiffIcc.ofJet_apply]
    dsimp only [erratumSplineJet]
    split_ifs with hle
    · unfold erratumSplineLeft erratumSplineDelta erratumSplineAmp
      have h1 : 0 ≤ x.1 ^ 3 := pow_nonneg hx0 3
      have h2 : x.1 ^ 4 ≤ (1 / 2000 : ℝ) * x.1 ^ 3 := by
        calc x.1 ^ 4 = x.1 * x.1 ^ 3 := by ring
          _ ≤ (1 / 2000 : ℝ) * x.1 ^ 3 := mul_le_mul_of_nonneg_right hle h1
      ring_nf at h1 h2 ⊢
      linarith
    · have hgt : erratumSplineDelta < x.1 := lt_of_not_ge hle
      have hx1 : x.1 ≤ 1 := x.2.2
      unfold erratumSplineDelta at hgt
      unfold erratumSplineRight erratumSplineLeft erratumSplineLeftDeriv1
        erratumSplineDelta erratumSplineAmp
      have hchord : 0 ≤ (x.1 - 1 / 2000) * (1 - x.1) :=
        mul_nonneg (sub_nonneg.mpr hgt.le) (sub_nonneg.mpr hx1)
      ring_nf at hchord ⊢
      linarith

private lemma erratumSplinePerturbation_ne_zero : erratumSplinePerturbation ≠ 0 := by
  intro h0
  have heval := congr_arg
    (fun u : ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ ↦ u ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩) h0
  rw [erratumSplinePerturbation, ContDiffIcc.glue_apply_right _ _ _ _ _ _ (by norm_num),
    erratumSplineRightPiece, ContDiffIcc.ofJet_apply, ContDiffIcc.zero_apply] at heval
  dsimp only [erratumSplineJet] at heval
  rw [ite_eq_right_iff.mpr (by norm_num [erratumSplineDelta])] at heval
  unfold erratumSplineRight erratumSplineLeft erratumSplineLeftDeriv1
    erratumSplineDelta erratumSplineAmp at heval
  norm_num at heval

private lemma sin_le_of_nonneg {s : ℝ} (hs0 : 0 ≤ s) : Real.sin s ≤ s := by
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hs0
    (Real.continuous_cos.intervalIntegrable 0 s)
    (intervalIntegrable_const (c := (1 : ℝ)))
    (fun x _ ↦ Real.cos_le_one x)
  have hftc1 : (∫ x in (0 : ℝ)..s, Real.cos x) = Real.sin s := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := Real.sin) (f' := Real.cos)
      (fun x _ ↦ Real.hasDerivAt_sin x)
      (Real.continuous_cos.intervalIntegrable 0 s)]
    simp
  rw [hftc1, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hmono
  exact hmono

private lemma one_sub_sq_div_two_le_cos_of_nonneg {u : ℝ} (hu0 : 0 ≤ u) :
    1 - u ^ 2 / 2 ≤ Real.cos u := by
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hu0
    (Real.continuous_sin.intervalIntegrable 0 u)
    ((by fun_prop : Continuous fun s : ℝ ↦ s).intervalIntegrable 0 u)
    (fun s hs ↦ sin_le_of_nonneg hs.1)
  have hftc1 : (∫ s in (0 : ℝ)..u, Real.sin s) = 1 - Real.cos u := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ -Real.cos s) (f' := Real.sin)
      (fun s _ ↦ ((Real.hasDerivAt_cos s).neg.congr_deriv (by ring)))
      (Real.continuous_sin.intervalIntegrable 0 u)]
    rw [Real.cos_zero]
    ring
  have hftc2 : (∫ s in (0 : ℝ)..u, s) = u ^ 2 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ s ^ 2 / 2) (f' := fun s : ℝ ↦ s)
      (fun s _ ↦ (((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)))
      ((by fun_prop : Continuous fun s : ℝ ↦ s).intervalIntegrable 0 u)]
    norm_num
  rw [hftc1, hftc2] at hmono
  linarith

private lemma one_sub_sq_div_two_le_cos_abs (t : ℝ) :
    1 - t ^ 2 / 2 ≤ Real.cos t := by
  have h := one_sub_sq_div_two_le_cos_of_nonneg (abs_nonneg t)
  rwa [Real.cos_abs, sq_abs] at h

/-- **Erratum 3 disproof (, `main.tex` lines 602, 613)**: there exist $\rho > 0$
and $u \in \partial K_{\widehat\psi_3, \rho}$ for which the verbatim Example 4.1 functional
$B[u] = \frac{1}{1 + (u(1/2))^2} + \int_{-1/2}^1 t^3 (u''(t))^2\,dt$ is strictly negative
($B[u] < 0 < \frac{1}{1 + \rho^2}$). -/
theorem not_forall_exampleBoundaryFunctional_ge_one_div_one_add_sq :
    ∃ (ρ : ℝ) (u : ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ),
      0 < ρ ∧
      u ∈ relFrontier (coneTranslate exampleProlongedInitialDatum (delayZeroCone (1 / 2)))
        (delayAffineConeBall one_half_pos exampleProlongedInitialDatum ρ) ∧
      exampleBoundaryFunctional u < 0 ∧
      exampleBoundaryFunctional u < 1 / (1 + ρ ^ 2) := by
  let w := erratumSplinePerturbation
  let ρ : ℝ := ‖w‖
  have hρ_pos : 0 < ρ := norm_pos_iff.mpr erratumSplinePerturbation_ne_zero
  let u : ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ := exampleProlongedInitialDatum + w
  have hu_front :
      u ∈ relFrontier (coneTranslate exampleProlongedInitialDatum (delayZeroCone (1 / 2)))
        (delayAffineConeBall one_half_pos exampleProlongedInitialDatum ρ) := by
    rw [relFrontier_delayAffineConeBall_eq one_half_pos exampleProlongedInitialDatum hρ_pos]
    refine ⟨add_mem_coneTranslate_iff.mpr erratumSplinePerturbation_mem_delayZeroCone, ?_⟩
    simp [u, ρ]
  have hu_half : 19 ≤ u ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ := by
    dsimp only [u, w]
    rw [ContDiffIcc.add_apply, exampleProlongedInitialDatum_apply_of_nonneg (by norm_num),
      erratumSplinePerturbation, ContDiffIcc.glue_apply_right _ _ _ _ _ _ (by norm_num),
      erratumSplineRightPiece, ContDiffIcc.ofJet_apply]
    dsimp only [erratumSplineJet]
    rw [ite_eq_right_iff.mpr (by norm_num [erratumSplineDelta])]
    unfold erratumSplineRight erratumSplineLeft erratumSplineLeftDeriv1
      erratumSplineDelta erratumSplineAmp
    norm_num
  have hterm1 : 1 / (1 + (u ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩) ^ 2) ≤ 1 / 300 := by
    have hden : (300 : ℝ) ≤ 1 + (u ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩) ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le (by norm_num) hden
  let ig : ℝ → ℝ := fun t ↦
    t ^ 3 * (u.derivMap 2 (Set.projIcc (-(1 / 2 : ℝ)) 1 (by norm_num) t)) ^ 2
  have hig_cont : Continuous ig :=
    (continuous_pow 3).mul (((u.derivMap 2).continuous.comp continuous_projIcc).pow 2)
  have hu_d2_nonpos : ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) 0,
      u.derivMap 2 (Set.projIcc (-(1 / 2 : ℝ)) 1 (by norm_num) t) = Real.cos t := by
    intro t ht
    rw [Set.projIcc_of_mem (by norm_num) ⟨ht.1, ht.2.trans zero_le_one⟩]
    dsimp only [u, w]
    rw [ContDiffIcc.derivMap_add, ContinuousMap.add_apply, exampleProlongedInitialDatum,
      prolongInitialDatum_derivMap_apply_of_nonpos 3 one_half_pos exampleInitialDatum 2 ht.2,
      exampleInitialDatum_derivMap_two_apply, erratumSplinePerturbation,
      ContDiffIcc.glue_derivMap_apply_left _ _ _ _ _ 2 _ ht.2, ContDiffIcc.derivMap_zero,
      ContinuousMap.zero_apply, add_zero]
  have hterm2 : (∫ t in (-(1 / 2 : ℝ))..0, ig t) ≤ -(1 / 128) := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      (hig_cont.intervalIntegrable _ _)
      (((continuous_pow 3).mul (continuous_const (y := (1 / 2 : ℝ)))).intervalIntegrable
        (-(1 / 2 : ℝ)) 0)
      (fun t ht ↦ by
        simp only [ig, Pi.mul_apply]
        rw [hu_d2_nonpos t ht]
        have hcos_lb : 7 / 8 ≤ Real.cos t := by
          have h1 := one_sub_sq_div_two_le_cos_abs t
          have h2 : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
          linarith
        have hcos_sq : (1 / 2 : ℝ) ≤ (Real.cos t) ^ 2 := by nlinarith
        have ht3_nonpos : t ^ 3 ≤ 0 := by nlinarith [ht.1, ht.2, sq_nonneg t]
        nlinarith)
    simp only [Pi.mul_apply] at hmono
    have hftc : (∫ t in (-(1 / 2 : ℝ))..0, t ^ 3 * (1 / 2)) = -(1 / 128) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ t ^ 4 / 8) (f' := fun t : ℝ ↦ t ^ 3 * (1 / 2))
        (fun t _ ↦ (((hasDerivAt_pow 4 t).div_const 8).congr_deriv (by ring)))
        (((continuous_pow 3).mul (continuous_const (y := (1 / 2 : ℝ)))).intervalIntegrable _ _)]
      norm_num
    linarith
  have hu_d2_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      u.derivMap 2 (Set.projIcc (-(1 / 2 : ℝ)) 1 (by norm_num) t) =
        1 + erratumSplineJet 2 t := by
    intro t ht
    rw [Set.projIcc_of_mem (by norm_num) ⟨by linarith [ht.1], ht.2⟩]
    dsimp only [u, w]
    rw [ContDiffIcc.derivMap_add, ContinuousMap.add_apply, exampleProlongedInitialDatum,
      prolongInitialDatum_derivMap_apply_of_nonneg 3 one_half_pos exampleInitialDatum 2 ht.1,
      exampleInitialDatum_zero, exampleInitialDatum_derivMap_one_zero,
      exampleInitialDatum_derivMap_two_zero, erratumSplinePerturbation,
      ContDiffIcc.glue_derivMap_apply_right _ _ _ _ _ 2 _ ht.1,
      erratumSplineRightPiece, ContDiffIcc.ofJet_derivMap_apply]
    simp only [Fin.val_two, iteratedDeriv_two_boundaryPoly_three_two]
    ring
  have hterm3 : (∫ t in (0 : ℝ)..1, ig t) ≤ 1 / 1000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hig_cont.intervalIntegrable 0 erratumSplineDelta)
      (hig_cont.intervalIntegrable erratumSplineDelta 1)]
    have htail : (∫ t in erratumSplineDelta..1, ig t) = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num [erratumSplineDelta])]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      dsimp only [ig]
      rw [hu_d2_nonneg t ⟨(by norm_num [erratumSplineDelta] : (0 : ℝ) ≤ erratumSplineDelta).trans
        ht.1.le, ht.2⟩]
      dsimp only [erratumSplineJet]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le.mpr ht.1) h))]
      simp
    have hhead : (∫ t in (0 : ℝ)..erratumSplineDelta, ig t) ≤ 1 / 1000 := by
      have hmono := intervalIntegral.integral_mono_on (μ := volume)
        (by norm_num [erratumSplineDelta] : (0 : ℝ) ≤ erratumSplineDelta)
        (hig_cont.intervalIntegrable _ _)
        (intervalIntegrable_const (c := (1 / 2000 : ℝ) ^ 3 * 120001 ^ 2))
        (fun t ht ↦ by
          dsimp only [ig]
          rw [hu_d2_nonneg t ⟨ht.1, ht.2.trans (by norm_num [erratumSplineDelta])⟩]
          dsimp only [erratumSplineJet]
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht.2))]
          have ht_le : t ≤ 1 / 2000 := ht.2
          have hd2_bounds : 0 ≤ 1 + erratumSplineLeftDeriv2 t ∧
              1 + erratumSplineLeftDeriv2 t ≤ 120001 := by
            unfold erratumSplineLeftDeriv2 erratumSplineDelta erratumSplineAmp
            constructor
            · nlinarith [ht.1, ht_le]
            · nlinarith [ht.1, ht_le, sq_nonneg (t - 1 / 4000)]
          have ht3_le : t ^ 3 ≤ (1 / 2000 : ℝ) ^ 3 := pow_le_pow_left₀ ht.1 ht_le 3
          have ht3_nn : 0 ≤ t ^ 3 := pow_nonneg ht.1 3
          have hsq_le : (1 + erratumSplineLeftDeriv2 t) ^ 2 ≤ 120001 ^ 2 := by
            nlinarith [hd2_bounds.1, hd2_bounds.2]
          exact mul_le_mul ht3_le hsq_le (sq_nonneg _) (by positivity))
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      have hnum : erratumSplineDelta * ((1 / 2000 : ℝ) ^ 3 * 120001 ^ 2) ≤ 1 / 1000 := by
        unfold erratumSplineDelta; norm_num
      linarith
    linarith
  have hB_neg : exampleBoundaryFunctional u < 0 := by
    rw [exampleBoundaryFunctional_eq_add_split]
    dsimp only [ig] at hterm2 hterm3
    linarith
  have hB_lt : exampleBoundaryFunctional u < 1 / (1 + ρ ^ 2) :=
    lt_trans hB_neg (by positivity)
  exact ⟨ρ, u, hρ_pos, hu_front, hB_neg, hB_lt⟩

end ErratumThreeDisproof

/-! ### Positive classical solutions and uncountable multiplicity for Example 4.1 -/

section PositiveSolutionsExample41

private lemma isBounded_relClosure_example {ρ : ℝ} (hρ : 0 < ρ) :
    Bornology.IsBounded
      (relClosure (coneTranslate exampleProlongedInitialDatum (delayZeroCone (1 / 2)))
        (delayAffineConeBall one_half_pos exampleProlongedInitialDatum ρ)) := by
  rw [relClosure_delayAffineConeBall_eq one_half_pos exampleProlongedInitialDatum hρ]
  exact Metric.isBounded_closedBall.subset fun u hu ↦ Metric.mem_closedBall.mpr (by
    simpa only [dist_eq_norm] using hu.2)

private lemma abs_eval_half_le_of_mem_relClosure {ρ : ℝ} (hρ : 0 < ρ)
    {u : ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ}
    (hu : u ∈ relClosure (coneTranslate exampleProlongedInitialDatum (delayZeroCone (1 / 2)))
      (delayAffineConeBall one_half_pos exampleProlongedInitialDatum ρ)) :
    |u ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩| ≤ ρ + 1 / 8 := by
  rw [relClosure_delayAffineConeBall_eq one_half_pos exampleProlongedInitialDatum hρ] at hu
  let x₀ : Set.Icc (-(1 / 2 : ℝ)) 1 := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  have hdiff : |(u - exampleProlongedInitialDatum) x₀| ≤ ρ := by
    simpa only [Real.norm_eq_abs] using
      ((u - exampleProlongedInitialDatum).norm_apply_le x₀).trans hu.2
  rw [ContDiffIcc.sub_apply] at hdiff
  have hψ0 : exampleProlongedInitialDatum x₀ = 1 / 8 := by
    rw [exampleProlongedInitialDatum_apply_of_nonneg (by norm_num)]; norm_num
  have h1 : -(ρ + 1 / 8) ≤ u x₀ := by linarith [(abs_le.mp hdiff).1]
  have h2 : u x₀ ≤ ρ + 1 / 8 := by linarith [(abs_le.mp hdiff).2]
  exact abs_le.mpr ⟨h1, h2⟩

private lemma verbatim_lower_bound_on_relClosure {ρ : ℝ} (hρ : 0 < ρ)
    {u : ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ}
    (hu : u ∈ relClosure (coneTranslate exampleProlongedInitialDatum (delayZeroCone (1 / 2)))
      (delayAffineConeBall one_half_pos exampleProlongedInitialDatum ρ)) :
    1 / (1 + (ρ + 1 / 8) ^ 2) - 1 / 64 ≤ exampleBoundaryFunctional u := by
  have hhalf := abs_eval_half_le_of_mem_relClosure hρ hu
  have hterm1 : 1 / (1 + (ρ + 1 / 8) ^ 2) ≤
      1 / (1 + (u ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩) ^ 2) := by
    have hsq : (u ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩) ^ 2 ≤ (ρ + 1 / 8) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hhalf 2
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hu_Kψ : u ∈ coneTranslate exampleProlongedInitialDatum (delayZeroCone (1 / 2)) :=
    relClosure_subset_left _ _ hu
  rw [mem_coneTranslate_iff, mem_delayZeroCone_iff_restrict_eq_zero one_half_pos] at hu_Kψ
  let ig : ℝ → ℝ := fun t ↦
    t ^ 3 * (u.derivMap 2 (Set.projIcc (-(1 / 2 : ℝ)) 1 (by norm_num) t)) ^ 2
  have hig_cont : Continuous ig :=
    (continuous_pow 3).mul (((u.derivMap 2).continuous.comp continuous_projIcc).pow 2)
  have hu_d2_nonpos : ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) 0,
      u.derivMap 2 (Set.projIcc (-(1 / 2 : ℝ)) 1 (by norm_num) t) = Real.cos t := by
    intro t ht
    let x : Set.Icc (-(1 / 2 : ℝ)) 1 := ⟨t, ⟨ht.1, ht.2.trans zero_le_one⟩⟩
    rw [Set.projIcc_of_mem (by norm_num) ⟨ht.1, ht.2.trans zero_le_one⟩]
    have hres0 : (u - exampleProlongedInitialDatum).derivMap 2 x = 0 := by
      have hsub_eq : ContDiffIcc.restrictCLM (le_refl (-(1 / 2 : ℝ))) zero_le_one
          (u - exampleProlongedInitialDatum) = 0 := hu_Kψ.2
      have h2 := congr_arg (fun w : ContDiffIcc 2 (-(1 / 2 : ℝ)) 0 ℝ ↦
        w.derivMap 2 ⟨t, ht⟩) hsub_eq
      rwa [ContDiffIcc.restrictCLM_derivMap_apply_of_lt (le_refl _) zero_le_one
          (by norm_num : -(1 / 2 : ℝ) < 0),
        ContDiffIcc.derivMap_zero, ContinuousMap.zero_apply] at h2
    rw [ContDiffIcc.derivMap_sub, ContinuousMap.sub_apply, sub_eq_zero] at hres0
    rw [hres0, exampleProlongedInitialDatum,
      prolongInitialDatum_derivMap_apply_of_nonpos 3 one_half_pos exampleInitialDatum 2 ht.2,
      exampleInitialDatum_derivMap_two_apply]
  have hterm2 : -(1 / 64 : ℝ) ≤ ∫ t in (-(1 / 2 : ℝ))..0, ig t := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      ((continuous_pow 3).intervalIntegrable (-(1 / 2 : ℝ)) 0)
      (hig_cont.intervalIntegrable _ _)
      (fun t ht ↦ by
        dsimp only [ig]
        rw [hu_d2_nonpos t ht]
        have ht3_nonpos : t ^ 3 ≤ 0 := by nlinarith [ht.1, ht.2, sq_nonneg t]
        have hcos_sq_le : (Real.cos t) ^ 2 ≤ 1 := Real.cos_sq_le_one t
        nlinarith)
    have hftc : (∫ t in (-(1 / 2 : ℝ))..0, t ^ 3) = -(1 / 64) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ t ^ 4 / 4) (f' := fun t : ℝ ↦ t ^ 3)
        (fun t _ ↦ (((hasDerivAt_pow 4 t).div_const 4).congr_deriv (by ring)))
        ((continuous_pow 3).intervalIntegrable _ _)]
      norm_num
    linarith
  have hterm3 : 0 ≤ ∫ t in (0 : ℝ)..1, ig t :=
    intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun t ht ↦
      mul_nonneg (pow_nonneg ht.1 3) (sq_nonneg _)
  rw [exampleBoundaryFunctional_eq_add_split]
  dsimp only [ig] at hterm2 hterm3
  linarith

/-- **Existence of classical positive solutions for verbatim Example 4.1 on $\rho \in (0, 3/4]$**:
for every radius $\rho \in (0, 3/4]$, there exist $\lambda_\rho > 0$ and a nonnegative classical
solution $u_\rho \in \partial K_{\widehat\psi_3, \rho} \cap C^4([0, 1], \mathbb{R})$ of the
three-lag fourth-order equation -- with the verbatim boundary
functional $B[u]$. -/
theorem exists_pos_classical_example41_verbatim {ρ : ℝ} (hρ : 0 < ρ) (hρ_le : ρ ≤ 3 / 4) :
    ∃ (lam_ρ : ℝ) (u_ρ : ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ),
      0 < lam_ρ ∧
      u_ρ ∈ relFrontier (coneTranslate exampleProlongedInitialDatum (delayZeroCone (1 / 2)))
        (delayAffineConeBall one_half_pos exampleProlongedInitialDatum ρ) ∧
      (∀ x : Set.Icc (-(1 / 2 : ℝ)) 1, 0 ≤ u_ρ x) ∧
      SolvesClassicalFBVP 3 one_half_pos exampleInitialDatum exampleNonlinearity
        exampleBoundaryFunctional lam_ρ u_ρ := by
  let η_ρ : ℝ := 1 / (1 + (ρ + 1 / 8) ^ 2) - 1 / 64
  have hη_pos : 0 < η_ρ := by
    dsimp only [η_ρ]
    have hsq : (ρ + 1 / 8) ^ 2 ≤ (7 / 8 : ℝ) ^ 2 := by nlinarith
    have hdiv : 1 / (1 + (7 / 8 : ℝ) ^ 2) ≤ 1 / (1 + (ρ + 1 / 8) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith [show (1 / 64 : ℝ) < 1 / (1 + (7 / 8 : ℝ) ^ 2) by norm_num]
  exact exists_pos_classical_fourthOrderFBVP 3 one_half_pos
    isAdmissibleInitialDatum_exampleInitialDatum
    isCaratheodoryNonlinearity_exampleNonlinearity
    continuous_uncurry_exampleNonlinearity
    exampleBoundaryFunctional hρ
    (exampleLowerDeltaExp ρ) (exampleLowerDeltaExp_nonneg ρ)
    (exampleLowerDeltaExp_le_exampleNonlinearity ρ)
    continuous_exampleBoundaryFunctional.continuousOn
    (isBounded_image_exampleBoundaryFunctional (isBounded_relClosure_example hρ))
    (fun u hu ↦ le_trans hη_pos.le (verbatim_lower_bound_on_relClosure hρ hu))
    hη_pos.le
    (fun u hu ↦ verbatim_lower_bound_on_relClosure hρ (relFrontier_subset_relClosure _ _ hu))
    (example_cond_c_holds_of_pos hη_pos)

/-- **Uncountable multiplicity for verbatim Example 4.1**: the family
$\{u_\rho : \rho \in (0, 3/4]\}$ of nonnegative classical solutions to the verbatim Example 4.1
problem is uncountable, because $\|u_\rho - \widehat\psi_3\| = \rho$ separates distinct radii. -/
theorem uncountable_solutions_example41_verbatim :
    ∃ S : Set (ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ),
      ¬ S.Countable ∧
      ∀ u ∈ S, ∃ lam > 0,
        (∀ x : Set.Icc (-(1 / 2 : ℝ)) 1, 0 ≤ u x) ∧
        SolvesClassicalFBVP 3 one_half_pos exampleInitialDatum exampleNonlinearity
          exampleBoundaryFunctional lam u := by
  let chooseSol (ρ : Set.Ioc (0 : ℝ) (3 / 4)) : ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ :=
    (exists_pos_classical_example41_verbatim ρ.2.1 ρ.2.2).choose_spec.choose
  have hinj : Function.Injective chooseSol := by
    intro ρ₁ ρ₂ heq
    have h1 : chooseSol ρ₁ ∈
        relFrontier (coneTranslate exampleProlongedInitialDatum (delayZeroCone (1 / 2)))
          (delayAffineConeBall one_half_pos exampleProlongedInitialDatum ρ₁.1) :=
      (exists_pos_classical_example41_verbatim ρ₁.2.1 ρ₁.2.2).choose_spec.choose_spec.2.1
    have h2 : chooseSol ρ₂ ∈
        relFrontier (coneTranslate exampleProlongedInitialDatum (delayZeroCone (1 / 2)))
          (delayAffineConeBall one_half_pos exampleProlongedInitialDatum ρ₂.1) :=
      (exists_pos_classical_example41_verbatim ρ₂.2.1 ρ₂.2.2).choose_spec.choose_spec.2.1
    rw [relFrontier_delayAffineConeBall_eq one_half_pos exampleProlongedInitialDatum ρ₁.2.1] at h1
    rw [relFrontier_delayAffineConeBall_eq one_half_pos exampleProlongedInitialDatum ρ₂.2.1] at h2
    have hn1 : ‖chooseSol ρ₁ - exampleProlongedInitialDatum‖ = ρ₁.1 := h1.2
    have hn2 : ‖chooseSol ρ₂ - exampleProlongedInitialDatum‖ = ρ₂.1 := h2.2
    rw [heq, hn2] at hn1
    exact Subtype.ext hn1.symm
  have hIoc_unc : ¬ (Set.Ioc (0 : ℝ) (3 / 4)).Countable := by
    intro hc
    have hle := hc.le_aleph0
    rw [Cardinal.mk_Ioc_real (by norm_num : (0 : ℝ) < 3 / 4)] at hle
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hle
  refine ⟨Set.range chooseSol, ?_, ?_⟩
  · intro hcnt
    have hsub : (Set.univ : Set (Set.Ioc (0 : ℝ) (3 / 4))).Countable :=
      (Set.mapsTo_range chooseSol Set.univ).countable_of_injOn hinj.injOn hcnt
    exact hIoc_unc (Set.countable_coe_iff.mp (Set.countable_univ_iff.mp hsub))
  · rintro _ ⟨ρ, rfl⟩
    have hspec := (exists_pos_classical_example41_verbatim ρ.2.1 ρ.2.2).choose_spec.choose_spec
    exact ⟨_, hspec.1, hspec.2.2.1, hspec.2.2.2⟩

/-- **Existence of classical positive solutions for repaired Example 4.1 across all $\rho > 0$**:
when $t^3$ in $B[u]$ is replaced by $|t|^3$ (`exampleRepairedBoundaryFunctional`), there exist
$\lambda_\rho > 0$ and a nonnegative classical solution
$u_\rho \in \partial K_{\widehat\psi_3, \rho} \cap C^4([0, 1], \mathbb{R})$ for every
$\rho \in (0, +\infty)$. -/
theorem exists_pos_classical_example41_repaired {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (lam_ρ : ℝ) (u_ρ : ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ),
      0 < lam_ρ ∧
      u_ρ ∈ relFrontier (coneTranslate exampleProlongedInitialDatum (delayZeroCone (1 / 2)))
        (delayAffineConeBall one_half_pos exampleProlongedInitialDatum ρ) ∧
      (∀ x : Set.Icc (-(1 / 2 : ℝ)) 1, 0 ≤ u_ρ x) ∧
      SolvesClassicalFBVP 3 one_half_pos exampleInitialDatum exampleNonlinearity
        exampleRepairedBoundaryFunctional lam_ρ u_ρ := by
  let η_ρ : ℝ := 1 / (1 + (ρ + 1 / 8) ^ 2)
  have hη_pos : 0 < η_ρ := by dsimp only [η_ρ]; positivity
  have hB_lb : ∀ u ∈ relClosure (coneTranslate exampleProlongedInitialDatum (delayZeroCone (1 / 2)))
      (delayAffineConeBall one_half_pos exampleProlongedInitialDatum ρ),
      η_ρ ≤ exampleRepairedBoundaryFunctional u := by
    intro u hu
    have hhalf := abs_eval_half_le_of_mem_relClosure hρ hu
    have hsq : (u ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩) ^ 2 ≤ (ρ + 1 / 8) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hhalf 2
    have hdiv : η_ρ ≤ 1 / (1 + (u ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact hdiv.trans (one_div_one_add_sq_le_exampleRepairedBoundaryFunctional u)
  exact exists_pos_classical_fourthOrderFBVP 3 one_half_pos
    isAdmissibleInitialDatum_exampleInitialDatum
    isCaratheodoryNonlinearity_exampleNonlinearity
    continuous_uncurry_exampleNonlinearity
    exampleRepairedBoundaryFunctional hρ
    (exampleLowerDeltaExp ρ) (exampleLowerDeltaExp_nonneg ρ)
    (exampleLowerDeltaExp_le_exampleNonlinearity ρ)
    continuous_exampleRepairedBoundaryFunctional.continuousOn
    (isBounded_image_exampleRepairedBoundaryFunctional (isBounded_relClosure_example hρ))
    (fun u hu ↦ le_trans hη_pos.le (hB_lb u hu))
    hη_pos.le
    (fun u hu ↦ hB_lb u (relFrontier_subset_relClosure _ _ hu))
    (example_cond_c_holds_of_pos hη_pos)

/-- **Uncountable multiplicity for repaired Example 4.1**: the family
$\{u_\rho : \rho \in (0, +\infty)\}$ of nonnegative classical solutions to the repaired
Example 4.1 problem is uncountable. -/
theorem uncountable_solutions_example41_repaired :
    ∃ S : Set (ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ),
      ¬ S.Countable ∧
      ∀ u ∈ S, ∃ lam > 0,
        (∀ x : Set.Icc (-(1 / 2 : ℝ)) 1, 0 ≤ u x) ∧
        SolvesClassicalFBVP 3 one_half_pos exampleInitialDatum exampleNonlinearity
          exampleRepairedBoundaryFunctional lam u := by
  let chooseSol (ρ : Set.Ioi (0 : ℝ)) : ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ :=
    (exists_pos_classical_example41_repaired ρ.2).choose_spec.choose
  have hinj : Function.Injective chooseSol := by
    intro ρ₁ ρ₂ heq
    have h1 : chooseSol ρ₁ ∈
        relFrontier (coneTranslate exampleProlongedInitialDatum (delayZeroCone (1 / 2)))
          (delayAffineConeBall one_half_pos exampleProlongedInitialDatum ρ₁.1) :=
      (exists_pos_classical_example41_repaired ρ₁.2).choose_spec.choose_spec.2.1
    have h2 : chooseSol ρ₂ ∈
        relFrontier (coneTranslate exampleProlongedInitialDatum (delayZeroCone (1 / 2)))
          (delayAffineConeBall one_half_pos exampleProlongedInitialDatum ρ₂.1) :=
      (exists_pos_classical_example41_repaired ρ₂.2).choose_spec.choose_spec.2.1
    rw [relFrontier_delayAffineConeBall_eq one_half_pos exampleProlongedInitialDatum ρ₁.2] at h1
    rw [relFrontier_delayAffineConeBall_eq one_half_pos exampleProlongedInitialDatum ρ₂.2] at h2
    have hn1 : ‖chooseSol ρ₁ - exampleProlongedInitialDatum‖ = ρ₁.1 := h1.2
    have hn2 : ‖chooseSol ρ₂ - exampleProlongedInitialDatum‖ = ρ₂.1 := h2.2
    rw [heq, hn2] at hn1
    exact Subtype.ext hn1.symm
  have hIoi_unc : ¬ (Set.Ioi (0 : ℝ)).Countable := by
    intro hc
    have hle := hc.le_aleph0
    rw [Cardinal.mk_Ioi_real 0] at hle
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hle
  refine ⟨Set.range chooseSol, ?_, ?_⟩
  · intro hcnt
    have hsub : (Set.univ : Set (Set.Ioi (0 : ℝ))).Countable :=
      (Set.mapsTo_range chooseSol Set.univ).countable_of_injOn hinj.injOn hcnt
    exact hIoi_unc (Set.countable_coe_iff.mp (Set.countable_univ_iff.mp hsub))
  · rintro _ ⟨ρ, rfl⟩
    have hspec := (exists_pos_classical_example41_repaired ρ.2).choose_spec.choose_spec
    exact ⟨_, hspec.1, hspec.2.2.1, hspec.2.2.2⟩

end PositiveSolutionsExample41

end Papers.arxiv_2209_04619
