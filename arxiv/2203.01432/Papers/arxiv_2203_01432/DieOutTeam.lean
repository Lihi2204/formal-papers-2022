module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naghmeh Akhavan, James A. Yorke,
   "Extinction of multiple populations and a team of Die-out Lyapunov functions",
   arXiv:2203.01432, https://arxiv.org/abs/2203.01432, DOI: https://doi.org/10.1137/22m1500253.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2203_01432.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Die-Out Lyapunov Teams and Simultaneous Exponential Extinction (Section 4)

This module formalizes Section 4 and Theorem 2 (`thm:DieOut1`) of Naghmeh Akhavan and James A.
Yorke, *"Extinction of multiple populations and a team of Die-out Lyapunov functions"*
(`arXiv:2203.01432`, *SIAM J. Appl. Dyn. Syst.* 2023):

- Constant Lie derivative of `logLyapunov ν` along the resource and Lotka-Volterra vector fields
  (Fact `Lambda dot`), together with trajectory differentiation along both positive and
  support-positive nonnegative solutions.
- Coordinatewise zero/positivity invariance along nonnegative resource solutions via the
  integrating-factor representation `X t i = X 0 i * exp (∫ 0..t, (C i + (S *ᵥ Z s) i))`.
- Positivity of `posPartSum ν` (Fact `fact positivity`), the quantitative single-function decay
  bound (`lemma:die-out`) for both positive and support-positive solutions, and the doubly
  bounded coexistence balance (`cor1`).
- Geometric structure of the minimal-support team `team S` as finitely many lines through the
  origin (Fact `fact T is lines`), almost-everywhere non-orthogonality `∀ᵐ C ∂volume`,
  conformal span decomposition of arbitrary null vectors, uniform team bounds `teamA` / `teamB`
  (Fact `fact max a min b`), and disjoint-support selection (Fact `fact T`).
- Theorem 2 (`thm:DieOut1`): simultaneous exponential extinction of at least
  `k = finrank ℝ (nullSpace S)` species (all within `kernelCoords S`) on both `posOrthant d` and
  `nonnegOrthant d`.

## Source correspondence

`main.tex` (`arXiv:2203.01432`, Section 4):
- `Lambda dot`, `nu dot C`: `lieDeriv_logLyapunov_resource`, `isDieOutLyapunov_logLyapunov`,
  `hasDerivWithinAt_logLyapunov_comp`, `logLyapunov_comp_eq`.
- `fact positivity`: `posPartSum_pos_of_boundedPosSolution`, `posPartSum_pos_of_support_pos`.
- `lemma:die-out`: `lemma_dieOut_lyapunov`, `lemma_dieOut_lyapunov_of_support_pos`.
- `cor1`: `cor_doublyBounded_dotProduct_eq_zero`.
- `fact T is lines`: `support_ne_of_linearIndependent_team`, `team_eq_finite_punctured_lines`,
  `team_union_zero_eq_finite_lines`, `ae_forall_team_dotProduct_ne_zero`,
  `mem_span_team_of_mem_nullSpace`.
- `fact max a min b`: `fact_team_uniform_decay`.
- `fact T`: `fact_team_exists_disjoint_support`.
- `thm:DieOut1`: `thm_dieOut_posOrthant_of_nonOrthogonal`, `thm_dieOut_posOrthant`,
  `thm_dieOut_kernelCoords_nonnegOrthant_of_nonOrthogonal`,
  `thm_dieOut_kernelCoords_nonnegOrthant`, `thm_dieOut_nonnegOrthant_of_nonOrthogonal`,
  `thm_dieOut_nonnegOrthant`.
-/

public section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2203_01432

/-- Finite set `{i : Fin d | 0 < ν i}` of strictly positive coordinates of a vector `ν`. -/
noncomputable def posSupport {d : ℕ} (ν : Fin d → ℝ) : Finset (Fin d) :=
  by classical exact Finset.univ.filter (fun i : Fin d ↦ 0 < ν i)

/-- Definitional unfolding of `posSupport`. -/
theorem posSupport_def {d : ℕ} (ν : Fin d → ℝ) :
    posSupport ν = by classical exact Finset.univ.filter (fun i : Fin d ↦ 0 < ν i) := by
  rfl

@[simp, grind =]
theorem mem_posSupport_iff {d : ℕ} {ν : Fin d → ℝ} {i : Fin d} :
    i ∈ posSupport ν ↔ 0 < ν i := by
  classical
  simp [posSupport_def]

/-! ### Fact `Lambda dot` and Trajectory Differentiation -/

section LambdaDot

/-- For any left null vector `ν ∈ nullSpace S` and forcing `Z`, the Lie derivative of
`logLyapunov ν` along `resourceVectorField S C Z` is the constant `dotProduct ν C` everywhere on
`posOrthant d`. -/
theorem lieDeriv_logLyapunov_resource {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {C : Fin d → ℝ} {ν : Fin d → ℝ} (hν : ν ∈ nullSpace S) (Z : Fin d' → ℝ)
    {X : Fin d → ℝ} (hX : X ∈ posOrthant d) :
    ODE.orbitalDeriv (logLyapunov ν) (resourceVectorField S C Z) X = dotProduct ν C := by
  rw [ODE.orbitalDeriv_def, (hasFDerivAt_logLyapunov ν hX).fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    resourceVectorField_apply]
  have hterm :
      ∀ i : Fin d, ν i / X i * (X i * (C i + (S *ᵥ Z) i)) =
        ν i * C i + ν i * (S *ᵥ Z) i := fun i ↦ by
    have hXi : X i ≠ 0 := (mem_posOrthant_iff.mp hX i).ne'
    calc ν i / X i * (X i * (C i + (S *ᵥ Z) i))
        = (ν i / X i * X i) * (C i + (S *ᵥ Z) i) := by ring
      _ = ν i * (C i + (S *ᵥ Z) i) := by rw [div_mul_cancel₀ _ hXi]
      _ = ν i * C i + ν i * (S *ᵥ Z) i := by ring
  calc ∑ i : Fin d, ν i / X i * (X i * (C i + (S *ᵥ Z) i))
      = ∑ i : Fin d, (ν i * C i + ν i * (S *ᵥ Z) i) := Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = dotProduct ν C + dotProduct ν (S *ᵥ Z) := by
        rw [Finset.sum_add_distrib]
        rfl
    _ = dotProduct ν C := by
        rw [Matrix.dotProduct_mulVec, mem_nullSpace_iff_vecMul.mp hν, zero_dotProduct, add_zero]

/-- For any left null vector `ν ∈ nullSpace S`, the Lie derivative of `logLyapunov ν` along the
autonomous Lotka-Volterra vector field `lvVectorField S C` is constant `dotProduct ν C` on
`posOrthant d`. -/
theorem lieDeriv_logLyapunov_lv {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} {C : Fin d → ℝ}
    {ν : Fin d → ℝ} (hν : ν ∈ nullSpace S) {X : Fin d → ℝ} (hX : X ∈ posOrthant d) :
    ODE.orbitalDeriv (logLyapunov ν) (lvVectorField S C) X = dotProduct ν C := by
  have hveq : lvVectorField S C X = resourceVectorField S C X X := by
    ext i
    simp [lvVectorField_apply, resourceVectorField_apply]
  rw [ODE.orbitalDeriv_def, hveq, ← ODE.orbitalDeriv_def]
  exact lieDeriv_logLyapunov_resource hν X hX

/-- If `ν ∈ nullSpace S` satisfies `dotProduct ν C < 0`, then `logLyapunov ν` is a die-out
Lyapunov function for `resourceVectorField S C Z` for every forcing vector `Z`. -/
theorem isDieOutLyapunov_logLyapunov {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {C : Fin d → ℝ} {ν : Fin d → ℝ} (hν : ν ∈ nullSpace S) (hdot : dotProduct ν C < 0)
    (Z : Fin d' → ℝ) :
    IsDieOutLyapunov (resourceVectorField S C Z) (logLyapunov ν) := by
  rw [isDieOutLyapunov_iff]
  refine ⟨differentiableOn_logLyapunov ν, fun X hX ↦ ?_⟩
  rwa [lieDeriv_logLyapunov_resource hν Z hX]

/-- If `ν ∈ nullSpace S` satisfies `dotProduct ν C < 0`, then `logLyapunov ν` is a die-out
Lyapunov function for the autonomous Lotka-Volterra vector field `lvVectorField S C`. -/
theorem isDieOutLyapunov_logLyapunov_lv {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} {C : Fin d → ℝ}
    {ν : Fin d → ℝ} (hν : ν ∈ nullSpace S) (hdot : dotProduct ν C < 0) :
    IsDieOutLyapunov (lvVectorField S C) (logLyapunov ν) := by
  rw [isDieOutLyapunov_iff]
  refine ⟨differentiableOn_logLyapunov ν, fun X hX ↦ ?_⟩
  rwa [lieDeriv_logLyapunov_lv hν hX]

private lemma isPos_to_isNonneg {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ} {C : Fin d → ℝ}
    {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ} (hX : IsPosResourceSolution S C Z X) :
    IsNonnegResourceSolution S C Z X := by
  have hp := isResourceSolutionOn_iff.mp (isPosResourceSolution_iff.mp hX)
  exact isNonnegResourceSolution_iff.mpr (isResourceSolutionOn_iff.mpr
    ⟨hp.1, fun s hs ↦ posOrthant_subset_nonnegOrthant d (hp.2.1 s hs), hp.2.2⟩)

private lemma isPos_support_pos {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ} {C : Fin d → ℝ}
    {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ} (hX : IsPosResourceSolution S C Z X)
    (ν : Fin d → ℝ) :
    ∀ i ∈ Function.support ν, ∀ s ≥ 0, 0 < X s i :=
  let hp := isResourceSolutionOn_iff.mp (isPosResourceSolution_iff.mp hX)
  fun i _ s hs ↦ mem_posOrthant_iff.mp (hp.2.1 s hs) i

private lemma isBoundedPos_to_isBoundedNonneg {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {C : Fin d → ℝ} {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ} {β : ℝ}
    (hX : IsBoundedPosResourceSolution S C Z X β) :
    IsBoundedNonnegResourceSolution S C Z X β :=
  let hbp := isBoundedPosResourceSolution_iff.mp hX
  isBoundedNonnegResourceSolution_iff.mpr ⟨isPos_to_isNonneg hbp.1, hbp.2⟩

/-- Support-restricted differentiation of `t ↦ logLyapunov ν (X t)` along a nonnegative resource
solution whose coordinates in `Function.support ν` stay strictly positive on `[0, ∞)`. -/
theorem hasDerivWithinAt_logLyapunov_comp_of_support_pos {d d' : ℕ}
    {S : Matrix (Fin d) (Fin d') ℝ} {C : Fin d → ℝ} {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ}
    (hX : IsNonnegResourceSolution S C Z X) {ν : Fin d → ℝ} (hν : ν ∈ nullSpace S)
    (hsupp : ∀ i ∈ Function.support ν, ∀ t ≥ 0, 0 < X t i) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ logLyapunov ν (X s)) (dotProduct ν C) (Ici 0) t := by
  have hfun : (fun s ↦ logLyapunov ν (X s)) = fun s ↦ ∑ i : Fin d, ν i * Real.log (X s i) := by
    ext s
    rw [logLyapunov_apply]
  rw [hfun]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      HasDerivWithinAt (fun s ↦ ν i * Real.log (X s i)) (ν i * (C i + (S *ᵥ Z t) i))
        (Ici 0) t := by
    intro i _
    by_cases hni : ν i = 0
    · simp only [hni, zero_mul]
      exact hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
    · have hpos : 0 < X t i := hsupp i (Function.mem_support.mpr hni) t ht
      have hcoord := (isNonnegResourceSolution_iff.mp hX).hasDerivWithinAt_coord ht i
      have hlog : HasDerivWithinAt (fun s ↦ Real.log (X s i))
          ((X t i)⁻¹ * (X t i * (C i + (S *ᵥ Z t) i))) (Ici 0) t := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_log hpos.ne').comp_hasDerivWithinAt t hcoord
      have hsimp : ν i * ((X t i)⁻¹ * (X t i * (C i + (S *ᵥ Z t) i))) =
          ν i * (C i + (S *ᵥ Z t) i) := by
        rw [← mul_assoc, mul_assoc (ν i), ← mul_assoc (X t i)⁻¹,
          inv_mul_cancel₀ hpos.ne', one_mul]
      simpa [hsimp] using hlog.const_mul (ν i)
  have hsum := HasDerivWithinAt.fun_sum hterm
  have hdot_eq : ∑ i : Fin d, ν i * (C i + (S *ᵥ Z t) i) = dotProduct ν C := by
    calc ∑ i : Fin d, ν i * (C i + (S *ᵥ Z t) i)
        = ∑ i : Fin d, (ν i * C i + ν i * (S *ᵥ Z t) i) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = dotProduct ν C + dotProduct ν (S *ᵥ Z t) := by
          rw [Finset.sum_add_distrib]
          rfl
      _ = dotProduct ν C := by
          rw [Matrix.dotProduct_mulVec, mem_nullSpace_iff_vecMul.mp hν, zero_dotProduct, add_zero]
  simpa [hdot_eq] using hsum

/-- Along any positive resource solution, `t ↦ logLyapunov ν (X t)` has right/within derivative
`dotProduct ν C` at every `t ≥ 0`. -/
theorem hasDerivWithinAt_logLyapunov_comp {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {C : Fin d → ℝ} {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ}
    (hX : IsPosResourceSolution S C Z X) {ν : Fin d → ℝ} (hν : ν ∈ nullSpace S)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ logLyapunov ν (X s)) (dotProduct ν C) (Ici 0) t :=
  hasDerivWithinAt_logLyapunov_comp_of_support_pos (isPos_to_isNonneg hX) hν
    (isPos_support_pos hX ν) ht

/-- Support-restricted linear evolution of `logLyapunov ν (X t)` along a nonnegative resource
solution whose coordinates in `Function.support ν` stay strictly positive on `[0, ∞)`. -/
theorem logLyapunov_comp_eq_of_support_pos {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {C : Fin d → ℝ} {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ}
    (hX : IsNonnegResourceSolution S C Z X) {ν : Fin d → ℝ} (hν : ν ∈ nullSpace S)
    (hsupp : ∀ i ∈ Function.support ν, ∀ t ≥ 0, 0 < X t i) :
    ∀ t ≥ 0, logLyapunov ν (X t) = logLyapunov ν (X 0) + dotProduct ν C * t := by
  let g : ℝ → ℝ := fun s ↦ logLyapunov ν (X s) - dotProduct ν C * s
  have hderiv : ∀ s ≥ 0, HasDerivWithinAt g 0 (Ici 0) s := fun s hs ↦ by
    have h1 := hasDerivWithinAt_logLyapunov_comp_of_support_pos hX hν hsupp hs
    have h2 : HasDerivWithinAt (fun u : ℝ ↦ dotProduct ν C * u) (dotProduct ν C) (Ici 0) s := by
      simpa using ((hasDerivWithinAt_id s (Ici 0)).const_mul (dotProduct ν C))
    simpa [g, sub_self] using h1.fun_sub h2
  have hcont : ContinuousOn g (Ici 0) := fun s hs ↦ (hderiv s hs).continuousWithinAt
  intro t ht
  have hconst := constant_of_has_deriv_right_zero (hcont.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hderiv s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    t ⟨ht, le_rfl⟩
  have hg0 : g 0 = logLyapunov ν (X 0) := by simp [g]
  have hgt : g t = logLyapunov ν (X t) - dotProduct ν C * t := rfl
  linarith [hconst, hg0, hgt]

/-- Along any positive resource solution, `logLyapunov ν (X t) = logLyapunov ν (X 0) + (ν · C) t`
for all `t ≥ 0`. -/
theorem logLyapunov_comp_eq {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ} {C : Fin d → ℝ}
    {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ} (hX : IsPosResourceSolution S C Z X)
    {ν : Fin d → ℝ} (hν : ν ∈ nullSpace S) :
    ∀ t ≥ 0, logLyapunov ν (X t) = logLyapunov ν (X 0) + dotProduct ν C * t :=
  logLyapunov_comp_eq_of_support_pos (isPos_to_isNonneg hX) hν (isPos_support_pos hX ν)

end LambdaDot

/-! ### Coordinate Zero/Positivity Dichotomy -/

section CoordinateDichotomy

/-- Integrating-factor representation for each coordinate of a nonnegative resource solution:
`X t i = X 0 i * Real.exp (∫ s in 0..t, (C i + (S *ᵥ Z (max s 0)) i))` for all `t ≥ 0`. -/
theorem coord_eq_mul_exp_integral_of_nonnegResourceSolution {d d' : ℕ}
    {S : Matrix (Fin d) (Fin d') ℝ} {C : Fin d → ℝ} {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ}
    (hX : IsNonnegResourceSolution S C Z X) (i : Fin d) :
    ∀ t ≥ 0,
      X t i = X 0 i * Real.exp (∫ s in (0 : ℝ)..t, (C i + (S *ᵥ Z (max s 0)) i)) := by
  have hsol := isNonnegResourceSolution_iff.mp hX
  have hZ_cont : ContinuousOn Z (Ici 0) := (isResourceSolutionOn_iff.mp hsol).1
  let r : ℝ → ℝ := fun s ↦ C i + (S *ᵥ Z (max s 0)) i
  have hr_cont : Continuous r := by
    have hZmax : Continuous (fun s : ℝ ↦ Z (max s 0)) :=
      hZ_cont.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
    have hmul : Continuous (fun s : ℝ ↦ (S *ᵥ Z (max s 0)) i) :=
      (continuous_apply i).comp (S.mulVecLin.continuous_of_finiteDimensional.comp hZmax)
    exact continuous_const.add hmul
  let φ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, r s
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (r t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hr_cont.intervalIntegrable 0 t)
      hr_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hr_cont.continuousAt
  let g : ℝ → ℝ := fun s ↦ X s i * Real.exp (-φ s)
  have hg_deriv : ∀ s ≥ 0, HasDerivWithinAt g 0 (Ici 0) s := fun s hs ↦ by
    have hX_deriv := hsol.hasDerivWithinAt_coord hs i
    have hexp_deriv : HasDerivAt (fun u ↦ Real.exp (-φ u)) (Real.exp (-φ s) * (-r s)) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-φ s)).comp s (hφ_deriv s).neg
    have hprod : HasDerivWithinAt g
        (X s i * (C i + (S *ᵥ Z s) i) * Real.exp (-φ s) +
          -(X s i * (Real.exp (-φ s) * r s))) (Ici 0) s := by
      simpa [g] using hX_deriv.fun_mul hexp_deriv.hasDerivWithinAt
    have hrs : r s = C i + (S *ᵥ Z s) i := by simp [r, max_eq_left hs]
    have hzero : X s i * (C i + (S *ᵥ Z s) i) * Real.exp (-φ s) +
        -(X s i * (Real.exp (-φ s) * r s)) = 0 := by
      rw [hrs]
      ring
    rwa [hzero] at hprod
  have hg_cont : ContinuousOn g (Ici 0) := fun s hs ↦ (hg_deriv s hs).continuousWithinAt
  intro t ht
  have hconst := constant_of_has_deriv_right_zero (hg_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hg_deriv s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    t ⟨ht, le_rfl⟩
  have hg0 : g 0 = X 0 i := by simp [g, φ]
  have heq : X t i * Real.exp (-φ t) = X 0 i := hconst.trans hg0
  calc X t i = (X t i * Real.exp (-φ t)) * Real.exp (φ t) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = X 0 i * Real.exp (φ t) := by rw [heq]

/-- If coordinate `i` of a nonnegative resource solution starts at `0`, it remains identically `0`
for all `t ≥ 0`. -/
theorem coord_eq_zero_of_nonnegResourceSolution {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {C : Fin d → ℝ} {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ}
    (hX : IsNonnegResourceSolution S C Z X) {i : Fin d} (h0 : X 0 i = 0) :
    ∀ t ≥ 0, X t i = 0 := fun t ht ↦ by
  rw [coord_eq_mul_exp_integral_of_nonnegResourceSolution hX i t ht, h0, zero_mul]

/-- If coordinate `i` of a nonnegative resource solution starts strictly positive, it remains
strictly positive for all `t ≥ 0`. -/
theorem coord_pos_of_nonnegResourceSolution {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {C : Fin d → ℝ} {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ}
    (hX : IsNonnegResourceSolution S C Z X) {i : Fin d} (h0 : 0 < X 0 i) :
    ∀ t ≥ 0, 0 < X t i := fun t ht ↦ by
  rw [coord_eq_mul_exp_integral_of_nonnegResourceSolution hX i t ht]
  exact mul_pos h0 (Real.exp_pos _)

/-- Coordinate zero/positivity dichotomy along any nonnegative resource solution: every coordinate
is either identically zero for `t ≥ 0` or strictly positive for all `t ≥ 0`. -/
theorem coord_eq_zero_or_pos_of_nonnegResourceSolution {d d' : ℕ}
    {S : Matrix (Fin d) (Fin d') ℝ} {C : Fin d → ℝ} {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ}
    (hX : IsNonnegResourceSolution S C Z X) (i : Fin d) :
    (∀ t ≥ 0, X t i = 0) ∨ (∀ t ≥ 0, 0 < X t i) := by
  have hnonneg : 0 ≤ X 0 i :=
    mem_nonnegOrthant_iff.mp
      ((isResourceSolutionOn_iff.mp (isNonnegResourceSolution_iff.mp hX)).2.1 0 le_rfl) i
  rcases hnonneg.eq_or_lt with h0 | hpos
  · exact Or.inl (coord_eq_zero_of_nonnegResourceSolution hX h0.symm)
  · exact Or.inr (coord_pos_of_nonnegResourceSolution hX hpos)

end CoordinateDichotomy

/-! ### Fact `fact positivity`, Lemma `lemma:die-out`, and Corollary `cor1` -/

section DieOutLemma

/-- Along a bounded nonnegative solution whose coordinates in `Function.support ν` are positive,
`dotProduct ν C < 0` forces `0 < β`. -/
theorem bound_pos_of_support_pos {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ} {C : Fin d → ℝ}
    {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ} {β : ℝ}
    (hX : IsBoundedNonnegResourceSolution S C Z X β) {ν : Fin d → ℝ}
    (hsupp : ∀ i ∈ Function.support ν, ∀ t ≥ 0, 0 < X t i) (hdot : dotProduct ν C < 0) :
    0 < β := by
  have hν_ne : ν ≠ 0 := by
    intro h0
    simp [h0] at hdot
  obtain ⟨i, hi⟩ := Function.support_nonempty_iff.mpr hν_ne
  exact lt_of_lt_of_le (hsupp i hi 0 le_rfl)
    ((isBoundedNonnegResourceSolution_iff.mp hX).2 0 le_rfl i)

/-- Along a bounded positive resource solution, `dotProduct ν C < 0` forces `0 < β`. -/
theorem bound_pos_of_boundedPosSolution {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {C : Fin d → ℝ} {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ} {β : ℝ}
    (hX : IsBoundedPosResourceSolution S C Z X β) {ν : Fin d → ℝ}
    (hdot : dotProduct ν C < 0) : 0 < β :=
  bound_pos_of_support_pos (isBoundedPos_to_isBoundedNonneg hX)
    (isPos_support_pos (isBoundedPosResourceSolution_iff.mp hX).1 ν) hdot

/-- Support-restricted positivity of the positive-part sum: if `X` is a bounded nonnegative resource
solution with `X t i > 0` for all `i ∈ Function.support ν` and `dotProduct ν C < 0`, then
`0 < posPartSum ν`. -/
theorem posPartSum_pos_of_support_pos {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {C : Fin d → ℝ} {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ} {β : ℝ}
    (hX : IsBoundedNonnegResourceSolution S C Z X β) {ν : Fin d → ℝ}
    (hν : ν ∈ nullSpace S) (hsupp : ∀ i ∈ Function.support ν, ∀ t ≥ 0, 0 < X t i)
    (hdot : dotProduct ν C < 0) :
    0 < posPartSum ν := by
  have hX' := (isBoundedNonnegResourceSolution_iff.mp hX).1
  have hβ : ∀ t ≥ 0, ∀ i : Fin d, X t i ≤ β := (isBoundedNonnegResourceSolution_iff.mp hX).2
  by_contra hnpos
  have hle0 : ∀ i : Fin d, ν i ≤ 0 := by
    intro i
    by_contra hi
    exact hnpos (posPartSum_pos_iff.mpr ⟨i, not_le.mp hi⟩)
  have hlower : ∀ t ≥ 0, ∑ i : Fin d, ν i * Real.log β ≤ logLyapunov ν (X t) := by
    intro t ht
    rw [logLyapunov_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases (hle0 i).eq_or_lt with hi0 | hineg
    · simp [hi0]
    · have hpos : 0 < X t i := hsupp i (Function.mem_support.mpr hineg.ne) t ht
      have hlog : Real.log (X t i) ≤ Real.log β := Real.log_le_log hpos (hβ t ht i)
      exact mul_le_mul_of_nonpos_left hlog hineg.le
  let M : ℝ := ∑ i : Fin d, ν i * Real.log β
  let t : ℝ := max 0 ((logLyapunov ν (X 0) - M + 1) / (-dotProduct ν C))
  have ht0 : 0 ≤ t := le_max_left 0 _
  have hneg_pos : 0 < -dotProduct ν C := neg_pos.mpr hdot
  have hmul : logLyapunov ν (X 0) - M + 1 ≤ (-dotProduct ν C) * t := by
    have hdiv : (logLyapunov ν (X 0) - M + 1) / (-dotProduct ν C) ≤ t := le_max_right 0 _
    simpa [mul_comm] using (div_le_iff₀ hneg_pos).mp hdiv
  have hcomp := logLyapunov_comp_eq_of_support_pos hX' hν hsupp t ht0
  have hcontra := hlower t ht0
  linarith

/-- Positivity of the positive-part sum: if `X` is a bounded positive resource solution,
`ν ∈ nullSpace S`, and `dotProduct ν C < 0`, then `0 < posPartSum ν` (equivalently
`∃ j, 0 < ν j`). -/
theorem posPartSum_pos_of_boundedPosSolution {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {C : Fin d → ℝ} {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ} {β : ℝ}
    (hX : IsBoundedPosResourceSolution S C Z X β) {ν : Fin d → ℝ}
    (hν : ν ∈ nullSpace S) (hdot : dotProduct ν C < 0) :
    0 < posPartSum ν :=
  posPartSum_pos_of_support_pos (isBoundedPos_to_isBoundedNonneg hX) hν
    (isPos_support_pos (isBoundedPosResourceSolution_iff.mp hX).1 ν) hdot

private lemma dieOutB_eq_neg_dotProduct_div {d : ℕ} {ν C : Fin d → ℝ}
    (hpos : 0 < posPartSum ν) (hdot : dotProduct ν C < 0) :
    dieOutB ν C = -dotProduct ν C / posPartSum ν := by
  rw [dieOutB_def]
  have hdot_eq : dotProduct (fun i ↦ ν i / posPartSum ν) C = dotProduct ν C / posPartSum ν := by
    simp only [dotProduct, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hdot_eq, abs_of_neg (div_neg_of_neg_of_pos hdot hpos), neg_div]

/-- Support-restricted single-function exponential die-out bound: for a bounded nonnegative
resource solution with `X t i > 0` on `Function.support ν` and `dotProduct ν C < 0`, the
positive-coordinate minimum decays exponentially with explicit constants `dieOutA ν (X 0) β` and
`dieOutB ν C > 0`. -/
theorem lemma_dieOut_lyapunov_of_support_pos {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {C : Fin d → ℝ} {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ} {β : ℝ}
    (hX : IsBoundedNonnegResourceSolution S C Z X β) {ν : Fin d → ℝ}
    (hν : ν ∈ nullSpace S) (hsupp : ∀ i ∈ Function.support ν, ∀ t ≥ 0, 0 < X t i)
    (hdot : dotProduct ν C < 0) :
    ∃ hP : (posSupport ν).Nonempty,
      0 < dieOutB ν C ∧
        ∀ t ≥ 0,
          (posSupport ν).inf' hP (fun i ↦ X t i) ≤
            Real.exp (dieOutA ν (X 0) β - dieOutB ν C * t) := by
  classical
  have hpos_sum : 0 < posPartSum ν := posPartSum_pos_of_support_pos hX hν hsupp hdot
  obtain ⟨j, hj⟩ := posPartSum_pos_iff.mp hpos_sum
  have hP : (posSupport ν).Nonempty := ⟨j, mem_posSupport_iff.mpr hj⟩
  have hb_eq : dieOutB ν C = -dotProduct ν C / posPartSum ν :=
    dieOutB_eq_neg_dotProduct_div hpos_sum hdot
  have hb_pos : 0 < dieOutB ν C := by
    rw [hb_eq]
    exact div_pos (neg_pos.mpr hdot) hpos_sum
  refine ⟨hP, hb_pos, fun t ht ↦ ?_⟩
  let P : Finset (Fin d) := posSupport ν
  let N : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ ν i < 0)
  let m : ℝ := P.inf' hP (fun i ↦ X t i)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hP).mpr fun i hi ↦
    hsupp i (Function.mem_support.mpr (mem_posSupport_iff.mp hi).ne') t ht
  have hbd : ∀ i : Fin d, X t i ≤ β := (isBoundedNonnegResourceSolution_iff.mp hX).2 t ht
  have hP_sum : posPartSum ν * Real.log m ≤ ∑ i ∈ P, ν i * Real.log (X t i) := by
    have hP_eq : P = Finset.univ.filter (fun i : Fin d ↦ 0 < ν i) := by
      ext i
      simp [P, mem_posSupport_iff]
    rw [posPartSum_def, ← hP_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_pos : 0 < ν i := mem_posSupport_iff.mp hi
    have hXi_pos : 0 < X t i := hsupp i (Function.mem_support.mpr hi_pos.ne') t ht
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log hm_pos (Finset.inf'_le (fun k ↦ X t k) hi)) hi_pos.le
  have hN_sum : Real.log β * ∑ i ∈ N, ν i ≤ ∑ i ∈ N, ν i * Real.log (X t i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_neg : ν i < 0 := (Finset.mem_filter.mp hi).2
    have hXi_pos : 0 < X t i := hsupp i (Function.mem_support.mpr hi_neg.ne) t ht
    rw [mul_comm (Real.log β) (ν i)]
    exact mul_le_mul_of_nonpos_left (Real.log_le_log hXi_pos (hbd i)) hi_neg.le
  have hsplit : logLyapunov ν (X t) =
      (∑ i ∈ P, ν i * Real.log (X t i)) + (∑ i ∈ N, ν i * Real.log (X t i)) := by
    rw [logLyapunov_apply]
    have hdisj : Disjoint P N := Finset.disjoint_left.mpr fun i hiP hiN ↦
      lt_asymm (mem_posSupport_iff.mp hiP) (Finset.mem_filter.mp hiN).2
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hi0 : ν i = 0 := by
      rcases lt_trichotomy (ν i) 0 with hlt | heq | hgt
      · exact False.elim
          (hi (Finset.mem_union_right P (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)))
      · exact heq
      · exact False.elim
          (hi (Finset.mem_union_left N (mem_posSupport_iff.mpr hgt)))
    simp [hi0]
  have hcomp := logLyapunov_comp_eq_of_support_pos
    (isBoundedNonnegResourceSolution_iff.mp hX).1 hν hsupp t ht
  have hineq : posPartSum ν * Real.log m + Real.log β * ∑ i ∈ N, ν i ≤
      logLyapunov ν (X 0) + dotProduct ν C * t := by
    linarith [hP_sum, hN_sum, hsplit, hcomp]
  have ha_eq : dieOutA ν (X 0) β =
      (-Real.log β * ∑ i ∈ N, ν i + logLyapunov ν (X 0)) / posPartSum ν := by
    rw [dieOutA_def, logLyapunov_apply]
    simp only [N]
    rw [add_div, mul_div_assoc, Finset.sum_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hlog_m : Real.log m ≤ dieOutA ν (X 0) β - dieOutB ν C * t := by
    rw [ha_eq, hb_eq]
    have hmul_pos : posPartSum ν * Real.log m ≤
        (-Real.log β * ∑ i ∈ N, ν i + logLyapunov ν (X 0)) - (-dotProduct ν C) * t := by
      linarith
    have hdiv := (le_div_iff₀' hpos_sum).mpr hmul_pos
    calc Real.log m
        ≤ (-Real.log β * ∑ i ∈ N, ν i + logLyapunov ν (X 0) - (-dotProduct ν C) * t) /
            posPartSum ν := hdiv
      _ = (-Real.log β * ∑ i ∈ N, ν i + logLyapunov ν (X 0)) / posPartSum ν -
            (-dotProduct ν C) / posPartSum ν * t := by ring
  calc m = Real.exp (Real.log m) := (Real.exp_log hm_pos).symm
    _ ≤ Real.exp (dieOutA ν (X 0) β - dieOutB ν C * t) := Real.exp_le_exp.mpr hlog_m

/-- Single-function exponential die-out bound: for any bounded positive resource solution `X` and
left null vector `ν ∈ nullSpace S` with `dotProduct ν C < 0`, the positive-coordinate set
`P = posSupport ν` is nonempty, `0 < dieOutB ν C`, and
`P.inf' hP (fun i ↦ X t i) ≤ Real.exp (dieOutA ν (X 0) β - dieOutB ν C * t)` for all `t ≥ 0`.
By `dieOutA_smul_pos` and `dieOutB_smul_pos`, these constants depend on `ν` only via the
normalized direction `ν / posPartSum ν`. -/
theorem lemma_dieOut_lyapunov {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ} {C : Fin d → ℝ}
    {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ} {β : ℝ}
    (hX : IsBoundedPosResourceSolution S C Z X β) {ν : Fin d → ℝ} (hν : ν ∈ nullSpace S)
    (hdot : dotProduct ν C < 0) :
    ∃ hP : (posSupport ν).Nonempty,
      0 < dieOutB ν C ∧
        ∀ t ≥ 0,
          (posSupport ν).inf' hP (fun i ↦ X t i) ≤
            Real.exp (dieOutA ν (X 0) β - dieOutB ν C * t) :=
  lemma_dieOut_lyapunov_of_support_pos (isBoundedPos_to_isBoundedNonneg hX) hν
    (isPos_support_pos (isBoundedPosResourceSolution_iff.mp hX).1 ν) hdot

/-- Coexistence orthogonality condition: if the resource system admits a doubly bounded solution
`X`, then every left null vector `ν ∈ nullSpace S` satisfies `dotProduct ν C = 0`. -/
theorem cor_doublyBounded_dotProduct_eq_zero {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {C : Fin d → ℝ} {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ}
    (hX : IsDoublyBoundedSolution S C Z X) :
    ∀ ν ∈ nullSpace S, dotProduct ν C = 0 := by
  intro ν hν
  by_contra hne
  have hdb := isDoublyBoundedSolution_iff.mp hX
  rcases hdb.2 with ⟨β, hβ_pos, hbd⟩
  have hbdd : IsBoundedPosResourceSolution S C Z X β :=
    isBoundedPosResourceSolution_iff.mpr ⟨hdb.1, fun t ht i ↦ (hbd t ht i).2.le⟩
  have hneg : ∃ ν' ∈ nullSpace S, dotProduct ν' C < 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨ν, hν, hlt⟩
    · refine ⟨-ν, (nullSpace S).neg_mem hν, ?_⟩
      simp [hgt]
  rcases hneg with ⟨ν', hν', hdot⟩
  obtain ⟨hP, hb_pos, hdecay⟩ := lemma_dieOut_lyapunov hbdd hν' hdot
  let t : ℝ := max 0 ((dieOutA ν' (X 0) β - Real.log (1 / β)) / dieOutB ν' C)
  have ht0 : 0 ≤ t := le_max_left 0 _
  have hlow : 1 / β < (posSupport ν').inf' hP (fun i ↦ X t i) :=
    (Finset.lt_inf'_iff hP).mpr fun i _ ↦ (hbd t ht0 i).1
  have hexp_arg : dieOutA ν' (X 0) β - dieOutB ν' C * t ≤ Real.log (1 / β) := by
    have hdiv : (dieOutA ν' (X 0) β - Real.log (1 / β)) / dieOutB ν' C ≤ t := le_max_right 0 _
    have hmul : dieOutA ν' (X 0) β - Real.log (1 / β) ≤ dieOutB ν' C * t := by
      simpa [mul_comm] using (div_le_iff₀ hb_pos).mp hdiv
    linarith
  have hup : Real.exp (dieOutA ν' (X 0) β - dieOutB ν' C * t) ≤ 1 / β := by
    calc Real.exp (dieOutA ν' (X 0) β - dieOutB ν' C * t)
        ≤ Real.exp (Real.log (1 / β)) := Real.exp_le_exp.mpr hexp_arg
      _ = 1 / β := Real.exp_log (one_div_pos.mpr hβ_pos)
  exact not_le_of_gt hlow ((hdecay t ht0).trans hup)

end DieOutLemma

/-! ### Geometry of the Minimal-Support Team `team S` -/

section TeamGeometry

/-- Two linearly independent vectors in `team S` cannot share the same support. -/
theorem support_ne_of_linearIndependent_team {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {ν η : Fin d → ℝ} (hν : ν ∈ team S) (hη : η ∈ team S)
    (hli : LinearIndependent ℝ ![ν, η]) :
    Function.support ν ≠ Function.support η := by
  intro hsupp
  rw [mem_team_iff] at hν hη
  obtain ⟨c, _, hc⟩ := hν.exists_smul_eq_of_support_eq hη hsupp
  rw [Fintype.linearIndependent_iff] at hli
  have hsum : ∑ i : Fin 2, (![c, -1] : Fin 2 → ℝ) i • ![ν, η] i = 0 := by
    simp [Fin.sum_univ_two, hc]
  have h1 := hli ![c, -1] hsum 1
  norm_num at h1

/-- The collection of supports realized by vectors in `team S` is finite. -/
theorem finite_support_image_team {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) :
    (Function.support '' team S).Finite :=
  (Set.finite_univ : (Set.univ : Set (Set (Fin d))).Finite).subset (Set.subset_univ _)

/-- Punctured-line structure of the minimal-support team: `team S` is a finite union of
1-dimensional subspaces minus the origin. -/
theorem team_eq_finite_punctured_lines {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) :
    ∃ L : Finset (Submodule ℝ (Fin d → ℝ)),
      (∀ ℓ ∈ L, Module.finrank ℝ ℓ = 1) ∧
        team S = ⋃ ℓ ∈ L, ((ℓ : Set (Fin d → ℝ)) \ {0}) := by
  classical
  let 𝒮 : Finset (Finset (Fin d)) :=
    Finset.univ.filter fun σ ↦ ∃ ν ∈ team S, (Function.support ν).toFinset = σ
  have hchoose : ∀ σ ∈ 𝒮, ∃ ν ∈ team S, (Function.support ν).toFinset = σ :=
    fun σ hσ ↦ (Finset.mem_filter.mp hσ).2
  let rep : Finset (Fin d) → Fin d → ℝ := fun σ ↦
    if hσ : σ ∈ 𝒮 then (hchoose σ hσ).choose else 0
  have hrep_mem : ∀ {σ}, σ ∈ 𝒮 → rep σ ∈ team S := fun {σ} hσ ↦ by
    simp only [rep, dite_eq_left hσ]
    exact (hchoose σ hσ).choose_spec.1
  have hrep_supp : ∀ {σ}, σ ∈ 𝒮 → (Function.support (rep σ)).toFinset = σ := fun {σ} hσ ↦ by
    simp only [rep, dite_eq_left hσ]
    exact (hchoose σ hσ).choose_spec.2
  let L : Finset (Submodule ℝ (Fin d → ℝ)) := 𝒮.image fun σ ↦ Submodule.span ℝ {rep σ}
  refine ⟨L, ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hℓ
    have hne : rep σ ≠ 0 := (mem_team_iff.mp (hrep_mem hσ)).ne_zero
    exact finrank_span_singleton hne
  · ext ν
    constructor
    · intro hν
      let σ : Finset (Fin d) := (Function.support ν).toFinset
      have hσ : σ ∈ 𝒮 := Finset.mem_filter.mpr ⟨Finset.mem_univ σ, ⟨ν, hν, rfl⟩⟩
      have hsupp_eq : Function.support (rep σ) = Function.support ν := by
        rw [← Set.toFinset_inj]
        exact hrep_supp hσ
      obtain ⟨c, _, hc⟩ := (mem_team_iff.mp (hrep_mem hσ)).exists_smul_eq_of_support_eq
        (mem_team_iff.mp hν) hsupp_eq
      refine Set.mem_iUnion₂.mpr ⟨Submodule.span ℝ {rep σ},
        Finset.mem_image_of_mem _ hσ, ?_, (mem_team_iff.mp hν).ne_zero⟩
      rw [hc]
      exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
    · intro hmem
      obtain ⟨ℓ, hℓ, hν_mem, hν_ne⟩ := Set.mem_iUnion₂.mp hmem
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hℓ
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hν_mem
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hc
        exact hν_ne hc.symm
      rw [← hc]
      exact team_smul (hrep_mem hσ) hc0

private lemma team_nonempty_of_finrank_pos {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    (hfin : 0 < Module.finrank ℝ (nullSpace S)) : (team S).Nonempty := by
  have hne : nullSpace S ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hfin
    exact lt_irrefl 0 hfin
  obtain ⟨z, hzW, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨h, g, _, hzsum, hgelem, _, _⟩ :=
    PaperLib.CircuitImbalance.exists_conformal_elementaryVector_sum (nullSpace S) hzW
  have hh_pos : 0 < h := by
    by_contra h0
    have heq : h = 0 := Nat.eq_zero_of_not_pos h0
    subst heq
    exact hz0 (by simpa using hzsum)
  exact ⟨g ⟨0, hh_pos⟩, mem_team_iff.mpr (hgelem ⟨0, hh_pos⟩)⟩

private lemma span_singleton_eq_of_finrank_one {d : ℕ} {ℓ : Submodule ℝ (Fin d → ℝ)}
    (hdim : Module.finrank ℝ ℓ = 1) {v : Fin d → ℝ} (hv_mem : v ∈ (ℓ : Set (Fin d → ℝ)))
    (hv_ne : v ≠ 0) :
    Submodule.span ℝ {v} = ℓ := by
  have hle : Submodule.span ℝ {v} ≤ ℓ :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem)
  exact Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_span_singleton hv_ne, hdim])

/-- Full-line structure of `team S ∪ {0}` when `0 < finrank ℝ (nullSpace S)`: `team S ∪ {0}` is
the union of finitely many 1-dimensional subspaces through the origin, in bijection with the
distinct supports `Function.support '' team S`. -/
theorem team_union_zero_eq_finite_lines {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ)
    (hfin : 0 < Module.finrank ℝ (nullSpace S)) :
    ∃ L : Finset (Submodule ℝ (Fin d → ℝ)),
      (∀ ℓ ∈ L, Module.finrank ℝ ℓ = 1) ∧
        (team S ∪ {0} = ⋃ ℓ ∈ L, (ℓ : Set (Fin d → ℝ))) ∧
        ∃ f : ↥(L : Set (Submodule ℝ (Fin d → ℝ))) → ↥(Function.support '' team S),
          Function.Bijective f := by
  obtain ⟨L, hL_dim, hL_eq⟩ := team_eq_finite_punctured_lines S
  have hL_nonempty : L.Nonempty := by
    obtain ⟨ν, hν⟩ := team_nonempty_of_finrank_pos hfin
    rw [hL_eq] at hν
    obtain ⟨ℓ, hℓ, _⟩ := Set.mem_iUnion₂.mp hν
    exact ⟨ℓ, hℓ⟩
  refine ⟨L, hL_dim, ?_, ?_⟩
  · ext ν
    constructor
    · rintro (hν | rfl)
      · rw [hL_eq] at hν
        obtain ⟨ℓ, hℓ, hνℓ, _⟩ := Set.mem_iUnion₂.mp hν
        exact Set.mem_iUnion₂.mpr ⟨ℓ, hℓ, hνℓ⟩
      · obtain ⟨ℓ₀, hℓ₀⟩ := hL_nonempty
        exact Set.mem_iUnion₂.mpr ⟨ℓ₀, hℓ₀, ℓ₀.zero_mem⟩
    · intro hν
      obtain ⟨ℓ, hℓ, hνℓ⟩ := Set.mem_iUnion₂.mp hν
      by_cases h0 : ν = 0
      · exact Or.inr h0
      · exact Or.inl (hL_eq ▸ Set.mem_iUnion₂.mpr ⟨ℓ, hℓ, hνℓ, h0⟩)
  · have hex_nz : ∀ ℓ : ↥(L : Set (Submodule ℝ (Fin d → ℝ))),
        ∃ v ∈ (ℓ.1 : Set (Fin d → ℝ)), v ≠ 0 := fun ℓ ↦ by
      have hbot : ℓ.1 ≠ ⊥ := by
        intro h0
        have hd1 := hL_dim ℓ.1 ℓ.2
        rw [h0, finrank_bot] at hd1
        omega
      exact Submodule.exists_mem_ne_zero_of_ne_bot hbot
    let pick : ↥(L : Set (Submodule ℝ (Fin d → ℝ))) → Fin d → ℝ := fun ℓ ↦ (hex_nz ℓ).choose
    have hpick_mem : ∀ ℓ, pick ℓ ∈ (ℓ.1 : Set (Fin d → ℝ)) := fun ℓ ↦ (hex_nz ℓ).choose_spec.1
    have hpick_ne : ∀ ℓ, pick ℓ ≠ 0 := fun ℓ ↦ (hex_nz ℓ).choose_spec.2
    have hpick_team : ∀ ℓ, pick ℓ ∈ team S := fun ℓ ↦
      hL_eq ▸ Set.mem_iUnion₂.mpr ⟨ℓ.1, ℓ.2, hpick_mem ℓ, hpick_ne ℓ⟩
    let f : ↥(L : Set (Submodule ℝ (Fin d → ℝ))) → ↥(Function.support '' team S) :=
      fun ℓ ↦ ⟨Function.support (pick ℓ), ⟨pick ℓ, hpick_team ℓ, rfl⟩⟩
    refine ⟨f, ?_, ?_⟩
    · intro ℓ₁ ℓ₂ heq
      have hsupp : Function.support (pick ℓ₁) = Function.support (pick ℓ₂) :=
        congrArg Subtype.val heq
      obtain ⟨c, hc0, hc⟩ := (mem_team_iff.mp (hpick_team ℓ₁)).exists_smul_eq_of_support_eq
        (mem_team_iff.mp (hpick_team ℓ₂)) hsupp
      have hsub1 := span_singleton_eq_of_finrank_one (hL_dim ℓ₁.1 ℓ₁.2)
        (hpick_mem ℓ₁) (hpick_ne ℓ₁)
      have hsub2 := span_singleton_eq_of_finrank_one (hL_dim ℓ₂.1 ℓ₂.2)
        (hpick_mem ℓ₂) (hpick_ne ℓ₂)
      apply Subtype.ext
      rw [← hsub1, ← hsub2, hc]
      exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc0) (pick ℓ₁)).symm
    · rintro ⟨s, ν, hν, rfl⟩
      have hν_mem : ν ∈ ⋃ ℓ ∈ L, ((ℓ : Set (Fin d → ℝ)) \ {0}) := hL_eq ▸ hν
      obtain ⟨ℓ, hℓ, hνℓ, hν0⟩ := Set.mem_iUnion₂.mp hν_mem
      refine ⟨⟨ℓ, hℓ⟩, Subtype.ext ?_⟩
      change Function.support (pick ⟨ℓ, hℓ⟩) = Function.support ν
      have hspan := span_singleton_eq_of_finrank_one (hL_dim ℓ hℓ)
        (hpick_mem ⟨ℓ, hℓ⟩) (hpick_ne ⟨ℓ, hℓ⟩)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hνℓ)
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hc
        exact hν0 hc.symm
      rw [← hc]
      ext i
      simp [Function.mem_support, hc0]

/-- Almost-everywhere non-orthogonality to the minimal-support team: for Lebesgue-almost every
growth vector `C : Fin d → ℝ`, every minimal-support null vector `ν ∈ team S` satisfies
`dotProduct ν C ≠ 0`. -/
theorem ae_forall_team_dotProduct_ne_zero {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) :
    ∀ᵐ C ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin d → ℝ)),
      ∀ ν ∈ team S, dotProduct ν C ≠ 0 := by
  obtain ⟨L, hL_dim, hL_eq⟩ := team_eq_finite_punctured_lines S
  have hex_nz : ∀ ℓ ∈ L, ∃ v ∈ (ℓ : Set (Fin d → ℝ)), v ≠ 0 := fun ℓ hℓ ↦ by
    have hbot : ℓ ≠ ⊥ := by
      intro h0
      have hd1 := hL_dim ℓ hℓ
      rw [h0, finrank_bot] at hd1
      omega
    exact Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hae_line : ∀ ℓ ∈ L,
      ∀ᵐ C ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin d → ℝ)),
        ∀ v ∈ (ℓ : Set (Fin d → ℝ)), v ≠ 0 → dotProduct v C ≠ 0 := by
    intro ℓ hℓ
    obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := hex_nz ℓ hℓ
    let φ : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun C ↦ dotProduct v₀ C
        map_add' := fun C₁ C₂ ↦ dotProduct_add v₀ C₁ C₂
        map_smul' := fun r C ↦ dotProduct_smul r v₀ C }
    have hker_ne : LinearMap.ker φ ≠ ⊤ := by
      intro htop
      have hv₀_ker : v₀ ∈ LinearMap.ker φ := htop.symm ▸ Submodule.mem_top
      have hsum : ∑ i : Fin d, v₀ i * v₀ i = 0 := hv₀_ker
      have hsq_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ v₀ i * v₀ i := fun i _ ↦
        mul_self_nonneg (v₀ i)
      have hzero : ∀ i : Fin d, v₀ i = 0 := fun i ↦
        mul_self_eq_zero.mp (Finset.sum_eq_zero_iff_of_nonneg hsq_nonneg |>.mp hsum i
          (Finset.mem_univ i))
      exact hv₀_ne (funext hzero)
    have hnull : volume (LinearMap.ker φ : Set (Fin d → ℝ)) = 0 :=
      MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker φ) hker_ne
    have hae_v₀ : ∀ᵐ C ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin d → ℝ)),
        dotProduct v₀ C ≠ 0 := by
      rw [ae_iff]
      convert hnull using 2
      ext C
      simp [φ]
    refine hae_v₀.mono fun C hC v hv hv0 ↦ ?_
    have hspan := span_singleton_eq_of_finrank_one (hL_dim ℓ hℓ) hv₀_mem hv₀_ne
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hv)
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      exact hv0 hc.symm
    rw [← hc, smul_dotProduct, smul_eq_mul]
    exact mul_ne_zero hc0 hC
  have hae_all : ∀ᵐ C ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin d → ℝ)),
      ∀ ℓ ∈ L, ∀ v ∈ (ℓ : Set (Fin d → ℝ)), v ≠ 0 → dotProduct v C ≠ 0 :=
    (ae_ball_iff L.countable_toSet).mpr fun ℓ hℓ ↦ hae_line ℓ hℓ
  refine hae_all.mono fun C hC ν hν ↦ ?_
  rw [hL_eq] at hν
  obtain ⟨ℓ, hℓ, hνℓ, hν0⟩ := Set.mem_iUnion₂.mp hν
  exact hC ℓ hℓ ν hνℓ hν0

/-- Spanning property of minimal-support team vectors: every left null vector `ν ∈ nullSpace S`
lies in the linear span of the team vectors supported inside `Function.support ν`, and
`Function.support ν` equals the union of their supports. -/
theorem mem_span_team_of_mem_nullSpace {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {ν : Fin d → ℝ} (hν : ν ∈ nullSpace S) :
    ν ∈ Submodule.span ℝ {η ∈ team S | Function.support η ⊆ Function.support ν} ∧
      Function.support ν =
        ⋃ η ∈ {η ∈ team S | Function.support η ⊆ Function.support ν}, Function.support η := by
  obtain ⟨h, g, _, hsum, hgelem, hgconf, _⟩ :=
    PaperLib.CircuitImbalance.exists_conformal_elementaryVector_sum (nullSpace S) hν
  have hgmem : ∀ k : Fin h,
      g k ∈ {η ∈ team S | Function.support η ⊆ Function.support ν} := fun k ↦
    ⟨mem_team_iff.mpr (hgelem k), (hgconf k).support_subset⟩
  refine ⟨?_, ?_⟩
  · have hmem_sum :
        (∑ k : Fin h, g k) ∈
          Submodule.span ℝ {η ∈ team S | Function.support η ⊆ Function.support ν} :=
      Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span (hgmem k)
    rwa [← hsum] at hmem_sum
  · ext i
    constructor
    · intro hi
      have hne : ∑ k : Fin h, g k i ≠ 0 := by
        have : ν i ≠ 0 := Function.mem_support.mp hi
        simpa [hsum] using this
      obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact Set.mem_iUnion₂.mpr ⟨g k, hgmem k, Function.mem_support.mpr hk⟩
    · intro hi
      obtain ⟨η, ⟨_, hsub⟩, hiη⟩ := Set.mem_iUnion₂.mp hi
      exact hsub hiη

end TeamGeometry

/-! ### Uniform Team Bounds (`fact max a min b`) and Disjoint-Support Selection (`fact T`) -/

section UniformTeamAndSelection

private lemma exists_pos_smul_of_support_eq_negTeam {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {C : Fin d → ℝ} {ν η : Fin d → ℝ} (hν : ν ∈ negTeam S C) (hη : η ∈ negTeam S C)
    (hsupp : Function.support ν = Function.support η) :
    ∃ α : ℝ, 0 < α ∧ η = α • ν := by
  have hν' := mem_negTeam_iff.mp hν
  have hη' := mem_negTeam_iff.mp hη
  obtain ⟨α, _, hα⟩ := (mem_team_iff.mp hν'.1).exists_smul_eq_of_support_eq
    (mem_team_iff.mp hη'.1) hsupp
  refine ⟨α, ?_, hα⟩
  by_contra hle
  have hnonneg : 0 ≤ α * dotProduct ν C :=
    mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hle) hν'.2.le
  have hneg : α * dotProduct ν C < 0 := by
    simpa [hα, smul_dotProduct, smul_eq_mul] using hη'.2
  exact not_le_of_gt hneg hnonneg

private lemma dieOutA_eq_of_support_eq_negTeam {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {C : Fin d → ℝ} {ν η : Fin d → ℝ} (hν : ν ∈ negTeam S C) (hη : η ∈ negTeam S C)
    (hsupp : Function.support ν = Function.support η) (X₀ : Fin d → ℝ) (β : ℝ) :
    dieOutA η X₀ β = dieOutA ν X₀ β := by
  obtain ⟨α, hα_pos, hα⟩ := exists_pos_smul_of_support_eq_negTeam hν hη hsupp
  rw [hα, dieOutA_smul_pos hα_pos]

private lemma dieOutB_eq_of_support_eq_negTeam {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {C : Fin d → ℝ} {ν η : Fin d → ℝ} (hν : ν ∈ negTeam S C) (hη : η ∈ negTeam S C)
    (hsupp : Function.support ν = Function.support η) :
    dieOutB η C = dieOutB ν C := by
  obtain ⟨α, hα_pos, hα⟩ := exists_pos_smul_of_support_eq_negTeam hν hη hsupp
  rw [hα, dieOutB_smul_pos hα_pos]

private lemma finite_image_of_support_invariant {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {C : Fin d → ℝ} (Tsub : Set (Fin d → ℝ)) (hTsub : Tsub ⊆ negTeam S C)
    (f : (Fin d → ℝ) → ℝ)
    (hf : ∀ {ν η}, ν ∈ negTeam S C → η ∈ negTeam S C →
      Function.support ν = Function.support η → f η = f ν) :
    (f '' Tsub).Finite := by
  classical
  let 𝒮 : Finset (Finset (Fin d)) :=
    Finset.univ.filter fun σ ↦ ∃ ν ∈ Tsub, (Function.support ν).toFinset = σ
  have hchoose : ∀ σ ∈ 𝒮, ∃ ν ∈ Tsub, (Function.support ν).toFinset = σ :=
    fun σ hσ ↦ (Finset.mem_filter.mp hσ).2
  let rep : Finset (Fin d) → Fin d → ℝ := fun σ ↦
    if hσ : σ ∈ 𝒮 then (hchoose σ hσ).choose else 0
  have hsub : f '' Tsub ⊆ ↑(𝒮.image fun σ ↦ f (rep σ)) := by
    rintro y ⟨η, hη, rfl⟩
    let σ : Finset (Fin d) := (Function.support η).toFinset
    have hσ : σ ∈ 𝒮 := Finset.mem_filter.mpr ⟨Finset.mem_univ σ, ⟨η, hη, rfl⟩⟩
    have hrep_mem : rep σ ∈ Tsub := by
      simp only [rep, dite_eq_left hσ]
      exact (hchoose σ hσ).choose_spec.1
    have hrep_supp : (Function.support (rep σ)).toFinset = σ := by
      simp only [rep, dite_eq_left hσ]
      exact (hchoose σ hσ).choose_spec.2
    have hsupp_eq : Function.support (rep σ) = Function.support η := by
      rw [← Set.toFinset_inj]
      exact hrep_supp
    have heq : f (rep σ) = f η := hf (hTsub hη) (hTsub hrep_mem) hsupp_eq.symm
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨σ, hσ, heq⟩
  exact (𝒮.image fun σ ↦ f (rep σ)).finite_toSet.subset hsub

/-- Uniform team decay bounds: assuming `0 < finrank ℝ (nullSpace S)`, a bounded positive
resource solution `X`, and `∀ ν ∈ team S, dotProduct ν C ≠ 0`, the negative-drift team
`negTeam S C` attains finitely many `dieOutA` and `dieOutB` values, satisfies `0 < teamB S C`,
and yields the uniform exponential decay bound for every `ν ∈ negTeam S C`. -/
theorem fact_team_uniform_decay {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ} {C : Fin d → ℝ}
    {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ} {β : ℝ}
    (hfin : 0 < Module.finrank ℝ (nullSpace S))
    (hX : IsBoundedPosResourceSolution S C Z X β)
    (hC : ∀ ν ∈ team S, dotProduct ν C ≠ 0) :
    ((fun ν ↦ dieOutA ν (X 0) β) '' negTeam S C).Finite ∧
      ((fun ν ↦ dieOutA ν (X 0) β) '' negTeam S C).Nonempty ∧
      ((fun ν ↦ dieOutB ν C) '' negTeam S C).Finite ∧
      ((fun ν ↦ dieOutB ν C) '' negTeam S C).Nonempty ∧
      0 < teamB S C ∧
      ∀ ν ∈ negTeam S C,
        ∀ hP : (posSupport ν).Nonempty, ∀ t ≥ 0,
          (posSupport ν).inf' hP (fun i ↦ X t i) ≤
            Real.exp (teamA S C (X 0) β - teamB S C * t) := by
  classical
  have hneg_ne : (negTeam S C).Nonempty := by
    obtain ⟨ν₀, hν₀⟩ := team_nonempty_of_finrank_pos hfin
    rcases lt_or_gt_of_ne (hC ν₀ hν₀) with hlt | hgt
    · exact ⟨ν₀, mem_negTeam_iff.mpr ⟨hν₀, hlt⟩⟩
    · exact ⟨-ν₀, mem_negTeam_iff.mpr ⟨team_neg hν₀, by simp [hgt]⟩⟩
  have hA_fin : ((fun ν ↦ dieOutA ν (X 0) β) '' negTeam S C).Finite :=
    finite_image_of_support_invariant (negTeam S C) Subset.rfl (fun ν ↦ dieOutA ν (X 0) β)
      fun hν hη hs ↦ dieOutA_eq_of_support_eq_negTeam hν hη hs (X 0) β
  have hB_fin : ((fun ν ↦ dieOutB ν C) '' negTeam S C).Finite :=
    finite_image_of_support_invariant (negTeam S C) Subset.rfl (fun ν ↦ dieOutB ν C)
      fun hν hη hs ↦ dieOutB_eq_of_support_eq_negTeam hν hη hs
  have hA_ne : ((fun ν ↦ dieOutA ν (X 0) β) '' negTeam S C).Nonempty := hneg_ne.image _
  have hB_ne : ((fun ν ↦ dieOutB ν C) '' negTeam S C).Nonempty := hneg_ne.image _
  have hB_pos : 0 < teamB S C := by
    rw [teamB_def]
    obtain ⟨b₀, hb₀_mem, hb₀_min⟩ :=
      hB_fin.toFinset.exists_min_image id (hB_fin.toFinset_nonempty.mpr hB_ne)
    have hb₀_mem' : b₀ ∈ (fun ν ↦ dieOutB ν C) '' negTeam S C := hB_fin.mem_toFinset.mp hb₀_mem
    have hleast : IsLeast ((fun ν ↦ dieOutB ν C) '' negTeam S C) b₀ :=
      ⟨hb₀_mem', fun y hy ↦ hb₀_min y (hB_fin.mem_toFinset.mpr hy)⟩
    rw [hleast.csInf_eq]
    obtain ⟨ν₀, hν₀, rfl⟩ := hb₀_mem'
    have hν₀' := mem_negTeam_iff.mp hν₀
    exact (lemma_dieOut_lyapunov hX (mem_team_iff.mp hν₀'.1).mem hν₀'.2).2.1
  refine ⟨hA_fin, hA_ne, hB_fin, hB_ne, hB_pos, fun ν hν hP t ht ↦ ?_⟩
  have hν' := mem_negTeam_iff.mp hν
  obtain ⟨hP', _, hdec⟩ := lemma_dieOut_lyapunov hX (mem_team_iff.mp hν'.1).mem hν'.2
  have ha_le : dieOutA ν (X 0) β ≤ teamA S C (X 0) β := by
    rw [teamA_def]
    exact le_csSup hA_fin.bddAbove (Set.mem_image_of_mem _ hν)
  have hb_le : teamB S C ≤ dieOutB ν C := by
    rw [teamB_def]
    exact csInf_le hB_fin.bddBelow (Set.mem_image_of_mem _ hν)
  have harg : dieOutA ν (X 0) β - dieOutB ν C * t ≤ teamA S C (X 0) β - teamB S C * t := by
    have hmul : teamB S C * t ≤ dieOutB ν C * t := mul_le_mul_of_nonneg_right hb_le ht
    linarith
  exact (hdec t ht).trans (Real.exp_le_exp.mpr harg)

/-- Disjoint-support team selection: if `J : Finset (Fin d)` has cardinality strictly less than
`Module.finrank ℝ (nullSpace S)`, then there exists a minimal-support null vector `ν ∈ team S`
whose support is disjoint from `J`. -/
theorem fact_team_exists_disjoint_support {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {J : Finset (Fin d)} (hJ : J.card < Module.finrank ℝ (nullSpace S)) :
    ∃ ν ∈ team S, Disjoint (J : Set (Fin d)) (Function.support ν) := by
  let φ : nullSpace S →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun ν i ↦ ν.1 i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  have hrange : Module.finrank ℝ (LinearMap.range φ) ≤ J.card := by
    calc Module.finrank ℝ (LinearMap.range φ)
        ≤ Module.finrank ℝ (J → ℝ) := Submodule.finrank_le (LinearMap.range φ)
      _ = Fintype.card J := Module.finrank_fintype_fun_eq_card ℝ
      _ = J.card := Fintype.card_coe J
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker φ) := by omega
  have hker_ne : LinearMap.ker φ ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨η, hη_ker, hη_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  obtain ⟨h, g, _, hzsum, hgelem, hgconf, _⟩ :=
    PaperLib.CircuitImbalance.exists_conformal_elementaryVector_sum (nullSpace S) η.2
  have hh_pos : 0 < h := by
    by_contra h0
    have heq : h = 0 := Nat.eq_zero_of_not_pos h0
    subst heq
    exact hη_ne (Subtype.ext (by simpa using hzsum))
  refine ⟨g ⟨0, hh_pos⟩, mem_team_iff.mpr (hgelem ⟨0, hh_pos⟩), ?_⟩
  rw [Set.disjoint_left]
  intro i hiJ hi_supp
  have hi_z : i ∈ Function.support (η : Fin d → ℝ) :=
    (hgconf ⟨0, hh_pos⟩).support_subset hi_supp
  have hi_zero : (η : Fin d → ℝ) i = 0 := by
    have hmem : φ η = 0 := LinearMap.mem_ker.mp hη_ker
    exact congrFun hmem ⟨i, hiJ⟩
  exact hi_z hi_zero

end UniformTeamAndSelection

/-! ### Theorem 2 (`thm:DieOut1`): Simultaneous Exponential Die-Out -/

section Theorem2

/-- Deterministic simultaneous exponential die-out on `posOrthant d`: if
`0 < finrank ℝ (nullSpace S)`, `∀ ν ∈ team S, dotProduct ν C ≠ 0`, and `X` is a bounded positive
resource solution, then at least `finrank ℝ (nullSpace S)` species die out exponentially fast
with rates `teamA` and `teamB`. -/
theorem thm_dieOut_posOrthant_of_nonOrthogonal {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {C : Fin d → ℝ} {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ} {β : ℝ}
    (hfin : 0 < Module.finrank ℝ (nullSpace S))
    (hC : ∀ ν ∈ team S, dotProduct ν C ≠ 0)
    (hX : IsBoundedPosResourceSolution S C Z X β) :
    DiesOutExponentially (Module.finrank ℝ (nullSpace S)) X := by
  obtain ⟨_, _, _, _, hb_pos, hdecay⟩ := fact_team_uniform_decay hfin hX hC
  rw [diesOutExponentially_iff]
  refine ⟨teamA S C (X 0) β, teamB S C, hb_pos, fun t ht ↦ ?_⟩
  have hind : ∀ m : ℕ, m ≤ Module.finrank ℝ (nullSpace S) →
      ∃ I : Finset (Fin d), m ≤ I.card ∧
        ∀ i ∈ I, X t i ≤ Real.exp (teamA S C (X 0) β - teamB S C * t) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨∅, Nat.zero_le 0, fun i hi ↦ False.elim (Finset.notMem_empty i hi)⟩
    | succ m ih =>
      intro hm
      obtain ⟨I, hI_card, hI_bd⟩ := ih (Nat.le_of_succ_le hm)
      by_cases hsucc : m + 1 ≤ I.card
      · exact ⟨I, hsucc, hI_bd⟩
      · have hI_lt : I.card < Module.finrank ℝ (nullSpace S) := by omega
        obtain ⟨ν, hν_team, hdisj⟩ := fact_team_exists_disjoint_support hI_lt
        have hneg : ∃ ν' ∈ negTeam S C, Disjoint (I : Set (Fin d)) (Function.support ν') := by
          rcases lt_or_gt_of_ne (hC ν hν_team) with hlt | hgt
          · exact ⟨ν, mem_negTeam_iff.mpr ⟨hν_team, hlt⟩, hdisj⟩
          · refine ⟨-ν, mem_negTeam_iff.mpr ⟨team_neg hν_team, by simp [hgt]⟩, ?_⟩
            simpa [Function.support_neg] using hdisj
        rcases hneg with ⟨ν', hν'_neg, hdisj'⟩
        have hν'_mem := mem_negTeam_iff.mp hν'_neg
        have hP : (posSupport ν').Nonempty :=
          (lemma_dieOut_lyapunov hX (mem_team_iff.mp hν'_mem.1).mem hν'_mem.2).1
        obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
          Finset.exists_mem_eq_inf' hP (fun i ↦ X t i)
        have hi₀_pos : 0 < ν' i₀ := mem_posSupport_iff.mp hi₀_mem
        have hi₀_not_I : i₀ ∉ I :=
          Set.disjoint_right.mp hdisj' (Function.mem_support.mpr hi₀_pos.ne')
        have hi₀_bd : X t i₀ ≤ Real.exp (teamA S C (X 0) β - teamB S C * t) := by
          rw [← hi₀_min]
          exact hdecay ν' hν'_neg hP t ht
        refine ⟨insert i₀ I, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hi₀_not_I]
          omega
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi_I
          · exact hi₀_bd
          · exact hI_bd i hi_I
  exact hind (Module.finrank ℝ (nullSpace S)) le_rfl

/-- Almost-everywhere simultaneous exponential die-out on `posOrthant d`: if
`0 < finrank ℝ (nullSpace S)`, then for Lebesgue-almost every `C`, every bounded positive
resource solution satisfies `DiesOutExponentially (finrank ℝ (nullSpace S)) X`. -/
theorem thm_dieOut_posOrthant {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ)
    (hfin : 0 < Module.finrank ℝ (nullSpace S)) :
    ∀ᵐ C ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin d → ℝ)),
      ∀ (Z : ℝ → Fin d' → ℝ) (X : ℝ → Fin d → ℝ) (β : ℝ),
        IsBoundedPosResourceSolution S C Z X β →
          DiesOutExponentially (Module.finrank ℝ (nullSpace S)) X :=
  (ae_forall_team_dotProduct_ne_zero S).mono fun _ hC _ _ _ hX ↦
    thm_dieOut_posOrthant_of_nonOrthogonal hfin hC hX

/-- Deterministic simultaneous exponential die-out on `nonnegOrthant d` tracking kernel
coordinates: if `0 < finrank ℝ (nullSpace S)`, `∀ ν ∈ team S, dotProduct ν C ≠ 0`, and `X` is a
bounded nonnegative resource solution, then at least `finrank ℝ (nullSpace S)` species in
`kernelCoords S` die out exponentially fast. -/
theorem thm_dieOut_kernelCoords_nonnegOrthant_of_nonOrthogonal {d d' : ℕ}
    {S : Matrix (Fin d) (Fin d') ℝ} {C : Fin d → ℝ} {Z : ℝ → Fin d' → ℝ}
    {X : ℝ → Fin d → ℝ} {β : ℝ}
    (hfin : 0 < Module.finrank ℝ (nullSpace S))
    (hC : ∀ ν ∈ team S, dotProduct ν C ≠ 0)
    (hX : IsBoundedNonnegResourceSolution S C Z X β) :
    ∃ (aStar bStar : ℝ), 0 < bStar ∧
      ∀ t ≥ 0, ∃ I : Finset (Fin d),
        Module.finrank ℝ (nullSpace S) ≤ I.card ∧
        (∀ i ∈ I, i ∈ kernelCoords S) ∧
        ∀ i ∈ I, X t i ≤ Real.exp (aStar - bStar * t) := by
  classical
  have hX_sol : IsNonnegResourceSolution S C Z X :=
    (isBoundedNonnegResourceSolution_iff.mp hX).1
  let K : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ i ∈ kernelCoords S
  let I₀K : Finset (Fin d) := K.filter fun i : Fin d ↦ X 0 i = 0
  let Ipos : Set (Fin d) := {i : Fin d | 0 < X 0 i}
  let Tpos : Set (Fin d → ℝ) := {ν ∈ negTeam S C | Function.support ν ⊆ Ipos}
  have hdisj_to_Ipos : ∀ {ν : Fin d → ℝ}, ν ∈ team S →
      Disjoint (I₀K : Set (Fin d)) (Function.support ν) → Function.support ν ⊆ Ipos := by
    intro ν hν hdisj i hi_supp
    have hi_K : i ∈ K := Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, mem_kernelCoords_iff.mpr ⟨ν, (mem_team_iff.mp hν).mem, hi_supp⟩⟩
    have hi_not_I₀ : i ∉ I₀K := Set.disjoint_right.mp hdisj hi_supp
    have hi_ne0 : X 0 i ≠ 0 := fun h0 ↦ hi_not_I₀ (Finset.mem_filter.mpr ⟨hi_K, h0⟩)
    have hi_nonneg : 0 ≤ X 0 i :=
      mem_nonnegOrthant_iff.mp
        ((isResourceSolutionOn_iff.mp (isNonnegResourceSolution_iff.mp hX_sol)).2.1 0 le_rfl) i
    exact lt_of_le_of_ne hi_nonneg hi_ne0.symm
  by_cases hT_ne : Tpos.Nonempty
  · have hT_sub : Tpos ⊆ negTeam S C := fun _ h ↦ h.1
    have hA_fin : ((fun ν ↦ dieOutA ν (X 0) β) '' Tpos).Finite :=
      finite_image_of_support_invariant Tpos hT_sub (fun ν ↦ dieOutA ν (X 0) β)
        fun hν hη hs ↦ dieOutA_eq_of_support_eq_negTeam hν hη hs (X 0) β
    have hB_fin : ((fun ν ↦ dieOutB ν C) '' Tpos).Finite :=
      finite_image_of_support_invariant Tpos hT_sub (fun ν ↦ dieOutB ν C)
        fun hν hη hs ↦ dieOutB_eq_of_support_eq_negTeam hν hη hs
    have hB_ne : ((fun ν ↦ dieOutB ν C) '' Tpos).Nonempty := hT_ne.image _
    let aStar : ℝ := sSup ((fun ν ↦ dieOutA ν (X 0) β) '' Tpos)
    let bStar : ℝ := sInf ((fun ν ↦ dieOutB ν C) '' Tpos)
    have hsupp_pos : ∀ {ν}, ν ∈ Tpos → ∀ i ∈ Function.support ν, ∀ t ≥ 0, 0 < X t i :=
      fun hν i hi t ht ↦ coord_pos_of_nonnegResourceSolution hX_sol (hν.2 hi) t ht
    have hb_pos : 0 < bStar := by
      obtain ⟨b₀, hb₀_mem, hb₀_min⟩ :=
        hB_fin.toFinset.exists_min_image id (hB_fin.toFinset_nonempty.mpr hB_ne)
      have hb₀_mem' : b₀ ∈ (fun ν ↦ dieOutB ν C) '' Tpos := hB_fin.mem_toFinset.mp hb₀_mem
      have hleast : IsLeast ((fun ν ↦ dieOutB ν C) '' Tpos) b₀ :=
        ⟨hb₀_mem', fun y hy ↦ hb₀_min y (hB_fin.mem_toFinset.mpr hy)⟩
      change 0 < sInf ((fun ν ↦ dieOutB ν C) '' Tpos)
      rw [hleast.csInf_eq]
      obtain ⟨ν₀, hν₀, rfl⟩ := hb₀_mem'
      have hν₀' := mem_negTeam_iff.mp hν₀.1
      exact (lemma_dieOut_lyapunov_of_support_pos hX (mem_team_iff.mp hν₀'.1).mem
        (hsupp_pos hν₀) hν₀'.2).2.1
    refine ⟨aStar, bStar, hb_pos, fun t ht ↦ ?_⟩
    have hI₀_subK : ∀ i ∈ I₀K, i ∈ kernelCoords S := fun i hi ↦
      (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have hI₀_bd : ∀ i ∈ I₀K, X t i ≤ Real.exp (aStar - bStar * t) := fun i hi ↦ by
      have h0 : X 0 i = 0 := (Finset.mem_filter.mp hi).2
      rw [coord_eq_zero_of_nonnegResourceSolution hX_sol h0 t ht]
      exact (Real.exp_pos _).le
    have hstep : ∀ I : Finset (Fin d), I₀K ⊆ I → (∀ i ∈ I, i ∈ kernelCoords S) →
        I.card < Module.finrank ℝ (nullSpace S) →
        (∀ i ∈ I, X t i ≤ Real.exp (aStar - bStar * t)) →
        ∃ I' : Finset (Fin d), I₀K ⊆ I' ∧ (∀ i ∈ I', i ∈ kernelCoords S) ∧
          I.card + 1 ≤ I'.card ∧ ∀ i ∈ I', X t i ≤ Real.exp (aStar - bStar * t) := by
      intro I hI₀ hIK hI_lt hI_bd
      obtain ⟨ν, hν_team, hdisj⟩ := fact_team_exists_disjoint_support hI_lt
      have hdisj_I₀ : Disjoint (I₀K : Set (Fin d)) (Function.support ν) :=
        hdisj.mono_left (Finset.coe_subset.mpr hI₀)
      have hν_Ipos : Function.support ν ⊆ Ipos := hdisj_to_Ipos hν_team hdisj_I₀
      have hneg : ∃ ν' ∈ Tpos, Disjoint (I : Set (Fin d)) (Function.support ν') := by
        rcases lt_or_gt_of_ne (hC ν hν_team) with hlt | hgt
        · exact ⟨ν, ⟨mem_negTeam_iff.mpr ⟨hν_team, hlt⟩, hν_Ipos⟩, hdisj⟩
        · refine ⟨-ν, ⟨mem_negTeam_iff.mpr ⟨team_neg hν_team, by simp [hgt]⟩, ?_⟩, ?_⟩
          · simpa [Function.support_neg] using hν_Ipos
          · simpa [Function.support_neg] using hdisj
      rcases hneg with ⟨ν', hν'T, hdisj'⟩
      have hν'_neg := mem_negTeam_iff.mp hν'T.1
      obtain ⟨hP, _, hdec⟩ := lemma_dieOut_lyapunov_of_support_pos hX
        (mem_team_iff.mp hν'_neg.1).mem (hsupp_pos hν'T) hν'_neg.2
      obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_mem_eq_inf' hP (fun i ↦ X t i)
      have hi₀_pos : 0 < ν' i₀ := mem_posSupport_iff.mp hi₀_mem
      have hi₀_not_I : i₀ ∉ I :=
        Set.disjoint_right.mp hdisj' (Function.mem_support.mpr hi₀_pos.ne')
      have hi₀_K : i₀ ∈ kernelCoords S :=
        mem_kernelCoords_iff.mpr ⟨ν', (mem_team_iff.mp hν'_neg.1).mem, hi₀_pos.ne'⟩
      have hle_exp : X t i₀ ≤ Real.exp (aStar - bStar * t) := by
        have ha_le : dieOutA ν' (X 0) β ≤ aStar :=
          le_csSup hA_fin.bddAbove (Set.mem_image_of_mem _ hν'T)
        have hb_le : bStar ≤ dieOutB ν' C :=
          csInf_le hB_fin.bddBelow (Set.mem_image_of_mem _ hν'T)
        have harg : dieOutA ν' (X 0) β - dieOutB ν' C * t ≤ aStar - bStar * t := by
          have hmul : bStar * t ≤ dieOutB ν' C * t := mul_le_mul_of_nonneg_right hb_le ht
          linarith
        rw [← hi₀_min]
        exact (hdec t ht).trans (Real.exp_le_exp.mpr harg)
      refine ⟨insert i₀ I, hI₀.trans (Finset.subset_insert i₀ I), ?_, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi_I
        · exact hi₀_K
        · exact hIK i hi_I
      · rw [Finset.card_insert_of_notMem hi₀_not_I]
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi_I
        · exact hle_exp
        · exact hI_bd i hi_I
    have hind : ∀ m : ℕ, 1 ≤ m → m ≤ Module.finrank ℝ (nullSpace S) →
        ∃ I : Finset (Fin d), I₀K ⊆ I ∧ (∀ i ∈ I, i ∈ kernelCoords S) ∧ m ≤ I.card ∧
          ∀ i ∈ I, X t i ≤ Real.exp (aStar - bStar * t) := by
      intro m hm1
      induction m, hm1 using Nat.le_induction with
      | base =>
        intro _
        by_cases h1 : 1 ≤ I₀K.card
        · exact ⟨I₀K, Subset.rfl, hI₀_subK, h1, hI₀_bd⟩
        · have hlt : I₀K.card < Module.finrank ℝ (nullSpace S) := by omega
          obtain ⟨I', hI₀', hIK', hcard', hbd'⟩ := hstep I₀K Subset.rfl hI₀_subK hlt hI₀_bd
          exact ⟨I', hI₀', hIK', by omega, hbd'⟩
      | succ m hm1 ih =>
        intro hm
        obtain ⟨I, hI₀, hIK, hI_card, hI_bd⟩ := ih (Nat.le_of_succ_le hm)
        by_cases hsucc : m + 1 ≤ I.card
        · exact ⟨I, hI₀, hIK, hsucc, hI_bd⟩
        · have hI_lt : I.card < Module.finrank ℝ (nullSpace S) := by omega
          obtain ⟨I', hI₀', hIK', hcard', hbd'⟩ := hstep I hI₀ hIK hI_lt hI_bd
          exact ⟨I', hI₀', hIK', by omega, hbd'⟩
    obtain ⟨I, _, hIK, hI_card, hI_bd⟩ := hind (Module.finrank ℝ (nullSpace S)) hfin le_rfl
    exact ⟨I, hI_card, hIK, hI_bd⟩
  · have hI₀_ge : Module.finrank ℝ (nullSpace S) ≤ I₀K.card := by
      by_contra hlt
      obtain ⟨ν, hν_team, hdisj⟩ := fact_team_exists_disjoint_support (not_le.mp hlt)
      have hν_Ipos : Function.support ν ⊆ Ipos := hdisj_to_Ipos hν_team hdisj
      have hν_T : Tpos.Nonempty := by
        rcases lt_or_gt_of_ne (hC ν hν_team) with hlt' | hgt'
        · exact ⟨ν, mem_negTeam_iff.mpr ⟨hν_team, hlt'⟩, hν_Ipos⟩
        · exact ⟨-ν, mem_negTeam_iff.mpr ⟨team_neg hν_team, by simp [hgt']⟩,
            by simpa [Function.support_neg] using hν_Ipos⟩
      exact hT_ne hν_T
    refine ⟨0, 1, zero_lt_one, fun t ht ↦ ⟨I₀K, hI₀_ge,
      fun i hi ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2, fun i hi ↦ ?_⟩⟩
    have h0 : X 0 i = 0 := (Finset.mem_filter.mp hi).2
    rw [coord_eq_zero_of_nonnegResourceSolution hX_sol h0 t ht]
    exact (Real.exp_pos _).le

/-- Almost-everywhere simultaneous exponential die-out on `nonnegOrthant d` tracking kernel
coordinates: for Lebesgue-almost every `C`, every bounded nonnegative resource solution has at
least `finrank ℝ (nullSpace S)` species in `kernelCoords S` dying out exponentially fast. -/
theorem thm_dieOut_kernelCoords_nonnegOrthant {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ)
    (hfin : 0 < Module.finrank ℝ (nullSpace S)) :
    ∀ᵐ C ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin d → ℝ)),
      ∀ (Z : ℝ → Fin d' → ℝ) (X : ℝ → Fin d → ℝ) (β : ℝ),
        IsBoundedNonnegResourceSolution S C Z X β →
          ∃ (aStar bStar : ℝ), 0 < bStar ∧
            ∀ t ≥ 0, ∃ I : Finset (Fin d),
              Module.finrank ℝ (nullSpace S) ≤ I.card ∧
              (∀ i ∈ I, i ∈ kernelCoords S) ∧
              ∀ i ∈ I, X t i ≤ Real.exp (aStar - bStar * t) :=
  (ae_forall_team_dotProduct_ne_zero S).mono fun _ hC _ _ _ hX ↦
    thm_dieOut_kernelCoords_nonnegOrthant_of_nonOrthogonal hfin hC hX

/-- Deterministic simultaneous exponential die-out on `nonnegOrthant d`: if
`0 < finrank ℝ (nullSpace S)`, `∀ ν ∈ team S, dotProduct ν C ≠ 0`, and `X` is a bounded
nonnegative resource solution, then `DiesOutExponentially (finrank ℝ (nullSpace S)) X`. -/
theorem thm_dieOut_nonnegOrthant_of_nonOrthogonal {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {C : Fin d → ℝ} {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ} {β : ℝ}
    (hfin : 0 < Module.finrank ℝ (nullSpace S))
    (hC : ∀ ν ∈ team S, dotProduct ν C ≠ 0)
    (hX : IsBoundedNonnegResourceSolution S C Z X β) :
    DiesOutExponentially (Module.finrank ℝ (nullSpace S)) X := by
  obtain ⟨aStar, bStar, hb_pos, hI⟩ :=
    thm_dieOut_kernelCoords_nonnegOrthant_of_nonOrthogonal hfin hC hX
  rw [diesOutExponentially_iff]
  refine ⟨aStar, bStar, hb_pos, fun t ht ↦ ?_⟩
  obtain ⟨I, hcard, _, hbd⟩ := hI t ht
  exact ⟨I, hcard, hbd⟩

/-- Almost-everywhere simultaneous exponential die-out on `nonnegOrthant d`: if
`0 < finrank ℝ (nullSpace S)`, then for Lebesgue-almost every `C`, every bounded nonnegative
resource solution satisfies `DiesOutExponentially (finrank ℝ (nullSpace S)) X`. -/
theorem thm_dieOut_nonnegOrthant {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ)
    (hfin : 0 < Module.finrank ℝ (nullSpace S)) :
    ∀ᵐ C ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin d → ℝ)),
      ∀ (Z : ℝ → Fin d' → ℝ) (X : ℝ → Fin d → ℝ) (β : ℝ),
        IsBoundedNonnegResourceSolution S C Z X β →
          DiesOutExponentially (Module.finrank ℝ (nullSpace S)) X :=
  (ae_forall_team_dotProduct_ne_zero S).mono fun _ hC _ _ _ hX ↦
    thm_dieOut_nonnegOrthant_of_nonOrthogonal hfin hC hX

end Theorem2

end Papers.arxiv_2203_01432
