/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matúš Benko, Helmut Gfrerer, Jane J. Ye,
   Jin Zhang, Jinchuan Zhou, "Second-Order Optimality Conditions for General Nonconvex
   Optimization Problems and Variational Analysis of Disjunctive Systems", arXiv:2203.10015,
   https://arxiv.org/abs/2203.10015, DOI: https://doi.org/10.1137/22m1484742. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10015.DisjunctiveNondegeneracy
public import Papers.arxiv_2203_10015.SufficientOptimality

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Application: Second-Order Conditions for Disjunctive Programs

Formalization of Section 6 (`main.tex`, `arXiv:2203.10015`,
lines 1573–1637) for the disjunctive program `(DP)  min f(x)  s.t.  g(x) ∈ D` with twice
continuously differentiable `g` and polyhedral `D`:

- **Polyhedral specializations of Theorem 5.1 (`G := id`)**:
  `lowerGenSupportFun_secondOrderTangentSet_of_isPolyhedralSet_eq_zero` and
  `secondSubderiv_charIndicator_of_isPolyhedralSet_eq_zero` (together with the equivalent
  `innerFrechetNormalCone (posTangentConeAt D z) w` form).
- **Theorem 6.1, part (i)**:
  `exists_mem_gpDirMMultipliers_second_order_necessary_disjunctive` under directional metric
  subregularity `HasDirMSCQ g D xBar u`.
- **Theorem 6.1, part (ii)**:
  `unique_gpDirSMultipliers_second_order_necessary_disjunctive` under directional nondegeneracy.
- **Theorem 6.1 converse counterexample (`disjunctive_unrepaired_converse_counterexample`)**: the
  literal converse text of Theorem 6.1 (`main.tex:1610–1615`) omits first-order stationarity
  `gradient (fun x ↦ genLagrangian f g α x lam) xBar = 0` and is refuted on `ℝ` by
  `f x = x + (1 / 2) * x ^ 2`, `g = id`, `D = Set.univ`, `xBar = 0`, `α = 1`, `lam = 0`.
- **Theorem 6.1, repaired converse**:
  `isEssentialLocalMinSecondOrder_disjunctive_repaired` (and `SatisfiesQuadraticGrowthAt`
  specializations for both `L^α` and `gpDirProxMultipliers` / `gpDirSMultipliers`), plus a concrete
  2D `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)` with `D = coordAxesSet`.

## Main declarations

All declarations below are in `namespace Papers.arxiv_2203_10015`:

- `lowerGenSupportFun_secondOrderTangentSet_of_isPolyhedralSet_eq_zero`,
  `secondSubderiv_charIndicator_of_isPolyhedralSet_eq_zero`,
  `secondSubderiv_charIndicator_of_isPolyhedralSet_eq_zero_of_innerFrechet`.
- `exists_mem_gpDirMMultipliers_second_order_necessary_disjunctive`,
  `unique_gpDirSMultipliers_second_order_necessary_disjunctive`.
- `disjunctive_unrepaired_converse_counterexample`,
  `not_theorem_6_1_converse_unrepaired`,
  `isEssentialLocalMinSecondOrder_disjunctive_repaired`,
  `isEssentialLocalMinSecondOrder_disjunctive_repaired_innerFrechet`,
  `satisfiesQuadraticGrowthAt_disjunctive_of_gpDirSMultipliers`.
- `disjunctive_program_coordAxesSet_witness`.

## Source correspondence

Anchored to `main.tex` (Section 6, lines 1573–1637):
Problem `(DP)` and Theorem 6.1.

## Formalization notes

- **Theorem 6.1 converse (`main.tex:1610–1615`)**: the published sufficient condition
  omits first-order stationarity `∇_x L^α(x̄, λ) = 0`, which is required to invoke Theorem 3.3
  (, Eq. `(31)`, ) in the paper's own proof
  (`main.tex:1632–1635`) and is explicitly present in the cited Gfrerer [9, Theorem 3.17]. Refuted
  by `disjunctive_unrepaired_converse_counterexample` and `not_theorem_6_1_converse_unrepaired`,
  and repaired in `isEssentialLocalMinSecondOrder_disjunctive_repaired` (documented in
  `Papers/arxiv_2203_10015/README.md`).
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace Papers.arxiv_2203_10015
open VariationalAnalysis

private lemma fderiv_fderiv_id_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (z : H) : fderiv ℝ (fderiv ℝ (id : H → H)) z = 0 := by
  have heq : fderiv ℝ (id : H → H) = fun _ ↦ ContinuousLinearMap.id ℝ H :=
    funext fun _ ↦ fderiv_id
  rw [heq]; exact fderiv_const_apply (ContinuousLinearMap.id ℝ H)

private lemma ereal_nonneg_of_neg_nonpos {a : EReal} (h : -a ≤ 0) : (0 : EReal) ≤ a := by
  cases a with
  | bot => simp at h
  | top => exact le_top
  | coe r =>
    rw [EReal.coe_nonneg]
    rw [← EReal.coe_neg, EReal.coe_nonpos] at h
    linarith

private lemma ereal_eq_zero_of_neg_eq_zero {a : EReal} (h : -a = 0) : a = 0 := by
  cases a with
  | bot => simp at h
  | top => simp at h
  | coe r =>
    rw [← EReal.coe_neg, ← EReal.coe_zero, EReal.coe_eq_coe_iff, neg_eq_zero] at h
    rw [h, EReal.coe_zero]

/-! ### Polyhedral Identity-Mapping Specializations of Theorem 5.1 -/

section PolyhedralIdentity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Polyhedral lower generalized support evaluation: for polyhedral `D`, `z ∈ D`, `w ∈
posTangentConeAt D z`, and any `lam` with `lowerGenSupportFun (secondOrderTangentSet D z w) lam <
⊤`, `lowerGenSupportFun (secondOrderTangentSet D z w) lam = 0`. -/
theorem lowerGenSupportFun_secondOrderTangentSet_of_isPolyhedralSet_eq_zero
    {D : Set H} (hD : IsPolyhedralSet D) {z w lam : H} (hz : z ∈ D)
    (hw : w ∈ posTangentConeAt D z)
    (hlam : lowerGenSupportFun (secondOrderTangentSet D z w) lam < ⊤) :
    lowerGenSupportFun (secondOrderTangentSet D z w) lam = 0 := by
  have hsub : HasDirMSCQWith (id : H → H) D z w 1 :=
    ⟨zero_lt_one, hz, 1, zero_lt_one, 1, zero_lt_one, fun x _ ↦ by simp⟩
  have hlin : w ∈ disjLinCone (id : H → H) D z := by
    rw [mem_disjLinCone_iff, fderiv_id]; exact hw
  have hid : ContDiffAt ℝ 2 (id : H → H) z := contDiff_id.contDiffAt
  have hiSup_le : (⨆ yStar ∈ disjMMultipliers (id : H → H) D z w lam ∩
      Metric.closedBall 0 (1 * ‖lam‖),
        (⟪yStar, fderiv ℝ (fderiv ℝ (id : H → H)) z w w⟫_ℝ : EReal)) ≤ 0 := by
    refine iSup₂_le fun yStar _ ↦ ?_
    rw [fderiv_fderiv_id_zero z]; simp
  have hneg_le : -lowerGenSupportFun (secondOrderTangentSet D z w) lam ≤ 0 := by
    have h1 := neg_lowerGenSupportFun_disjunctive_le_iSup_of_hasDirMSCQWith hD hlin hsub hid lam
    rw [Set.preimage_id] at h1
    exact h1.trans hiSup_le
  have h0_le : (0 : EReal) ≤ lowerGenSupportFun (secondOrderTangentSet D z w) lam :=
    ereal_nonneg_of_neg_nonpos hneg_le
  have hne_bot : lowerGenSupportFun (secondOrderTangentSet D z w) lam ≠ ⊥ :=
    fun hbot ↦ EReal.zero_ne_bot (le_bot_iff.mp (hbot ▸ h0_le))
  have hdom_lam :
      lowerGenSupportFun (secondOrderTangentSet ((id : H → H) ⁻¹' D) z w) lam ≠ ⊥ ∧
      lowerGenSupportFun (secondOrderTangentSet ((id : H → H) ⁻¹' D) z w) lam ≠ ⊤ := by
    rw [Set.preimage_id]; exact ⟨hne_bot, hlam.ne⟩
  obtain ⟨_, _, _, _, _, _, yStar, _, _, hval⟩ :=
    neg_lowerGenSupportFun_disjunctive_bounds_of_hasDirMSCQWith hD hlin hsub hid hdom_lam
  rw [Set.preimage_id, fderiv_fderiv_id_zero z] at hval
  have hneg0 : -lowerGenSupportFun (secondOrderTangentSet D z w) lam = 0 := by
    have hz0 : ⟪yStar, ((0 : H →L[ℝ] H →L[ℝ] H) w) w⟫_ℝ = 0 := by simp
    rwa [hz0, EReal.coe_zero] at hval
  exact ereal_eq_zero_of_neg_eq_zero hneg0

/-- Polyhedral indicator second subderivative evaluation: for polyhedral `D`, `z ∈ D`, `w ∈
posTangentConeAt D z`, and `lam ∈ dirProximalNormalCone D z w`, `secondSubderiv (charIndicator D)
z lam w = 0`. -/
theorem secondSubderiv_charIndicator_of_isPolyhedralSet_eq_zero
    {D : Set H} (hD : IsPolyhedralSet D) {z w lam : H} (hz : z ∈ D)
    (hw : w ∈ posTangentConeAt D z) (hlam : lam ∈ dirProximalNormalCone D z w) :
    secondSubderiv (charIndicator D) z lam w = 0 := by
  have hsub : HasDirMSCQWith (id : H → H) D z w 1 :=
    ⟨zero_lt_one, hz, 1, zero_lt_one, 1, zero_lt_one, fun x _ ↦ by simp⟩
  have hlin : w ∈ disjLinCone (id : H → H) D z := by
    rw [mem_disjLinCone_iff, fderiv_id]; exact hw
  have hid : ContDiffAt ℝ 2 (id : H → H) z := contDiff_id.contDiffAt
  have hdom := (setOf_supportFun_secondOrderTangentSet_disjunctive_ne_bot_ne_top
    hD hlin ⟨1, hsub⟩ hid).1
  have hlam_dom : supportFun (innerₗ H) (secondOrderTangentSet ((id : H → H) ⁻¹' D) z w) lam ≠ ⊥ ∧
      supportFun (innerₗ H) (secondOrderTangentSet ((id : H → H) ⁻¹' D) z w) lam ≠ ⊤ := by
    change lam ∈ {xStar | supportFun (innerₗ H)
      (secondOrderTangentSet ((id : H → H) ⁻¹' D) z w) xStar ≠ ⊥ ∧
      supportFun (innerₗ H) (secondOrderTangentSet ((id : H → H) ⁻¹' D) z w) xStar ≠ ⊤}
    rw [hdom, Set.preimage_id]; exact hlam
  obtain ⟨_, _, _, _, _, _, _, _, yStar, _, _, hval⟩ :=
    secondSubderiv_charIndicator_disjunctive_bounds_of_hasDirMSCQWith hD hlin hsub hid hlam_dom
  rw [Set.preimage_id, fderiv_fderiv_id_zero z] at hval
  simpa using hval

/-- Variant of `secondSubderiv_charIndicator_of_isPolyhedralSet_eq_zero` for
`lam ∈ innerFrechetNormalCone (posTangentConeAt D z) w`. -/
theorem secondSubderiv_charIndicator_of_isPolyhedralSet_eq_zero_of_innerFrechet
    {D : Set H} (hD : IsPolyhedralSet D) {z w lam : H} (hz : z ∈ D)
    (hw : w ∈ posTangentConeAt D z)
    (hlam : lam ∈ innerFrechetNormalCone (posTangentConeAt D z) w) :
    secondSubderiv (charIndicator D) z lam w = 0 :=
  secondSubderiv_charIndicator_of_isPolyhedralSet_eq_zero hD hz hw
    ((dirProximalNormalCone_of_isPolyhedralSet_eq_innerFrechet_posTangentConeAt hD hz w).symm ▸
      hlam)

end PolyhedralIdentity

/-! ### Theorem 6.1: Necessary and Sufficient Conditions for Disjunctive Programs -/

section DisjunctiveProgram

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]

/-- Second-order necessary condition for disjunctive programs under directional MSCQ: at a local
minimizer `xBar` of the disjunctive program `(DP)` (`min f(x) s.t. g(x) ∈ D` with polyhedral `D`)
and any critical direction `u ∈ gpCriticalCone f g D xBar` satisfying `HasDirMSCQ g D xBar u`,
there exists a directional M-multiplier `lam ∈ gpDirMMultipliers f g D xBar u` such that `0 ≤
fderiv ℝ (fderiv ℝ (fun x ↦ lagrangian f g x lam)) xBar u u` (and `lowerGenSupportFun
(secondOrderTangentSet D (g xBar) (fderiv ℝ g xBar u)) lam = 0`). -/
theorem exists_mem_gpDirMMultipliers_second_order_necessary_disjunctive
    {f : H₁ → ℝ} {g : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar u : H₁}
    (hx : xBar ∈ g ⁻¹' D) (hmin : IsLocalMinOn f (g ⁻¹' D) xBar)
    (hf : ContDiffAt ℝ 2 f xBar) (hg : ContDiffAt ℝ 2 g xBar)
    (hu : u ∈ gpCriticalCone f g D xBar) (hsub : HasDirMSCQ g D xBar u) :
    ∃ lam ∈ gpDirMMultipliers f g D xBar u,
      0 ≤ fderiv ℝ (fderiv ℝ (fun x ↦ lagrangian f g x lam)) xBar u u ∧
      lowerGenSupportFun (secondOrderTangentSet D (g xBar) (fderiv ℝ g xBar u)) lam = 0 := by
  obtain ⟨lam, hlam, hlower_le, _⟩ :=
    exists_mem_gpDirMMultipliers_second_order_necessary hD.isClosed hx hmin hf hg hu hsub
  have hlt_top : lowerGenSupportFun (secondOrderTangentSet D (g xBar) (fderiv ℝ g xBar u)) lam <
      ⊤ := hlower_le.trans_lt (EReal.coe_lt_top _)
  have hzero := lowerGenSupportFun_secondOrderTangentSet_of_isPolyhedralSet_eq_zero hD hx hu.1
    hlt_top
  rw [hzero, EReal.coe_nonneg] at hlower_le
  exact ⟨lam, hlam, hlower_le, hzero⟩

/-- Second-order necessary condition for disjunctive programs under directional nondegeneracy: at
a local minimizer `xBar` of `(DP)` and any critical direction `u ∈ gpCriticalCone f g D xBar`
satisfying the directional nondegeneracy condition, `gpDirSMultipliers f g D xBar u =
gpDirMMultipliers f g D xBar u = {lam₀}` is a singleton (agreeing also with `gpDirProxMultipliers
f g D xBar u`) and `0 ≤ fderiv ℝ (fderiv ℝ (fun x ↦ lagrangian f g x lam₀)) xBar u u`. -/
theorem unique_gpDirSMultipliers_second_order_necessary_disjunctive
    {f : H₁ → ℝ} {g : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar u : H₁}
    (hx : xBar ∈ g ⁻¹' D) (hmin : IsLocalMinOn f (g ⁻¹' D) xBar)
    (hf : ContDiffAt ℝ 2 f xBar) (hg : ContDiffAt ℝ 2 g xBar)
    (hu : u ∈ gpCriticalCone f g D xBar)
    (hnd : ∀ yStar ∈ Submodule.span ℝ (dirLimitingNormalCone D (g xBar) (fderiv ℝ g xBar u)),
      (fderiv ℝ g xBar).adjoint yStar = 0 → yStar = 0) :
    ∃ lam₀, gpDirSMultipliers f g D xBar u = {lam₀} ∧
      gpDirMMultipliers f g D xBar u = {lam₀} ∧
      gpDirProxMultipliers f g D xBar u = {lam₀} ∧
      0 ≤ fderiv ℝ (fderiv ℝ (fun x ↦ lagrangian f g x lam₀)) xBar u u := by
  obtain ⟨lam₀, hS_eq, hM_eq, hsup_le, _⟩ :=
    unique_gpDirSMultipliers_second_order_necessary hD.isClosed hx hmin hf hg hu hnd
  have h0_mem : (0 : H₂) ∈ secondOrderTangentSet D (g xBar) (fderiv ℝ g xBar u) := by
    rw [secondOrderTangentSet_of_isPolyhedralSet hD hx]
    exact zero_mem_posTangentConeAt_of_mem hu.1
  have h0_le : (0 : EReal) ≤
      supportFun (innerₗ H₂) (secondOrderTangentSet D (g xBar) (fderiv ℝ g xBar u)) lam₀ := by
    simpa using le_supportFun (innerₗ H₂) h0_mem lam₀
  have hprox_eq : gpDirProxMultipliers f g D xBar u = gpDirSMultipliers f g D xBar u := by
    ext lam; simp only [mem_gpDirProxMultipliers_iff, mem_gpDirSMultipliers_iff,
      dirProximalNormalCone_of_isPolyhedralSet_eq_innerFrechet_posTangentConeAt hD hx]
  exact ⟨lam₀, hS_eq, hM_eq, hprox_eq.trans hS_eq,
    EReal.coe_nonneg.mp (h0_le.trans hsup_le)⟩

/-- Second-order sufficient condition for disjunctive programs (with first-order stationarity):
if `xBar ∈ g ⁻¹' D` is feasible for `(DP)` with polyhedral `D`, `f` and `g` are `C²` at `xBar`,
and for every nonzero critical direction `u ∈ gpCriticalCone f g D xBar \ {0}` there exist `α ≥
0` and `lam ∈ dirProximalNormalCone D (g xBar) (fderiv ℝ g xBar u)` (not both zero) satisfying
first-order stationarity `gradient (fun x ↦ genLagrangian f g α x lam) xBar = 0` and strict
second-order positivity `0 < fderiv ℝ (fderiv ℝ (fun x ↦ genLagrangian f g α x lam)) xBar u u`,
then `xBar` is an essential local minimizer of second order (and hence satisfies quadratic
growth). -/
theorem isEssentialLocalMinSecondOrder_disjunctive_repaired
    {f : H₁ → ℝ} {g : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar : H₁}
    (hx : xBar ∈ g ⁻¹' D) (hf : ContDiffAt ℝ 2 f xBar) (hg : ContDiffAt ℝ 2 g xBar)
    (hsuf : ∀ u ∈ gpCriticalCone f g D xBar \ {0}, ∃ α ≥ (0 : ℝ),
      ∃ lam ∈ dirProximalNormalCone D (g xBar) (fderiv ℝ g xBar u),
        ¬ (α = 0 ∧ lam = 0) ∧
        gradient (fun x ↦ genLagrangian f g α x lam) xBar = 0 ∧
        0 < fderiv ℝ (fderiv ℝ (fun x ↦ genLagrangian f g α x lam)) xBar u u) :
    IsEssentialLocalMinSecondOrder f g D xBar := by
  refine isEssentialLocalMinSecondOrder_of_second_order_sufficient hx hf hg fun u hu ↦ ?_
  obtain ⟨α, hα, lam, hlam_prox, _, hgrad, hpos⟩ := hsuf u hu
  refine ⟨α, hα, lam, hgrad, ?_⟩
  rw [secondSubderiv_charIndicator_of_isPolyhedralSet_eq_zero hD hx hu.1.1 hlam_prox, add_zero]
  exact EReal.coe_pos.mpr hpos

/-- Second-order sufficient condition for disjunctive programs phrased via
`lam ∈ innerFrechetNormalCone (posTangentConeAt D (g xBar)) (fderiv ℝ g xBar u)` (using
`dirProximalNormalCone D (g xBar) w = innerFrechetNormalCone (posTangentConeAt D (g xBar)) w`). -/
theorem isEssentialLocalMinSecondOrder_disjunctive_repaired_innerFrechet
    {f : H₁ → ℝ} {g : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar : H₁}
    (hx : xBar ∈ g ⁻¹' D) (hf : ContDiffAt ℝ 2 f xBar) (hg : ContDiffAt ℝ 2 g xBar)
    (hsuf : ∀ u ∈ gpCriticalCone f g D xBar \ {0}, ∃ α ≥ (0 : ℝ),
      ∃ lam ∈ innerFrechetNormalCone (posTangentConeAt D (g xBar)) (fderiv ℝ g xBar u),
        ¬ (α = 0 ∧ lam = 0) ∧
        gradient (fun x ↦ genLagrangian f g α x lam) xBar = 0 ∧
        0 < fderiv ℝ (fderiv ℝ (fun x ↦ genLagrangian f g α x lam)) xBar u u) :
    IsEssentialLocalMinSecondOrder f g D xBar :=
  isEssentialLocalMinSecondOrder_disjunctive_repaired hD hx hf hg fun u hu ↦ by
    obtain ⟨α, hα, lam, hlam, hne, hgrad, hpos⟩ := hsuf u hu
    exact ⟨α, hα, lam,
      (dirProximalNormalCone_of_isPolyhedralSet_eq_innerFrechet_posTangentConeAt hD hx _) ▸ hlam,
      hne, hgrad, hpos⟩

/-- Sufficient condition for both `IsEssentialLocalMinSecondOrder` and `SatisfiesQuadraticGrowthAt`
in `(DP)` via standard directional S-multipliers `gpDirSMultipliers f g D xBar u` (which include
first-order stationarity `gradient (fun x ↦ lagrangian f g x lam) xBar = 0` by definition). -/
theorem satisfiesQuadraticGrowthAt_disjunctive_of_gpDirSMultipliers
    {f : H₁ → ℝ} {g : H₁ → H₂} {D : Set H₂} (hD : IsPolyhedralSet D) {xBar : H₁}
    (hx : xBar ∈ g ⁻¹' D) (hf : ContDiffAt ℝ 2 f xBar) (hg : ContDiffAt ℝ 2 g xBar)
    (hsuf : ∀ u ∈ gpCriticalCone f g D xBar \ {0}, ∃ lam ∈ gpDirSMultipliers f g D xBar u,
      0 < fderiv ℝ (fderiv ℝ (fun x ↦ lagrangian f g x lam)) xBar u u) :
    IsEssentialLocalMinSecondOrder f g D xBar ∧ SatisfiesQuadraticGrowthAt f g D xBar := by
  have hess : IsEssentialLocalMinSecondOrder f g D xBar :=
    isEssentialLocalMinSecondOrder_disjunctive_repaired_innerFrechet hD hx hf hg fun u hu ↦ by
      obtain ⟨lam, hlam, hpos⟩ := hsuf u hu
      exact ⟨1, zero_le_one, lam, hlam.1, fun h ↦ one_ne_zero h.1, hlam.2, hpos⟩
  exact ⟨hess, hess.satisfiesQuadraticGrowthAt⟩

end DisjunctiveProgram

/-! ### Erratum 1 Counterexample and Concrete `[Nontrivial]` Witnesses -/

section ErratumAndWitnesses

/-- Counterexample to the sufficient condition without first-order stationarity: on `H₁ = H₂ =
ℝ`, let `f x = x + (1 / 2) * x ^ 2`, `g = id`, `D = Set.univ`, and `xBar = 0`. Then `D` is
polyhedral, `0 ∈ g ⁻¹' D`, `f` and `g` are `C²` at `0`, `(-1 : ℝ) ∈ gpCriticalCone`, and for
EVERY nonzero critical direction `u ∈ gpCriticalCone f g D 0 \ {0}` the pair `(α, lam) = (1, 0)`
satisfies `α ≥ 0`, `¬ (α = 0 ∧ lam = 0)`, `lam ∈ dirProximalNormalCone D (g 0) (fderiv ℝ g 0 u)`
(and `innerFrechetNormalCone`), and `0 < fderiv ℝ (fderiv ℝ (fun x ↦ genLagrangian f g α x lam))
0 u u` — i.e., every literal hypothesis without `gradient (fun x ↦ genLagrangian f g α x lam) 0 =
0` holds — yet `0` is neither a local minimizer of `f` on `g ⁻¹' D` nor an essential local
minimizer of second order (because `f (-t) < f 0` for `t ∈ (0, 2)`). -/
theorem disjunctive_unrepaired_converse_counterexample :
    let f : ℝ → ℝ := fun x ↦ x + (1 / 2 : ℝ) * x ^ 2
    let g : ℝ → ℝ := id
    let D : Set ℝ := Set.univ
    IsPolyhedralSet D ∧ (0 : ℝ) ∈ g ⁻¹' D ∧ ContDiffAt ℝ 2 f 0 ∧ ContDiffAt ℝ 2 g 0 ∧
      (-1 : ℝ) ∈ gpCriticalCone f g D 0 \ {0} ∧
      (∀ u ∈ gpCriticalCone f g D 0 \ {0}, ∃ α ≥ (0 : ℝ),
        ∃ lam ∈ dirProximalNormalCone D (g 0) (fderiv ℝ g 0 u),
          lam ∈ innerFrechetNormalCone (posTangentConeAt D (g 0)) (fderiv ℝ g 0 u) ∧
          ¬ (α = 0 ∧ lam = 0) ∧
          0 < fderiv ℝ (fderiv ℝ (fun x ↦ genLagrangian f g α x lam)) 0 u u) ∧
      ¬ IsLocalMinOn f (g ⁻¹' D) 0 ∧ ¬ IsEssentialLocalMinSecondOrder f g D 0 := by
  intro f g D
  have hD : IsPolyhedralSet D := isPolyhedralSet_univ
  have hx0 : (0 : ℝ) ∈ g ⁻¹' D := trivial
  have hf_c2 : ContDiffAt ℝ 2 f 0 :=
    (contDiff_id.add ((contDiff_id.pow 2).const_smul (1 / 2 : ℝ))).contDiffAt
  have hg_c2 : ContDiffAt ℝ 2 g 0 := contDiff_id.contDiffAt
  have hf_grad0 : HasGradientAt f (1 : ℝ) 0 := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd2 : HasFDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
      have hsq : HasFDerivAt (fun x : ℝ ↦ x ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).hasFDerivAt
      exact (hsq.const_smul (1 / 2 : ℝ)).congr_fderiv (by simp)
    refine ((hasFDerivAt_id (0 : ℝ)).add hd2).congr_fderiv ?_
    ext; simp
  have hg_fd0 : HasFDerivAt g (ContinuousLinearMap.id ℝ ℝ) 0 := hasFDerivAt_id 0
  have htan_univ : ∀ w : ℝ, w ∈ posTangentConeAt D 0 := fun w ↦
    mem_posTangentConeAt_iff_exists_seq_pos.mpr
      ⟨fun k : ℕ ↦ 1 / ((k : ℝ) + 1), fun _ ↦ w, fun _ ↦ by positivity,
        tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds, fun _ ↦ trivial⟩
  have hneg1_crit : (-1 : ℝ) ∈ gpCriticalCone f g D 0 \ {0} := by
    refine ⟨(mem_gpCriticalCone_iff_of_hasGradientAt hf_grad0 hg_fd0).mpr ⟨htan_univ (-1), ?_⟩,
      by norm_num⟩
    simp
  have hD2f : ∀ u : ℝ, fderiv ℝ (fderiv ℝ (fun x ↦ genLagrangian f g 1 x 0)) 0 u u = u ^ 2 := by
    intro u
    have hL : (fun x ↦ genLagrangian f g 1 x 0) = f := by ext x; simp [genLagrangian_apply]
    rw [hL]
    have hfd1 : fderiv ℝ f = fun x : ℝ ↦ (1 + x) • ContinuousLinearMap.id ℝ ℝ :=
      funext fun x ↦ by
        have hsq : HasFDerivAt (fun z : ℝ ↦ z ^ 2) ((2 * x) • ContinuousLinearMap.id ℝ ℝ) x := by
          have h1 := (hasDerivAt_pow 2 x).hasFDerivAt
          refine h1.congr_fderiv ?_
          ext; simp [mul_comm]
        have hd : HasFDerivAt f ((1 + x) • ContinuousLinearMap.id ℝ ℝ) x := by
          dsimp only [f]
          refine ((hasFDerivAt_id x).add (hsq.const_smul (1 / 2 : ℝ))).congr_fderiv ?_
          ext; simp
        exact hd.fderiv
    have hfd2 : HasFDerivAt (fun x : ℝ ↦ (1 + x) • ContinuousLinearMap.id ℝ ℝ)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)) 0 :=
      (((hasFDerivAt_id (0 : ℝ)).const_add 1).smul_const (ContinuousLinearMap.id ℝ ℝ))
    rw [hfd1, hfd2.fderiv]; simp; ring
  have hsuf_unrep : ∀ u ∈ gpCriticalCone f g D 0 \ {0}, ∃ α ≥ (0 : ℝ),
      ∃ lam ∈ dirProximalNormalCone D (g 0) (fderiv ℝ g 0 u),
        lam ∈ innerFrechetNormalCone (posTangentConeAt D (g 0)) (fderiv ℝ g 0 u) ∧
        ¬ (α = 0 ∧ lam = 0) ∧
        0 < fderiv ℝ (fderiv ℝ (fun x ↦ genLagrangian f g α x lam)) 0 u u := by
    intro u ⟨hu_crit, hu_ne⟩
    have h0_prox : (0 : ℝ) ∈ dirProximalNormalCone D (g 0) (fderiv ℝ g 0 u) :=
      zero_mem_dirProximalNormalCone_iff.mpr ⟨hx0, hu_crit.1⟩
    have h0_fr : (0 : ℝ) ∈ innerFrechetNormalCone (posTangentConeAt D (g 0)) (fderiv ℝ g 0 u) :=
      zero_mem_innerFrechetNormalCone_iff.mpr hu_crit.1
    exact ⟨1, zero_le_one, 0, h0_prox, h0_fr, fun h ↦ one_ne_zero h.1,
      by rw [hD2f u]; exact sq_pos_iff.mpr hu_ne⟩
  have hnot_min : ¬ IsLocalMinOn f (g ⁻¹' D) 0 := by
    intro hmin
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hmin
    let t : ℝ := min (δ / 2) 1
    have ht_pos : 0 < t := lt_min (half_pos hδ) zero_lt_one
    have ht_le1 : t ≤ 1 := min_le_right _ _
    have hdist : dist (-t) 0 < δ := by
      rw [dist_zero_right, norm_neg, Real.norm_of_nonneg ht_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hle := hball hdist trivial
    dsimp [f] at hle
    nlinarith
  exact ⟨hD, hx0, hf_c2, hg_c2, hneg1_crit, hsuf_unrep, hnot_min,
    fun hess ↦ hnot_min hess.isLocalMinOn⟩

/-- Explicit refutation of the universally quantified unrepaired converse of Theorem 6.1
(, `main.tex:1610–1615`) without first-order stationarity. -/
theorem not_theorem_6_1_converse_unrepaired :
    ¬ (∀ {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
        [FiniteDimensional ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
        [FiniteDimensional ℝ H₂] {f : H₁ → ℝ} {g : H₁ → H₂} {D : Set H₂},
        IsPolyhedralSet D → ∀ {xBar : H₁}, xBar ∈ g ⁻¹' D →
        ContDiffAt ℝ 2 f xBar → ContDiffAt ℝ 2 g xBar →
        (∀ u ∈ gpCriticalCone f g D xBar \ {0}, ∃ α ≥ (0 : ℝ),
          ∃ lam ∈ dirProximalNormalCone D (g xBar) (fderiv ℝ g xBar u),
            lam ∈ innerFrechetNormalCone (posTangentConeAt D (g xBar)) (fderiv ℝ g xBar u) ∧
            ¬ (α = 0 ∧ lam = 0) ∧
            0 < fderiv ℝ (fderiv ℝ (fun x ↦ genLagrangian f g α x lam)) xBar u u) →
        IsEssentialLocalMinSecondOrder f g D xBar) := by
  intro h
  obtain ⟨hD, hx0, hf, hg, _, hsuf, _, hnot⟩ := disjunctive_unrepaired_converse_counterexample
  exact hnot (h hD hx0 hf hg hsuf)

/-- Concrete 2D `[Nontrivial]` disjunctive program witness on `EuclideanSpace ℝ (Fin 2)`:
minimize `f(x) = (3 / 2) * x₀ ^ 2 + (1 / 2) * x₁ ^ 2` subject to `g(x) = x + (x₀ ^ 2) • e₁ ∈ D`
where `D := coordAxesSet` (the nonconvex polyhedral union of the two coordinate axes).
At `xBar = 0`, `gpCriticalCone f g coordAxesSet 0 = coordAxesSet`, and:
- in direction `e₀`, directional nondegeneracy holds and yields the unique
  directional multiplier `gpDirSMultipliers = gpDirMMultipliers = gpDirProxMultipliers = {0}` with
  `D²_{xx} L(0, 0)(e₀, e₀) = 3 > 0`;
- across all nonzero critical directions `u ∈ coordAxesSet \ {0}`,
  `satisfiesQuadraticGrowthAt_disjunctive_of_gpDirSMultipliers`
  proves `IsEssentialLocalMinSecondOrder f g coordAxesSet 0` and
  `SatisfiesQuadraticGrowthAt f g coordAxesSet 0`. -/
theorem disjunctive_program_coordAxesSet_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ (3 / 2 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ x + (x 0 ^ 2) • e₁
    IsPolyhedralSet coordAxesSet ∧
      e₀ ∈ gpCriticalCone f g coordAxesSet 0 \ {0} ∧
      gpDirSMultipliers f g coordAxesSet 0 e₀ = {0} ∧
      gpDirMMultipliers f g coordAxesSet 0 e₀ = {0} ∧
      gpDirProxMultipliers f g coordAxesSet 0 e₀ = {0} ∧
      0 ≤ fderiv ℝ (fderiv ℝ (fun x ↦ lagrangian f g x 0)) 0 e₀ e₀ ∧
      IsEssentialLocalMinSecondOrder f g coordAxesSet 0 ∧
      SatisfiesQuadraticGrowthAt f g coordAxesSet 0 := by
  intro e₀ e₁ f g
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hf_c2 : ContDiffAt ℝ 2 f 0 :=
    (((p0.contDiff.pow 2).const_smul (3 / 2 : ℝ)).add
      ((p1.contDiff.pow 2).const_smul (1 / 2 : ℝ))).contDiffAt
  have hg_c2 : ContDiffAt ℝ 2 g 0 :=
    (contDiff_id.add ((p0.contDiff.pow 2).smul contDiff_const)).contDiffAt
  have hp0_sq0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2) (0 : _ →L[ℝ] ℝ) 0 := by
    simpa [p0] using (p0.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 2)))).pow 2
  have hp1_sq0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 ^ 2) (0 : _ →L[ℝ] ℝ) 0 := by
    simpa [p1] using (p1.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 2)))).pow 2
  have hf_grad0 : HasGradientAt f 0 0 := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hp0_sq0.const_smul (3 / 2 : ℝ)).add (hp1_sq0.const_smul (1 / 2 : ℝ))).congr_fderiv ?_
    ext v; simp
  have hg_fd0 : HasFDerivAt g (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 := by
    dsimp only [g]
    exact ((hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 2))).add (hp0_sq0.smul_const e₁)).congr_fderiv
      (by simp)
  have hx0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ g ⁻¹' coordAxesSet := by
    change g 0 ∈ coordAxesSet; rw [show g 0 = 0 by simp [g]]; exact zero_mem_coordAxesSet
  have hpos_axes : posTangentConeAt coordAxesSet 0 = coordAxesSet := by
    have hcone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ coordAxesSet, c • x ∈ coordAxesSet := by
      rintro c _ x (hx0' | hx1')
      · exact Or.inl (by simp [hx0'])
      · exact Or.inr (by simp [hx1'])
    simpa using posTangentConeAt_cone_eq isClosed_coordAxesSet hcone 0
  have he₀_crit : e₀ ∈ gpCriticalCone f g coordAxesSet 0 \ {0} := by
    refine ⟨(mem_gpCriticalCone_iff_of_hasGradientAt hf_grad0 hg_fd0).mpr ⟨?_, by simp⟩,
      by simp [e₀]⟩
    rw [show g 0 = 0 by simp [g], hpos_axes, ContinuousLinearMap.id_apply]
    exact Or.inr (by simp [e₀])
  have hgrad_L0 : gradient (fun x ↦ lagrangian f g x 0) 0 = 0 := by
    rw [gradient_lagrangian_eq (hf_c2.differentiableAt (by norm_num))
      (hg_c2.differentiableAt (by norm_num)), hf_grad0.gradient, map_zero, add_zero]
  have hD2_L0 : ∀ u : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fderiv ℝ (fun x ↦ lagrangian f g x 0)) 0 u u = 3 * u 0 ^ 2 + u 1 ^ 2 := by
    intro u
    have hL0 : (fun x ↦ lagrangian f g x 0) = f := by ext x; simp [lagrangian_apply]
    rw [hL0]
    have hfd1 : fderiv ℝ f = fun x ↦ ((3 : ℝ) * p0 x) • p0 + (p1 x) • p1 := funext fun x ↦ by
      have hp0_2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2) ((2 * x 0) • p0) x := by
        simpa [p0, smul_smul, mul_comm] using (p0.hasFDerivAt (x := x)).pow 2
      have hp1_2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 ^ 2) ((2 * x 1) • p1) x := by
        simpa [p1, smul_smul, mul_comm] using (p1.hasFDerivAt (x := x)).pow 2
      have hd0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (3 / 2 : ℝ) * z 0 ^ 2)
          (((3 : ℝ) * p0 x) • p0) x := (hp0_2.const_smul (3 / 2 : ℝ)).congr_fderiv (by
            ext w; simp only [smul_apply, smul_eq_mul, p0, PiLp.proj_apply]; ring)
      have hd1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * z 1 ^ 2)
          ((p1 x) • p1) x := (hp1_2.const_smul (1 / 2 : ℝ)).congr_fderiv (by
            ext w; simp only [smul_apply, smul_eq_mul, p1, PiLp.proj_apply]; ring)
      exact (hd0.add hd1).fderiv
    have hfd2 : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((3 : ℝ) * p0 x) • p0 + (p1 x) • p1)
        (((3 : ℝ) • p0).smulRight p0 + p1.smulRight p1) 0 :=
      (((p0.hasFDerivAt (x := 0)).const_mul 3).smul_const p0).add
        ((p1.hasFDerivAt (x := 0)).smul_const p1)
    rw [hfd1, hfd2.fderiv]; simp [p0, p1]; ring
  have hsuf_all : ∀ u ∈ gpCriticalCone f g coordAxesSet 0 \ {0},
      ∃ lam ∈ gpDirSMultipliers f g coordAxesSet 0 u,
        0 < fderiv ℝ (fderiv ℝ (fun x ↦ lagrangian f g x lam)) 0 u u := by
    intro u ⟨hu_crit, hu_ne⟩
    have hu_pos : 0 < 3 * u 0 ^ 2 + u 1 ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : u 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (u 1)])
        (sq_nonneg _))
      have h1 : u 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (u 0)])
        (sq_nonneg _))
      exact hu_ne (by ext i; fin_cases i <;> [exact h0; exact h1])
    exact ⟨0, ⟨zero_mem_innerFrechetNormalCone_iff.mpr hu_crit.1, hgrad_L0⟩,
      by rw [hD2_L0 u]; exact hu_pos⟩
  obtain ⟨hess, hgrow⟩ := satisfiesQuadraticGrowthAt_disjunctive_of_gpDirSMultipliers
    isPolyhedralSet_coordAxesSet hx0 hf_c2 hg_c2 hsuf_all
  obtain ⟨lam₀, hS_sing, hM_sing, hP_sing, hhess_nonneg⟩ :=
    unique_gpDirSMultipliers_second_order_necessary_disjunctive isPolyhedralSet_coordAxesSet hx0
      hess.isLocalMinOn hf_c2 hg_c2 he₀_crit.1 fun yStar _ hadj ↦ by
        simpa [hg_fd0.fderiv, ContinuousLinearMap.adjoint_id] using hadj
  have hlam₀_eq : lam₀ = 0 := by
    have h0_mem_S : (0 : EuclideanSpace ℝ (Fin 2)) ∈ gpDirSMultipliers f g coordAxesSet 0 e₀ :=
      ⟨zero_mem_innerFrechetNormalCone_iff.mpr he₀_crit.1.1, hgrad_L0⟩
    rw [hS_sing, Set.mem_singleton_iff] at h0_mem_S; exact h0_mem_S.symm
  rw [hlam₀_eq] at hS_sing hM_sing hP_sing hhess_nonneg
  exact ⟨isPolyhedralSet_coordAxesSet, he₀_crit, hS_sing, hM_sing, hP_sing, hhess_nonneg, hess,
    hgrow⟩

end ErratumAndWitnesses

end Papers.arxiv_2203_10015
