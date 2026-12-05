module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annalisa Iuorio, Gaspard Jankowiak, Peter
   Szmolyan, Marie-Therese Wolfram, "Canards in a bottleneck", arXiv:2211.16652,
   https://arxiv.org/abs/2211.16652v1, DOI: https://doi.org/10.1016/j.physd.2023.133768. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Singularly Perturbed Scalar Riccati Boundary Value Problem and Comparison Theory

Global initial value problem well-posedness, Grönwall continuous dependence, comparison
principles, spatial reflection duality, and unconditional existence and uniqueness for the
stationary scalar Riccati boundary value problem on `[0, 1]`.

This module develops the analytical theory of the one-dimensional singularly perturbed stationary
Riccati boundary value problem on `[0, 1]` arising from area-averaged crowd-flow models in a
corridor with width profile `k : ℝ → ℝ`, diffusion parameter `ε > 0`, conserved total flux `J`,
and inflow and outflow rates `α, β > 0`:
`ε * ρ'(x) = ρ(x) * (1 - ρ(x)) - J / k(x)` on `[0, 1]`,
`J / k(0) = α * (1 - ρ(0))` and `J / k(1) = β * ρ(1)`.

## Main declarations

- `Papers.arxiv_2211_16652.clampedLogistic`,
  `Papers.arxiv_2211_16652.lipschitzWith_clampedLogistic`: `[0, 1]`-clamped logistic
  nonlinearity `r ↦ max 0 (min 1 r) * (1 - max 0 (min 1 r))`, bounded in `[0, 1 / 4]` and
  globally `1`-Lipschitz on `ℝ`.
- `Papers.arxiv_2211_16652.IsRiccatiIVPSol`, `Papers.arxiv_2211_16652.exists_isRiccatiIVPSol`,
  `Papers.arxiv_2211_16652.riccatiIVPSol`,
  `Papers.arxiv_2211_16652.abs_sub_le_of_isRiccatiIVPSol`,
    `Papers.arxiv_2211_16652.riccatiIVPSol_lt_of_flux_lt_of_init_ge`,
  `Papers.arxiv_2211_16652.riccatiIVPSol_lt_of_flux_le_of_init_gt`: global initial value problem
  well-posedness on
  `[0, 1]`, quantitative Grönwall continuous dependence on `(J, ρ₀)`, and strict monotonicity.
- `Papers.arxiv_2211_16652.IsRiccatiBVPSol`, `Papers.arxiv_2211_16652.isRiccatiBVPSol_reflect`,
  `Papers.arxiv_2211_16652.IsRiccatiBVPSol.flux_pos`,
  `Papers.arxiv_2211_16652.IsRiccatiBVPSol.mem_Ioo`,
    `Papers.arxiv_2211_16652.IsRiccatiBVPSol.flux_lt_min`,
  `Papers.arxiv_2211_16652.exists_unique_riccatiBVP`, `Papers.arxiv_2211_16652.riccatiBVPFlux`,
    `Papers.arxiv_2211_16652.riccatiBVPSol`: spatial reflection
  duality, unconditional `(0, 1)` density and flux a priori bounds, and global existence and
  uniqueness of solutions to the nonlinear two-point boundary value problem for all `ε > 0`.
- `Papers.arxiv_2211_16652.riccati_le_of_strict_supersolution`,
  `Papers.arxiv_2211_16652.riccati_ge_of_strict_subsolution`,
  `Papers.arxiv_2211_16652.riccati_half_le_of_flux_le`,
  `Papers.arxiv_2211_16652.riccati_ge_of_backward_supersolution`,
  `Papers.arxiv_2211_16652.riccati_le_of_backward_subsolution`: forward and backward sub- and
  supersolution comparison principles on subintervals `[a, b] ⊆ [0, 1]`.

## Source correspondence

- Paper: Annalisa Iuorio, Gaspard Jankowiak, Peter Szmolyan, and Marie-Therese Wolfram,
  *Canards in a bottleneck*, `arXiv:2211.16652v1`.
- Stationary boundary value problem `\eqref{eq:reduced equation}`,
  `\eqref{eq:reduced equation rho}`, `\eqref{eq:boundary conditions reduced rho}`, and slow-fast
  reformulation `\eqref{eq:sys}`--`\eqref{eq:sys_fast}`:
  `Papers.arxiv_2211_16652.IsRiccatiBVPSol`,
  `Papers.arxiv_2211_16652.exists_unique_riccatiBVP`,
  `Papers.arxiv_2211_16652.riccatiBVPFlux`,
  `Papers.arxiv_2211_16652.riccatiBVPSol`,
  `Papers.arxiv_2211_16652.isRiccatiBVPSol_reflect`.

## Formalization notes

- None in this module (see `CornerLayerLowerBound.lean`, `OuterPersistence.lean`, and
  `MainClassification.lean` for the `\label{thm:k}` outer-region exponent refinement).
-/

@[expose] public section

open Bornology Filter Function Metric ODE Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2211_16652

/-! ### 1. Clamped Logistic Nonlinearity and Global IVP Well-Posedness -/

/-- The `[0, 1]`-clamped logistic nonlinearity `r ↦ u * (1 - u)` where `u = max 0 (min 1 r)`.
It agrees with `r * (1 - r)` on `[0, 1]`, vanishes outside `(0, 1)`, takes values in `[0, 1 / 4]`,
and is globally `1`-Lipschitz on `ℝ`. -/
def clampedLogistic (r : ℝ) : ℝ :=
  max 0 (min 1 r) * (1 - max 0 (min 1 r))

theorem clampedLogistic_def (r : ℝ) :
    clampedLogistic r = max 0 (min 1 r) * (1 - max 0 (min 1 r)) := rfl

/-- On `[0, 1]`,
  `Papers.arxiv_2211_16652.clampedLogistic` agrees with the polynomial `r * (1 - r)`. -/
theorem clampedLogistic_eq_of_mem_Icc {r : ℝ} (hr : r ∈ Icc 0 1) :
    clampedLogistic r = r * (1 - r) := by
  rw [clampedLogistic_def, min_eq_right hr.2, max_eq_right hr.1]

/-- For `r ≤ 0`, `Papers.arxiv_2211_16652.clampedLogistic r = 0`. -/
theorem clampedLogistic_of_le_zero {r : ℝ} (hr : r ≤ 0) :
    clampedLogistic r = 0 := by
  rw [clampedLogistic_def, min_eq_right (hr.trans zero_le_one), max_eq_left hr, zero_mul]

/-- For `1 ≤ r`, `Papers.arxiv_2211_16652.clampedLogistic r = 0`. -/
theorem clampedLogistic_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    clampedLogistic r = 0 := by
  rw [clampedLogistic_def, min_eq_left hr, max_eq_right zero_le_one, sub_self, mul_zero]

@[simp, grind =]
theorem clampedLogistic_zero : clampedLogistic 0 = 0 :=
  clampedLogistic_of_le_zero le_rfl

@[simp, grind =]
theorem clampedLogistic_one : clampedLogistic 1 = 0 :=
  clampedLogistic_of_one_le le_rfl

/-- Symmetry of `Papers.arxiv_2211_16652.clampedLogistic` about `1 / 2`. -/
theorem clampedLogistic_one_sub (r : ℝ) :
    clampedLogistic (1 - r) = clampedLogistic r := by
  rcases le_total r 0 with hr | hr
  · rw [clampedLogistic_of_le_zero hr, clampedLogistic_of_one_le (by linarith)]
  · rcases le_total 1 r with hr1 | hr1
    · rw [clampedLogistic_of_one_le hr1, clampedLogistic_of_le_zero (by linarith)]
    · rw [clampedLogistic_eq_of_mem_Icc ⟨by linarith, by linarith⟩,
        clampedLogistic_eq_of_mem_Icc ⟨hr, hr1⟩]
      ring

/-- `Papers.arxiv_2211_16652.clampedLogistic` is everywhere nonnegative. -/
theorem clampedLogistic_nonneg (r : ℝ) : 0 ≤ clampedLogistic r := by
  rw [clampedLogistic_def]
  have h0 : 0 ≤ max 0 (min 1 r) := le_max_left 0 (min 1 r)
  have h1 : max 0 (min 1 r) ≤ 1 := max_le zero_le_one (min_le_left 1 r)
  nlinarith

/-- `Papers.arxiv_2211_16652.clampedLogistic` is bounded above by `1 / 4`. -/
theorem clampedLogistic_le_quarter (r : ℝ) : clampedLogistic r ≤ 1 / 4 := by
  rw [clampedLogistic_def]
  nlinarith [sq_nonneg (max 0 (min 1 r) - 1 / 2)]

/-- `Papers.arxiv_2211_16652.clampedLogistic` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_clampedLogistic : LipschitzWith 1 clampedLogistic := by
  have hclamp_lip : LipschitzWith 1 (fun r : ℝ ↦ max 0 (min 1 r)) := by
    have h1 : LipschitzWith (max 0 1) (fun r : ℝ ↦ min 1 r) :=
      (LipschitzWith.const 1).min LipschitzWith.id
    have h2 : LipschitzWith (max 0 (max 0 1)) (fun r : ℝ ↦ max 0 (min 1 r)) :=
      (LipschitzWith.const 0).max h1
    simpa only [max_eq_right zero_le_one] using h2
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  set u := max 0 (min 1 x)
  set v := max 0 (min 1 y)
  have hu0 : 0 ≤ u := le_max_left 0 (min 1 x)
  have hu1 : u ≤ 1 := max_le zero_le_one (min_le_left 1 x)
  have hv0 : 0 ≤ v := le_max_left 0 (min 1 y)
  have hv1 : v ≤ 1 := max_le zero_le_one (min_le_left 1 y)
  have hfac : clampedLogistic x - clampedLogistic y = (u - v) * (1 - (u + v)) := by
    rw [clampedLogistic_def, clampedLogistic_def]
    ring
  have habs1 : |1 - (u + v)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have huv : |u - v| ≤ |x - y| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hclamp_lip.dist_le_mul x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, hfac, abs_mul]
  calc |u - v| * |1 - (u + v)|
    _ ≤ |u - v| * 1 := mul_le_mul_of_nonneg_left habs1 (abs_nonneg _)
    _ = |u - v| := mul_one _
    _ ≤ |x - y| := huv

/-- Predicate stating that `ρ : ℝ → ℝ` is a `C¹([0, 1])` solution of the clamped scalar Riccati
initial value problem `ε * derivWithin ρ (Set.Icc 0 1) x = clampedLogistic (ρ x) - J / k x` on
`[0, 1]` with initial value `ρ 0 = ρ₀`. -/
def IsRiccatiIVPSol (k : ℝ → ℝ) (ε J ρ₀ : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 ρ (Icc 0 1) ∧ ρ 0 = ρ₀ ∧
    ∀ x ∈ Icc 0 1, ε * derivWithin ρ (Icc 0 1) x = clampedLogistic (ρ x) - J / k x

theorem isRiccatiIVPSol_def (k : ℝ → ℝ) (ε J ρ₀ : ℝ) (ρ : ℝ → ℝ) :
    IsRiccatiIVPSol k ε J ρ₀ ρ =
      (ContDiffOn ℝ 1 ρ (Icc 0 1) ∧ ρ 0 = ρ₀ ∧
        ∀ x ∈ Icc 0 1, ε * derivWithin ρ (Icc 0 1) x = clampedLogistic (ρ x) - J / k x) := rfl

@[simp, grind =]
theorem isRiccatiIVPSol_iff {k : ℝ → ℝ} {ε J ρ₀ : ℝ} {ρ : ℝ → ℝ} :
    IsRiccatiIVPSol k ε J ρ₀ ρ ↔
      ContDiffOn ℝ 1 ρ (Icc 0 1) ∧ ρ 0 = ρ₀ ∧
        ∀ x ∈ Icc 0 1, ε * derivWithin ρ (Icc 0 1) x = clampedLogistic (ρ x) - J / k x := Iff.rfl

theorem IsRiccatiIVPSol.contDiffOn {k : ℝ → ℝ} {ε J ρ₀ : ℝ} {ρ : ℝ → ℝ}
    (h : IsRiccatiIVPSol k ε J ρ₀ ρ) : ContDiffOn ℝ 1 ρ (Icc 0 1) := h.1

theorem IsRiccatiIVPSol.continuousOn {k : ℝ → ℝ} {ε J ρ₀ : ℝ} {ρ : ℝ → ℝ}
    (h : IsRiccatiIVPSol k ε J ρ₀ ρ) : ContinuousOn ρ (Icc 0 1) := h.1.continuousOn

theorem IsRiccatiIVPSol.init {k : ℝ → ℝ} {ε J ρ₀ : ℝ} {ρ : ℝ → ℝ}
    (h : IsRiccatiIVPSol k ε J ρ₀ ρ) : ρ 0 = ρ₀ := h.2.1

theorem IsRiccatiIVPSol.ode_eq {k : ℝ → ℝ} {ε J ρ₀ : ℝ} {ρ : ℝ → ℝ}
    (h : IsRiccatiIVPSol k ε J ρ₀ ρ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ε * derivWithin ρ (Icc 0 1) x = clampedLogistic (ρ x) - J / k x := h.2.2 x hx

/-- Within-interval derivative formula for a solution of `Papers.arxiv_2211_16652.IsRiccatiIVPSol`
when `0 < ε`. -/
theorem IsRiccatiIVPSol.hasDerivWithinAt_Icc {k : ℝ → ℝ} {ε J ρ₀ : ℝ} {ρ : ℝ → ℝ}
    (h : IsRiccatiIVPSol k ε J ρ₀ ρ) (hε : 0 < ε) {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt ρ ((clampedLogistic (ρ x) - J / k x) / ε) (Icc 0 1) x := by
  have hd : HasDerivWithinAt ρ (derivWithin ρ (Icc 0 1) x) (Icc 0 1) x :=
    (h.contDiffOn.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have heq : derivWithin ρ (Icc 0 1) x = (clampedLogistic (ρ x) - J / k x) / ε := by
    rw [eq_div_iff hε.ne', mul_comm, h.ode_eq hx]
  exact heq ▸ hd

/-- Interior `HasDerivAt` formula on `(0,
  1)` for a solution of `Papers.arxiv_2211_16652.IsRiccatiIVPSol`. -/
theorem IsRiccatiIVPSol.hasDerivAt_Ioo {k : ℝ → ℝ} {ε J ρ₀ : ℝ} {ρ : ℝ → ℝ}
    (h : IsRiccatiIVPSol k ε J ρ₀ ρ) (hε : 0 < ε) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt ρ ((clampedLogistic (ρ x) - J / k x) / ε) x :=
  (h.hasDerivWithinAt_Icc hε (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- Right-hand `HasDerivWithinAt` formula on `[0,
  1)` for a solution of `Papers.arxiv_2211_16652.IsRiccatiIVPSol`. -/
theorem IsRiccatiIVPSol.hasDerivWithinAt_Ici {k : ℝ → ℝ} {ε J ρ₀ : ℝ} {ρ : ℝ → ℝ}
    (h : IsRiccatiIVPSol k ε J ρ₀ ρ) (hε : 0 < ε) {x : ℝ} (hx : x ∈ Ico 0 1) :
    HasDerivWithinAt ρ ((clampedLogistic (ρ x) - J / k x) / ε) (Ici x) x := by
  have hmem : Icc 0 1 ∈ 𝓝[≥] x :=
    mem_nhdsGE_iff_exists_Ico_subset.mpr ⟨1, hx.2, fun _ ht ↦ ⟨hx.1.trans ht.1, ht.2.le⟩⟩
  exact (h.hasDerivWithinAt_Icc hε ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin hmem

private lemma lipschitzWith_clampedField (k : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (J x : ℝ) :
    LipschitzWith ⟨ε⁻¹, inv_nonneg.mpr hε.le⟩
      (fun y : ℝ ↦ (clampedLogistic y - J / k x) / ε) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  change dist ((clampedLogistic y₁ - J / k x) / ε) ((clampedLogistic y₂ - J / k x) / ε) ≤
    ε⁻¹ * dist y₁ y₂
  rw [Real.dist_eq, Real.dist_eq]
  have hsub : (clampedLogistic y₁ - J / k x) / ε - (clampedLogistic y₂ - J / k x) / ε =
      (clampedLogistic y₁ - clampedLogistic y₂) / ε := by ring
  rw [hsub, abs_div, abs_of_pos hε, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right
    (by simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      lipschitzWith_clampedLogistic.dist_le_mul y₁ y₂) hε.le

/-- Global existence of a `C¹([0,
  1])` solution to `Papers.arxiv_2211_16652.IsRiccatiIVPSol` on `[0, 1]` whenever `k`
is continuous and strictly positive on `[0, 1]` and `0 < ε`. -/
theorem exists_isRiccatiIVPSol {k : ℝ → ℝ} {ε : ℝ} (hk_cont : ContinuousOn k (Icc 0 1))
    (hk_pos : ∀ x ∈ Icc 0 1, 0 < k x) (hε : 0 < ε) (J ρ₀ : ℝ) :
    ∃ ρ : ℝ → ℝ, IsRiccatiIVPSol k ε J ρ₀ ρ := by
  let f : ℝ → ℝ → ℝ := fun x y ↦ (clampedLogistic y - J / k x) / ε
  have hJk_cont : ContinuousOn (fun x ↦ J / k x) (Icc 0 1) :=
    continuousOn_const.div hk_cont fun x hx ↦ (hk_pos x hx).ne'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hJk_cont
  let Lr : ℝ := (1 / 4 + max M 0) / ε
  have hLr : 0 ≤ Lr := by positivity
  let L : ℝ≥0 := ⟨Lr, hLr⟩
  let K : ℝ≥0 := ⟨ε⁻¹, inv_nonneg.mpr hε.le⟩
  let t₀ : Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  have hpl : IsPicardLindelof f t₀ ρ₀ L 0 L K :=
    { lipschitzOnWith := fun x _ ↦ (lipschitzWith_clampedField k hε J x).lipschitzOnWith
      continuousOn := fun y _ ↦ (continuousOn_const.sub hJk_cont).div_const ε
      norm_le := fun x hx y _ ↦ by
        change ‖f x y‖ ≤ Lr
        rw [Real.norm_eq_abs]
        have h1 : |clampedLogistic y| ≤ 1 / 4 :=
          abs_le.mpr ⟨by linarith [clampedLogistic_nonneg y], clampedLogistic_le_quarter y⟩
        have h2 : |J / k x| ≤ max M 0 := (Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left M 0)
        rw [show f x y = (clampedLogistic y - J / k x) / ε from rfl, abs_div, abs_of_pos hε]
        exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add h1 h2)) hε.le
      mul_max_le := by simp [t₀] }
  obtain ⟨ρ, hρ0, hρ_deriv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hdiff : DifferentiableOn ℝ ρ (Icc 0 1) :=
    fun x hx ↦ (hρ_deriv x hx).differentiableWithinAt
  have hd_eq : ∀ x ∈ Icc 0 1, derivWithin ρ (Icc 0 1) x = f x (ρ x) :=
    fun x hx ↦ (hρ_deriv x hx).derivWithin (uniqueDiffOn_Icc_zero_one.uniqueDiffWithinAt hx)
  have hd_cont : ContinuousOn (derivWithin ρ (Icc 0 1)) (Icc 0 1) := by
    have hf_cont : ContinuousOn (fun x ↦ f x (ρ x)) (Icc 0 1) :=
      ((lipschitzWith_clampedLogistic.continuous.comp_continuousOn hdiff.continuousOn).sub
        hJk_cont).div_const ε
    exact hf_cont.congr fun x hx ↦ hd_eq x hx
  have hcd : ContDiffOn ℝ 1 ρ (Icc 0 1) :=
    (contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mpr ⟨hdiff, hd_cont⟩
  refine ⟨ρ, hcd, hρ0, fun x hx ↦ ?_⟩
  rw [hd_eq x hx]
  exact mul_div_cancel₀ _ hε.ne'

/-- Uniqueness on `[0, 1]` for solutions of `Papers.arxiv_2211_16652.IsRiccatiIVPSol` when `0 <
  ε`. -/
theorem IsRiccatiIVPSol.eqOn {k : ℝ → ℝ} {ε J ρ₀ : ℝ} {ρ₁ ρ₂ : ℝ → ℝ}
    (h₁ : IsRiccatiIVPSol k ε J ρ₀ ρ₁) (h₂ : IsRiccatiIVPSol k ε J ρ₀ ρ₂) (hε : 0 < ε) :
    EqOn ρ₁ ρ₂ (Icc 0 1) :=
  ODE_solution_unique (fun x ↦ lipschitzWith_clampedField k hε J x)
    h₁.continuousOn (fun _ hx ↦ h₁.hasDerivWithinAt_Ici hε hx)
    h₂.continuousOn (fun _ hx ↦ h₂.hasDerivWithinAt_Ici hε hx) (h₁.init.trans h₂.init.symm)

/-- Canonical global solution on `[0, 1]` of the clamped Riccati initial value problem
`Papers.arxiv_2211_16652.IsRiccatiIVPSol k ε J ρ₀`,
  defaulting to the constant `fun _ ↦ ρ₀` when no solution exists. -/
noncomputable def riccatiIVPSol (k : ℝ → ℝ) (ε J ρ₀ : ℝ) : ℝ → ℝ :=
  @dite _ (∃ ρ : ℝ → ℝ, IsRiccatiIVPSol k ε J ρ₀ ρ) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ _ ↦ ρ₀)

theorem riccatiIVPSol_def (k : ℝ → ℝ) (ε J ρ₀ : ℝ) :
    riccatiIVPSol k ε J ρ₀ =
      @dite _ (∃ ρ : ℝ → ℝ, IsRiccatiIVPSol k ε J ρ₀ ρ) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ _ ↦ ρ₀) := rfl

@[simp, grind =]
theorem riccatiIVPSol_zero (k : ℝ → ℝ) (ε J ρ₀ : ℝ) :
    riccatiIVPSol k ε J ρ₀ 0 = ρ₀ := by
  classical
  rw [riccatiIVPSol_def]
  split_ifs with h
  · exact (Classical.choose_spec h).init
  · rfl

/-- `Papers.arxiv_2211_16652.riccatiIVPSol k ε J ρ₀` solves
`Papers.arxiv_2211_16652.IsRiccatiIVPSol k ε J ρ₀` whenever `k` is continuous
and positive on `[0, 1]` and `0 < ε`. -/
theorem isRiccatiIVPSol_riccatiIVPSol {k : ℝ → ℝ} {ε : ℝ} (hk_cont : ContinuousOn k (Icc 0 1))
    (hk_pos : ∀ x ∈ Icc 0 1, 0 < k x) (hε : 0 < ε) (J ρ₀ : ℝ) :
    IsRiccatiIVPSol k ε J ρ₀ (riccatiIVPSol k ε J ρ₀) := by
  have hex := exists_isRiccatiIVPSol hk_cont hk_pos hε J ρ₀
  rw [riccatiIVPSol_def, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Any solution of `Papers.arxiv_2211_16652.IsRiccatiIVPSol k ε J ρ₀` agrees on `[0, 1]` with
`Papers.arxiv_2211_16652.riccatiIVPSol k ε J ρ₀` when `0 < ε`. -/
theorem eqOn_riccatiIVPSol {k : ℝ → ℝ} {ε J ρ₀ : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsRiccatiIVPSol k ε J ρ₀ ρ) (hε : 0 < ε) :
    EqOn ρ (riccatiIVPSol k ε J ρ₀) (Icc 0 1) := by
  have hex : ∃ u : ℝ → ℝ, IsRiccatiIVPSol k ε J ρ₀ u := ⟨ρ, hρ⟩
  rw [riccatiIVPSol_def, dite_eq_left hex]
  exact hρ.eqOn (Classical.choose_spec hex) hε

/-- Quantitative Lipschitz continuous dependence of `Papers.arxiv_2211_16652.IsRiccatiIVPSol` on
the flux parameter `J`
and initial value `ρ₀`: if `kMin ≤ k x` on `[0, 1]` with `0 < kMin` and `0 < ε`, then
`|ρ₁ x - ρ₂ x| ≤ (|ρ₀₁ - ρ₀₂| + |J₁ - J₂| / (ε * kMin)) * exp (x / ε)` for all `x ∈ [0, 1]`. -/
theorem abs_sub_le_of_isRiccatiIVPSol {k : ℝ → ℝ} {ε kMin J₁ J₂ ρ₀₁ ρ₀₂ : ℝ} {ρ₁ ρ₂ : ℝ → ℝ}
    (h₁ : IsRiccatiIVPSol k ε J₁ ρ₀₁ ρ₁) (h₂ : IsRiccatiIVPSol k ε J₂ ρ₀₂ ρ₂)
    (hε : 0 < ε) (hkMin : 0 < kMin) (hk_ge : ∀ x ∈ Icc 0 1, kMin ≤ k x)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    |ρ₁ x - ρ₂ x| ≤ (|ρ₀₁ - ρ₀₂| + |J₁ - J₂| / (ε * kMin)) * exp (x / ε) := by
  let v₁ : ℝ → ℝ → ℝ := fun t y ↦ (clampedLogistic y - J₁ / k t) / ε
  let K : ℝ≥0 := ⟨ε⁻¹, inv_nonneg.mpr hε.le⟩
  have hg_err : ∀ t ∈ Ico 0 1,
      dist ((clampedLogistic (ρ₂ t) - J₂ / k t) / ε) (v₁ t (ρ₂ t)) ≤
        |J₁ - J₂| / (ε * kMin) := fun t ht ↦ by
    have hkt_ge : kMin ≤ k t := hk_ge t ⟨ht.1, ht.2.le⟩
    have hkt_pos : 0 < k t := hkMin.trans_le hkt_ge
    rw [Real.dist_eq]
    have hdiff : (clampedLogistic (ρ₂ t) - J₂ / k t) / ε - v₁ t (ρ₂ t) =
        (J₁ - J₂) / (ε * k t) := by
      dsimp [v₁]
      field_simp
      ring
    rw [hdiff, abs_div, abs_of_pos (mul_pos hε hkt_pos)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hε hkMin)
      (mul_le_mul_of_nonneg_left hkt_ge hε.le)
  have hgron := dist_le_of_approx_trajectories_ODE (v := v₁) (K := K)
    (εf := 0) (εg := |J₁ - J₂| / (ε * kMin)) (δ := |ρ₀₁ - ρ₀₂|)
    (fun t ↦ lipschitzWith_clampedField k hε J₁ t)
    h₁.continuousOn (fun t ht ↦ h₁.hasDerivWithinAt_Ici hε ht)
    (fun t _ ↦ by simp [v₁])
    h₂.continuousOn (fun t ht ↦ h₂.hasDerivWithinAt_Ici hε ht) hg_err
    (by rw [Real.dist_eq, h₁.init, h₂.init]) x hx
  have hK0 : (K : ℝ) ≠ 0 := inv_ne_zero hε.ne'
  rw [Real.dist_eq, zero_add, sub_zero, gronwallBound_of_K_ne_0 hK0] at hgron
  have hexp_sub : exp (x / ε) - 1 ≤ (x / ε) * exp (x / ε) := by
    have h1 : 1 - x / ε ≤ exp (-(x / ε)) := by linarith [add_one_le_exp (-(x / ε))]
    have h2 : exp (x / ε) * (1 - exp (-(x / ε))) ≤ exp (x / ε) * (x / ε) :=
      mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    have hprod : exp (x / ε) * exp (-(x / ε)) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    linarith
  have hx_div : x / ε ≤ 1 / ε := div_le_div_of_nonneg_right hx.2 hε.le
  have hK_eq : (K : ℝ) * x = x / ε := by
    change ε⁻¹ * x = x / ε
    rw [inv_mul_eq_div]
  have hdiv_K : |J₁ - J₂| / (ε * kMin) / (K : ℝ) = |J₁ - J₂| / kMin := by
    change |J₁ - J₂| / (ε * kMin) / ε⁻¹ = |J₁ - J₂| / kMin
    rw [div_inv_eq_mul]
    field_simp
  have hterm : |J₁ - J₂| / kMin * (exp (x / ε) - 1) ≤
      |J₁ - J₂| / (ε * kMin) * exp (x / ε) := by
    calc |J₁ - J₂| / kMin * (exp (x / ε) - 1)
      _ ≤ |J₁ - J₂| / kMin * ((x / ε) * exp (x / ε)) :=
          mul_le_mul_of_nonneg_left hexp_sub (by positivity)
      _ ≤ |J₁ - J₂| / kMin * ((1 / ε) * exp (x / ε)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hx_div (exp_pos _).le) (by positivity)
      _ = |J₁ - J₂| / (ε * kMin) * exp (x / ε) := by ring
  dsimp only at hgron
  rw [hK_eq, hdiv_K] at hgron
  linarith

/-- Nonstrict comparison in `(J,
  ρ₀)` for `Papers.arxiv_2211_16652.IsRiccatiIVPSol`: larger flux `J₁ ≤ J₂` and smaller
initial value `ρ₀₂ ≤ ρ₀₁` give `ρ₂ x ≤ ρ₁ x` across `[0, 1]`. -/
theorem riccatiIVPSol_le_of_flux_le_of_init_ge {k : ℝ → ℝ} {ε J₁ J₂ ρ₀₁ ρ₀₂ : ℝ} {ρ₁ ρ₂ : ℝ → ℝ}
    (h₁ : IsRiccatiIVPSol k ε J₁ ρ₀₁ ρ₁) (h₂ : IsRiccatiIVPSol k ε J₂ ρ₀₂ ρ₂)
    (hk_pos : ∀ x ∈ Ioo 0 1, 0 < k x) (hε : 0 < ε) (hJ : J₁ ≤ J₂) (hρ₀ : ρ₀₂ ≤ ρ₀₁) :
    ∀ x ∈ Icc 0 1, ρ₂ x ≤ ρ₁ x := by
  refine ode_comparison_le_of_le (K := ε⁻¹) (F := fun t y ↦ (clampedLogistic y - J₁ / k t) / ε)
    (inv_nonneg.mpr hε.le) h₂.continuousOn h₁.continuousOn
    (fun t ht ↦ h₂.hasDerivAt_Ioo hε ht) (fun t ht ↦ h₁.hasDerivAt_Ioo hε ht)
    (fun t _ y₁ y₂ hy ↦ ?_) (fun t ht ↦ ?_) (fun _ _ ↦ le_rfl)
    (by rw [h₂.init, h₁.init]; exact hρ₀)
  · have hlip : dist ((clampedLogistic y₁ - J₁ / k t) / ε)
        ((clampedLogistic y₂ - J₁ / k t) / ε) ≤ ε⁻¹ * dist y₁ y₂ :=
      (lipschitzWith_clampedField k hε J₁ t).dist_le_mul y₁ y₂
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy)] at hlip
    exact (le_abs_self _).trans hlip
  · have hkt : 0 < k t := hk_pos t ht
    exact div_le_div_of_nonneg_right (sub_le_sub_left
      (div_le_div_of_nonneg_right hJ hkt.le) _) hε.le

/-- Strict monotonicity of `Papers.arxiv_2211_16652.IsRiccatiIVPSol` under strictly larger flux
`J₁ < J₂` and
`ρ₀₂ ≤ ρ₀₁`: `ρ₂ x < ρ₁ x` for all `x ∈ (0, 1]`, hence on `(0, 1)` and at `x = 1`. -/
theorem riccatiIVPSol_lt_of_flux_lt_of_init_ge {k : ℝ → ℝ} {ε J₁ J₂ ρ₀₁ ρ₀₂ : ℝ} {ρ₁ ρ₂ : ℝ → ℝ}
    (h₁ : IsRiccatiIVPSol k ε J₁ ρ₀₁ ρ₁) (h₂ : IsRiccatiIVPSol k ε J₂ ρ₀₂ ρ₂)
    (hk_pos : ∀ x ∈ Ioo 0 1, 0 < k x) (hε : 0 < ε) (hJ : J₁ < J₂) (hρ₀ : ρ₀₂ ≤ ρ₀₁) :
    (∀ x ∈ Ioc 0 1, ρ₂ x < ρ₁ x) ∧ (∀ x ∈ Ioo 0 1, ρ₂ x < ρ₁ x) ∧ ρ₂ 1 < ρ₁ 1 := by
  have hlt : ∀ x ∈ Ioc 0 1, ρ₂ x < ρ₁ x := by
    refine ode_comparison_lt_of_le_of_strict (K := ε⁻¹)
      (F := fun t y ↦ (clampedLogistic y - J₁ / k t) / ε)
      (inv_nonneg.mpr hε.le) h₂.continuousOn h₁.continuousOn
      (fun t ht ↦ h₂.hasDerivAt_Ioo hε ht) (fun t ht ↦ h₁.hasDerivAt_Ioo hε ht)
      (fun t _ y₁ y₂ ↦ by
        have hlip : dist ((clampedLogistic y₁ - J₁ / k t) / ε)
            ((clampedLogistic y₂ - J₁ / k t) / ε) ≤ ε⁻¹ * dist y₁ y₂ :=
          (lipschitzWith_clampedField k hε J₁ t).dist_le_mul y₁ y₂
        simpa only [Real.dist_eq] using hlip)
      (fun t ht ↦ ?_) (fun _ _ ↦ le_rfl) (by rw [h₂.init, h₁.init]; exact hρ₀)
    have hkt : 0 < k t := hk_pos t ht
    exact div_lt_div_of_pos_right (sub_lt_sub_left (div_lt_div_of_pos_right hJ hkt) _) hε
  exact ⟨hlt, fun x hx ↦ hlt x (Ioo_subset_Ioc_self hx), hlt 1 ⟨zero_lt_one, le_rfl⟩⟩

/-- Strict monotonicity of `Papers.arxiv_2211_16652.IsRiccatiIVPSol` under `J₁ ≤
  J₂` and strictly smaller initial value
`ρ₀₂ < ρ₀₁`: `ρ₂ x < ρ₁ x` for all `x ∈ [0, 1]`, hence on `(0, 1)` and at `x = 1`. -/
theorem riccatiIVPSol_lt_of_flux_le_of_init_gt {k : ℝ → ℝ} {ε J₁ J₂ ρ₀₁ ρ₀₂ : ℝ} {ρ₁ ρ₂ : ℝ → ℝ}
    (h₁ : IsRiccatiIVPSol k ε J₁ ρ₀₁ ρ₁) (h₂ : IsRiccatiIVPSol k ε J₂ ρ₀₂ ρ₂)
    (hk_pos : ∀ x ∈ Ioo 0 1, 0 < k x) (hε : 0 < ε) (hJ : J₁ ≤ J₂) (hρ₀ : ρ₀₂ < ρ₀₁) :
    (∀ x ∈ Icc 0 1, ρ₂ x < ρ₁ x) ∧ (∀ x ∈ Ioo 0 1, ρ₂ x < ρ₁ x) ∧ ρ₂ 1 < ρ₁ 1 := by
  have hlt : ∀ x ∈ Icc 0 1, ρ₂ x < ρ₁ x := by
    refine ode_comparison_lt_of_lt (K := ε⁻¹)
      (F := fun t y ↦ (clampedLogistic y - J₁ / k t) / ε)
      (inv_nonneg.mpr hε.le) h₂.continuousOn h₁.continuousOn
      (fun t ht ↦ h₂.hasDerivAt_Ioo hε ht) (fun t ht ↦ h₁.hasDerivAt_Ioo hε ht)
      (fun t _ y₁ y₂ ↦ by
        have hlip : dist ((clampedLogistic y₁ - J₁ / k t) / ε)
            ((clampedLogistic y₂ - J₁ / k t) / ε) ≤ ε⁻¹ * dist y₁ y₂ :=
          (lipschitzWith_clampedField k hε J₁ t).dist_le_mul y₁ y₂
        simpa only [Real.dist_eq] using hlip)
      (fun t ht ↦ ?_) (fun _ _ ↦ le_rfl) (by rw [h₂.init, h₁.init]; exact hρ₀)
    have hkt : 0 < k t := hk_pos t ht
    exact div_le_div_of_nonneg_right (sub_le_sub_left
      (div_le_div_of_nonneg_right hJ hkt.le) _) hε.le
  exact ⟨hlt, fun x hx ↦ hlt x (Ioo_subset_Icc_self hx), hlt 1 ⟨zero_le_one, le_rfl⟩⟩

/-! ### 2. Crossing Helpers and Forward/Backward Riccati Comparison Principles -/

/-- General forward crossing principle on `[a, b]`: if `d` is continuous on `[a, b]` with
`d a ≤ 0`, and at every `x₁ ∈ [a, b)` where `d x₁ = 0` the function `d` has a strictly negative
within-`[a, b]` derivative, then `d x ≤ 0` for all `x ∈ [a, b]`. -/
theorem nonpos_of_right_crossing {a b : ℝ} {d d' : ℝ → ℝ}
    (hd_cont : ContinuousOn d (Icc a b)) (hda : d a ≤ 0)
    (hd_deriv : ∀ x ∈ Ico a b, d x = 0 → HasDerivWithinAt d (d' x) (Icc a b) x ∧ d' x < 0) :
    ∀ x ∈ Icc a b, d x ≤ 0 := by
  intro x hx
  by_contra hpos
  push Not at hpos
  let S : Set ℝ := {t ∈ Icc a x | d t ≤ 0}
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, hx.1⟩, hda⟩
  have hS_bdd : BddAbove S := ⟨x, fun _ ht ↦ ht.1.2⟩
  have hS_closed : IsClosed S := by
    have hd_sub : ContinuousOn d (Icc a x) := hd_cont.mono (Icc_subset_Icc_right hx.2)
    simpa only [S, Set.inter_def, Set.mem_preimage, Set.mem_Iic] using
      hd_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set x₁ := sSup S
  have hx₁_mem : x₁ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hx₁_lt_x : x₁ < x := lt_of_le_of_ne hx₁_mem.1.2 fun hEq ↦ by linarith [hx₁_mem.2, hEq ▸ hpos]
  have hx₁_Ico : x₁ ∈ Ico a b := ⟨hx₁_mem.1.1, hx₁_lt_x.trans_le hx.2⟩
  have hgt_above : ∀ t ∈ Ioc x₁ x, 0 < d t := fun t ht ↦ by
    by_contra hle
    push Not at hle
    have htS : t ∈ S := ⟨⟨hx₁_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩
    linarith [le_csSup hS_bdd htS, ht.1]
  have hd_x₁_ge : 0 ≤ d x₁ := by
    have htend : Tendsto d (𝓝[>] x₁) (𝓝 (d x₁)) :=
      (hd_cont x₁ ⟨hx₁_Ico.1, hx₁_Ico.2.le⟩).mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem ⟨hx₁_Ico.1, hx₁_Ico.2⟩))
    exact ge_of_tendsto htend (Filter.eventually_of_mem (Ioc_mem_nhdsGT hx₁_lt_x)
      fun t ht ↦ (hgt_above t ht).le)
  have hd_x₁ : d x₁ = 0 := le_antisymm hx₁_mem.2 hd_x₁_ge
  obtain ⟨hderiv, hneg⟩ := hd_deriv x₁ hx₁_Ico hd_x₁
  have hderiv_gt : HasDerivWithinAt d (d' x₁) (Ioi x₁) x₁ :=
    hderiv.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem ⟨hx₁_Ico.1, hx₁_Ico.2⟩)
  have hslope_tendsto : Tendsto (slope d x₁) (𝓝[>] x₁) (𝓝 (d' x₁)) := by
    simpa only [sdiff_singleton_eq_self self_notMem_Ioi] using
      hasDerivWithinAt_iff_tendsto_slope.mp hderiv_gt
  have hslope_nonneg : 0 ≤ d' x₁ := by
    refine ge_of_tendsto hslope_tendsto ?_
    filter_upwards [Ioc_mem_nhdsGT hx₁_lt_x] with t ht
    rw [slope_def_field, hd_x₁, sub_zero]
    exact div_nonneg (hgt_above t ht).le (sub_pos.mpr ht.1).le
  linarith

/-- General backward crossing principle on `[a, b]`: if `d` is continuous on `[a, b]` with
`d b ≤ 0`, and at every `x₁ ∈ (a, b]` where `d x₁ = 0` the function `d` has a strictly positive
within-`[a, b]` derivative, then `d x ≤ 0` for all `x ∈ [a, b]`. -/
theorem nonpos_of_left_crossing {a b : ℝ} {d d' : ℝ → ℝ}
    (hd_cont : ContinuousOn d (Icc a b)) (hdb : d b ≤ 0)
    (hd_deriv : ∀ x ∈ Ioc a b, d x = 0 → HasDerivWithinAt d (d' x) (Icc a b) x ∧ 0 < d' x) :
    ∀ x ∈ Icc a b, d x ≤ 0 := by
  have hmap : MapsTo (fun s ↦ a + b - s) (Icc a b) (Icc a b) :=
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hrev := nonpos_of_right_crossing (a := a) (b := b)
    (d := fun s ↦ d (a + b - s)) (d' := fun s ↦ -d' (a + b - s))
    (hd_cont.comp (by fun_prop) hmap) (by simpa using hdb) fun s hs hs0 ↦ by
      have hx : a + b - s ∈ Ioc a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      obtain ⟨hd_at, hpos⟩ := hd_deriv (a + b - s) hx hs0
      have hlin : HasDerivWithinAt (fun r ↦ a + b - r) (-1) (Icc a b) s :=
        (((hasDerivAt_const s (a + b)).sub (hasDerivAt_id s)).congr_deriv
          (by ring)).hasDerivWithinAt
      exact ⟨(hd_at.comp s hlin hmap).congr_deriv (by ring), by linarith⟩
  intro x hx
  simpa using hrev (a + b - x) (hmap hx)

/-- **Forward strict supersolution comparison on `[a, b] ⊆ [0, 1]`**: if `ρ` solves the Riccati
equation on `[a, b]`, `u` is `C¹` on `[a, b]` with `ρ a ≤ u a`, and
`u x * (1 - u x) - J / k x < ε * derivWithin u (Set.Icc a b) x` on `[a, b]`, then `ρ ≤ u` on
`[a, b]`. -/
theorem riccati_le_of_strict_supersolution {k : ℝ → ℝ} {a b ε J : ℝ} {ρ u : ℝ → ℝ}
    (hsub : Icc a b ⊆ Icc 0 1) (hε : 0 < ε)
    (hρ_cd : ContDiffOn ℝ 1 ρ (Icc 0 1))
    (hρ_ode : ∀ x ∈ Icc a b, ε * derivWithin ρ (Icc 0 1) x = ρ x * (1 - ρ x) - J / k x)
    (hu_cd : ContDiffOn ℝ 1 u (Icc a b)) (hinit : ρ a ≤ u a)
    (hu_super : ∀ x ∈ Icc a b, u x * (1 - u x) - J / k x < ε * derivWithin u (Icc a b) x) :
    ∀ x ∈ Icc a b, ρ x ≤ u x := by
  intro x hx
  suffices h : ρ x - u x ≤ 0 by linarith
  refine nonpos_of_right_crossing
    (d := fun t ↦ ρ t - u t)
    (d' := fun t ↦ derivWithin ρ (Icc 0 1) t - derivWithin u (Icc a b) t)
    ((hρ_cd.continuousOn.mono hsub).sub hu_cd.continuousOn) (by linarith) (fun t ht ht0 ↦ ?_) x hx
  have ht_ab : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
  have hρt : HasDerivWithinAt ρ (derivWithin ρ (Icc 0 1) t) (Icc a b) t :=
    ((hρ_cd.differentiableOn one_ne_zero t (hsub ht_ab)).hasDerivWithinAt).mono hsub
  have hut : HasDerivWithinAt u (derivWithin u (Icc a b) t) (Icc a b) t :=
    (hu_cd.differentiableOn one_ne_zero t ht_ab).hasDerivWithinAt
  have heq : ρ t = u t := sub_eq_zero.mp ht0
  have hlt : ε * derivWithin ρ (Icc 0 1) t < ε * derivWithin u (Icc a b) t := by
    rw [hρ_ode t ht_ab, heq]
    exact hu_super t ht_ab
  exact ⟨hρt.sub hut, sub_neg.mpr (lt_of_mul_lt_mul_left hlt hε.le)⟩

/-- **Forward strict subsolution comparison on `[a, b] ⊆ [0, 1]`**: if `ρ` solves the Riccati
equation on `[a, b]`, `u` is `C¹` on `[a, b]` with `u a ≤ ρ a`, and
`ε * derivWithin u (Set.Icc a b) x < u x * (1 - u x) - J / k x` on `[a, b]`, then `u ≤ ρ` on
`[a, b]`. -/
theorem riccati_ge_of_strict_subsolution {k : ℝ → ℝ} {a b ε J : ℝ} {ρ u : ℝ → ℝ}
    (hsub : Icc a b ⊆ Icc 0 1) (hε : 0 < ε)
    (hρ_cd : ContDiffOn ℝ 1 ρ (Icc 0 1))
    (hρ_ode : ∀ x ∈ Icc a b, ε * derivWithin ρ (Icc 0 1) x = ρ x * (1 - ρ x) - J / k x)
    (hu_cd : ContDiffOn ℝ 1 u (Icc a b)) (hinit : u a ≤ ρ a)
    (hu_sub : ∀ x ∈ Icc a b, ε * derivWithin u (Icc a b) x < u x * (1 - u x) - J / k x) :
    ∀ x ∈ Icc a b, u x ≤ ρ x := by
  intro x hx
  suffices h : u x - ρ x ≤ 0 by linarith
  refine nonpos_of_right_crossing
    (d := fun t ↦ u t - ρ t)
    (d' := fun t ↦ derivWithin u (Icc a b) t - derivWithin ρ (Icc 0 1) t)
    (hu_cd.continuousOn.sub (hρ_cd.continuousOn.mono hsub)) (by linarith) (fun t ht ht0 ↦ ?_) x hx
  have ht_ab : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
  have hut : HasDerivWithinAt u (derivWithin u (Icc a b) t) (Icc a b) t :=
    (hu_cd.differentiableOn one_ne_zero t ht_ab).hasDerivWithinAt
  have hρt : HasDerivWithinAt ρ (derivWithin ρ (Icc 0 1) t) (Icc a b) t :=
    ((hρ_cd.differentiableOn one_ne_zero t (hsub ht_ab)).hasDerivWithinAt).mono hsub
  have heq : u t = ρ t := sub_eq_zero.mp ht0
  have hlt : ε * derivWithin u (Icc a b) t < ε * derivWithin ρ (Icc 0 1) t := by
    rw [hρ_ode t ht_ab, ← heq]
    exact hu_sub t ht_ab
  exact ⟨hut.sub hρt, sub_neg.mpr (lt_of_mul_lt_mul_left hlt hε.le)⟩

/-- **Forward invariance of `[1 / 2, ∞)` under subcritical flux `4 * J ≤ k x`**: if `1 / 2 ≤ ρ a`
and `4 * J ≤ k x` with `0 < k x` across `[a, b] ⊆ [0, 1]`, then `1 / 2 ≤ ρ x` on `[a, b]`. -/
theorem riccati_half_le_of_flux_le {k : ℝ → ℝ} {a b ε J : ℝ} {ρ : ℝ → ℝ}
    (hsub : Icc a b ⊆ Icc 0 1) (hε : 0 < ε)
    (hρ_cd : ContDiffOn ℝ 1 ρ (Icc 0 1))
    (hρ_ode : ∀ x ∈ Icc a b, ε * derivWithin ρ (Icc 0 1) x = ρ x * (1 - ρ x) - J / k x)
    (hk_pos : ∀ x ∈ Icc a b, 0 < k x) (hflux : ∀ x ∈ Icc a b, 4 * J ≤ k x)
    (hinit : 1 / 2 ≤ ρ a) :
    ∀ x ∈ Icc a b, 1 / 2 ≤ ρ x := by
  intro x hx
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with hab | hab
  · have hxa : x = a := by linarith [hx.1, hx.2]
    exact hxa ▸ hinit
  by_contra hlt
  push Not at hlt
  set E := exp ((b - a) / ε)
  have hE_pos : 0 < E := exp_pos _
  set δ := min (1 / (2 * E)) ((1 / 2 - ρ x) / (2 * E))
  have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  let u : ℝ → ℝ := fun t ↦ 1 / 2 - δ * exp ((t - a) / ε)
  have hu_deriv : ∀ t, HasDerivAt u (-(δ * exp ((t - a) / ε)) / ε) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (s - a) / ε) (1 / ε) t := by
      simpa using ((hasDerivAt_id t).sub_const a).div_const ε
    exact ((hasDerivAt_const t (1 / 2 : ℝ)).sub (hlin.exp.const_mul δ)).congr_deriv (by ring)
  have hu_cd : ContDiffOn ℝ 1 u (Icc a b) := by
    refine (contDiff_const.sub (contDiff_const.mul (Real.contDiff_exp.comp ?_))).contDiffOn
    exact (contDiff_id.sub contDiff_const).div_const ε
  have hu_le := riccati_ge_of_strict_subsolution hsub hε hρ_cd hρ_ode hu_cd
    (by simp only [u, sub_self, zero_div, exp_zero, mul_one]; linarith)
    (fun t ht ↦ ?_) x hx
  · have hexp_x : exp ((x - a) / ε) ≤ E :=
      exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [hx.2]) hε.le)
    have hδE : δ * exp ((x - a) / ε) ≤ (1 / 2 - ρ x) / 2 := by
      calc δ * exp ((x - a) / ε)
        _ ≤ δ * E := mul_le_mul_of_nonneg_left hexp_x hδ_pos.le
        _ ≤ (1 / 2 - ρ x) / (2 * E) * E :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hE_pos.le
        _ = (1 / 2 - ρ x) / 2 := by field_simp
    dsimp [u] at hu_le
    linarith
  · have hd_eq : derivWithin u (Icc a b) t = -(δ * exp ((t - a) / ε)) / ε :=
      (hu_deriv t).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt ht)
    rw [hd_eq, mul_div_cancel₀ _ hε.ne']
    have hkt : 0 < k t := hk_pos t ht
    have hJk : J / k t ≤ 1 / 4 := by
      rw [div_le_iff₀ hkt]
      linarith [hflux t ht]
    set q := δ * exp ((t - a) / ε)
    have hq_pos : 0 < q := mul_pos hδ_pos (exp_pos _)
    have hexp_t : exp ((t - a) / ε) ≤ E :=
      exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [ht.2]) hε.le)
    have hq_lt_one : q < 1 := by
      calc q ≤ δ * E := mul_le_mul_of_nonneg_left hexp_t hδ_pos.le
        _ ≤ 1 / (2 * E) * E := mul_le_mul_of_nonneg_right (min_le_left _ _) hE_pos.le
        _ = 1 / 2 := by field_simp
        _ < 1 := by norm_num
    have hquad : u t * (1 - u t) = 1 / 4 - q ^ 2 := by
      dsimp [u, q]
      ring
    rw [hquad]
    nlinarith

/-- **Backward strict supersolution comparison on `[a, b] ⊆ [0, 1]`**: if `ρ` solves the Riccati
equation on `[a, b]`, `u` is `C¹` on `[a, b]` with `u b ≤ ρ b`, and
`u x * (1 - u x) - J / k x < ε * derivWithin u (Set.Icc a b) x` on `[a, b]`, then `u ≤ ρ` on
`[a, b]`. -/
theorem riccati_ge_of_backward_supersolution {k : ℝ → ℝ} {a b ε J : ℝ} {ρ u : ℝ → ℝ}
    (hsub : Icc a b ⊆ Icc 0 1) (hε : 0 < ε)
    (hρ_cd : ContDiffOn ℝ 1 ρ (Icc 0 1))
    (hρ_ode : ∀ x ∈ Icc a b, ε * derivWithin ρ (Icc 0 1) x = ρ x * (1 - ρ x) - J / k x)
    (hu_cd : ContDiffOn ℝ 1 u (Icc a b)) (hinit : u b ≤ ρ b)
    (hu_super : ∀ x ∈ Icc a b, u x * (1 - u x) - J / k x < ε * derivWithin u (Icc a b) x) :
    ∀ x ∈ Icc a b, u x ≤ ρ x := by
  intro x hx
  suffices h : u x - ρ x ≤ 0 by linarith
  refine nonpos_of_left_crossing
    (d := fun t ↦ u t - ρ t)
    (d' := fun t ↦ derivWithin u (Icc a b) t - derivWithin ρ (Icc 0 1) t)
    (hu_cd.continuousOn.sub (hρ_cd.continuousOn.mono hsub)) (by linarith) (fun t ht ht0 ↦ ?_) x hx
  have ht_ab : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
  have hut : HasDerivWithinAt u (derivWithin u (Icc a b) t) (Icc a b) t :=
    (hu_cd.differentiableOn one_ne_zero t ht_ab).hasDerivWithinAt
  have hρt : HasDerivWithinAt ρ (derivWithin ρ (Icc 0 1) t) (Icc a b) t :=
    ((hρ_cd.differentiableOn one_ne_zero t (hsub ht_ab)).hasDerivWithinAt).mono hsub
  have heq : u t = ρ t := sub_eq_zero.mp ht0
  have hlt : ε * derivWithin ρ (Icc 0 1) t < ε * derivWithin u (Icc a b) t := by
    rw [hρ_ode t ht_ab, ← heq]
    exact hu_super t ht_ab
  exact ⟨hut.sub hρt, sub_pos.mpr (lt_of_mul_lt_mul_left hlt hε.le)⟩

/-- **Backward strict subsolution comparison on `[a, b] ⊆ [0, 1]`**: if `ρ` solves the Riccati
equation on `[a, b]`, `u` is `C¹` on `[a, b]` with `ρ b ≤ u b`, and
`ε * derivWithin u (Set.Icc a b) x < u x * (1 - u x) - J / k x` on `[a, b]`, then `ρ ≤ u` on
`[a, b]`. -/
theorem riccati_le_of_backward_subsolution {k : ℝ → ℝ} {a b ε J : ℝ} {ρ u : ℝ → ℝ}
    (hsub : Icc a b ⊆ Icc 0 1) (hε : 0 < ε)
    (hρ_cd : ContDiffOn ℝ 1 ρ (Icc 0 1))
    (hρ_ode : ∀ x ∈ Icc a b, ε * derivWithin ρ (Icc 0 1) x = ρ x * (1 - ρ x) - J / k x)
    (hu_cd : ContDiffOn ℝ 1 u (Icc a b)) (hinit : ρ b ≤ u b)
    (hu_sub : ∀ x ∈ Icc a b, ε * derivWithin u (Icc a b) x < u x * (1 - u x) - J / k x) :
    ∀ x ∈ Icc a b, ρ x ≤ u x := by
  intro x hx
  suffices h : ρ x - u x ≤ 0 by linarith
  refine nonpos_of_left_crossing
    (d := fun t ↦ ρ t - u t)
    (d' := fun t ↦ derivWithin ρ (Icc 0 1) t - derivWithin u (Icc a b) t)
    ((hρ_cd.continuousOn.mono hsub).sub hu_cd.continuousOn) (by linarith) (fun t ht ht0 ↦ ?_) x hx
  have ht_ab : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
  have hρt : HasDerivWithinAt ρ (derivWithin ρ (Icc 0 1) t) (Icc a b) t :=
    ((hρ_cd.differentiableOn one_ne_zero t (hsub ht_ab)).hasDerivWithinAt).mono hsub
  have hut : HasDerivWithinAt u (derivWithin u (Icc a b) t) (Icc a b) t :=
    (hu_cd.differentiableOn one_ne_zero t ht_ab).hasDerivWithinAt
  have heq : ρ t = u t := sub_eq_zero.mp ht0
  have hlt : ε * derivWithin u (Icc a b) t < ε * derivWithin ρ (Icc 0 1) t := by
    rw [hρ_ode t ht_ab, heq]
    exact hu_sub t ht_ab
  exact ⟨hρt.sub hut, sub_pos.mpr (lt_of_mul_lt_mul_left hlt hε.le)⟩

/-! ### 3. Unconditional Riccati BVP Well-Posedness, Bounds, and Reflection Duality -/

/-- Predicate stating that `(J, ρ)` is a `C¹([0, 1])` solution of the stationary scalar Riccati
boundary value problem `ε * derivWithin ρ (Set.Icc 0 1) x = ρ x * (1 - ρ x) - J / k x` on `[0, 1]`
with inflow condition `J / k 0 = α * (1 - ρ 0)` and outflow condition `J / k 1 = β * ρ 1`. -/
def IsRiccatiBVPSol (k : ℝ → ℝ) (α β ε J : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 ρ (Icc 0 1) ∧
    (∀ x ∈ Icc 0 1, ε * derivWithin ρ (Icc 0 1) x = ρ x * (1 - ρ x) - J / k x) ∧
    J / k 0 = α * (1 - ρ 0) ∧
    J / k 1 = β * ρ 1

theorem isRiccatiBVPSol_def (k : ℝ → ℝ) (α β ε J : ℝ) (ρ : ℝ → ℝ) :
    IsRiccatiBVPSol k α β ε J ρ =
      (ContDiffOn ℝ 1 ρ (Icc 0 1) ∧
        (∀ x ∈ Icc 0 1, ε * derivWithin ρ (Icc 0 1) x = ρ x * (1 - ρ x) - J / k x) ∧
        J / k 0 = α * (1 - ρ 0) ∧ J / k 1 = β * ρ 1) := rfl

@[simp, grind =]
theorem isRiccatiBVPSol_iff {k : ℝ → ℝ} {α β ε J : ℝ} {ρ : ℝ → ℝ} :
    IsRiccatiBVPSol k α β ε J ρ ↔
      ContDiffOn ℝ 1 ρ (Icc 0 1) ∧
        (∀ x ∈ Icc 0 1, ε * derivWithin ρ (Icc 0 1) x = ρ x * (1 - ρ x) - J / k x) ∧
        J / k 0 = α * (1 - ρ 0) ∧ J / k 1 = β * ρ 1 := Iff.rfl

theorem IsRiccatiBVPSol.contDiffOn {k : ℝ → ℝ} {α β ε J : ℝ} {ρ : ℝ → ℝ}
    (h : IsRiccatiBVPSol k α β ε J ρ) : ContDiffOn ℝ 1 ρ (Icc 0 1) := h.1

theorem IsRiccatiBVPSol.continuousOn {k : ℝ → ℝ} {α β ε J : ℝ} {ρ : ℝ → ℝ}
    (h : IsRiccatiBVPSol k α β ε J ρ) : ContinuousOn ρ (Icc 0 1) := h.1.continuousOn

theorem IsRiccatiBVPSol.ode_eq {k : ℝ → ℝ} {α β ε J : ℝ} {ρ : ℝ → ℝ}
    (h : IsRiccatiBVPSol k α β ε J ρ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ε * derivWithin ρ (Icc 0 1) x = ρ x * (1 - ρ x) - J / k x := h.2.1 x hx

theorem IsRiccatiBVPSol.left_bc {k : ℝ → ℝ} {α β ε J : ℝ} {ρ : ℝ → ℝ}
    (h : IsRiccatiBVPSol k α β ε J ρ) : J / k 0 = α * (1 - ρ 0) := h.2.2.1

theorem IsRiccatiBVPSol.right_bc {k : ℝ → ℝ} {α β ε J : ℝ} {ρ : ℝ → ℝ}
    (h : IsRiccatiBVPSol k α β ε J ρ) : J / k 1 = β * ρ 1 := h.2.2.2

private lemma isRiccatiBVPSol_reflect_imp {k : ℝ → ℝ} {α β ε J : ℝ} {ρ : ℝ → ℝ}
    (h : IsRiccatiBVPSol k α β ε J ρ) :
    IsRiccatiBVPSol (fun x ↦ k (1 - x)) β α ε J (fun x ↦ 1 - ρ (1 - x)) := by
  have hmap : MapsTo (fun x : ℝ ↦ 1 - x) (Icc 0 1) (Icc 0 1) :=
    fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hcd : ContDiffOn ℝ 1 (fun x ↦ 1 - ρ (1 - x)) (Icc 0 1) :=
    contDiffOn_const.sub (h.contDiffOn.comp (contDiff_const.sub contDiff_id).contDiffOn hmap)
  refine ⟨hcd, fun x hx ↦ ?_, ?_, ?_⟩
  · have hρ' : HasDerivWithinAt ρ (derivWithin ρ (Icc 0 1) (1 - x)) (Icc 0 1) (1 - x) :=
      (h.contDiffOn.differentiableOn one_ne_zero (1 - x) (hmap hx)).hasDerivWithinAt
    have hσ' : HasDerivWithinAt (fun y : ℝ ↦ 1 - y) (-1) (Icc 0 1) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)).hasDerivWithinAt
    have hcomp' : HasDerivWithinAt (fun y ↦ 1 - ρ (1 - y))
        (derivWithin ρ (Icc 0 1) (1 - x)) (Icc 0 1) x :=
      ((hasDerivWithinAt_const x (Icc 0 1) (1 : ℝ)).sub (hρ'.comp x hσ' hmap)).congr_deriv (by ring)
    rw [hcomp'.derivWithin (uniqueDiffOn_Icc_zero_one.uniqueDiffWithinAt hx), h.ode_eq (hmap hx)]
    ring
  · simpa only [sub_zero, sub_sub_cancel] using h.right_bc
  · simpa only [sub_self] using h.left_bc

/-- **Spatial reflection duality** `(x, ρ) ↦ (1 - x, 1 - ρ)` exchanging `(k, α, β)` with
`(fun x ↦ k (1 - x), β, α)` while preserving the flux `J`. -/
theorem isRiccatiBVPSol_reflect {k : ℝ → ℝ} {α β ε J : ℝ} {ρ : ℝ → ℝ} :
    IsRiccatiBVPSol (fun x ↦ k (1 - x)) β α ε J (fun x ↦ 1 - ρ (1 - x)) ↔
      IsRiccatiBVPSol k α β ε J ρ := by
  constructor
  · intro h
    have h2 : IsRiccatiBVPSol (fun x ↦ k (1 - (1 - x))) α β ε J
        (fun x ↦ 1 - (1 - ρ (1 - (1 - x)))) :=
      isRiccatiBVPSol_reflect_imp h
    simpa only [sub_sub_cancel] using h2
  · exact isRiccatiBVPSol_reflect_imp

/-- Every solution `(J, ρ)` of `Papers.arxiv_2211_16652.IsRiccatiBVPSol` with `0 < k x`, `0 <
  α`, `0 < β`, `0 < ε`
has strictly positive conserved flux `0 < J`. -/
theorem IsRiccatiBVPSol.flux_pos {k : ℝ → ℝ} {α β ε J : ℝ} {ρ : ℝ → ℝ}
    (h : IsRiccatiBVPSol k α β ε J ρ) (hk_pos : ∀ x ∈ Icc 0 1, 0 < k x)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) : 0 < J := by
  have hk0 : 0 < k 0 := hk_pos 0 ⟨le_rfl, zero_le_one⟩
  have hk1 : 0 < k 1 := hk_pos 1 ⟨zero_le_one, le_rfl⟩
  by_contra hJ_le
  push Not at hJ_le
  rcases lt_or_eq_of_le hJ_le with hJ_neg | rfl
  · have hρ0_gt : 1 < ρ 0 := by
      have h1 : α * (1 - ρ 0) < 0 := h.left_bc ▸ div_neg_of_neg_of_pos hJ_neg hk0
      nlinarith
    have hρ1_lt : ρ 1 < 0 := by
      have h1 : β * ρ 1 < 0 := h.right_bc ▸ div_neg_of_neg_of_pos hJ_neg hk1
      nlinarith
    have hge1 := riccati_ge_of_strict_subsolution (u := fun _ ↦ (1 : ℝ)) Subset.rfl hε
      h.contDiffOn (fun x hx ↦ h.ode_eq hx) contDiffOn_const hρ0_gt.le (fun x hx ↦ by
        rw [(hasDerivWithinAt_const x (Icc 0 1) (1 : ℝ)).derivWithin
          (uniqueDiffOn_Icc_zero_one.uniqueDiffWithinAt hx), mul_zero, sub_self, mul_zero,
          zero_sub, lt_neg, neg_zero]
        exact div_neg_of_neg_of_pos hJ_neg (hk_pos x hx)) 1 ⟨zero_le_one, le_rfl⟩
    linarith
  · have hρ0_eq : ρ 0 = 1 := by
      have h1 : α * (1 - ρ 0) = 0 := by simpa only [zero_div] using h.left_bc.symm
      rcases mul_eq_zero.mp h1 with hα0 | h2 <;> linarith
    have hρ1_eq : ρ 1 = 0 := by
      have h1 : β * ρ 1 = 0 := by simpa only [zero_div] using h.right_bc.symm
      rcases mul_eq_zero.mp h1 with hβ0 | h2
      · linarith
      · exact h2
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuousOn
    set R : ℝ := max M 1
    let K : ℝ≥0 := ⟨(1 + 2 * R) / ε, by positivity⟩
    have hlip : LipschitzOnWith K (fun y : ℝ ↦ y * (1 - y) / ε) (closedBall 0 R) := by
      refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
      change dist (y₁ * (1 - y₁) / ε) (y₂ * (1 - y₂) / ε) ≤ (1 + 2 * R) / ε * dist y₁ y₂
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hy₁ hy₂
      rw [Real.dist_eq, Real.dist_eq]
      have hfac : y₁ * (1 - y₁) / ε - y₂ * (1 - y₂) / ε =
          (1 - y₁ - y₂) * (y₁ - y₂) / ε := by ring
      have hb : |1 - y₁ - y₂| ≤ 1 + 2 * R :=
        abs_le.mpr ⟨by linarith [abs_le.mp hy₁, abs_le.mp hy₂],
          by linarith [abs_le.mp hy₁, abs_le.mp hy₂]⟩
      rw [hfac, abs_div, abs_mul, abs_of_pos hε, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (abs_nonneg _)) hε.le
    have hρ_deriv : ∀ x ∈ Ico (0 : ℝ) 1,
        HasDerivWithinAt ρ (ρ x * (1 - ρ x) / ε) (Ici x) x := fun x hx ↦ by
      have hmem : Icc 0 1 ∈ 𝓝[≥] x :=
        mem_nhdsGE_iff_exists_Ico_subset.mpr ⟨1, hx.2, fun _ ht ↦ ⟨hx.1.trans ht.1, ht.2.le⟩⟩
      have hd := (h.contDiffOn.differentiableOn one_ne_zero x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt
      have heq : derivWithin ρ (Icc 0 1) x = ρ x * (1 - ρ x) / ε := by
        rw [eq_div_iff hε.ne', mul_comm]
        simpa only [zero_div, sub_zero] using h.ode_eq ⟨hx.1, hx.2.le⟩
      exact (heq ▸ hd).mono_of_mem_nhdsWithin hmem
    have heqOn := ODE_solution_unique_of_mem_Icc_right
      (v := fun _ y ↦ y * (1 - y) / ε) (s := fun _ ↦ closedBall 0 R)
      (fun _ _ ↦ hlip) h.continuousOn hρ_deriv
      (fun x hx ↦ mem_closedBall_zero_iff.mpr
        ((hM x ⟨hx.1, hx.2.le⟩).trans (le_max_left M 1)))
      continuousOn_const
      (fun x _ ↦ by simpa using hasDerivWithinAt_const x (Ici x) (1 : ℝ))
      (fun _ _ ↦ mem_closedBall_zero_iff.mpr (by simp [R]))
      hρ0_eq
    have hρ1_one : ρ 1 = 1 := heqOn ⟨zero_le_one, le_rfl⟩
    linarith [hρ1_eq, hρ1_one]

/-- Every solution `(J, ρ)` of `Papers.arxiv_2211_16652.IsRiccatiBVPSol` with `0 < k x`, `0 <
  α`, `0 < β`, `0 < ε`
takes values strictly inside `(0, 1)` across the entire closed interval `[0, 1]`. -/
theorem IsRiccatiBVPSol.mem_Ioo {k : ℝ → ℝ} {α β ε J : ℝ} {ρ : ℝ → ℝ}
    (h : IsRiccatiBVPSol k α β ε J ρ) (hk_pos : ∀ x ∈ Icc 0 1, 0 < k x)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) :
    ∀ x ∈ Icc 0 1, ρ x ∈ Ioo 0 1 := by
  have hJ : 0 < J := h.flux_pos hk_pos hα hβ hε
  have hk0 : 0 < k 0 := hk_pos 0 ⟨le_rfl, zero_le_one⟩
  have hk1 : 0 < k 1 := hk_pos 1 ⟨zero_le_one, le_rfl⟩
  have hρ0_lt : ρ 0 < 1 := by
    have h1 : 0 < α * (1 - ρ 0) := h.left_bc ▸ div_pos hJ hk0
    nlinarith
  have hρ1_pos : 0 < ρ 1 := by
    have h1 : 0 < β * ρ 1 := h.right_bc ▸ div_pos hJ hk1
    nlinarith
  have hlt1 : ∀ x ∈ Icc 0 1, ρ x < 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨x_bad, hx_bad, h1_le⟩ := hnot
    have hle1 := riccati_le_of_strict_supersolution (u := fun _ ↦ (1 : ℝ)) Subset.rfl hε
      h.contDiffOn (fun x hx ↦ h.ode_eq hx) contDiffOn_const hρ0_lt.le (fun x hx ↦ by
        rw [(hasDerivWithinAt_const x (Icc 0 1) (1 : ℝ)).derivWithin
          (uniqueDiffOn_Icc_zero_one.uniqueDiffWithinAt hx), mul_zero, sub_self, mul_zero,
          zero_sub, neg_lt_zero]
        exact div_pos hJ (hk_pos x hx)) x_bad hx_bad
    have hρ_xbad : ρ x_bad = 1 := le_antisymm hle1 h1_le
    have hxbad_pos : 0 < x_bad := lt_of_le_of_ne hx_bad.1 fun h0 ↦ by linarith [h0 ▸ hρ_xbad]
    have hd_nonneg : 0 ≤ derivWithin ρ (Icc 0 1) x_bad := by
      have hd := (h.contDiffOn.differentiableOn one_ne_zero x_bad hx_bad).hasDerivWithinAt
      have hd_lt : HasDerivWithinAt ρ (derivWithin ρ (Icc 0 1) x_bad) (Iio x_bad) x_bad :=
        hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT_of_mem ⟨hxbad_pos, hx_bad.2⟩)
      have hslope_t : Tendsto (slope ρ x_bad) (𝓝[<] x_bad) (𝓝 (derivWithin ρ (Icc 0 1) x_bad)) := by
        simpa only [sdiff_singleton_eq_self self_notMem_Iio] using
          hasDerivWithinAt_iff_tendsto_slope.mp hd_lt
      refine ge_of_tendsto hslope_t ?_
      filter_upwards [Ico_mem_nhdsLT hxbad_pos] with t ht
      rw [slope_def_field, hρ_xbad]
      have ht_le1 : ρ t ≤ 1 := riccati_le_of_strict_supersolution (u := fun _ ↦ (1 : ℝ))
        Subset.rfl hε h.contDiffOn (fun x hx ↦ h.ode_eq hx) contDiffOn_const hρ0_lt.le
        (fun x hx ↦ by
          rw [(hasDerivWithinAt_const x (Icc 0 1) (1 : ℝ)).derivWithin
            (uniqueDiffOn_Icc_zero_one.uniqueDiffWithinAt hx), mul_zero, sub_self, mul_zero,
            zero_sub, neg_lt_zero]
          exact div_pos hJ (hk_pos x hx)) t ⟨ht.1, ht.2.le.trans hx_bad.2⟩
      exact div_nonneg_of_nonpos (by linarith) (by linarith [ht.2])
    have hode_bad := h.ode_eq hx_bad
    rw [hρ_xbad, sub_self, mul_zero, zero_sub] at hode_bad
    linarith [mul_nonneg hε.le hd_nonneg, div_pos hJ (hk_pos x_bad hx_bad)]
  have hgt0 : ∀ x ∈ Icc 0 1, 0 < ρ x := by
    intro x hx
    have hle0 := riccati_ge_of_backward_supersolution (u := fun _ ↦ (0 : ℝ)) Subset.rfl hε
      h.contDiffOn (fun t ht ↦ h.ode_eq ht) contDiffOn_const hρ1_pos.le (fun t ht ↦ by
        rw [(hasDerivWithinAt_const t (Icc 0 1) (0 : ℝ)).derivWithin
          (uniqueDiffOn_Icc_zero_one.uniqueDiffWithinAt ht), mul_zero, zero_mul, zero_sub,
          neg_lt_zero]
        exact div_pos hJ (hk_pos t ht)) x hx
    rcases lt_or_eq_of_le hle0 with hpos | hzero
    · exact hpos
    · exfalso
      have hx_lt1 : x < 1 := lt_of_le_of_ne hx.2 fun h1 ↦ by linarith [h1 ▸ hzero]
      have hd_nonneg : 0 ≤ derivWithin ρ (Icc 0 1) x := by
        have hd := (h.contDiffOn.differentiableOn one_ne_zero x hx).hasDerivWithinAt
        have hd_gt : HasDerivWithinAt ρ (derivWithin ρ (Icc 0 1) x) (Ioi x) x :=
          hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem ⟨hx.1, hx_lt1⟩)
        have hslope_t : Tendsto (slope ρ x) (𝓝[>] x) (𝓝 (derivWithin ρ (Icc 0 1) x)) := by
          simpa only [sdiff_singleton_eq_self self_notMem_Ioi] using
            hasDerivWithinAt_iff_tendsto_slope.mp hd_gt
        refine ge_of_tendsto hslope_t ?_
        filter_upwards [Ioc_mem_nhdsGT hx_lt1] with t ht
        rw [slope_def_field, ← hzero, sub_zero]
        have ht_ge0 := riccati_ge_of_backward_supersolution (u := fun _ ↦ (0 : ℝ)) Subset.rfl hε
          h.contDiffOn (fun s hs ↦ h.ode_eq hs) contDiffOn_const hρ1_pos.le (fun s hs ↦ by
            rw [(hasDerivWithinAt_const s (Icc 0 1) (0 : ℝ)).derivWithin
              (uniqueDiffOn_Icc_zero_one.uniqueDiffWithinAt hs), mul_zero, zero_mul, zero_sub,
              neg_lt_zero]
            exact div_pos hJ (hk_pos s hs)) t ⟨hx.1.trans ht.1.le, ht.2⟩
        exact div_nonneg ht_ge0 (sub_pos.mpr ht.1).le
      have hode_x := h.ode_eq hx
      rw [← hzero, zero_mul, zero_sub] at hode_x
      linarith [mul_nonneg hε.le hd_nonneg, div_pos hJ (hk_pos x hx)]
  exact fun x hx ↦ ⟨hgt0 x hx, hlt1 x hx⟩

/-- Every solution `(J, ρ)` of `Papers.arxiv_2211_16652.IsRiccatiBVPSol` satisfies `J <
  min (α * k 0) (β * k 1)`. -/
theorem IsRiccatiBVPSol.flux_lt_min {k : ℝ → ℝ} {α β ε J : ℝ} {ρ : ℝ → ℝ}
    (h : IsRiccatiBVPSol k α β ε J ρ) (hk_pos : ∀ x ∈ Icc 0 1, 0 < k x)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) :
    J < min (α * k 0) (β * k 1) := by
  have hmem := h.mem_Ioo hk_pos hα hβ hε
  have hk0 : 0 < k 0 := hk_pos 0 ⟨le_rfl, zero_le_one⟩
  have hk1 : 0 < k 1 := hk_pos 1 ⟨zero_le_one, le_rfl⟩
  have h0 := (hmem 0 ⟨le_rfl, zero_le_one⟩).1
  have h1 := (hmem 1 ⟨zero_le_one, le_rfl⟩).2
  refine lt_min ?_ ?_
  · rw [← div_lt_iff₀ hk0, h.left_bc]
    nlinarith
  · rw [← div_lt_iff₀ hk1, h.right_bc]
    nlinarith

/-- Because `ρ x ∈ (0, 1)` on `[0, 1]`,
  any solution of `Papers.arxiv_2211_16652.IsRiccatiBVPSol` also solves the
clamped initial value problem `Papers.arxiv_2211_16652.IsRiccatiIVPSol k ε J (1 - J / (α * k 0))
ρ`. -/
theorem IsRiccatiBVPSol.isRiccatiIVPSol {k : ℝ → ℝ} {α β ε J : ℝ} {ρ : ℝ → ℝ}
    (h : IsRiccatiBVPSol k α β ε J ρ) (hk_pos : ∀ x ∈ Icc 0 1, 0 < k x)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) :
    IsRiccatiIVPSol k ε J (1 - J / (α * k 0)) ρ := by
  have hmem := h.mem_Ioo hk_pos hα hβ hε
  have hk0 : 0 < k 0 := hk_pos 0 ⟨le_rfl, zero_le_one⟩
  have hinit : ρ 0 = 1 - J / (α * k 0) := by
    have hbc := h.left_bc
    field_simp [hα.ne', hk0.ne'] at hbc ⊢
    linarith
  refine ⟨h.contDiffOn, hinit, fun x hx ↦ ?_⟩
  rw [clampedLogistic_eq_of_mem_Icc (Ioo_subset_Icc_self (hmem x hx))]
  exact h.ode_eq hx

/-- **Global existence and uniqueness of the stationary Riccati boundary value problem**: for any
continuous positive width profile `k` on `[0, 1]` and parameters `α, β, ε > 0`, there exists a
solution `(J, ρ)` to `Papers.arxiv_2211_16652.IsRiccatiBVPSol k α β ε J ρ`, and `(J,
  ρ)` is unique on `[0, 1]`. -/
theorem exists_unique_riccatiBVP {k : ℝ → ℝ} {α β ε : ℝ}
    (hk_cont : ContinuousOn k (Icc 0 1)) (hk_pos : ∀ x ∈ Icc 0 1, 0 < k x)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) :
    (∃ J ρ, IsRiccatiBVPSol k α β ε J ρ) ∧
      ∀ J₁ ρ₁ J₂ ρ₂, IsRiccatiBVPSol k α β ε J₁ ρ₁ → IsRiccatiBVPSol k α β ε J₂ ρ₂ →
        J₁ = J₂ ∧ EqOn ρ₁ ρ₂ (Icc 0 1) := by
  have hk0 : 0 < k 0 := hk_pos 0 ⟨le_rfl, zero_le_one⟩
  have hk1 : 0 < k 1 := hk_pos 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨xMin, hxMin, hkMin_isMin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hk_cont
  set kMin := k xMin
  have hkMin_pos : 0 < kMin := hk_pos xMin hxMin
  have hk_ge : ∀ x ∈ Icc 0 1, kMin ≤ k x := fun x hx ↦ hkMin_isMin hx
  let sol : ℝ → ℝ → ℝ := fun J ↦ riccatiIVPSol k ε J (1 - J / (α * k 0))
  have hsol : ∀ J, IsRiccatiIVPSol k ε J (1 - J / (α * k 0)) (sol J) :=
    fun J ↦ isRiccatiIVPSol_riccatiIVPSol hk_cont hk_pos hε J _
  let Φ : ℝ → ℝ := fun J ↦ sol J 1 - J / (β * k 1)
  have hΦ_cont : Continuous Φ := by
    have hsol1_cont : Continuous (fun J ↦ sol J 1) := by
      refine continuous_iff_continuousAt.mpr fun J₀ ↦ Metric.continuousAt_iff.mpr fun δ hδ ↦ ?_
      let C : ℝ := (1 / (α * k 0) + 1 / (ε * kMin)) * exp (1 / ε)
      have hC_pos : 0 < C := by positivity
      refine ⟨δ / (C + 1), by positivity, fun {J} hJ ↦ ?_⟩
      rw [Real.dist_eq] at hJ ⊢
      have hdep := abs_sub_le_of_isRiccatiIVPSol (hsol J) (hsol J₀) hε hkMin_pos hk_ge
        (x := 1) ⟨zero_le_one, le_rfl⟩
      have hinit_diff : |(1 - J / (α * k 0)) - (1 - J₀ / (α * k 0))| =
          |J - J₀| / (α * k 0) := by
        have hsub : (1 - J / (α * k 0)) - (1 - J₀ / (α * k 0)) = -(J - J₀) / (α * k 0) := by ring
        rw [hsub, abs_div, abs_neg, abs_of_pos (mul_pos hα hk0)]
      rw [hinit_diff] at hdep
      have hleC : (|J - J₀| / (α * k 0) + |J - J₀| / (ε * kMin)) * exp (1 / ε) =
          |J - J₀| * C := by
        dsimp [C]
        ring
      rw [hleC] at hdep
      have hC_lt : |J - J₀| * C < δ := by
        calc |J - J₀| * C
          _ ≤ δ / (C + 1) * C := mul_le_mul_of_nonneg_right hJ.le hC_pos.le
          _ < δ / (C + 1) * (C + 1) := by
              exact mul_lt_mul_of_pos_left (lt_add_one C) (by positivity)
          _ = δ := div_mul_cancel₀ δ (by positivity)
      exact hdep.trans_lt hC_lt
    exact hsol1_cont.sub (continuous_id.div_const (β * k 1))
  have hΦ0 : Φ 0 = 1 := by
    have hconst : IsRiccatiIVPSol k ε 0 1 (fun _ ↦ (1 : ℝ)) := by
      refine ⟨contDiffOn_const, rfl, fun x hx ↦ ?_⟩
      rw [(hasDerivWithinAt_const x (Icc 0 1) (1 : ℝ)).derivWithin
        (uniqueDiffOn_Icc_zero_one.uniqueDiffWithinAt hx), mul_zero,
        clampedLogistic_one, zero_div, sub_zero]
    have h0_init : (1 : ℝ) - 0 / (α * k 0) = 1 := by simp
    have heq := (h0_init ▸ hsol 0).eqOn hconst hε ⟨zero_le_one, le_rfl⟩
    simp only [Φ, zero_div, sub_zero]
    exact heq
  set Jmax := α * k 0
  have hJmax_pos : 0 < Jmax := mul_pos hα hk0
  have hΦ_max : Φ Jmax < 0 := by
    have hinit_max : sol Jmax 0 = 0 := by
      rw [(hsol Jmax).init]
      dsimp [Jmax]
      rw [div_self hJmax_pos.ne', sub_self]
    have hle0 : sol Jmax 1 ≤ 0 := by
      refine ode_comparison_le_of_le (K := ε⁻¹)
        (F := fun t y ↦ (clampedLogistic y - Jmax / k t) / ε)
        (inv_nonneg.mpr hε.le) (hsol Jmax).continuousOn continuousOn_const
        (fun t ht ↦ (hsol Jmax).hasDerivAt_Ioo hε ht)
        (fun t _ ↦ hasDerivAt_const t (0 : ℝ))
        (fun t _ y₁ y₂ hy ↦ by
          have hlip : dist ((clampedLogistic y₁ - Jmax / k t) / ε)
              ((clampedLogistic y₂ - Jmax / k t) / ε) ≤ ε⁻¹ * dist y₁ y₂ :=
            (lipschitzWith_clampedField k hε Jmax t).dist_le_mul y₁ y₂
          rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy)] at hlip
          exact (le_abs_self _).trans hlip)
        (fun _ _ ↦ le_rfl)
        (fun t ht ↦ by
          rw [clampedLogistic_zero, zero_sub]
          exact div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (div_pos hJmax_pos (hk_pos t (Ioo_subset_Icc_self ht))).le) hε.le)
        hinit_max.le 1 ⟨zero_le_one, le_rfl⟩
    have hpos_rhs : 0 < Jmax / (β * k 1) := div_pos hJmax_pos (mul_pos hβ hk1)
    dsimp [Φ]
    linarith
  have h0_mem : (0 : ℝ) ∈ Icc (Φ Jmax) (Φ 0) := ⟨hΦ_max.le, by linarith⟩
  obtain ⟨J, hJ_Icc, hΦJ⟩ :=
    intermediate_value_Icc' hJmax_pos.le hΦ_cont.continuousOn h0_mem
  have hJ_pos : 0 < J := lt_of_le_of_ne hJ_Icc.1 fun h0 ↦ by
    have hJ0 : J = 0 := h0.symm
    rw [hJ0, hΦ0] at hΦJ
    linarith
  have hsolJ_1 : sol J 1 = J / (β * k 1) := sub_eq_zero.mp hΦJ
  have hsolJ_le1 : ∀ x ∈ Icc 0 1, sol J x ≤ 1 := by
    refine ode_comparison_le_of_le (K := ε⁻¹)
      (F := fun t y ↦ (clampedLogistic y - J / k t) / ε)
      (inv_nonneg.mpr hε.le) (hsol J).continuousOn continuousOn_const
      (fun t ht ↦ (hsol J).hasDerivAt_Ioo hε ht)
      (fun t _ ↦ hasDerivAt_const t (1 : ℝ))
      (fun t _ y₁ y₂ hy ↦ by
        have hlip : dist ((clampedLogistic y₁ - J / k t) / ε)
            ((clampedLogistic y₂ - J / k t) / ε) ≤ ε⁻¹ * dist y₁ y₂ :=
          (lipschitzWith_clampedField k hε J t).dist_le_mul y₁ y₂
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy)] at hlip
        exact (le_abs_self _).trans hlip)
      (fun _ _ ↦ le_rfl)
      (fun t ht ↦ by
        rw [clampedLogistic_one, zero_sub]
        exact div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (div_pos hJ_pos (hk_pos t (Ioo_subset_Icc_self ht))).le) hε.le)
      (by rw [(hsol J).init]; linarith [div_pos hJ_pos (mul_pos hα hk0)])
  have hsolJ_ge0 : ∀ x ∈ Icc 0 1, 0 ≤ sol J x := fun x hx ↦ by
    by_contra hneg
    push Not at hneg
    have hle_end := ode_comparison_le_of_le (a := x) (b := 1) (K := ε⁻¹)
      (F := fun t y ↦ (clampedLogistic y - J / k t) / ε)
      (inv_nonneg.mpr hε.le)
      ((hsol J).continuousOn.mono (Icc_subset_Icc_left hx.1)) continuousOn_const
      (fun t ht ↦ (hsol J).hasDerivAt_Ioo hε ⟨hx.1.trans_lt ht.1, ht.2⟩)
      (fun t _ ↦ hasDerivAt_const t (0 : ℝ))
      (fun t _ y₁ y₂ hy ↦ by
        have hlip : dist ((clampedLogistic y₁ - J / k t) / ε)
            ((clampedLogistic y₂ - J / k t) / ε) ≤ ε⁻¹ * dist y₁ y₂ :=
          (lipschitzWith_clampedField k hε J t).dist_le_mul y₁ y₂
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy)] at hlip
        exact (le_abs_self _).trans hlip)
      (fun _ _ ↦ le_rfl)
      (fun t ht ↦ by
        rw [clampedLogistic_zero, zero_sub]
        exact div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (div_pos hJ_pos (hk_pos t ⟨hx.1.trans ht.1.le, ht.2.le⟩)).le) hε.le)
      hneg.le 1 ⟨hx.2, le_rfl⟩
    linarith [hsolJ_1, div_pos hJ_pos (mul_pos hβ hk1)]
  have hsolJ_bvp : IsRiccatiBVPSol k α β ε J (sol J) := by
    refine ⟨(hsol J).contDiffOn, fun x hx ↦ ?_, ?_, ?_⟩
    · rw [(hsol J).ode_eq hx, clampedLogistic_eq_of_mem_Icc ⟨hsolJ_ge0 x hx, hsolJ_le1 x hx⟩]
    · rw [(hsol J).init]
      field_simp [hα.ne', hk0.ne']
      ring
    · rw [hsolJ_1]
      field_simp [hβ.ne', hk1.ne']
  refine ⟨⟨J, sol J, hsolJ_bvp⟩, fun J₁ ρ₁ J₂ ρ₂ h₁ h₂ ↦ ?_⟩
  have hivp₁ := h₁.isRiccatiIVPSol hk_pos hα hβ hε
  have hivp₂ := h₂.isRiccatiIVPSol hk_pos hα hβ hε
  have hJ_eq : J₁ = J₂ := by
    rcases lt_trichotomy J₁ J₂ with hlt | heq | hgt
    · exfalso
      have hinit_gt : 1 - J₂ / (α * k 0) < 1 - J₁ / (α * k 0) :=
        sub_lt_sub_left (div_lt_div_of_pos_right hlt (mul_pos hα hk0)) 1
      have h1_lt := (riccatiIVPSol_lt_of_flux_lt_of_init_ge hivp₁ hivp₂
        (fun x hx ↦ hk_pos x (Ioo_subset_Icc_self hx)) hε hlt hinit_gt.le).2.2
      have hbc₁ : ρ₁ 1 = J₁ / (β * k 1) := by
        have h := h₁.right_bc; field_simp [hβ.ne', hk1.ne'] at h ⊢; linarith
      have hbc₂ : ρ₂ 1 = J₂ / (β * k 1) := by
        have h := h₂.right_bc; field_simp [hβ.ne', hk1.ne'] at h ⊢; linarith
      linarith [div_lt_div_of_pos_right hlt (mul_pos hβ hk1)]
    · exact heq
    · exfalso
      have hinit_gt : 1 - J₁ / (α * k 0) < 1 - J₂ / (α * k 0) :=
        sub_lt_sub_left (div_lt_div_of_pos_right hgt (mul_pos hα hk0)) 1
      have h1_lt := (riccatiIVPSol_lt_of_flux_lt_of_init_ge hivp₂ hivp₁
        (fun x hx ↦ hk_pos x (Ioo_subset_Icc_self hx)) hε hgt hinit_gt.le).2.2
      have hbc₁ : ρ₁ 1 = J₁ / (β * k 1) := by
        have h := h₁.right_bc; field_simp [hβ.ne', hk1.ne'] at h ⊢; linarith
      have hbc₂ : ρ₂ 1 = J₂ / (β * k 1) := by
        have h := h₂.right_bc; field_simp [hβ.ne', hk1.ne'] at h ⊢; linarith
      linarith [div_lt_div_of_pos_right hgt (mul_pos hβ hk1)]
  subst hJ_eq
  exact ⟨rfl, hivp₁.eqOn hivp₂ hε⟩

/-- Canonical conserved flux `J` of the stationary Riccati boundary value problem
`Papers.arxiv_2211_16652.IsRiccatiBVPSol k α β ε`, defaulting to `0` when no solution exists. -/
noncomputable def riccatiBVPFlux (k : ℝ → ℝ) (α β ε : ℝ) : ℝ :=
  @dite _ (∃ J ρ, IsRiccatiBVPSol k α β ε J ρ) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

theorem riccatiBVPFlux_def (k : ℝ → ℝ) (α β ε : ℝ) :
    riccatiBVPFlux k α β ε =
      @dite _ (∃ J ρ, IsRiccatiBVPSol k α β ε J ρ) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

/-- Canonical density profile `ρ : ℝ → ℝ` solving `Papers.arxiv_2211_16652.IsRiccatiBVPSol k α β
ε` paired with
`Papers.arxiv_2211_16652.riccatiBVPFlux k α β ε`,
  defaulting to `fun _ ↦ 0` when no solution exists. -/
noncomputable def riccatiBVPSol (k : ℝ → ℝ) (α β ε : ℝ) : ℝ → ℝ :=
  @dite _ (∃ J ρ, IsRiccatiBVPSol k α β ε J ρ) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (Classical.choose_spec h)) (fun _ _ ↦ 0)

theorem riccatiBVPSol_def (k : ℝ → ℝ) (α β ε : ℝ) :
    riccatiBVPSol k α β ε =
      @dite _ (∃ J ρ, IsRiccatiBVPSol k α β ε J ρ) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (Classical.choose_spec h)) (fun _ _ ↦ 0) := rfl

/-- `(Papers.arxiv_2211_16652.riccatiBVPFlux k α β ε,
  Papers.arxiv_2211_16652.riccatiBVPSol k α β ε)` solves
  `Papers.arxiv_2211_16652.IsRiccatiBVPSol`. -/
theorem isRiccatiBVPSol_riccatiBVPSol {k : ℝ → ℝ} {α β ε : ℝ}
    (hk_cont : ContinuousOn k (Icc 0 1)) (hk_pos : ∀ x ∈ Icc 0 1, 0 < k x)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) :
    IsRiccatiBVPSol k α β ε (riccatiBVPFlux k α β ε) (riccatiBVPSol k α β ε) := by
  have hex := (exists_unique_riccatiBVP hk_cont hk_pos hα hβ hε).1
  rw [riccatiBVPFlux_def, riccatiBVPSol_def, dite_eq_left hex, dite_eq_left hex]
  exact Classical.choose_spec (Classical.choose_spec hex)

/-- Uniqueness characterization of `(Papers.arxiv_2211_16652.riccatiBVPFlux,
  Papers.arxiv_2211_16652.riccatiBVPSol)` on `[0, 1]`. -/
theorem eq_riccatiBVPFlux_and_eqOn_riccatiBVPSol {k : ℝ → ℝ} {α β ε J : ℝ} {ρ : ℝ → ℝ}
    (hk_cont : ContinuousOn k (Icc 0 1)) (hk_pos : ∀ x ∈ Icc 0 1, 0 < k x)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (hsol : IsRiccatiBVPSol k α β ε J ρ) :
    J = riccatiBVPFlux k α β ε ∧ EqOn ρ (riccatiBVPSol k α β ε) (Icc 0 1) :=
  (exists_unique_riccatiBVP hk_cont hk_pos hα hβ hε).2 J ρ _ _ hsol
    (isRiccatiBVPSol_riccatiBVPSol hk_cont hk_pos hα hβ hε)

/-- Positivity of `Papers.arxiv_2211_16652.riccatiBVPFlux`. -/
theorem riccatiBVPFlux_pos {k : ℝ → ℝ} {α β ε : ℝ}
    (hk_cont : ContinuousOn k (Icc 0 1)) (hk_pos : ∀ x ∈ Icc 0 1, 0 < k x)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) :
    0 < riccatiBVPFlux k α β ε :=
  (isRiccatiBVPSol_riccatiBVPSol hk_cont hk_pos hα hβ hε).flux_pos hk_pos hα hβ hε

/-- Upper bound `Papers.arxiv_2211_16652.riccatiBVPFlux k α β ε < min (α * k 0) (β * k 1)`. -/
theorem riccatiBVPFlux_lt_min {k : ℝ → ℝ} {α β ε : ℝ}
    (hk_cont : ContinuousOn k (Icc 0 1)) (hk_pos : ∀ x ∈ Icc 0 1, 0 < k x)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) :
    riccatiBVPFlux k α β ε < min (α * k 0) (β * k 1) :=
  (isRiccatiBVPSol_riccatiBVPSol hk_cont hk_pos hα hβ hε).flux_lt_min hk_pos hα hβ hε

/-- Strict `(0, 1)` density bounds for `Papers.arxiv_2211_16652.riccatiBVPSol` on `[0, 1]`. -/
theorem riccatiBVPSol_mem_Ioo {k : ℝ → ℝ} {α β ε : ℝ}
    (hk_cont : ContinuousOn k (Icc 0 1)) (hk_pos : ∀ x ∈ Icc 0 1, 0 < k x)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) {x : ℝ} (hx : x ∈ Icc 0 1) :
    riccatiBVPSol k α β ε x ∈ Ioo 0 1 :=
  (isRiccatiBVPSol_riccatiBVPSol hk_cont hk_pos hα hβ hε).mem_Ioo hk_pos hα hβ hε x hx

/-- Spatial reflection invariance of `Papers.arxiv_2211_16652.riccatiBVPFlux` and
`Papers.arxiv_2211_16652.riccatiBVPSol`. -/
theorem riccatiBVP_reflect_eq {k : ℝ → ℝ} {α β ε : ℝ}
    (hk_cont : ContinuousOn k (Icc 0 1)) (hk_pos : ∀ x ∈ Icc 0 1, 0 < k x)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) :
    riccatiBVPFlux (fun x ↦ k (1 - x)) β α ε = riccatiBVPFlux k α β ε ∧
      ∀ x ∈ Icc 0 1,
        riccatiBVPSol (fun x ↦ k (1 - x)) β α ε x = 1 - riccatiBVPSol k α β ε (1 - x) := by
  have hk_ref_cont : ContinuousOn (fun x ↦ k (1 - x)) (Icc 0 1) :=
    hk_cont.comp (continuousOn_const.sub continuousOn_id)
      fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hk_ref_pos : ∀ x ∈ Icc 0 1, 0 < k (1 - x) :=
    fun x hx ↦ hk_pos (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have href := isRiccatiBVPSol_reflect.mpr
    (isRiccatiBVPSol_riccatiBVPSol hk_cont hk_pos hα hβ hε)
  obtain ⟨hJ, hρ⟩ := eq_riccatiBVPFlux_and_eqOn_riccatiBVPSol
    hk_ref_cont hk_ref_pos hβ hα hε href
  exact ⟨hJ.symm, fun x hx ↦ (hρ hx).symm⟩


end Papers.arxiv_2211_16652
