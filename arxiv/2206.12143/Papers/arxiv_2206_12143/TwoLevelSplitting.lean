module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr N. Vabishchevich, "Subdomain solution
   decomposition method for nonstationary problems", arXiv:2206.12143 (v1),
   https://arxiv.org/abs/2206.12143, DOI: https://doi.org/10.1016/j.jcp.2022.111679. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12143.SubdomainDecomposition
public import PaperLib.NumericalAnalysis.TimeIntegration.SolutionSplitting.SplitSchemes

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Two-Level Subdomain Solution Splitting Schemes and Truncation Error Bounds

This module formalizes the two-level subdomain splitting schemes, unconditional stability
theorems, and inhomogeneous time-approximation error estimates of Section 4 of
`arXiv:2206.12143v1`, proved strictly under standard Lean axioms:

- **Two-level weighted vector scheme**: the coupled decomposed scheme `IsVectorTwoLevelScheme` on
  `PiLp 2 Hα`, Samarskii canonical reduction `vectorTwoLevel_canonical_iff` with regularizer
  $(\sigma - \tfrac{1}{2}) \bm A$, unconditional stability `thm_two_vectorTwoLevel_stability`
  at $\sigma \ge \tfrac{1}{2}$ together with synthesis recovery of the scalar grid scheme and
  scalar energy estimate, unique step and trajectory solvability, and repaired operator and
  componentwise step systems `vectorTwoLevel_step_eq_iff` and
  `vectorTwoLevel_step_iff_componentwise`.
- **Two-level diagonal explicit-implicit scheme and $O(\tau h^{-3/2})$ error analysis**: the
  block-diagonal explicit-implicit scheme `IsDiagTwoLevelScheme`, diagonal operator domination
  `grid_diagBlockOp_ge_inv_p_liftedBlockOp` ($\bm A_0 \ge \tfrac{1}{p} \bm A$), canonical
  reduction `diagTwoLevel_canonical_iff` with $\bm C = \sigma \bm A_0 - \tfrac{1}{2} \bm A \ge 0$
  for $\sigma \ge p / 2$, componentwise decoupling `diagTwoLevel_step_iff_componentwise`,
  unconditional stability `thm_three_diagTwoLevel_stability`, comparison against the fully
  implicit ($\sigma = 1$) vector scheme via `diagTwoLevel_error_scheme`, exact truncation
  decomposition `diagTwoLevel_residual_decomp`, and non-overlapping interface bound
  `diagTwoLevel_residual_nonOverlapping_bound` of order $O(\tau h^{-3/2})$.
- **Alternating-triangular (Peaceman–Rachford) scheme and $O(\tau^2 h^{-7/2})$ error analysis**:
  conjugate triangular splitting `grid_triangular_splitting` ($\bm A = \bm A_1 + \bm A_2$,
  $\bm A_1^* = \bm A_2$, $\bm A_1 \bm A_2 \ge 0$), factorized scheme `IsAltTriGridScheme`,
  Peaceman–Rachford two-half-step equivalence `altTriGrid_iff_peacemanRachford`, parameter-free
  unconditional stability `thm_four_altTri_stability`, comparison against the symmetric
  Crank–Nicolson ($\sigma = \tfrac{1}{2}$) vector scheme via `altTri_error_scheme`, block-sum
  residual estimate `altTri_residual_blockSum_le`, and iterated non-overlapping interface bound
  `altTri_residual_nonOverlapping_bound` of order $O(\tau^2 h^{-7/2})$.

## Source correspondence

Corresponds to Section 4 of `arXiv:2206.12143v1` (`ddm.tex`,
lines 503–769):
* `\label{4.1}`, `\label{4.5}`:
  `IsVectorTwoLevelScheme`, `vectorTwoLevel_canonical_iff`, `thm_two_vectorTwoLevel_stability`,
  `existsUnique_vectorTwoLevel_step`, `vectorTwoLevel_step_eq_iff`,
  `vectorTwoLevel_step_iff_componentwise`.
* `\label{4.6}`, `\label{4.10}`:
  `IsDiagTwoLevelScheme`, `grid_diagBlockOp_ge_inv_p_liftedBlockOp`, `diagTwoLevel_canonical_iff`,
  `grid_nonneg_twoLevelDiagRegularizer`, `diagTwoLevel_step_iff_componentwise`,
  `existsUnique_diagTwoLevel_step`, `thm_three_diagTwoLevel_stability`.
* `\label{4.11}`, `\label{4.12}` and lines 642–682: `diagTwoLevelErrorSource`,
  `diagTwoLevel_error_scheme`, `diagTwoLevel_residual_decomp`,
  `diagTwoLevel_residual_nonOverlapping_bound`.
* `\label{4.13}`, `\label{4.15}` and lines 708–767:
  `grid_triangular_splitting`, `IsAltTriGridScheme`, `altTriGrid_iff_peacemanRachford`,
  `existsUnique_altTriGrid_step`, `thm_four_altTri_stability`, `altTriErrorSource`,
  `altTri_error_scheme`, `altTri_residual_blockSum_le`, `altTri_iterated_proj_rpow_le`,
  `altTri_residual_nonOverlapping_bound`.

## Formalization Notes

Three minor typographical slips in the two-level part of Section 4 of `arXiv:2206.12143v1` are
repaired in their mathematically consistent forms (in addition to the general positivity,
projection-order $R_\alpha^* R_\alpha$, and interior smoothness remarks documented in
`SubdomainDecomposition.lean`):
1. In equation `(4.5)` (`ddm.tex` line 549), the right-hand side writes
   $\bm \psi^n = (\bm I - (1 - \sigma) \tau \bm A) \bm y^{n+1} + \tau \bm \varphi^{n+\sigma}$
   instead of $(\bm I - (1 - \sigma) \tau \bm A) \bm y^n + \tau \bm \varphi^{n+\sigma}$;
   `vectorTwoLevel_step_eq_iff` proves exact equivalence to `(4.1)` with `y n`.
2. In the componentwise expansion of `(4.5)` (`ddm.tex` line 554), the sum writes
   $\sum_{\beta=1}^p R_\alpha A R_\alpha^* y_\alpha^{n+1}$ instead of
   $\sum_{\beta=1}^p R_\alpha A R_\beta^* y_\beta^{n+1}$; `vectorTwoLevel_step_iff_componentwise`
   establishes the coupled $\beta$-indexed system.
3. In the second Peaceman–Rachford half-step equation (`ddm.tex` line 713), the upper-triangular
   term writes $\bm A_2 \bm w^{n+1/2}$ instead of $\bm A_2 \bm w^{n+1}$;
   `altTriGrid_iff_peacemanRachford` proves exact equivalence between `(4.14)` and the repaired
   two-half-step system `IsAltTriHalfStepSystem`.
-/

public section

namespace Papers.arxiv_2206_12143

open scoped InnerProductSpace Papers.arxiv_2206_12143
open PaperLib.NumericalAnalysis.SolutionSplitting

section Helpers

private lemma energyNormSq_liftedBlockOp {ι : Type*} [Fintype ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Hα : ι → Type*} [∀ α, NormedAddCommGroup (Hα α)] [∀ α, InnerProductSpace ℝ (Hα α)]
    [∀ α, CompleteSpace (Hα α)] (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (v : PiLp 2 Hα) :
    energyNormSq (liftedBlockOp R A) v = energyNormSq A (frameSynthesis R v) := by
  rw [energyNormSq_def, energyNormSq_def, inner_liftedBlockOp]

private lemma frameSynthesis_apply_adjoint {ι : Type*} [Fintype ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Hα : ι → Type*} [∀ α, NormedAddCommGroup (Hα α)] [∀ α, InnerProductSpace ℝ (Hα α)]
    [∀ α, CompleteSpace (Hα α)] {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R) (u : H) :
    frameSynthesis R ((frameSynthesis R).adjoint u) = u :=
  DFunLike.congr_fun (frameSynthesis_comp_adjoint hR) u

private lemma weightedTimeSource_map_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (σ : ℝ) (φ : ℕ → E) (n : ℕ) :
    L (weightedTimeSource σ φ n) = weightedTimeSource σ (fun m ↦ L (φ m)) n := by
  rw [weightedTimeSource_apply, weightedTimeSource_apply, map_add, map_smul, map_smul]

private lemma existsUnique_trajectory_of_step {X : Type*} {P : ℕ → X → X → Prop}
    {S : (ℕ → X) → Prop} (N : ℕ) (v₀ : X)
    (hS : ∀ w : ℕ → X, S w ↔ w 0 = v₀ ∧ ∀ n < N, P n (w n) (w (n + 1)))
    (hstep : ∀ (n : ℕ) (w_cur : X), ∃! w_next : X, P n w_cur w_next) :
    (∃ w : ℕ → X, S w) ∧
      ∀ w₁ w₂ : ℕ → X, S w₁ → S w₂ → ∀ n ≤ N, w₁ n = w₂ n := by
  classical
  let w : ℕ → X := fun n ↦ Nat.rec v₀ (fun k wk ↦ (hstep k wk).choose) n
  refine ⟨⟨w, (hS w).mpr ⟨rfl, fun k _ ↦ (hstep k (w k)).choose_spec.1⟩⟩,
    fun w₁ w₂ hw₁ hw₂ n hn ↦ ?_⟩
  rcases (hS w₁).mp hw₁ with ⟨hw₁0, hs₁⟩
  rcases (hS w₂).mp hw₂ with ⟨hw₂0, hs₂⟩
  induction n with
  | zero => rw [hw₁0, hw₂0]
  | succ m ih =>
    have hm_lt : m < N := Nat.lt_of_succ_le hn
    have hm_eq : w₁ m = w₂ m := ih (Nat.le_of_lt hm_lt)
    exact (hstep m (w₁ m)).unique (hs₁ m hm_lt) (hm_eq ▸ hs₂ m hm_lt)

end Helpers

/-! ### 1. Two-Level Weighted Vector Scheme and Synthesis Recovery -/

section VectorTwoLevel

variable {ι : Type*} [Fintype ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Hα : ι → Type*} [∀ α, NormedAddCommGroup (Hα α)] [∀ α, InnerProductSpace ℝ (Hα α)]
  [∀ α, CompleteSpace (Hα α)]

/-- Two-level weighted operator-difference scheme on the decomposed direct-sum Hilbert space
`PiLp 2 Hα` with lifted block operator `liftedBlockOp R A`, initial state `v₀_vec`, and weighted
forcing `weightedTimeSource σ φ_vec`. -/
def IsVectorTwoLevelScheme (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ τ : ℝ) (N : ℕ)
    (v₀_vec : PiLp 2 Hα) (φ_vec y : ℕ → PiLp 2 Hα) : Prop :=
  y 0 = v₀_vec ∧
    ∀ n < N, IsTwoLevelWeightedStep (liftedBlockOp R A) σ τ (y n) (y (n + 1))
      (weightedTimeSource σ φ_vec n)

theorem isVectorTwoLevelScheme_def (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ τ : ℝ) (N : ℕ)
    (v₀_vec : PiLp 2 Hα) (φ_vec y : ℕ → PiLp 2 Hα) :
    IsVectorTwoLevelScheme R A σ τ N v₀_vec φ_vec y =
      (y 0 = v₀_vec ∧
        ∀ n < N, IsTwoLevelWeightedStep (liftedBlockOp R A) σ τ (y n) (y (n + 1))
          (weightedTimeSource σ φ_vec n)) := by rfl

@[simp, grind =]
theorem isVectorTwoLevelScheme_iff (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ τ : ℝ) (N : ℕ)
    (v₀_vec : PiLp 2 Hα) (φ_vec y : ℕ → PiLp 2 Hα) :
    IsVectorTwoLevelScheme R A σ τ N v₀_vec φ_vec y ↔
      y 0 = v₀_vec ∧
        ∀ n < N, IsTwoLevelWeightedStep (liftedBlockOp R A) σ τ (y n) (y (n + 1))
          (weightedTimeSource σ φ_vec n) := by rfl

/-- Identification of `IsVectorTwoLevelScheme R A` with `IsGridTwoLevelScheme (liftedBlockOp R A)`
on the direct-sum Hilbert space `PiLp 2 Hα`. -/
theorem isVectorTwoLevelScheme_iff_gridTwoLevel (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H)
    (σ τ : ℝ) (N : ℕ) (v₀_vec : PiLp 2 Hα) (φ_vec y : ℕ → PiLp 2 Hα) :
    IsVectorTwoLevelScheme R A σ τ N v₀_vec φ_vec y ↔
      IsGridTwoLevelScheme (liftedBlockOp R A) σ τ N v₀_vec φ_vec y := by
  rw [isVectorTwoLevelScheme_iff, isGridTwoLevelScheme_iff]

/-- Equivalence between `IsVectorTwoLevelScheme` and the Samarskii canonical form on `PiLp 2 Hα`
with regularizer `(σ - 1 / 2) • liftedBlockOp R A` whenever `τ ≠ 0`. -/
theorem vectorTwoLevel_canonical_iff (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ : ℝ)
    {τ : ℝ} (hτ : τ ≠ 0) (N : ℕ) (v₀_vec : PiLp 2 Hα) (φ_vec y : ℕ → PiLp 2 Hα) :
    IsVectorTwoLevelScheme R A σ τ N v₀_vec φ_vec y ↔
      y 0 = v₀_vec ∧ ∀ n < N,
        IsTwoLevelCanonicalStep (liftedBlockOp R A) ((σ - 1 / 2) • liftedBlockOp R A) τ
          (y n) (y (n + 1)) (weightedTimeSource σ φ_vec n) := by
  rw [isVectorTwoLevelScheme_iff_gridTwoLevel, gridTwoLevel_canonical_iff _ σ hτ]

/-- Single-step energy stability estimate for the two-level weighted vector scheme when `0 ≤ A`,
`1 / 2 ≤ σ`, and `0 < τ`. -/
theorem vectorTwoLevel_step_energy_bound {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {σ τ : ℝ} (hσ : 1 / 2 ≤ σ) (hτ : 0 < τ) {y₀ y₁ φ_step : PiLp 2 Hα}
    (hstep : IsTwoLevelWeightedStep (liftedBlockOp R A) σ τ y₀ y₁ φ_step) :
    energyNormSq (liftedBlockOp R A) y₁ ≤
      energyNormSq (liftedBlockOp R A) y₀ + (1 / 2 : ℝ) * τ * ‖φ_step‖ ^ 2 := by
  have hL := nonneg_liftedBlockOp (R := R) hA
  have hLpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hL
  have hD : 0 ≤ (σ - 1 / 2) • liftedBlockOp R A :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (hLpos.smul_of_nonneg (sub_nonneg.mpr hσ))
  have hcan := (isTwoLevelCanonicalStep_of_weighted (liftedBlockOp R A) σ hτ.ne'
    y₀ y₁ φ_step).mp hstep
  have hle := twoLevelCanonical_step_bound hLpos.isSymmetric hD hτ hcan
  rwa [← energyNormSq_eq_inner_right hLpos.isSymmetric y₁,
    ← energyNormSq_eq_inner_right hLpos.isSymmetric y₀] at hle

/-- Cumulative operator-level energy stability for `IsVectorTwoLevelScheme` when `0 ≤ A`,
`1 / 2 ≤ σ`, and `0 < τ`. -/
theorem vectorTwoLevel_energy_bound {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {σ τ : ℝ} (hσ : 1 / 2 ≤ σ) (hτ : 0 < τ) {N : ℕ} {v₀_vec : PiLp 2 Hα}
    {φ_vec y : ℕ → PiLp 2 Hα} (hscheme : IsVectorTwoLevelScheme R A σ τ N v₀_vec φ_vec y)
    {n : ℕ} (hn : n < N) :
    energyNormSq (liftedBlockOp R A) (y (n + 1)) ≤
      energyNormSq (liftedBlockOp R A) v₀_vec +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.range (n + 1), τ * ‖weightedTimeSource σ φ_vec m‖ ^ 2 :=
  twoLevelScheme_energy_bound (nonneg_liftedBlockOp hA) hσ hτ
    ((isVectorTwoLevelScheme_iff_gridTwoLevel R A σ τ N v₀_vec φ_vec y).mp hscheme) hn

/-- Tight-frame synthesis projection of `IsVectorTwoLevelScheme`: when the initial vector and
forcing sequence are lifted via `(frameSynthesis R).adjoint`, the synthesized trajectory
`y_scal m := frameSynthesis R (y m)` solves `IsGridTwoLevelScheme A σ τ N v₀ φ y_scal`. -/
theorem isGridTwoLevelScheme_of_vectorTwoLevel {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R)
    {A : H →L[ℝ] H} {σ τ : ℝ} {N : ℕ} {v₀_vec : PiLp 2 Hα} {φ_vec y : ℕ → PiLp 2 Hα}
    {v₀ : H} {φ : ℕ → H} (hscheme : IsVectorTwoLevelScheme R A σ τ N v₀_vec φ_vec y)
    (hv₀ : v₀_vec = (frameSynthesis R).adjoint v₀)
    (hφ : ∀ m, φ_vec m = (frameSynthesis R).adjoint (φ m)) :
    IsGridTwoLevelScheme A σ τ N v₀ φ (fun m ↦ frameSynthesis R (y m)) := by
  rcases (isVectorTwoLevelScheme_iff R A σ τ N v₀_vec φ_vec y).mp hscheme with ⟨hy0, hstep⟩
  rw [isGridTwoLevelScheme_iff]
  refine ⟨by rw [hy0, hv₀, frameSynthesis_apply_adjoint hR], fun n hn ↦ ?_⟩
  have hsn := (isTwoLevelWeightedStep_iff _ _ _ _ _ _).mp (hstep n hn)
  rw [isTwoLevelWeightedStep_iff]
  have happ := congrArg (frameSynthesis R) hsn
  rw [map_add, map_smul, map_sub, liftedBlockOp_apply, frameSynthesis_apply_adjoint hR, map_add,
    map_smul, map_smul, weightedTimeSource_map_clm] at happ
  have hsrc :
      weightedTimeSource σ (fun m ↦ frameSynthesis R (φ_vec m)) n = weightedTimeSource σ φ n := by
    simp_rw [hφ, frameSynthesis_apply_adjoint hR]
  rwa [hsrc] at happ

/-- Recovery of the scalar energy stability estimate for `y_scal m := frameSynthesis R (y m)`
directly from the vector energy estimate under a tight operator frame. -/
theorem vectorTwoLevel_synthesized_energy_bound {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R)
    {A : H →L[ℝ] H} (hA : 0 ≤ A) {σ τ : ℝ} (hσ : 1 / 2 ≤ σ) (hτ : 0 < τ) {N : ℕ}
    {v₀_vec : PiLp 2 Hα} {φ_vec y : ℕ → PiLp 2 Hα} {v₀ : H} {φ : ℕ → H}
    (hscheme : IsVectorTwoLevelScheme R A σ τ N v₀_vec φ_vec y)
    (hv₀ : v₀_vec = (frameSynthesis R).adjoint v₀)
    (hφ : ∀ m, φ_vec m = (frameSynthesis R).adjoint (φ m)) {n : ℕ} (hn : n < N) :
    energyNormSq A (frameSynthesis R (y (n + 1))) ≤
      energyNormSq A v₀ +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.range (n + 1), τ * ‖weightedTimeSource σ φ m‖ ^ 2 := by
  have hvec := vectorTwoLevel_energy_bound hA hσ hτ hscheme hn
  rw [energyNormSq_liftedBlockOp, energyNormSq_liftedBlockOp, hv₀,
    frameSynthesis_apply_adjoint hR] at hvec
  have hsum :
      ∑ m ∈ Finset.range (n + 1), τ * ‖weightedTimeSource σ φ_vec m‖ ^ 2 =
        ∑ m ∈ Finset.range (n + 1), τ * ‖weightedTimeSource σ φ m‖ ^ 2 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm : weightedTimeSource σ φ_vec m =
        (frameSynthesis R).adjoint (weightedTimeSource σ φ m) := by
      rw [weightedTimeSource_map_clm ((frameSynthesis R).adjoint)]
      simp only [weightedTimeSource_apply, hφ]
    rw [hm, frameSynthesis_adjoint_norm hR]
  rwa [hsum] at hvec

/-- Repaired linear time-step equation `(1 + (σ * τ) • liftedBlockOp R A) (y (n + 1)) =
(1 - ((1 - σ) * τ) • liftedBlockOp R A) (y n) + τ • weightedTimeSource σ φ_vec n` for one step of
the two-level weighted vector scheme when `τ ≠ 0`. -/
theorem vectorTwoLevel_step_eq_iff (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ : ℝ)
    {τ : ℝ} (hτ : τ ≠ 0) (φ_vec y : ℕ → PiLp 2 Hα) (n : ℕ) :
    IsTwoLevelWeightedStep (liftedBlockOp R A) σ τ (y n) (y (n + 1))
        (weightedTimeSource σ φ_vec n) ↔
      (1 + (σ * τ) • liftedBlockOp R A) (y (n + 1)) =
        (1 - ((1 - σ) * τ) • liftedBlockOp R A) (y n) + τ • weightedTimeSource σ φ_vec n := by
  rw [isTwoLevelWeightedStep_iff_step_eq (liftedBlockOp R A) σ hτ φ_vec y n,
    twoLevelStepRhs_apply]

/-- Repaired componentwise coupled subdomain system for one step of the two-level weighted vector
scheme when `τ ≠ 0`, summing `R α (A ((R β).adjoint (y (n + 1) β)))` over all `β : ι`. -/
theorem vectorTwoLevel_step_iff_componentwise (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ : ℝ)
    {τ : ℝ} (hτ : τ ≠ 0) (φ_vec y : ℕ → PiLp 2 Hα) (n : ℕ) :
    IsTwoLevelWeightedStep (liftedBlockOp R A) σ τ (y n) (y (n + 1))
        (weightedTimeSource σ φ_vec n) ↔
      ∀ α : ι,
        y (n + 1) α + (σ * τ) • ∑ β : ι, R α (A ((R β).adjoint (y (n + 1) β))) =
          (twoLevelStepRhs (liftedBlockOp R A) σ τ φ_vec y n) α := by
  rw [isTwoLevelWeightedStep_iff_step_eq (liftedBlockOp R A) σ hτ φ_vec y n, PiLp.ext_iff]
  refine forall_congr' fun α ↦ ?_
  simp only [add_apply, one_apply_eq_self, smul_apply, PiLp.add_apply, PiLp.smul_apply,
    liftedBlockOp_component]

/-- Unconditional unique solvability of a single step of the two-level weighted vector scheme
when `0 ≤ A`, `0 ≤ σ`, and `0 < τ`. -/
theorem existsUnique_vectorTwoLevel_step (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 < τ) (y₀ φ_step : PiLp 2 Hα) :
    ∃! y₁ : PiLp 2 Hα, IsTwoLevelWeightedStep (liftedBlockOp R A) σ τ y₀ y₁ φ_step :=
  existsUnique_twoLevelWeighted_step (nonneg_liftedBlockOp hA) hσ hτ y₀ φ_step

/-- Unconditional existence and uniqueness on `{0, ..., N}` of the two-level weighted vector
scheme trajectory when `0 ≤ A`, `0 ≤ σ`, and `0 < τ`. -/
theorem existsUnique_vectorTwoLevelScheme (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 < τ) (N : ℕ) (v₀_vec : PiLp 2 Hα)
    (φ_vec : ℕ → PiLp 2 Hα) :
    (∃ y : ℕ → PiLp 2 Hα, IsVectorTwoLevelScheme R A σ τ N v₀_vec φ_vec y) ∧
      ∀ y₁ y₂ : ℕ → PiLp 2 Hα,
        IsVectorTwoLevelScheme R A σ τ N v₀_vec φ_vec y₁ →
        IsVectorTwoLevelScheme R A σ τ N v₀_vec φ_vec y₂ →
        ∀ n ≤ N, y₁ n = y₂ n := by
  simp_rw [isVectorTwoLevelScheme_iff_gridTwoLevel]
  exact existsUnique_gridTwoLevelScheme (nonneg_liftedBlockOp hA) hσ hτ N v₀_vec φ_vec

end VectorTwoLevel

section GridVectorTwoLevel

variable {N₁ N₂ p : ℕ} {h₁ h₂ : ℝ}

/-- Unconditional energy stability of the two-level weighted vector scheme with
`subdomainRestrict` and `gridEllipticOp` at `1 / 2 ≤ σ` and `0 < τ` under elliptic coefficient
lower bounds `0 < k₁ ≤ k(x)` and `0 < c₁ ≤ c(x)` on `rectDomain l₁ l₂` and a grid cover
`IsGridCover ω_sub`, together with exact synthesis recovery of the scalar grid scheme and scalar
energy bound when initialized from `(frameSynthesis R).adjoint`. -/
theorem thm_two_vectorTwoLevel_stability {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)}
    (hcov : IsGridCover ω_sub) {l₁ l₂ k₁ c₁ σ τ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (hk₁ : 0 < k₁) (hc₁ : 0 < c₁) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, k₁ ≤ k x) (hc : ∀ x ∈ rectDomain l₁ l₂, c₁ ≤ c x)
    (hσ : 1 / 2 ≤ σ) (hτ : 0 < τ) {N : ℕ}
    {v₀_vec : DecomposedGridH ω_sub h₁ h₂ hh₁ hh₂}
    {φ_vec y : ℕ → DecomposedGridH ω_sub h₁ h₂ hh₁ hh₂}
    (hscheme : IsVectorTwoLevelScheme (subdomainRestrict ω_sub hh₁ hh₂)
      (gridEllipticOp hh₁ hh₂ k c) σ τ N v₀_vec φ_vec y)
    {n : ℕ} (hn : n < N) :
    (energyNormSq
        (liftedBlockOp (subdomainRestrict ω_sub hh₁ hh₂) (gridEllipticOp hh₁ hh₂ k c))
        (y (n + 1)) ≤
      energyNormSq
        (liftedBlockOp (subdomainRestrict ω_sub hh₁ hh₂) (gridEllipticOp hh₁ hh₂ k c))
        v₀_vec +
        (1 / 2 : ℝ) *
          ∑ m ∈ Finset.range (n + 1), τ * ‖weightedTimeSource σ φ_vec m‖ ^ 2) ∧
    (∀ (v₀ : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) (φ : ℕ → GridH N₁ N₂ h₁ h₂ hh₁ hh₂),
      v₀_vec = (frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂)).adjoint v₀ →
      (∀ m, φ_vec m = (frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂)).adjoint (φ m)) →
      IsGridTwoLevelScheme (gridEllipticOp hh₁ hh₂ k c) σ τ N v₀ φ
        (fun m ↦ frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂) (y m)) ∧
      energyNormSq (gridEllipticOp hh₁ hh₂ k c)
          (frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂) (y (n + 1))) ≤
        energyNormSq (gridEllipticOp hh₁ hh₂ k c) v₀ +
          (1 / 2 : ℝ) * ∑ m ∈ Finset.range (n + 1), τ * ‖weightedTimeSource σ φ m‖ ^ 2) := by
  have hk0 : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ k x := fun x hx ↦ hk₁.le.trans (hk x hx)
  have hA : 0 ≤ gridEllipticOp (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c :=
    nonneg_gridEllipticOp hh₁ hh₂ hl₁ hl₂ hc₁.le hk0 hc
  have htf := isTightFrame_subdomainRestrict hcov hh₁ hh₂
  refine ⟨vectorTwoLevel_energy_bound hA hσ hτ hscheme hn, fun v₀ φ hv₀ hφ ↦
    ⟨isGridTwoLevelScheme_of_vectorTwoLevel htf hscheme hv₀ hφ,
      vectorTwoLevel_synthesized_energy_bound htf hA hσ hτ hscheme hv₀ hφ hn⟩⟩

end GridVectorTwoLevel

/-! ### 2. Two-Level Diagonal Explicit-Implicit Scheme and Error Analysis -/

section DiagTwoLevel

variable {ι : Type*} [Fintype ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Hα : ι → Type*} [∀ α, NormedAddCommGroup (Hα α)] [∀ α, InnerProductSpace ℝ (Hα α)]
  [∀ α, CompleteSpace (Hα α)]

/-- Two-level explicit-implicit block-diagonal solution splitting scheme on `PiLp 2 Hα` with
initial state `v₀_vec` and implicit-level forcing `φ_vec (n + 1)`. -/
def IsDiagTwoLevelScheme (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ τ : ℝ) (N : ℕ)
    (v₀_vec : PiLp 2 Hα) (φ_vec w : ℕ → PiLp 2 Hα) : Prop :=
  w 0 = v₀_vec ∧
    ∀ n < N, IsTwoLevelDiagSplitStep R A σ τ (w n) (w (n + 1)) (φ_vec (n + 1))

theorem isDiagTwoLevelScheme_def (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ τ : ℝ) (N : ℕ)
    (v₀_vec : PiLp 2 Hα) (φ_vec w : ℕ → PiLp 2 Hα) :
    IsDiagTwoLevelScheme R A σ τ N v₀_vec φ_vec w =
      (w 0 = v₀_vec ∧
        ∀ n < N, IsTwoLevelDiagSplitStep R A σ τ (w n) (w (n + 1)) (φ_vec (n + 1))) := by rfl

@[simp, grind =]
theorem isDiagTwoLevelScheme_iff (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ τ : ℝ) (N : ℕ)
    (v₀_vec : PiLp 2 Hα) (φ_vec w : ℕ → PiLp 2 Hα) :
    IsDiagTwoLevelScheme R A σ τ N v₀_vec φ_vec w ↔
      w 0 = v₀_vec ∧
        ∀ n < N, IsTwoLevelDiagSplitStep R A σ τ (w n) (w (n + 1)) (φ_vec (n + 1)) := by rfl

/-- Equivalence between `IsDiagTwoLevelScheme` and its Samarskii canonical form with regularizer
`σ • diagBlockOp R A - (1 / 2 : ℝ) • liftedBlockOp R A` whenever `τ ≠ 0`. -/
theorem diagTwoLevel_canonical_iff (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ : ℝ)
    {τ : ℝ} (hτ : τ ≠ 0) (N : ℕ) (v₀_vec : PiLp 2 Hα) (φ_vec w : ℕ → PiLp 2 Hα) :
    IsDiagTwoLevelScheme R A σ τ N v₀_vec φ_vec w ↔
      w 0 = v₀_vec ∧ ∀ n < N,
        IsTwoLevelCanonicalStep (liftedBlockOp R A)
          (σ • diagBlockOp R A - (1 / 2 : ℝ) • liftedBlockOp R A) τ
          (w n) (w (n + 1)) (φ_vec (n + 1)) := by
  rw [isDiagTwoLevelScheme_iff]
  refine and_congr_right' (forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_)
  exact isTwoLevelDiagSplitStep_iff_canonical R A σ hτ (w n) (w (n + 1)) (φ_vec (n + 1))

/-- Componentwise parallel decoupling of one step of the two-level diagonal splitting scheme into
independent subdomain equations on `Hα α` whenever `τ ≠ 0`. -/
theorem diagTwoLevel_step_iff_componentwise (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ : ℝ)
    {τ : ℝ} (hτ : τ ≠ 0) (φ_vec w : ℕ → PiLp 2 Hα) (n : ℕ) :
    IsTwoLevelDiagSplitStep R A σ τ (w n) (w (n + 1)) (φ_vec (n + 1)) ↔
      ∀ α : ι,
        (1 + (σ * τ) • (R α).comp (A.comp (R α).adjoint)) (w (n + 1) α) =
          w n α - τ • ((liftedBlockOp R A (w n)) α - σ • R α (A ((R α).adjoint (w n α)))) +
            τ • φ_vec (n + 1) α :=
  isTwoLevelDiagSplitStep_iff_forall_component R A σ hτ (w n) (w (n + 1)) (φ_vec (n + 1))

/-- Block-decoupled unique step solvability for the two-level diagonal splitting scheme when
`0 ≤ A`, `0 ≤ σ`, and `0 < τ`. -/
theorem existsUnique_diagTwoLevel_step (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 < τ) (w₀ φ_step : PiLp 2 Hα) :
    ∃! w₁ : PiLp 2 Hα, IsTwoLevelDiagSplitStep R A σ τ w₀ w₁ φ_step :=
  existsUnique_twoLevelDiagSplit_step R hA hσ hτ w₀ φ_step

/-- Unconditional existence and uniqueness on `{0, ..., N}` of the two-level diagonal splitting
trajectory when `0 ≤ A`, `0 ≤ σ`, and `0 < τ`. -/
theorem existsUnique_diagTwoLevelScheme (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 < τ) (N : ℕ) (v₀_vec : PiLp 2 Hα)
    (φ_vec : ℕ → PiLp 2 Hα) :
    (∃ w : ℕ → PiLp 2 Hα, IsDiagTwoLevelScheme R A σ τ N v₀_vec φ_vec w) ∧
      ∀ w₁ w₂ : ℕ → PiLp 2 Hα,
        IsDiagTwoLevelScheme R A σ τ N v₀_vec φ_vec w₁ →
        IsDiagTwoLevelScheme R A σ τ N v₀_vec φ_vec w₂ →
        ∀ n ≤ N, w₁ n = w₂ n :=
  existsUnique_trajectory_of_step N v₀_vec (isDiagTwoLevelScheme_iff R A σ τ N v₀_vec φ_vec)
    fun n w_cur ↦ existsUnique_diagTwoLevel_step R hA hσ hτ w_cur (φ_vec (n + 1))

/-- Cumulative operator-level energy bound for `IsDiagTwoLevelScheme` when `0 ≤ A`,
`(Fintype.card ι : ℝ) / 2 ≤ σ`, and `0 < τ`. -/
theorem diagTwoLevel_energy_bound {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {σ τ : ℝ} (hσ : (Fintype.card ι : ℝ) / 2 ≤ σ) (hτ : 0 < τ) {N : ℕ}
    {v₀_vec : PiLp 2 Hα} {φ_vec w : ℕ → PiLp 2 Hα}
    (hscheme : IsDiagTwoLevelScheme R A σ τ N v₀_vec φ_vec w) {n : ℕ} (hn : n < N) :
    energyNormSq (liftedBlockOp R A) (w (n + 1)) ≤
      energyNormSq (liftedBlockOp R A) v₀_vec +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.range (n + 1), τ * ‖φ_vec (m + 1)‖ ^ 2 := by
  rcases (isDiagTwoLevelScheme_iff R A σ τ N v₀_vec φ_vec w).mp hscheme with ⟨hw0, hstep⟩
  have hAsym := liftedBlockOp_isSymmetric (R := R)
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).isSymmetric
  have hle := twoLevelDiagSplit_energy_bound hA hσ hτ (φ := fun m ↦ φ_vec (m + 1)) n
    fun m hm ↦ hstep m (Nat.lt_of_le_of_lt hm hn)
  rwa [← energyNormSq_eq_inner_right hAsym (w (n + 1)),
    ← energyNormSq_eq_inner_right hAsym (w 0), hw0] at hle

/-- Synthesized scalar energy bound for `IsDiagTwoLevelScheme` under a tight operator frame when
`v₀_vec = (frameSynthesis R).adjoint v₀` and `φ_vec m = (frameSynthesis R).adjoint (φ m)`. -/
theorem diagTwoLevel_synthesized_energy_bound {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R)
    {A : H →L[ℝ] H} (hA : 0 ≤ A) {σ τ : ℝ} (hσ : (Fintype.card ι : ℝ) / 2 ≤ σ) (hτ : 0 < τ)
    {N : ℕ} {v₀_vec : PiLp 2 Hα} {φ_vec w : ℕ → PiLp 2 Hα} {v₀ : H} {φ : ℕ → H}
    (hscheme : IsDiagTwoLevelScheme R A σ τ N v₀_vec φ_vec w)
    (hv₀ : v₀_vec = (frameSynthesis R).adjoint v₀)
    (hφ : ∀ m, φ_vec m = (frameSynthesis R).adjoint (φ m)) {n : ℕ} (hn : n < N) :
    energyNormSq A (frameSynthesis R (w (n + 1))) ≤
      energyNormSq A v₀ +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.range (n + 1), τ * ‖φ (m + 1)‖ ^ 2 := by
  rcases (isDiagTwoLevelScheme_iff R A σ τ N v₀_vec φ_vec w).mp hscheme with ⟨hw0, hstep⟩
  have hAsym := (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).isSymmetric
  have hle := twoLevelDiagSplit_synthesized_energy_bound hR hA hσ hτ
    (φ := fun m ↦ φ_vec (m + 1)) (φ_H := fun m ↦ φ (m + 1)) n
    (fun m hm ↦ hstep m (Nat.lt_of_le_of_lt hm hn)) (hw0.trans hv₀) (fun m _ ↦ hφ (m + 1))
  rwa [← energyNormSq_eq_inner_right hAsym (frameSynthesis R (w (n + 1))),
    ← energyNormSq_eq_inner_right hAsym v₀] at hle

/-- Regularizer discrepancy forcing `ψ_diag n` driving the error `z n = w n - y n` between the
two-level diagonal splitting scheme and the fully implicit (`σ = 1`) vector scheme. -/
noncomputable def diagTwoLevelErrorSource (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ τ : ℝ)
    (y w : ℕ → PiLp 2 Hα) (n : ℕ) : PiLp 2 Hα :=
  τ • ((1 / 2 : ℝ) • liftedBlockOp R A) ((1 / τ) • (y (n + 1) - y n)) -
    τ • (σ • diagBlockOp R A - (1 / 2 : ℝ) • liftedBlockOp R A) ((1 / τ) • (w (n + 1) - w n))

theorem diagTwoLevelErrorSource_def (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ τ : ℝ)
    (y w : ℕ → PiLp 2 Hα) :
    diagTwoLevelErrorSource R A σ τ y w = fun n ↦
      τ • ((1 / 2 : ℝ) • liftedBlockOp R A) ((1 / τ) • (y (n + 1) - y n)) -
        τ • (σ • diagBlockOp R A - (1 / 2 : ℝ) • liftedBlockOp R A)
          ((1 / τ) • (w (n + 1) - w n)) := by rfl

@[simp, grind =]
theorem diagTwoLevelErrorSource_apply (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ τ : ℝ)
    (y w : ℕ → PiLp 2 Hα) (n : ℕ) :
    diagTwoLevelErrorSource R A σ τ y w n =
      τ • ((1 / 2 : ℝ) • liftedBlockOp R A) ((1 / τ) • (y (n + 1) - y n)) -
        τ • (σ • diagBlockOp R A - (1 / 2 : ℝ) • liftedBlockOp R A)
          ((1 / τ) • (w (n + 1) - w n)) := by rfl

/-- Exact error evolution and cumulative energy error bound comparing `w` solving
`IsDiagTwoLevelScheme R A σ τ N v₀_vec φ_vec w` against `y` solving the fully implicit (`σ = 1`)
vector scheme `IsVectorTwoLevelScheme R A 1 τ N v₀_vec φ_vec y`. -/
theorem diagTwoLevel_error_scheme {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H} (hA : A.IsSymmetric)
    {σ τ : ℝ} (hτ : 0 < τ) {N : ℕ} {v₀_vec : PiLp 2 Hα} {φ_vec y w : ℕ → PiLp 2 Hα}
    (hy : IsVectorTwoLevelScheme R A 1 τ N v₀_vec φ_vec y)
    (hw : IsDiagTwoLevelScheme R A σ τ N v₀_vec φ_vec w) :
    w 0 - y 0 = 0 ∧
      (∀ m < N,
        IsTwoLevelCanonicalStep (liftedBlockOp R A) 0 τ (w m - y m) (w (m + 1) - y (m + 1))
          (diagTwoLevelErrorSource R A σ τ y w m)) ∧
      ∀ n < N,
        energyNormSq (liftedBlockOp R A) (w (n + 1) - y (n + 1)) ≤
          (1 / 2 : ℝ) *
            ∑ m ∈ Finset.range (n + 1), τ * ‖diagTwoLevelErrorSource R A σ τ y w m‖ ^ 2 := by
  rcases (isVectorTwoLevelScheme_iff R A 1 τ N v₀_vec φ_vec y).mp hy with ⟨hy0, hys⟩
  rcases (isDiagTwoLevelScheme_iff R A σ τ N v₀_vec φ_vec w).mp hw with ⟨hw0, hws⟩
  have hy_can : ∀ m < N,
      IsTwoLevelCanonicalStep (liftedBlockOp R A) ((1 / 2 : ℝ) • liftedBlockOp R A) τ
        (y m) (y (m + 1)) (φ_vec (m + 1)) := by
    intro m hm
    have hs := hys m hm
    rw [weightedTimeSource_one_weight,
      isTwoLevelCanonicalStep_of_weighted (liftedBlockOp R A) 1 hτ.ne'] at hs
    have hhalf : ((1 : ℝ) - 1 / 2) = (1 / 2 : ℝ) := by norm_num
    rwa [hhalf] at hs
  have hw_can : ∀ m < N,
      IsTwoLevelCanonicalStep (liftedBlockOp R A)
        (σ • diagBlockOp R A - (1 / 2 : ℝ) • liftedBlockOp R A) τ
        (w m) (w (m + 1)) (φ_vec (m + 1)) :=
    fun m hm ↦ (isTwoLevelDiagSplitStep_iff_canonical R A σ hτ.ne' _ _ _).mp (hws m hm)
  refine ⟨by rw [hw0, hy0, sub_self],
    fun m hm ↦ twoLevelCanonical_diff_step (hy_can m hm) (hw_can m hm), fun n hn ↦ ?_⟩
  have hLsym := liftedBlockOp_isSymmetric (R := R) hA
  have hbd := twoLevelCanonical_diff_energy_bound hLsym hτ n (hw0.trans hy0.symm)
    (fun k hk ↦ hy_can k (Nat.lt_of_le_of_lt hk hn))
    (fun k hk ↦ hw_can k (Nat.lt_of_le_of_lt hk hn))
  rwa [← energyNormSq_eq_inner_right hLsym] at hbd

/-- Leading truncation residual decomposition `τ • (D_bm - C_bm) (S^* u) = ψ₀ + ψ₁` for a tight
operator frame, together with the exact homogeneous norm `‖ψ₀‖ = τ * ‖A u‖` and inhomogeneous
splitting bound `‖ψ₁‖ ≤ τ * σ * ∑ α, ‖A ((R α).adjoint (R α u))‖`. -/
theorem diagTwoLevel_residual_decomp {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R)
    (A : H →L[ℝ] H) {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 < τ) (u : H) :
    let D_bm := (1 / 2 : ℝ) • liftedBlockOp R A
    let C_bm := σ • diagBlockOp R A - (1 / 2 : ℝ) • liftedBlockOp R A
    let ψ₀ := τ • liftedBlockOp R A ((frameSynthesis R).adjoint u)
    let ψ₁ := (-(τ * σ)) • diagBlockOp R A ((frameSynthesis R).adjoint u)
    τ • (D_bm - C_bm) ((frameSynthesis R).adjoint u) = ψ₀ + ψ₁ ∧
      ‖ψ₀‖ = τ * ‖A u‖ ∧
      ‖ψ₁‖ ≤ τ * σ * ∑ α : ι, ‖A ((R α).adjoint (R α u))‖ := by
  intro D_bm C_bm ψ₀ ψ₁
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [D_bm, C_bm, ψ₀, ψ₁]
    simp only [sub_apply, smul_apply, smul_sub, smul_smul]
    module
  · dsimp only [ψ₀]
    rw [norm_smul, Real.norm_of_nonneg hτ.le, liftedBlockOp_apply,
      frameSynthesis_apply_adjoint hR, frameSynthesis_adjoint_norm hR]
  · dsimp only [ψ₁]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg hτ.le hσ)]
    exact mul_le_mul_of_nonneg_left (norm_diagBlockOp_adjoint_le hR A u) (mul_nonneg hτ.le hσ)

end DiagTwoLevel

section GridDiagTwoLevel

variable {N₁ N₂ p : ℕ} {h₁ h₂ : ℝ}

/-- Diagonal block operator domination `⟪liftedBlockOp R A v, v⟫ ≤ p * ⟪diagBlockOp R A v, v⟫`
and `(1 / p) • liftedBlockOp R A ≤ diagBlockOp R A` specialized to `subdomainRestrict` and
`gridEllipticOp` on a nonempty subdomain family (`[NeZero p]`). -/
theorem grid_diagBlockOp_ge_inv_p_liftedBlockOp [NeZero p]
    (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)) {l₁ l₂ k₁ c₁ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (hk₁ : 0 < k₁) (hc₁ : 0 < c₁) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, k₁ ≤ k x) (hc : ∀ x ∈ rectDomain l₁ l₂, c₁ ≤ c x) :
    (∀ v : DecomposedGridH ω_sub h₁ h₂ hh₁ hh₂,
      ⟪liftedBlockOp (subdomainRestrict ω_sub hh₁ hh₂) (gridEllipticOp hh₁ hh₂ k c) v, v⟫_ℝ ≤
        (p : ℝ) *
          ⟪diagBlockOp (subdomainRestrict ω_sub hh₁ hh₂) (gridEllipticOp hh₁ hh₂ k c) v, v⟫_ℝ) ∧
    (1 / (p : ℝ)) •
        liftedBlockOp (subdomainRestrict ω_sub hh₁ hh₂) (gridEllipticOp hh₁ hh₂ k c) ≤
      diagBlockOp (subdomainRestrict ω_sub hh₁ hh₂) (gridEllipticOp hh₁ hh₂ k c) := by
  have hk0 : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ k x := fun x hx ↦ hk₁.le.trans (hk x hx)
  have hA : 0 ≤ gridEllipticOp (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c :=
    nonneg_gridEllipticOp hh₁ hh₂ hl₁ hl₂ hc₁.le hk0 hc
  refine ⟨fun v ↦ ?_, ?_⟩
  · simpa [Fintype.card_fin] using
      liftedBlockOp_le_card_smul_diagBlockOp (subdomainRestrict ω_sub hh₁ hh₂) hA v
  · simpa [Fintype.card_fin] using
      card_inv_smul_liftedBlockOp_le_diagBlockOp (R := subdomainRestrict ω_sub hh₁ hh₂) hA

/-- Nonnegativity of the canonical regularizer
`σ • diagBlockOp R A - (1 / 2 : ℝ) • liftedBlockOp R A` for `subdomainRestrict` and
`gridEllipticOp` whenever `(p : ℝ) / 2 ≤ σ`. -/
theorem grid_nonneg_twoLevelDiagRegularizer (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    {l₁ l₂ k₁ c₁ σ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (hk₁ : 0 < k₁) (hc₁ : 0 < c₁) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, k₁ ≤ k x) (hc : ∀ x ∈ rectDomain l₁ l₂, c₁ ≤ c x)
    (hσ : (p : ℝ) / 2 ≤ σ) :
    0 ≤ σ • diagBlockOp (subdomainRestrict ω_sub hh₁ hh₂) (gridEllipticOp hh₁ hh₂ k c) -
      (1 / 2 : ℝ) •
        liftedBlockOp (subdomainRestrict ω_sub hh₁ hh₂) (gridEllipticOp hh₁ hh₂ k c) := by
  have hk0 : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ k x := fun x hx ↦ hk₁.le.trans (hk x hx)
  have hA := nonneg_gridEllipticOp hh₁ hh₂ hl₁ hl₂ hc₁.le hk0 hc
  exact nonneg_twoLevelDiagRegularizer (subdomainRestrict ω_sub hh₁ hh₂) hA
    (by simpa [Fintype.card_fin] using hσ)

/-- Unconditional stability of the two-level diagonal explicit-implicit subdomain splitting scheme
at `(p : ℝ) / 2 ≤ σ` and `0 < τ`, together with the synthesized scalar `GridH` energy bound when
initialized from `(frameSynthesis R).adjoint`. -/
theorem thm_three_diagTwoLevel_stability {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)}
    (hcov : IsGridCover ω_sub) {l₁ l₂ k₁ c₁ σ τ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (hk₁ : 0 < k₁) (hc₁ : 0 < c₁) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, k₁ ≤ k x) (hc : ∀ x ∈ rectDomain l₁ l₂, c₁ ≤ c x)
    (hσ : (p : ℝ) / 2 ≤ σ) (hτ : 0 < τ) {N : ℕ}
    {v₀_vec : DecomposedGridH ω_sub h₁ h₂ hh₁ hh₂}
    {φ_vec w : ℕ → DecomposedGridH ω_sub h₁ h₂ hh₁ hh₂}
    (hscheme : IsDiagTwoLevelScheme (subdomainRestrict ω_sub hh₁ hh₂)
      (gridEllipticOp hh₁ hh₂ k c) σ τ N v₀_vec φ_vec w)
    {n : ℕ} (hn : n < N) :
    (energyNormSq
        (liftedBlockOp (subdomainRestrict ω_sub hh₁ hh₂) (gridEllipticOp hh₁ hh₂ k c))
        (w (n + 1)) ≤
      energyNormSq
        (liftedBlockOp (subdomainRestrict ω_sub hh₁ hh₂) (gridEllipticOp hh₁ hh₂ k c))
        v₀_vec +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.range (n + 1), τ * ‖φ_vec (m + 1)‖ ^ 2) ∧
    (∀ (v₀ : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) (φ : ℕ → GridH N₁ N₂ h₁ h₂ hh₁ hh₂),
      v₀_vec = (frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂)).adjoint v₀ →
      (∀ m, φ_vec m = (frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂)).adjoint (φ m)) →
      energyNormSq (gridEllipticOp hh₁ hh₂ k c)
          (frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂) (w (n + 1))) ≤
        energyNormSq (gridEllipticOp hh₁ hh₂ k c) v₀ +
          (1 / 2 : ℝ) * ∑ m ∈ Finset.range (n + 1), τ * ‖φ (m + 1)‖ ^ 2) := by
  have hk0 : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ k x := fun x hx ↦ hk₁.le.trans (hk x hx)
  have hA : 0 ≤ gridEllipticOp (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c :=
    nonneg_gridEllipticOp hh₁ hh₂ hl₁ hl₂ hc₁.le hk0 hc
  have hσ' : (Fintype.card (Fin p) : ℝ) / 2 ≤ σ := by simpa [Fintype.card_fin] using hσ
  have htf := isTightFrame_subdomainRestrict hcov hh₁ hh₂
  exact ⟨diagTwoLevel_energy_bound hA hσ' hτ hscheme hn,
    fun v₀ φ hv₀ hφ ↦ diagTwoLevel_synthesized_energy_bound htf hA hσ' hτ hscheme hv₀ hφ hn⟩

/-- Explicit non-overlapping $O(\tau h^{-3/2})$ truncation residual bound on a uniform square mesh
($h_1 = h_2 = h_0$, $h = \sqrt{h_0^2 + h_0^2}$) under interface perimeter control
`((interfaceZone (ω_sub α)).card : ℝ) ≤ C_bdry / h₀`. -/
theorem diagTwoLevel_residual_nonOverlapping_bound [NeZero N₁] [NeZero N₂]
    {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)} (hcov : IsNonOverlappingCover ω_sub)
    {h₀ h l₁ l₂ k₂ C_bdry σ τ : ℝ} (hh₀ : 0 < h₀) (hh : h = Real.sqrt (h₀ ^ 2 + h₀ ^ 2))
    (hl₁ : (N₁ : ℝ) * h₀ = l₁) (hl₂ : (N₂ : ℝ) * h₀ = l₂)
    (hk₂ : 0 ≤ k₂) (hC : 0 ≤ C_bdry) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, |k x| ≤ k₂)
    (hbdry : ∀ α : Fin p, ((interfaceZone (ω_sub α)).card : ℝ) ≤ C_bdry / h₀)
    (hσ : 0 ≤ σ) (hτ : 0 < τ) (u : GridH N₁ N₂ h₀ h₀ hh₀ hh₀) :
    let R := subdomainRestrict ω_sub hh₀ hh₀
    let A := gridEllipticOp hh₀ hh₀ k c
    let D_bm := (1 / 2 : ℝ) • liftedBlockOp R A
    let C_bm := σ • diagBlockOp R A - (1 / 2 : ℝ) • liftedBlockOp R A
    ∑ α : Fin p, ‖A ((R α).adjoint (R α u))‖ ≤
      (p : ℝ) * ‖A u‖ +
        (p : ℝ) *
          (4 * (2 : ℝ) ^ (3 / 4 : ℝ) * k₂ * Real.sqrt C_bdry * h ^ (-(3 / 2 : ℝ))) *
          gridMaxNorm u ∧
    ‖(-(τ * σ)) • diagBlockOp R A ((frameSynthesis R).adjoint u)‖ ≤
      τ * σ * (p : ℝ) *
        (‖A u‖ +
          4 * (2 : ℝ) ^ (3 / 4 : ℝ) * k₂ * Real.sqrt C_bdry * h ^ (-(3 / 2 : ℝ)) *
            gridMaxNorm u) ∧
    ‖τ • (D_bm - C_bm) ((frameSynthesis R).adjoint u)‖ ≤
      τ * (1 + σ * (p : ℝ)) * ‖A u‖ +
        τ * σ * (p : ℝ) *
          (4 * (2 : ℝ) ^ (3 / 4 : ℝ) * k₂ * Real.sqrt C_bdry * h ^ (-(3 / 2 : ℝ))) *
          gridMaxNorm u := by
  intro R A D_bm C_bm
  have htf := isTightFrame_subdomainRestrict ((isNonOverlappingCover_iff ω_sub).mp hcov).1 hh₀ hh₀
  obtain ⟨hdecomp, hψ₀, _⟩ := diagTwoLevel_residual_decomp htf A hσ hτ u
  have hdiag_sub := norm_diagBlockOp_subdomain_le (c := c) hcov hh₀ hh₀ hl₁ hl₂ hk₂ hk u
  let M : ℝ := 4 * (2 : ℝ) ^ (3 / 4 : ℝ) * k₂ * Real.sqrt C_bdry * h ^ (-(3 / 2 : ℝ))
  have hsum_if :
      2 * k₂ * (1 / h₀ ^ 2 + 1 / h₀ ^ 2) *
          (∑ α : Fin p, Real.sqrt (((interfaceZone (ω_sub α)).card : ℝ) * (h₀ * h₀))) ≤
        (p : ℝ) * M := by
    rw [Finset.mul_sum]
    calc ∑ α : Fin p,
          2 * k₂ * (1 / h₀ ^ 2 + 1 / h₀ ^ 2) *
            Real.sqrt (((interfaceZone (ω_sub α)).card : ℝ) * (h₀ * h₀))
        ≤ ∑ _α : Fin p, M := Finset.sum_le_sum fun α _ ↦
            interface_factor_le_rpow_neg_three_halves hh₀ hh hk₂ hC (hbdry α)
      _ = (p : ℝ) * M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_proj :
      ∑ α : Fin p, ‖A ((R α).adjoint (R α u))‖ ≤
        (p : ℝ) * ‖A u‖ + (p : ℝ) * M * gridMaxNorm u := by
    calc ∑ α : Fin p, ‖A ((R α).adjoint (R α u))‖
        ≤ ∑ α : Fin p,
            (‖A u‖ +
              2 * k₂ * (1 / h₀ ^ 2 + 1 / h₀ ^ 2) *
                Real.sqrt (((interfaceZone (ω_sub α)).card : ℝ) * (h₀ * h₀)) * gridMaxNorm u) :=
          Finset.sum_le_sum fun α _ ↦
            norm_gridEllipticOp_proj_le (c := c) hcov hh₀ hh₀ hl₁ hl₂ hk₂ hk α u
      _ = (p : ℝ) * ‖A u‖ +
            (2 * k₂ * (1 / h₀ ^ 2 + 1 / h₀ ^ 2) *
              ∑ α : Fin p, Real.sqrt (((interfaceZone (ω_sub α)).card : ℝ) * (h₀ * h₀))) *
              gridMaxNorm u := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (p : ℝ) * ‖A u‖ + (p : ℝ) * M * gridMaxNorm u :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hsum_if (gridMaxNorm_nonneg u))
  have hdiag_le :
      ‖diagBlockOp R A ((frameSynthesis R).adjoint u)‖ ≤
        (p : ℝ) * ‖A u‖ + (p : ℝ) * M * gridMaxNorm u :=
    hdiag_sub.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hsum_if (gridMaxNorm_nonneg u)))
  have hψ₁ :
      ‖(-(τ * σ)) • diagBlockOp R A ((frameSynthesis R).adjoint u)‖ ≤
        τ * σ * (p : ℝ) * (‖A u‖ + M * gridMaxNorm u) := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg hτ.le hσ)]
    calc (τ * σ) * ‖diagBlockOp R A ((frameSynthesis R).adjoint u)‖
        ≤ (τ * σ) * ((p : ℝ) * ‖A u‖ + (p : ℝ) * M * gridMaxNorm u) :=
          mul_le_mul_of_nonneg_left hdiag_le (mul_nonneg hτ.le hσ)
      _ = τ * σ * (p : ℝ) * (‖A u‖ + M * gridMaxNorm u) := by ring
  refine ⟨hsum_proj, hψ₁, ?_⟩
  rw [hdecomp]
  calc ‖τ • liftedBlockOp R A ((frameSynthesis R).adjoint u) +
          (-(τ * σ)) • diagBlockOp R A ((frameSynthesis R).adjoint u)‖
      ≤ ‖τ • liftedBlockOp R A ((frameSynthesis R).adjoint u)‖ +
          ‖(-(τ * σ)) • diagBlockOp R A ((frameSynthesis R).adjoint u)‖ := norm_add_le _ _
    _ ≤ τ * ‖A u‖ + τ * σ * (p : ℝ) * (‖A u‖ + M * gridMaxNorm u) := by
        rw [hψ₀]; exact add_le_add le_rfl hψ₁
    _ = τ * (1 + σ * (p : ℝ)) * ‖A u‖ + τ * σ * (p : ℝ) * M * gridMaxNorm u := by ring

end GridDiagTwoLevel

/-! ### 3. Alternating-Triangular (Peaceman–Rachford) Scheme and Error Analysis -/

section AltTriScheme

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Hα : ι → Type*} [∀ α, NormedAddCommGroup (Hα α)] [∀ α, InnerProductSpace ℝ (Hα α)]
  [∀ α, CompleteSpace (Hα α)]

/-- Factorized alternating-triangular solution splitting scheme on `PiLp 2 Hα` with initial state
`v₀_vec` and midpoint forcing sequence `φ_mid`. -/
def IsAltTriGridScheme (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (τ : ℝ) (N : ℕ)
    (v₀_vec : PiLp 2 Hα) (φ_mid w : ℕ → PiLp 2 Hα) : Prop :=
  w 0 = v₀_vec ∧
    ∀ n < N, IsAltTriFactorizedStep R A τ (w n) (w (n + 1)) (φ_mid n)

theorem isAltTriGridScheme_def (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (τ : ℝ) (N : ℕ)
    (v₀_vec : PiLp 2 Hα) (φ_mid w : ℕ → PiLp 2 Hα) :
    IsAltTriGridScheme R A τ N v₀_vec φ_mid w =
      (w 0 = v₀_vec ∧
        ∀ n < N, IsAltTriFactorizedStep R A τ (w n) (w (n + 1)) (φ_mid n)) := by rfl

@[simp, grind =]
theorem isAltTriGridScheme_iff (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (τ : ℝ) (N : ℕ)
    (v₀_vec : PiLp 2 Hα) (φ_mid w : ℕ → PiLp 2 Hα) :
    IsAltTriGridScheme R A τ N v₀_vec φ_mid w ↔
      w 0 = v₀_vec ∧
        ∀ n < N, IsAltTriFactorizedStep R A τ (w n) (w (n + 1)) (φ_mid n) := by rfl

/-- Exact equivalence between the factorized alternating-triangular scheme `IsAltTriGridScheme`
and the repaired two-half-step Peaceman–Rachford system `IsAltTriHalfStepSystem` whenever
`τ ≠ 0`. -/
theorem altTriGrid_iff_peacemanRachford (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H)
    {τ : ℝ} (hτ : τ ≠ 0) (N : ℕ) (v₀_vec : PiLp 2 Hα) (φ_mid w : ℕ → PiLp 2 Hα) :
    IsAltTriGridScheme R A τ N v₀_vec φ_mid w ↔
      w 0 = v₀_vec ∧ ∀ n < N,
        ∃ whalf : PiLp 2 Hα, IsAltTriHalfStepSystem R A τ (w n) whalf (w (n + 1)) (φ_mid n) := by
  rw [isAltTriGridScheme_iff]
  refine and_congr_right' (forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_)
  exact isAltTriFactorizedStep_iff_exists_halfStep R A hτ (w n) (w (n + 1)) (φ_mid n)

/-- Equivalence between `IsAltTriGridScheme` and its Samarskii canonical form with regularizer
`(τ / 4) • (lowerTriBlockOp R A ∘L upperTriBlockOp R A)` whenever `τ ≠ 0`. -/
theorem altTriGrid_canonical_iff (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H)
    {τ : ℝ} (hτ : τ ≠ 0) (N : ℕ) (v₀_vec : PiLp 2 Hα) (φ_mid w : ℕ → PiLp 2 Hα) :
    IsAltTriGridScheme R A τ N v₀_vec φ_mid w ↔
      w 0 = v₀_vec ∧ ∀ n < N,
        IsTwoLevelCanonicalStep (liftedBlockOp R A)
          ((τ / 4) • (lowerTriBlockOp R A ∘L upperTriBlockOp R A)) τ
          (w n) (w (n + 1)) (φ_mid n) := by
  rw [isAltTriGridScheme_iff]
  refine and_congr_right' (forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_)
  exact isAltTriFactorizedStep_iff_canonical R A hτ (w n) (w (n + 1)) (φ_mid n)

/-- Unconditional unique solvability of a single step of the factorized alternating-triangular
scheme when `0 ≤ A` and `0 < τ`. -/
theorem existsUnique_altTriGrid_step (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {τ : ℝ} (hτ : 0 < τ) (w₀ φ_step : PiLp 2 Hα) :
    ∃! w₁ : PiLp 2 Hα, IsAltTriFactorizedStep R A τ w₀ w₁ φ_step :=
  existsUnique_altTriFactorized_step R hA hτ w₀ φ_step

/-- Unconditional existence and uniqueness on `{0, ..., N}` of the alternating-triangular
trajectory when `0 ≤ A` and `0 < τ`. -/
theorem existsUnique_altTriGridScheme (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {τ : ℝ} (hτ : 0 < τ) (N : ℕ) (v₀_vec : PiLp 2 Hα) (φ_mid : ℕ → PiLp 2 Hα) :
    (∃ w : ℕ → PiLp 2 Hα, IsAltTriGridScheme R A τ N v₀_vec φ_mid w) ∧
      ∀ w₁ w₂ : ℕ → PiLp 2 Hα,
        IsAltTriGridScheme R A τ N v₀_vec φ_mid w₁ →
        IsAltTriGridScheme R A τ N v₀_vec φ_mid w₂ →
        ∀ n ≤ N, w₁ n = w₂ n :=
  existsUnique_trajectory_of_step N v₀_vec (isAltTriGridScheme_iff R A τ N v₀_vec φ_mid)
    fun n w_cur ↦ existsUnique_altTriGrid_step R hA hτ w_cur (φ_mid n)

/-- Parameter-free cumulative operator-level energy bound for `IsAltTriGridScheme` when `0 ≤ A`
and `0 < τ`. -/
theorem altTriGrid_energy_bound {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {τ : ℝ} (hτ : 0 < τ) {N : ℕ} {v₀_vec : PiLp 2 Hα} {φ_mid w : ℕ → PiLp 2 Hα}
    (hscheme : IsAltTriGridScheme R A τ N v₀_vec φ_mid w) {n : ℕ} (hn : n < N) :
    energyNormSq (liftedBlockOp R A) (w (n + 1)) ≤
      energyNormSq (liftedBlockOp R A) v₀_vec +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.range (n + 1), τ * ‖φ_mid m‖ ^ 2 := by
  rcases (isAltTriGridScheme_iff R A τ N v₀_vec φ_mid w).mp hscheme with ⟨hw0, hstep⟩
  have hAsym := liftedBlockOp_isSymmetric (R := R)
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).isSymmetric
  have hle := altTriFactorized_energy_bound hA hτ n fun m hm ↦
    hstep m (Nat.lt_of_le_of_lt hm hn)
  rwa [← energyNormSq_eq_inner_right hAsym (w (n + 1)),
    ← energyNormSq_eq_inner_right hAsym (w 0), hw0] at hle

/-- Synthesized scalar energy bound for `IsAltTriGridScheme` under a tight operator frame when
`v₀_vec = (frameSynthesis R).adjoint v₀` and `φ_mid m = (frameSynthesis R).adjoint (φ m)`. -/
theorem altTriGrid_synthesized_energy_bound {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R)
    {A : H →L[ℝ] H} (hA : 0 ≤ A) {τ : ℝ} (hτ : 0 < τ) {N : ℕ}
    {v₀_vec : PiLp 2 Hα} {φ_mid w : ℕ → PiLp 2 Hα} {v₀ : H} {φ : ℕ → H}
    (hscheme : IsAltTriGridScheme R A τ N v₀_vec φ_mid w)
    (hv₀ : v₀_vec = (frameSynthesis R).adjoint v₀)
    (hφ : ∀ m, φ_mid m = (frameSynthesis R).adjoint (φ m)) {n : ℕ} (hn : n < N) :
    energyNormSq A (frameSynthesis R (w (n + 1))) ≤
      energyNormSq A v₀ +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.range (n + 1), τ * ‖φ m‖ ^ 2 := by
  rcases (isAltTriGridScheme_iff R A τ N v₀_vec φ_mid w).mp hscheme with ⟨hw0, hstep⟩
  have hAsym := (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).isSymmetric
  have hle := altTriFactorized_synthesized_energy_bound hR hA hτ n
    (fun m hm ↦ hstep m (Nat.lt_of_le_of_lt hm hn)) (hw0.trans hv₀) (fun m _ ↦ hφ m)
  rwa [← energyNormSq_eq_inner_right hAsym (frameSynthesis R (w (n + 1))),
    ← energyNormSq_eq_inner_right hAsym v₀] at hle

/-- Alternating-triangular splitting discrepancy forcing
`ψ_at n = -(τ ^ 2 / 4) • (lowerTriBlockOp R A ∘L upperTriBlockOp R A) ((1 / τ) • (w (n+1) - w n))`
driving the error against the symmetric Crank–Nicolson (`σ = 1 / 2`) vector scheme. -/
noncomputable def altTriErrorSource (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (τ : ℝ)
    (w : ℕ → PiLp 2 Hα) (n : ℕ) : PiLp 2 Hα :=
  (-(τ ^ 2 / 4)) •
    ((lowerTriBlockOp R A ∘L upperTriBlockOp R A) ((1 / τ) • (w (n + 1) - w n)))

theorem altTriErrorSource_def (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (τ : ℝ)
    (w : ℕ → PiLp 2 Hα) :
    altTriErrorSource R A τ w = fun n ↦
      (-(τ ^ 2 / 4)) •
        ((lowerTriBlockOp R A ∘L upperTriBlockOp R A) ((1 / τ) • (w (n + 1) - w n))) := by rfl

@[simp, grind =]
theorem altTriErrorSource_apply (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (τ : ℝ)
    (w : ℕ → PiLp 2 Hα) (n : ℕ) :
    altTriErrorSource R A τ w n =
      (-(τ ^ 2 / 4)) •
        ((lowerTriBlockOp R A ∘L upperTriBlockOp R A) ((1 / τ) • (w (n + 1) - w n))) := by rfl

/-- Exact error evolution and cumulative energy error bound comparing `w` solving
`IsAltTriGridScheme R A τ N v₀_vec φ_mid w` against `y` solving the symmetric (`σ = 1 / 2`)
Crank–Nicolson vector scheme with matching initial state `y 0 = v₀_vec` and forcing `φ_mid`. -/
theorem altTri_error_scheme {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H} (hA : A.IsSymmetric)
    {τ : ℝ} (hτ : 0 < τ) {N : ℕ} {v₀_vec : PiLp 2 Hα} {φ_mid y w : ℕ → PiLp 2 Hα}
    (hy0 : y 0 = v₀_vec)
    (hys : ∀ n < N, IsTwoLevelWeightedStep (liftedBlockOp R A) (1 / 2) τ (y n) (y (n + 1))
      (φ_mid n))
    (hw : IsAltTriGridScheme R A τ N v₀_vec φ_mid w) :
    w 0 - y 0 = 0 ∧
      (∀ m < N,
        IsTwoLevelCanonicalStep (liftedBlockOp R A) 0 τ (w m - y m) (w (m + 1) - y (m + 1))
          (altTriErrorSource R A τ w m)) ∧
      ∀ n < N,
        energyNormSq (liftedBlockOp R A) (w (n + 1) - y (n + 1)) ≤
          (1 / 2 : ℝ) *
            ∑ m ∈ Finset.range (n + 1), τ * ‖altTriErrorSource R A τ w m‖ ^ 2 := by
  rcases (isAltTriGridScheme_iff R A τ N v₀_vec φ_mid w).mp hw with ⟨hw0, hws⟩
  have hy_can : ∀ m < N,
      IsTwoLevelCanonicalStep (liftedBlockOp R A) 0 τ (y m) (y (m + 1)) (φ_mid m) := by
    intro m hm
    have hs := (isTwoLevelCanonicalStep_of_weighted (liftedBlockOp R A) (1 / 2) hτ.ne'
      (y m) (y (m + 1)) (φ_mid m)).mp (hys m hm)
    simpa using hs
  have hw_can : ∀ m < N,
      IsTwoLevelCanonicalStep (liftedBlockOp R A)
        ((τ / 4) • (lowerTriBlockOp R A ∘L upperTriBlockOp R A)) τ
        (w m) (w (m + 1)) (φ_mid m) :=
    fun m hm ↦ (isAltTriFactorizedStep_iff_canonical R A hτ.ne' _ _ _).mp (hws m hm)
  have hrhs_eq : ∀ m,
      τ • (0 : PiLp 2 Hα →L[ℝ] PiLp 2 Hα) ((1 / τ) • (y (m + 1) - y m)) -
          τ • ((τ / 4) • (lowerTriBlockOp R A ∘L upperTriBlockOp R A))
            ((1 / τ) • (w (m + 1) - w m)) =
        altTriErrorSource R A τ w m := by
    intro m
    rw [altTriErrorSource_apply, zero_apply, smul_zero, zero_sub, smul_apply, smul_smul,
      ← neg_smul]
    congr 1; ring
  refine ⟨by rw [hw0, hy0, sub_self], fun m hm ↦ ?_, fun n hn ↦ ?_⟩
  · have hd := twoLevelCanonical_diff_step (hy_can m hm) (hw_can m hm)
    rwa [hrhs_eq m] at hd
  · have hLsym := liftedBlockOp_isSymmetric (R := R) hA
    have hbd := twoLevelCanonical_diff_energy_bound hLsym hτ n (hw0.trans hy0.symm)
      (fun k hk ↦ hy_can k (Nat.lt_of_le_of_lt hk hn))
      (fun k hk ↦ hw_can k (Nat.lt_of_le_of_lt hk hn))
    simp_rw [hrhs_eq] at hbd
    rwa [← energyNormSq_eq_inner_right hLsym] at hbd

/-- Block-sum norm bound for the leading alternating-triangular truncation residual
`-(τ ^ 2 / 4) • (lowerTriBlockOp R A ∘L upperTriBlockOp R A) ((frameSynthesis R).adjoint u)` on
any tight operator frame. -/
theorem altTri_residual_blockSum_le {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R)
    (A : H →L[ℝ] H) (τ : ℝ) (u : H) :
    ‖(-(τ ^ 2 / 4)) •
        ((lowerTriBlockOp R A ∘L upperTriBlockOp R A) ((frameSynthesis R).adjoint u))‖ ≤
      ((Fintype.card ι : ℝ) / 4) * τ ^ 2 *
        ∑ α : ι, ∑ β : ι, ‖A ((R α).adjoint (R α (A ((R β).adjoint (R β u)))))‖ := by
  have hτ2 : 0 ≤ τ ^ 2 / 4 := div_nonneg (sq_nonneg τ) (by norm_num)
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hτ2]
  calc (τ ^ 2 / 4) *
        ‖(lowerTriBlockOp R A ∘L upperTriBlockOp R A) ((frameSynthesis R).adjoint u)‖
      ≤ (τ ^ 2 / 4) *
          ((Fintype.card ι : ℝ) *
            ∑ α : ι, ∑ β : ι, ‖A ((R α).adjoint (R α (A ((R β).adjoint (R β u)))))‖) :=
        mul_le_mul_of_nonneg_left (norm_lowerTriBlockOp_comp_upperTriBlockOp_adjoint_le hR A u)
          hτ2
    _ = ((Fintype.card ι : ℝ) / 4) * τ ^ 2 *
          ∑ α : ι, ∑ β : ι, ‖A ((R α).adjoint (R α (A ((R β).adjoint (R β u)))))‖ := by ring

end AltTriScheme

section GridAltTriScheme

variable {N₁ N₂ p : ℕ} {h₁ h₂ : ℝ}

/-- Conjugate triangular operator splitting of `liftedBlockOp` specialized to `subdomainRestrict`
and `gridEllipticOp`: `A_1 + A_2 = A_bm`, `A_1^* = A_2`, and `0 ≤ A_1 ∘L A_2`. -/
theorem grid_triangular_splitting (ω_sub : Fin p → Finset (Fin N₁ × Fin N₂))
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (k c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    let R := subdomainRestrict ω_sub hh₁ hh₂
    let A := gridEllipticOp hh₁ hh₂ k c
    lowerTriBlockOp R A + upperTriBlockOp R A = liftedBlockOp R A ∧
      (lowerTriBlockOp R A).adjoint = upperTriBlockOp R A ∧
      0 ≤ lowerTriBlockOp R A ∘L upperTriBlockOp R A := by
  intro R A
  have hsym := gridEllipticOp_isSymmetric (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c
  exact ⟨lowerTriBlockOp_add_upperTriBlockOp R A,
    lowerTriBlockOp_adjoint hsym,
    nonneg_lowerTriBlockOp_comp_upperTriBlockOp hsym⟩

/-- Parameter-free unconditional energy stability of the alternating-triangular
(Peaceman–Rachford) subdomain splitting scheme for every `0 < τ`, together with the synthesized
scalar `GridH` energy bound when initialized from `(frameSynthesis R).adjoint`. -/
theorem thm_four_altTri_stability {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)}
    (hcov : IsGridCover ω_sub) {l₁ l₂ k₁ c₁ τ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (hk₁ : 0 < k₁) (hc₁ : 0 < c₁) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, k₁ ≤ k x) (hc : ∀ x ∈ rectDomain l₁ l₂, c₁ ≤ c x)
    (hτ : 0 < τ) {N : ℕ}
    {v₀_vec : DecomposedGridH ω_sub h₁ h₂ hh₁ hh₂}
    {φ_mid w : ℕ → DecomposedGridH ω_sub h₁ h₂ hh₁ hh₂}
    (hscheme : IsAltTriGridScheme (subdomainRestrict ω_sub hh₁ hh₂)
      (gridEllipticOp hh₁ hh₂ k c) τ N v₀_vec φ_mid w)
    {n : ℕ} (hn : n < N) :
    (energyNormSq
        (liftedBlockOp (subdomainRestrict ω_sub hh₁ hh₂) (gridEllipticOp hh₁ hh₂ k c))
        (w (n + 1)) ≤
      energyNormSq
        (liftedBlockOp (subdomainRestrict ω_sub hh₁ hh₂) (gridEllipticOp hh₁ hh₂ k c))
        v₀_vec +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.range (n + 1), τ * ‖φ_mid m‖ ^ 2) ∧
    (∀ (v₀ : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) (φ : ℕ → GridH N₁ N₂ h₁ h₂ hh₁ hh₂),
      v₀_vec = (frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂)).adjoint v₀ →
      (∀ m, φ_mid m = (frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂)).adjoint (φ m)) →
      energyNormSq (gridEllipticOp hh₁ hh₂ k c)
          (frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂) (w (n + 1))) ≤
        energyNormSq (gridEllipticOp hh₁ hh₂ k c) v₀ +
          (1 / 2 : ℝ) * ∑ m ∈ Finset.range (n + 1), τ * ‖φ m‖ ^ 2) := by
  have hk0 : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ k x := fun x hx ↦ hk₁.le.trans (hk x hx)
  have hA : 0 ≤ gridEllipticOp (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c :=
    nonneg_gridEllipticOp hh₁ hh₂ hl₁ hl₂ hc₁.le hk0 hc
  have htf := isTightFrame_subdomainRestrict hcov hh₁ hh₂
  exact ⟨altTriGrid_energy_bound hA hτ hscheme hn,
    fun v₀ φ hv₀ hφ ↦ altTriGrid_synthesized_energy_bound htf hA hτ hscheme hv₀ hφ hn⟩

/-- Asymptotic $O(h^{-7/2})$ bound for each iterated non-overlapping operator-projection block
`‖A (P_α (A (P_β u)))‖` on a uniform square mesh ($h_1 = h_2 = h_0$,
$h = \sqrt{h_0^2 + h_0^2}$) under interface perimeter control
`((interfaceZone (ω_sub β)).card : ℝ) ≤ C_bdry / h₀`. -/
theorem altTri_iterated_proj_rpow_le [NeZero N₁] [NeZero N₂]
    {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)} (hcov : IsNonOverlappingCover ω_sub)
    {h₀ h l₁ l₂ k₂ c₂ C_bdry : ℝ} (hh₀ : 0 < h₀) (hh : h = Real.sqrt (h₀ ^ 2 + h₀ ^ 2))
    (hl₁ : (N₁ : ℝ) * h₀ = l₁) (hl₂ : (N₂ : ℝ) * h₀ = l₂)
    (hk₂ : 0 ≤ k₂) (hc₂ : 0 ≤ c₂) (hC : 0 ≤ C_bdry)
    {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, |k x| ≤ k₂) (hc : ∀ x ∈ rectDomain l₁ l₂, |c x| ≤ c₂)
    (hbdry : ∀ β : Fin p, ((interfaceZone (ω_sub β)).card : ℝ) ≤ C_bdry / h₀)
    (α β : Fin p) (u : GridH N₁ N₂ h₀ h₀ hh₀ hh₀) :
    let R := subdomainRestrict ω_sub hh₀ hh₀
    let A := gridEllipticOp hh₀ hh₀ k c
    ‖A ((R α).adjoint (R α (A ((R β).adjoint (R β u)))))‖ ≤
      (16 * k₂ + 2 * c₂ * l₁ ^ 2) * h ^ (-2 : ℝ) * ‖A u‖ +
        4 * (2 : ℝ) ^ (3 / 4 : ℝ) * (16 * k₂ + 2 * c₂ * l₁ ^ 2) * k₂ * Real.sqrt C_bdry *
          h ^ (-(7 / 2 : ℝ)) * gridMaxNorm u := by
  intro R A
  have hh_pos : 0 < h := by rw [hh]; positivity
  have hh_sq : h ^ 2 = 2 * h₀ ^ 2 := by
    rw [hh, Real.sq_sqrt (by positivity)]; ring
  have hN₁_ge : (1 : ℝ) ≤ (N₁ : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N₁))
  have hh₀_le : h₀ ≤ l₁ := by
    calc h₀ = 1 * h₀ := (one_mul h₀).symm
      _ ≤ (N₁ : ℝ) * h₀ := mul_le_mul_of_nonneg_right hN₁_ge hh₀.le
      _ = l₁ := hl₁
  have hh_sq_le : h ^ 2 ≤ 2 * l₁ ^ 2 := by
    rw [hh_sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh₀.le hh₀_le 2) (by norm_num)
  have hinv_h2 : h ^ (-2 : ℝ) = (h ^ 2)⁻¹ := by
    rw [Real.rpow_neg hh_pos.le, Real.rpow_two]
  have hone_le : 1 ≤ 2 * l₁ ^ 2 * h ^ (-2 : ℝ) := by
    rw [hinv_h2]
    calc (1 : ℝ) = h ^ 2 * (h ^ 2)⁻¹ := (mul_inv_cancel₀ (pow_ne_zero 2 hh_pos.ne')).symm
      _ ≤ (2 * l₁ ^ 2) * (h ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hh_sq_le (by positivity)
  have hop_le :
      4 * k₂ / h₀ ^ 2 + 4 * k₂ / h₀ ^ 2 + c₂ ≤
        (16 * k₂ + 2 * c₂ * l₁ ^ 2) * h ^ (-2 : ℝ) := by
    have hk_term : 4 * k₂ / h₀ ^ 2 + 4 * k₂ / h₀ ^ 2 = 16 * k₂ * h ^ (-2 : ℝ) := by
      rw [hinv_h2, hh_sq]
      field_simp [hh₀.ne']
      ring
    have hc_term : c₂ ≤ 2 * c₂ * l₁ ^ 2 * h ^ (-2 : ℝ) := by
      calc c₂ = c₂ * 1 := (mul_one c₂).symm
        _ ≤ c₂ * (2 * l₁ ^ 2 * h ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left hone_le hc₂
        _ = 2 * c₂ * l₁ ^ 2 * h ^ (-2 : ℝ) := by ring
    linarith
  have hiter := norm_gridEllipticOp_proj_iterated_le hcov hh₀ hh₀ hl₁ hl₂ hk₂ hc₂ hk hc α β u
  have hif := interface_factor_le_rpow_neg_three_halves hh₀ hh hk₂ hC (hbdry β)
  have hsecond :
      ‖A u‖ +
          2 * k₂ * (1 / h₀ ^ 2 + 1 / h₀ ^ 2) *
            Real.sqrt (((interfaceZone (ω_sub β)).card : ℝ) * (h₀ * h₀)) * gridMaxNorm u ≤
        ‖A u‖ +
          4 * (2 : ℝ) ^ (3 / 4 : ℝ) * k₂ * Real.sqrt C_bdry * h ^ (-(3 / 2 : ℝ)) *
            gridMaxNorm u :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right hif (gridMaxNorm_nonneg u))
  have hrpow_mul : h ^ (-2 : ℝ) * h ^ (-(3 / 2 : ℝ)) = h ^ (-(7 / 2 : ℝ)) := by
    rw [← Real.rpow_add hh_pos]; norm_num
  calc ‖A ((R α).adjoint (R α (A ((R β).adjoint (R β u)))))‖
      ≤ (4 * k₂ / h₀ ^ 2 + 4 * k₂ / h₀ ^ 2 + c₂) *
          (‖A u‖ +
            2 * k₂ * (1 / h₀ ^ 2 + 1 / h₀ ^ 2) *
              Real.sqrt (((interfaceZone (ω_sub β)).card : ℝ) * (h₀ * h₀)) * gridMaxNorm u) :=
        hiter
    _ ≤ ((16 * k₂ + 2 * c₂ * l₁ ^ 2) * h ^ (-2 : ℝ)) *
          (‖A u‖ +
            4 * (2 : ℝ) ^ (3 / 4 : ℝ) * k₂ * Real.sqrt C_bdry * h ^ (-(3 / 2 : ℝ)) *
              gridMaxNorm u) :=
        mul_le_mul hop_le hsecond
          (add_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (gridMaxNorm_nonneg u)))
          (by positivity)
    _ = (16 * k₂ + 2 * c₂ * l₁ ^ 2) * h ^ (-2 : ℝ) * ‖A u‖ +
          4 * (2 : ℝ) ^ (3 / 4 : ℝ) * (16 * k₂ + 2 * c₂ * l₁ ^ 2) * k₂ * Real.sqrt C_bdry *
            (h ^ (-2 : ℝ) * h ^ (-(3 / 2 : ℝ))) * gridMaxNorm u := by ring
    _ = (16 * k₂ + 2 * c₂ * l₁ ^ 2) * h ^ (-2 : ℝ) * ‖A u‖ +
          4 * (2 : ℝ) ^ (3 / 4 : ℝ) * (16 * k₂ + 2 * c₂ * l₁ ^ 2) * k₂ * Real.sqrt C_bdry *
            h ^ (-(7 / 2 : ℝ)) * gridMaxNorm u := by rw [hrpow_mul]

/-- Explicit non-overlapping $O(\tau^2 h^{-7/2})$ truncation residual bound for the
alternating-triangular subdomain splitting scheme on a uniform square mesh ($h_1 = h_2 = h_0$,
$h = \sqrt{h_0^2 + h_0^2}$). -/
theorem altTri_residual_nonOverlapping_bound [NeZero N₁] [NeZero N₂]
    {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)} (hcov : IsNonOverlappingCover ω_sub)
    {h₀ h l₁ l₂ k₂ c₂ C_bdry τ : ℝ} (hh₀ : 0 < h₀) (hh : h = Real.sqrt (h₀ ^ 2 + h₀ ^ 2))
    (hl₁ : (N₁ : ℝ) * h₀ = l₁) (hl₂ : (N₂ : ℝ) * h₀ = l₂)
    (hk₂ : 0 ≤ k₂) (hc₂ : 0 ≤ c₂) (hC : 0 ≤ C_bdry)
    {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, |k x| ≤ k₂) (hc : ∀ x ∈ rectDomain l₁ l₂, |c x| ≤ c₂)
    (hbdry : ∀ β : Fin p, ((interfaceZone (ω_sub β)).card : ℝ) ≤ C_bdry / h₀)
    (u : GridH N₁ N₂ h₀ h₀ hh₀ hh₀) :
    let R := subdomainRestrict ω_sub hh₀ hh₀
    let A := gridEllipticOp hh₀ hh₀ k c
    ‖(-(τ ^ 2 / 4)) •
        ((lowerTriBlockOp R A ∘L upperTriBlockOp R A) ((frameSynthesis R).adjoint u))‖ ≤
      ((p : ℝ) ^ 3 / 4) * τ ^ 2 *
        ((16 * k₂ + 2 * c₂ * l₁ ^ 2) * h ^ (-2 : ℝ) * ‖A u‖ +
          4 * (2 : ℝ) ^ (3 / 4 : ℝ) * (16 * k₂ + 2 * c₂ * l₁ ^ 2) * k₂ * Real.sqrt C_bdry *
            h ^ (-(7 / 2 : ℝ)) * gridMaxNorm u) := by
  intro R A
  have htf := isTightFrame_subdomainRestrict ((isNonOverlappingCover_iff ω_sub).mp hcov).1 hh₀ hh₀
  have hblk := altTri_residual_blockSum_le htf A τ u
  rw [Fintype.card_fin] at hblk
  let B : ℝ :=
    (16 * k₂ + 2 * c₂ * l₁ ^ 2) * h ^ (-2 : ℝ) * ‖A u‖ +
      4 * (2 : ℝ) ^ (3 / 4 : ℝ) * (16 * k₂ + 2 * c₂ * l₁ ^ 2) * k₂ * Real.sqrt C_bdry *
        h ^ (-(7 / 2 : ℝ)) * gridMaxNorm u
  have hsum :
      ∑ α : Fin p, ∑ β : Fin p, ‖A ((R α).adjoint (R α (A ((R β).adjoint (R β u)))))‖ ≤
        (p : ℝ) ^ 2 * B := by
    calc ∑ α : Fin p, ∑ β : Fin p, ‖A ((R α).adjoint (R α (A ((R β).adjoint (R β u)))))‖
        ≤ ∑ _α : Fin p, ∑ _β : Fin p, B :=
          Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦
            altTri_iterated_proj_rpow_le hcov hh₀ hh hl₁ hl₂ hk₂ hc₂ hC hk hc hbdry α β u
      _ = (p : ℝ) ^ 2 * B := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc ‖(-(τ ^ 2 / 4)) •
          ((lowerTriBlockOp R A ∘L upperTriBlockOp R A) ((frameSynthesis R).adjoint u))‖
      ≤ ((p : ℝ) / 4) * τ ^ 2 *
          ∑ α : Fin p, ∑ β : Fin p, ‖A ((R α).adjoint (R α (A ((R β).adjoint (R β u)))))‖ :=
        hblk
    _ ≤ ((p : ℝ) / 4) * τ ^ 2 * ((p : ℝ) ^ 2 * B) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((p : ℝ) ^ 3 / 4) * τ ^ 2 * B := by ring

end GridAltTriScheme

end Papers.arxiv_2206_12143
