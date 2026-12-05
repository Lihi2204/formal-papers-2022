module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingcheng Lu, James D. Baeder,
   "Non-Oscillatory Limited-Time Integration for Conservation Laws and Convection-Diffusion
   Equations", arXiv:2210.14075 (v1), https://arxiv.org/abs/2210.14075. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.CentralUpwind
public import PaperLib.NumericalAnalysis.TimeIntegration.ImplicitTVD
public import PaperLib.NumericalAnalysis.TimeIntegration.SStability

import Mathlib.Analysis.Complex.Trigonometric

/-!
# 1D Limited-DIRK3 Time Integration and Conservation-Law Properties

Formalizes the 1D semi-discrete conservation-law framework, Alexander's 3-stage DIRK3 review
(Prothero–Robinson $S$-stability, strong $S$-stability, $A$/$L$-stability, uniqueness, and
oscillatory stage-2/stage-3 witnesses), the uniform-$\theta$ and `IE-IE-IE` tableaus, and the
spatially-varying 1D `L-DIRK3` scheme from Lu and Baeder (`arXiv:2210.14075v1`, Sections 2, 3,
and 4.1) on canonical Mathlib, `TauCeti`, and `PaperLib` types (`ButcherTableau`,
`Fin N → ℝ`, `ℤ → ℝ`, `rusanovFlux`, `periodicTotalVariation`, `discreteTotalVariation`).

## Main declarations

- **Semi-discrete conservation (Section 2)**: `periodicConservativeRhs`, `twoPointPeriodicFlux`,
  `IsPeriodicSemiDiscreteCL`, `sum_eq_of_isPeriodicSemiDiscreteCL`, `intConservativeRhs`,
  `twoPointIntFlux`, `IsIntSemiDiscreteCL`, `hasDerivAt_sum_Icc_of_isIntSemiDiscreteCL`.
- **DIRK3 review & non-TVD witnesses (Section 3)**: `dirk3Tau2`, `dirk3Nu_paper_cubic`,
  `dirk3Nu_mem_Ioo`, `dirk3Nu_eq_of_mem_Ioo`, `dirk3Beta1_paper_eq`, `dirk3Beta2_paper_eq`,
  `dirk3Weights_sum_eq_one`, `dirk3_protheroRobinson_stability_summary`,
  `isAStable_from_isSStableAt`, `dirk3_isAStable_from_isSStableAt`,
  `dirk3_alexander_uniqueness`, `dirk3Tableau_stage_equations`, `dirk3_negReal_amplification_neg`,
  `dirk3_stage2_backwardStep_not_tvd_fin4`, `dirk3_backwardEulerStep_not_tvd_fin4`,
  `dirk3_stage3_tv_increase_over_stage2_fin4`.
- **Uniform-$\theta$ / `IE-IE-IE` / 1D `L-DIRK3` (Section 4.1)**: `uniformThetaTableau`,
  `ieThreeTableau`, `uniformThetaTableau_one`, `uniformThetaTableau_zero`,
  `uniformThetaTableau_isOrderTwo_iff`, `uniformThetaTableau_isOrderThree_iff`,
  `ieThreeTableau_stage_eq_succ_backwardEuler`, `ieThreeTableau_isAStable`,
  `ieThreeTableau_isLStable_and_stronglySStable`, `ieThreeTableau_periodic_rusanov_tvd_and_bounds`,
  `ieThreeTableau_int_rusanov_tvd_and_bounds`, `ldirk3A21`–`ldirk3A33`, `periodicFaceLimiter`,
  `intFaceLimiter`, `IsPeriodicLDirk3Step`, `IsIntLDirk3Step`, `sum_periodicLDirk3Step_eq`,
  `sum_Icc_intLDirk3Step_sub`, `isPeriodicLDirk3Step_const`,
  `isPeriodicLDirk3Step_uniform_iff_uniformTheta`, `ldirk3_zero_periodic_rusanov_tvd_witness_fin4`,
  `ldirk3_nonuniform_local_limiter_witness_fin4`.

## Source correspondence

`main.tex`: Section 2 (`\eqref{eq:semidiscrete scheme}`),
Section 3 (`\eqref{eq:DIRK3}`; note line 154 prints the subscript $b_3$ for the second weight
$b_2$ used in `\eqref{eq:DIRK3}` and lines 210–226), and Section 4.1 (`\eqref{eq:L-DIRK3}`,
`\eqref{eq:uniform theta}`, `\eqref{eq:IE}`).
-/

public section

namespace Papers.arxiv_2210_14075

open NumericalAnalysis NumericalAnalysis.FiniteVolume
open scoped Topology

/-! ## 1. Conservative Semi-Discrete Systems and Mass Conservation -/

section SemiDiscreteLaws

/-- Periodic conservative semi-discrete RHS `-(fHat v j - fHat v (periodicPrev j)) / dx`. -/
noncomputable def periodicConservativeRhs {N : ℕ} [NeZero N] (dx : ℝ)
    (fHat : (Fin N → ℝ) → Fin N → ℝ) (v : Fin N → ℝ) (j : Fin N) : ℝ :=
  -((fHat v j - fHat v (periodicPrev j)) / dx)
/-- Definitional unfolding of `periodicConservativeRhs`. -/
lemma periodicConservativeRhs_def {N : ℕ} [NeZero N] (dx : ℝ) (fHat : (Fin N → ℝ) → Fin N → ℝ)
    (v : Fin N → ℝ) :
    periodicConservativeRhs dx fHat v = fun j ↦ -((fHat v j - fHat v (periodicPrev j)) / dx) := by
  rfl
/-- Pointwise evaluation of `periodicConservativeRhs`. -/
@[simp, grind =] lemma periodicConservativeRhs_apply {N : ℕ} [NeZero N] (dx : ℝ)
    (fHat : (Fin N → ℝ) → Fin N → ℝ) (v : Fin N → ℝ) (j : Fin N) :
    periodicConservativeRhs dx fHat v j = -((fHat v j - fHat v (periodicPrev j)) / dx) := by rfl

/-- Two-point periodic interface flux operator `v ↦ (j ↦ fHat (v j) (v (periodicNext j)))`. -/
def twoPointPeriodicFlux {N : ℕ} [NeZero N] (fHat : ℝ → ℝ → ℝ) (v : Fin N → ℝ) (j : Fin N) : ℝ :=
  fHat (v j) (v (periodicNext j))
/-- Definitional unfolding of `twoPointPeriodicFlux`. -/
lemma twoPointPeriodicFlux_def {N : ℕ} [NeZero N] (fHat : ℝ → ℝ → ℝ) (v : Fin N → ℝ) :
    twoPointPeriodicFlux fHat v = fun j ↦ fHat (v j) (v (periodicNext j)) := by rfl
/-- Pointwise evaluation of `twoPointPeriodicFlux`. -/
@[simp, grind =] lemma twoPointPeriodicFlux_apply {N : ℕ} [NeZero N] (fHat : ℝ → ℝ → ℝ)
    (v : Fin N → ℝ) (j : Fin N) :
    twoPointPeriodicFlux fHat v j = fHat (v j) (v (periodicNext j)) := by rfl
/-- Constant-state evaluation of `twoPointPeriodicFlux`. -/
theorem twoPointPeriodicFlux_const {N : ℕ} [NeZero N] (fHat : ℝ → ℝ → ℝ) (c : ℝ) (j : Fin N) :
    twoPointPeriodicFlux fHat (fun _ : Fin N ↦ c) j = fHat c c := by rfl
/-- Constant-state consistency of `periodicConservativeRhs` for any step size `dx`. -/
theorem periodicConservativeRhs_twoPoint_const {N : ℕ} [NeZero N] (dx : ℝ)
    (fHat : ℝ → ℝ → ℝ) (c : ℝ) (j : Fin N) :
    periodicConservativeRhs dx (twoPointPeriodicFlux fHat) (fun _ : Fin N ↦ c) j = 0 := by
  simp [periodicConservativeRhs_apply]
/-- Discrete flux telescoping: the periodic spatial sum of `periodicConservativeRhs` vanishes. -/
theorem sum_periodicConservativeRhs {N : ℕ} [NeZero N] (dx : ℝ)
    (fHat : (Fin N → ℝ) → Fin N → ℝ) (v : Fin N → ℝ) :
    ∑ j : Fin N, periodicConservativeRhs dx fHat v j = 0 := by
  simp only [periodicConservativeRhs_apply, Finset.sum_neg_distrib, ← Finset.sum_div,
    Finset.sum_sub_distrib, sum_periodicPrev, sub_self, zero_div, neg_zero]

/-- Periodic conservative semi-discrete ODE system `\eqref{eq:semidiscrete scheme}` on `T`. -/
def IsPeriodicSemiDiscreteCL {N : ℕ} [NeZero N] (dx : ℝ)
    (fHat : (Fin N → ℝ) → Fin N → ℝ) (u : ℝ → Fin N → ℝ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, ∀ j : Fin N, HasDerivAt (fun τ ↦ u τ j) (periodicConservativeRhs dx fHat (u t) j) t
/-- Definitional unfolding of `IsPeriodicSemiDiscreteCL`. -/
lemma isPeriodicSemiDiscreteCL_def {N : ℕ} [NeZero N] (dx : ℝ)
    (fHat : (Fin N → ℝ) → Fin N → ℝ) (u : ℝ → Fin N → ℝ) (T : Set ℝ) :
    IsPeriodicSemiDiscreteCL dx fHat u T =
      (∀ t ∈ T, ∀ j : Fin N,
        HasDerivAt (fun τ ↦ u τ j) (periodicConservativeRhs dx fHat (u t) j) t) := by rfl
/-- Equivalence characterization of `IsPeriodicSemiDiscreteCL`. -/
@[simp, grind =] lemma isPeriodicSemiDiscreteCL_iff {N : ℕ} [NeZero N] {dx : ℝ}
    {fHat : (Fin N → ℝ) → Fin N → ℝ} {u : ℝ → Fin N → ℝ} {T : Set ℝ} :
    IsPeriodicSemiDiscreteCL dx fHat u T ↔
      ∀ t ∈ T, ∀ j : Fin N,
        HasDerivAt (fun τ ↦ u τ j) (periodicConservativeRhs dx fHat (u t) j) t := by rfl
/-- Instantaneous discrete mass conservation for `IsPeriodicSemiDiscreteCL`. -/
theorem hasDerivAt_sum_of_isPeriodicSemiDiscreteCL {N : ℕ} [NeZero N] {dx : ℝ}
    {fHat : (Fin N → ℝ) → Fin N → ℝ} {u : ℝ → Fin N → ℝ} {T : Set ℝ}
    (hu : IsPeriodicSemiDiscreteCL dx fHat u T) {t : ℝ} (ht : t ∈ T) :
    HasDerivAt (fun τ ↦ ∑ j : Fin N, u τ j) 0 t :=
  (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hu t ht j).congr_deriv
    (sum_periodicConservativeRhs dx fHat (u t))
/-- Global discrete mass conservation along convex time intervals for `IsPeriodicSemiDiscreteCL`. -/
theorem sum_eq_of_isPeriodicSemiDiscreteCL {N : ℕ} [NeZero N] {dx : ℝ}
    {fHat : (Fin N → ℝ) → Fin N → ℝ} {u : ℝ → Fin N → ℝ} {T : Set ℝ}
    (hT : Convex ℝ T) (hu : IsPeriodicSemiDiscreteCL dx fHat u T) {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) : ∑ j : Fin N, u b j = ∑ j : Fin N, u a j := by
  have hbnd : ‖(∑ j : Fin N, u b j) - (∑ j : Fin N, u a j)‖ ≤ 0 * ‖b - a‖ :=
    hT.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hasDerivAt_sum_of_isPeriodicSemiDiscreteCL hu ht).hasDerivWithinAt)
      (fun _ _ ↦ by rw [norm_zero]) ha hb
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbnd; exact hbnd
/-- Every constant state is a stationary solution of `IsPeriodicSemiDiscreteCL`. -/
theorem isPeriodicSemiDiscreteCL_const {N : ℕ} [NeZero N] (dx : ℝ)
    (fHat : ℝ → ℝ → ℝ) (c : ℝ) :
    IsPeriodicSemiDiscreteCL dx (twoPointPeriodicFlux fHat)
      (fun _ (_ : Fin N) ↦ c) Set.univ := fun _ _ j ↦ by
  rw [periodicConservativeRhs_twoPoint_const dx]; exact hasDerivAt_const _ c
/-- Non-vacuity check: the linearly growing profile `u(τ) = (τ, τ)` fails the semi-discrete law. -/
theorem not_isPeriodicSemiDiscreteCL_id (dx : ℝ) (fHat : ℝ → ℝ → ℝ) :
    ¬ IsPeriodicSemiDiscreteCL dx (twoPointPeriodicFlux fHat)
        (fun τ (_ : Fin 2) ↦ τ) Set.univ := fun hu ↦ by
  have h0 := hu 0 (Set.mem_univ 0) 0
  rw [periodicConservativeRhs_twoPoint_const dx fHat 0 0] at h0
  exact one_ne_zero ((hasDerivAt_id (0 : ℝ)).unique h0)

/-- Integer-grid conservative semi-discrete RHS `-(fHat v j - fHat v (j - 1)) / dx`. -/
noncomputable def intConservativeRhs (dx : ℝ) (fHat : (ℤ → ℝ) → ℤ → ℝ)
    (v : ℤ → ℝ) (j : ℤ) : ℝ := -((fHat v j - fHat v (j - 1)) / dx)
/-- Definitional unfolding of `intConservativeRhs`. -/
lemma intConservativeRhs_def (dx : ℝ) (fHat : (ℤ → ℝ) → ℤ → ℝ) (v : ℤ → ℝ) :
    intConservativeRhs dx fHat v = fun j ↦ -((fHat v j - fHat v (j - 1)) / dx) := by rfl
/-- Pointwise evaluation of `intConservativeRhs`. -/
@[simp, grind =] lemma intConservativeRhs_apply (dx : ℝ) (fHat : (ℤ → ℝ) → ℤ → ℝ) (v : ℤ → ℝ)
    (j : ℤ) : intConservativeRhs dx fHat v j = -((fHat v j - fHat v (j - 1)) / dx) := by rfl
/-- Two-point integer-grid interface flux operator `v ↦ (j ↦ fHat (v j) (v (j + 1)))`. -/
def twoPointIntFlux (fHat : ℝ → ℝ → ℝ) (v : ℤ → ℝ) (j : ℤ) : ℝ := fHat (v j) (v (j + 1))
/-- Definitional unfolding of `twoPointIntFlux`. -/
lemma twoPointIntFlux_def (fHat : ℝ → ℝ → ℝ) (v : ℤ → ℝ) :
    twoPointIntFlux fHat v = fun j ↦ fHat (v j) (v (j + 1)) := by rfl
/-- Pointwise evaluation of `twoPointIntFlux`. -/
@[simp, grind =] lemma twoPointIntFlux_apply (fHat : ℝ → ℝ → ℝ) (v : ℤ → ℝ) (j : ℤ) :
    twoPointIntFlux fHat v j = fHat (v j) (v (j + 1)) := by rfl
/-- Flux telescoping on any integer cell interval `[jMin, jMax]`. -/
theorem sum_Icc_intConservativeRhs (dx : ℝ) (fHat : (ℤ → ℝ) → ℤ → ℝ) (v : ℤ → ℝ)
    {jMin jMax : ℤ} (h : jMin ≤ jMax) :
    ∑ j ∈ Finset.Icc jMin jMax, intConservativeRhs dx fHat v j =
      -((fHat v jMax - fHat v (jMin - 1)) / dx) := by
  simp only [intConservativeRhs_apply, Finset.sum_neg_distrib, ← Finset.sum_div]
  rw [sum_Icc_sub_pred_int (F := fHat v) h]

/-- Integer-grid conservative semi-discrete ODE system on `T : Set ℝ`. -/
def IsIntSemiDiscreteCL (dx : ℝ) (fHat : (ℤ → ℝ) → ℤ → ℝ) (u : ℝ → ℤ → ℝ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, ∀ j : ℤ, HasDerivAt (fun τ ↦ u τ j) (intConservativeRhs dx fHat (u t) j) t
/-- Definitional unfolding of `IsIntSemiDiscreteCL`. -/
lemma isIntSemiDiscreteCL_def (dx : ℝ) (fHat : (ℤ → ℝ) → ℤ → ℝ) (u : ℝ → ℤ → ℝ) (T : Set ℝ) :
    IsIntSemiDiscreteCL dx fHat u T =
      (∀ t ∈ T, ∀ j : ℤ,
        HasDerivAt (fun τ ↦ u τ j) (intConservativeRhs dx fHat (u t) j) t) := by rfl
/-- Equivalence characterization of `IsIntSemiDiscreteCL`. -/
@[simp, grind =] lemma isIntSemiDiscreteCL_iff {dx : ℝ}
    {fHat : (ℤ → ℝ) → ℤ → ℝ} {u : ℝ → ℤ → ℝ} {T : Set ℝ} :
    IsIntSemiDiscreteCL dx fHat u T ↔
      ∀ t ∈ T, ∀ j : ℤ,
        HasDerivAt (fun τ ↦ u τ j) (intConservativeRhs dx fHat (u t) j) t := by rfl
/-- Discrete integral-balance rate on `[jMin, jMax]` for `IsIntSemiDiscreteCL`. -/
theorem hasDerivAt_sum_Icc_of_isIntSemiDiscreteCL {dx : ℝ}
    {fHat : (ℤ → ℝ) → ℤ → ℝ} {u : ℝ → ℤ → ℝ} {T : Set ℝ}
    (hu : IsIntSemiDiscreteCL dx fHat u T) {t : ℝ} (ht : t ∈ T) {jMin jMax : ℤ} (h : jMin ≤ jMax) :
    HasDerivAt (fun τ ↦ ∑ j ∈ Finset.Icc jMin jMax, u τ j)
      (-((fHat (u t) jMax - fHat (u t) (jMin - 1)) / dx)) t :=
  (HasDerivAt.fun_sum (u := Finset.Icc jMin jMax) fun j _ ↦ hu t ht j).congr_deriv
    (sum_Icc_intConservativeRhs dx fHat (u t) h)

end SemiDiscreteLaws

/-! ## 2. Alexander DIRK3 Review: Parameters, $S$-Stability, and Oscillatory Witnesses -/

section Dirk3Analysis

/-- Second stage abscissa `τ₂ = (1 + α) / 2` of Alexander's 3-stage DIRK3 tableau. -/
noncomputable def dirk3Tau2 : ℝ := (1 + dirk3Nu) / 2
/-- Definitional unfolding of `dirk3Tau2`. -/
lemma dirk3Tau2_def : dirk3Tau2 = (1 + dirk3Nu) / 2 := by rfl
/-- `dirk3Tau2 ∈ (1 / 2, 1)`. -/
theorem dirk3Tau2_mem_Ioo : dirk3Tau2 ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
  ⟨by rw [dirk3Tau2_def]; linarith [dirk3Nu_mem_Icc.1],
   by rw [dirk3Tau2_def]; linarith [dirk3Nu_mem_Icc.2]⟩
/-- Strict positivity `0 < τ₂ - α`. -/
theorem dirk3Tau2_sub_dirk3Nu_pos : 0 < dirk3Tau2 - dirk3Nu := by
  rw [dirk3Tau2_def]; linarith [dirk3Nu_mem_Icc.2]
/-- Strict positivity `0 < 1 - τ₂`. -/
theorem one_sub_dirk3Tau2_pos : 0 < 1 - dirk3Tau2 := by
  rw [dirk3Tau2_def]; linarith [dirk3Nu_mem_Icc.2]
/-- Algebraic identity `τ₂ - α = (1 - α) / 2`. -/
theorem dirk3Tau2_sub_dirk3Nu_eq : dirk3Tau2 - dirk3Nu = (1 - dirk3Nu) / 2 := by
  rw [dirk3Tau2_def]; ring
/-- Algebraic identity `1 - τ₂ = (1 - α) / 2`. -/
theorem one_sub_dirk3Tau2_eq : 1 - dirk3Tau2 = (1 - dirk3Nu) / 2 := by rw [dirk3Tau2_def]; ring
/-- Defining cubic `α³ - 3 α² + (3/2) α - 1/6 = 0` from Section 3 (`main.tex:149`). -/
theorem dirk3Nu_paper_cubic :
    dirk3Nu ^ 3 - 3 * dirk3Nu ^ 2 + (3 / 2 : ℝ) * dirk3Nu - 1 / 6 = 0 := by
  linear_combination (1 / 6 : ℝ) * dirk3Nu_poly
/-- Location `α ∈ (1/6, 1/2)` stated in Section 3 (`main.tex:149`). -/
theorem dirk3Nu_mem_Ioo : dirk3Nu ∈ Set.Ioo (1 / 6 : ℝ) (1 / 2) :=
  ⟨by linarith [dirk3Nu_gt], by linarith [dirk3Nu_lt]⟩
/-- Uniqueness of `dirk3Nu` as the sole root of `x³ - 3x² + (3/2)x - 1/6 = 0` in `(1/6, 1/2)`. -/
theorem dirk3Nu_eq_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (1 / 6 : ℝ) (1 / 2))
    (hpoly : x ^ 3 - 3 * x ^ 2 + (3 / 2 : ℝ) * x - 1 / 6 = 0) : x = dirk3Nu := by
  have h6 : 6 * x ^ 3 - 18 * x ^ 2 + 9 * x - 1 = 0 := by linear_combination 6 * hpoly
  have h13 : 1 / 3 ≤ x := by
    by_contra hlt; push Not at hlt; set u := 6 * x - 1
    have hu0 : 0 ≤ u := by dsimp [u]; linarith [hx.1]
    have hu1 : 0 < 1 - u := by dsimp [u]; linarith
    have hid : 36 * (6 * x ^ 3 - 18 * x ^ 2 + 9 * x - 1) =
        u ^ 3 + 15 * u * (1 - u) + 6 * u + 1 := by dsimp [u]; ring
    have hpos : 0 < u ^ 3 + 15 * u * (1 - u) + 6 * u + 1 := by positivity
    linarith
  exact dirk3Nu_eq_of_mem_Icc ⟨h13, hx.2.le⟩ h6
/-- Closed-form weight `b₁ = -(6 α² - 16 α + 1) / 4` (`main.tex:153`). -/
theorem dirk3Beta1_paper_eq :
    dirk3Beta1 = -((6 * dirk3Nu ^ 2 - 16 * dirk3Nu + 1) / 4) := by rw [dirk3Beta1_def]; ring
/-- Closed-form weight `b₂ = (6 α² - 20 α + 5) / 4` (`main.tex:144–154`). -/
theorem dirk3Beta2_paper_eq :
    dirk3Beta2 = (6 * dirk3Nu ^ 2 - 20 * dirk3Nu + 5) / 4 := by rw [dirk3Beta2_def]; ring
/-- Order-1 weight sum `b₁ + b₂ + α = 1`. -/
theorem dirk3Weights_sum_eq_one : dirk3Beta1 + dirk3Beta2 + dirk3Nu = 1 := by
  rw [dirk3Beta1_def, dirk3Beta2_def]; ring
/-- Negative backward-step coefficient `τ₂ - 2 α < 0` driving Section 3's stage-2 analysis. -/
theorem dirk3Tau2_sub_two_mul_dirk3Nu_neg : dirk3Tau2 - 2 * dirk3Nu < 0 := by
  rw [dirk3Tau2_def]; linarith [dirk3Nu_gt]

/-- **Section 3 Prothero–Robinson Stability Summary for Alexander's DIRK3**:
`dirk3Tableau` is pointwise $S$-stable on $C^2$ forcing (`IsSStableAt`), strongly $S$-stable
(`IsStronglySStable`), $A$-stable (`IsAStable`), and $L$-stable (`IsLStable`), while uniform
`y_n`-independent `IsSStable` fails via the nonzero Prothero–Robinson defect obstruction. -/
theorem dirk3_protheroRobinson_stability_summary :
    dirk3Tableau.IsSStableAt ∧ dirk3Tableau.IsStronglySStable ∧
      dirk3Tableau.IsAStable ∧ dirk3Tableau.IsLStable ∧ ¬ dirk3Tableau.IsSStable :=
  ⟨dirk3Tableau_isSStableAt, dirk3Tableau_isStronglySStable, dirk3Tableau_isAStable,
    dirk3Tableau_isLStable, not_isSStable_dirk3Tableau⟩

/-- **Section 3 Implication ($S$-stability $\Rightarrow$ $A$-stability via $g \equiv 0$,
`main.tex:175`)**: for any Butcher tableau `T` with nonsingular stability pencil on the imaginary
axis, pointwise $S$-stability `IsSStableAt` (taking homogeneous forcing `g ≡ 0`) implies
`T.IsAStable`, instantiated directly for `dirk3Tableau`. -/
theorem isAStable_from_isSStableAt {s : ℕ} {T : ButcherTableau s} (hS : T.IsSStableAt)
    (hdet : ∀ z : ℂ, z.re = 0 → (T.stabilityPencil z).det ≠ 0) : T.IsAStable :=
  ButcherTableau.isAStable_of_isSStableAt hS hdet

/-- Direct specialization of `isAStable_from_isSStableAt` to `dirk3Tableau`. -/
theorem dirk3_isAStable_from_isSStableAt : dirk3Tableau.IsAStable :=
  isAStable_from_isSStableAt dirk3Tableau_isSStableAt fun z hz ↦ by
    rw [det_dirk3Tableau_stabilityPencil]
    refine pow_ne_zero 3 fun h0 ↦ ?_
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, hz, mul_zero, zero_mul, sub_zero, Complex.zero_re] at hre
    norm_num at hre

/-- **Section 3 Alexander DIRK3 Uniqueness (`main.tex:157`, Alexander 1977)**:
any 3-stage, order-3, stiffly accurate, node-consistent, $S$-stable (on $C^2$ forcing)
diagonally implicit RK tableau with constant diagonal `α` equals `dirk3Tableau` with
`α = dirk3Nu`. -/
theorem dirk3_alexander_uniqueness {T : ButcherTableau 3} {α : ℝ}
    (hDIRK : T.IsDiagonallyImplicit) (hdiag : ∀ i : Fin 3, T.matrix i i = α)
    (hSA : T.IsStifflyAccurate) (hNC : T.IsNodeConsistent) (hO3 : T.IsOrderThree)
    (hS : T.IsSStableAt) :
    α = dirk3Nu ∧ T = dirk3Tableau := by
  have hdet : ∀ z : ℂ, z.re = 0 → (T.stabilityPencil z).det ≠ 0 := fun z hz ↦ by
    have hdet_eq : (T.stabilityPencil z).det = (1 - (α : ℂ) * z) ^ 3 := by
      rw [Matrix.det_fin_three]
      simp only [ButcherTableau.stabilityPencil_apply, Matrix.one_apply, Fin.isValue,
        hdiag 0, hdiag 1, hdiag 2, hDIRK 0 1 (by decide), hDIRK 0 2 (by decide),
        hDIRK 1 2 (by decide)]
      norm_num; ring
    rw [hdet_eq]
    refine pow_ne_zero 3 fun h0 ↦ ?_
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, hz, mul_zero, zero_mul, sub_zero, Complex.zero_re] at hre
    norm_num at hre
  exact alexander_dirk3_uniqueness hDIRK hdiag hSA hNC hO3 (isAStable_from_isSStableAt hS hdet)

/-- Algebraic stage decomposition of Alexander's DIRK3 scheme (`main.tex:177–188`). -/
theorem dirk3Tableau_stage_equations {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : V → V} {dt : ℝ} {u₀ : V} {U : Fin 3 → V}
    (hU : dirk3Tableau.IsStageSolution L dt u₀ U) :
    U 0 = u₀ + (dirk3Nu * dt) • L (U 0) ∧
      U 1 = U 0 + ((dirk3Tau2 - 2 * dirk3Nu) * dt) • L (U 0) + (dirk3Nu * dt) • L (U 1) ∧
      U 2 = u₀ + (dirk3Beta1 * dt) • L (U 0) + (dirk3Beta2 * dt) • L (U 1) +
        (dirk3Nu * dt) • L (U 2) ∧ dirk3Tableau.stageOut L dt u₀ U = U 2 := by
  have h := ButcherTableau.isStageSolution_iff_forall.mp hU
  have h0 : U 0 = u₀ + (dirk3Nu * dt) • L (U 0) := by
    have hi := (h 0).symm; rw [Fin.sum_univ_three] at hi
    simpa [dirk3Tableau_matrix_zero_zero, dirk3Tableau_matrix_zero_one,
      dirk3Tableau_matrix_zero_two, smul_smul, mul_comm] using hi
  have h1_raw : U 1 = u₀ + ((dirk3Tau2 - dirk3Nu) * dt) • L (U 0) + (dirk3Nu * dt) • L (U 1) := by
    have hi := (h 1).symm; rw [Fin.sum_univ_three] at hi
    simp only [dirk3Tableau_matrix_one_zero, dirk3Tableau_matrix_one_one,
      dirk3Tableau_matrix_one_two, zero_smul, add_zero, smul_add, smul_smul] at hi
    rw [dirk3Tau2_sub_dirk3Nu_eq]; nth_rw 1 [hi]; simp only [mul_comm dt]; abel
  have h1 : U 1 = U 0 + ((dirk3Tau2 - 2 * dirk3Nu) * dt) • L (U 0) + (dirk3Nu * dt) • L (U 1) := by
    have hs : U 0 + ((dirk3Tau2 - 2 * dirk3Nu) * dt) • L (U 0) =
        u₀ + ((dirk3Tau2 - dirk3Nu) * dt) • L (U 0) := by
      nth_rw 1 [h0]; rw [add_assoc, ← add_smul]; congr 2; ring
    rw [hs]; exact h1_raw
  have h2 : U 2 = u₀ + (dirk3Beta1 * dt) • L (U 0) + (dirk3Beta2 * dt) • L (U 1) +
      (dirk3Nu * dt) • L (U 2) := by
    have hi := (h 2).symm; rw [Fin.sum_univ_three] at hi
    simp only [dirk3Tableau_matrix_two_zero, dirk3Tableau_matrix_two_one,
      dirk3Tableau_matrix_two_two, smul_add, smul_smul] at hi
    nth_rw 1 [hi]; simp only [mul_comm dt]; abel
  exact ⟨h0, h1, h2, dirk3Tableau.stageOut_eq_last_of_isStageSolution
    dirk3Tableau_isStifflyAccurate hU⟩

/-- For every negative real eigenvalue `-h` (`h ≥ 3`), the DIRK3 stability function is `< 0`. -/
theorem dirk3_negReal_amplification_neg {h : ℝ} (hh : 3 ≤ h) :
    (dirk3Tableau.stabilityFunction (-(h : ℂ))).re < 0 ∧
      (dirk3Tableau.stabilityFunction (-(h : ℂ))).im = 0 := by
  have hden_pos : 0 < 1 + dirk3Nu * h := by nlinarith [dirk3Nu_pos]
  have hz_ne : 1 - (dirk3Nu : ℂ) * (-(h : ℂ)) ≠ 0 := by
    rw [show (1 : ℂ) - (dirk3Nu : ℂ) * (-(h : ℂ)) = ((1 + dirk3Nu * h : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr hden_pos.ne'
  set numR := 1 - (1 - 3 * dirk3Nu) * h + (3 * dirk3Nu ^ 2 - 3 * dirk3Nu + 1 / 2) * h ^ 2
  have hstab : dirk3Tableau.stabilityFunction (-(h : ℂ)) =
      ((numR / (1 + dirk3Nu * h) ^ 3 : ℝ) : ℂ) := by
    rw [dirk3Tableau_stabilityFunction hz_ne]; push_cast [numR]; ring
  have hnu_lo : (0.4358665 : ℝ) < dirk3Nu := lt_trans (by norm_num) dirk3Nu_gt
  have hnu_hi : dirk3Nu < (0.4358666 : ℝ) := lt_trans dirk3Nu_lt (by norm_num)
  have hnu2_lo : (0.4358665 : ℝ) ^ 2 < dirk3Nu ^ 2 := by nlinarith
  have hnu2_hi : dirk3Nu ^ 2 < (0.4358666 : ℝ) ^ 2 := by nlinarith
  have hc1 : 18 * dirk3Nu ^ 2 - 15 * dirk3Nu + 2 < 0 := by linarith
  have hc2 : 3 * dirk3Nu ^ 2 - 3 * dirk3Nu + 1 / 2 < 0 := by linarith
  set t := h - 3; have ht : 0 ≤ t := sub_nonneg.mpr hh
  have hid : numR = (27 * dirk3Nu ^ 2 - 18 * dirk3Nu + 5 / 2) +
      (18 * dirk3Nu ^ 2 - 15 * dirk3Nu + 2) * t +
      (3 * dirk3Nu ^ 2 - 3 * dirk3Nu + 1 / 2) * t ^ 2 := by dsimp [numR, t]; ring
  have hnum_neg : numR < 0 := by
    rw [hid]; linarith [mul_nonpos_of_nonpos_of_nonneg hc1.le ht,
      mul_nonpos_of_nonpos_of_nonneg hc2.le (sq_nonneg t),
      show 27 * dirk3Nu ^ 2 - 18 * dirk3Nu + 5 / 2 < 0 by linarith]
  rw [hstab, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨div_neg_of_neg_of_pos hnum_neg (pow_pos hden_pos 3), rfl⟩

/-- First-order upwind identity for unit-speed Rusanov flux `rusanovFlux id 1` on `dx = 1`. -/
theorem periodicConservativeRhs_rusanov_id_one {N : ℕ} [NeZero N] (v : Fin N → ℝ) (j : Fin N) :
    periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1)) v j =
      v (periodicPrev j) - v j := by
  rw [periodicConservativeRhs_apply, twoPointPeriodicFlux_apply, twoPointPeriodicFlux_apply,
    rusanovFlux_def, rusanovFlux_def, periodicNext_periodicPrev]; dsimp only [id_eq]; ring
private lemma pNext {N : ℕ} [NeZero N] (j k : Fin N) (h : (j.1 + 1) % N = k.1 := by decide) :
    periodicNext j = k := Fin.ext ((periodicNext_val j).trans h)
private lemma pPrev {N : ℕ} [NeZero N] (j k : Fin N) (h : (j.1 + N - 1) % N = k.1 := by decide) :
    periodicPrev j = k := Fin.ext ((periodicPrev_val j).trans h)
private lemma periodicTotalVariation_fin4 (v : Fin 4 → ℝ) :
    periodicTotalVariation v = |v 1 - v 0| + |v 2 - v 1| + |v 3 - v 2| + |v 0 - v 3| := by
  rw [periodicTotalVariation_def, Fin.sum_univ_four,
    pNext (0 : Fin 4) 1, pNext (1 : Fin 4) 2, pNext (2 : Fin 4) 3, pNext (3 : Fin 4) 0]
private noncomputable def be4Inv (c : ℝ) (y : Fin 4 → ℝ) (j : Fin 4) : ℝ :=
  ((1 + c) ^ 3 * y j + c * (1 + c) ^ 2 * y (periodicPrev j) +
    c ^ 2 * (1 + c) * y (periodicPrev (periodicPrev j)) +
    c ^ 3 * y (periodicPrev (periodicPrev (periodicPrev j)))) / ((1 + c) ^ 4 - c ^ 4)
private lemma be4Inv_denom_pos {c : ℝ} (hc : 0 ≤ c) : 0 < (1 + c) ^ 4 - c ^ 4 := by
  nlinarith [pow_pos (by linarith : 0 < 1 + c) 3]
private lemma be4Inv_apply_fin4 (c : ℝ) (y : Fin 4 → ℝ) :
    let D := (1 + c) ^ 4 - c ^ 4
    be4Inv c y 0 = ((1 + c) ^ 3 * y 0 + c * (1 + c) ^ 2 * y 3 +
        c ^ 2 * (1 + c) * y 2 + c ^ 3 * y 1) / D ∧
      be4Inv c y 1 = ((1 + c) ^ 3 * y 1 + c * (1 + c) ^ 2 * y 0 +
        c ^ 2 * (1 + c) * y 3 + c ^ 3 * y 2) / D ∧
      be4Inv c y 2 = ((1 + c) ^ 3 * y 2 + c * (1 + c) ^ 2 * y 1 +
        c ^ 2 * (1 + c) * y 0 + c ^ 3 * y 3) / D ∧
      be4Inv c y 3 = ((1 + c) ^ 3 * y 3 + c * (1 + c) ^ 2 * y 2 +
        c ^ 2 * (1 + c) * y 1 + c ^ 3 * y 0) / D := by
  simp only [be4Inv, periodicPrev_def]; exact ⟨rfl, rfl, rfl, rfl⟩
private lemma be4Inv_spec {c : ℝ} (hc : 0 ≤ c) (y : Fin 4 → ℝ) :
    let L := periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))
    be4Inv c y = y + c • L (be4Inv c y) := by
  intro L; have hD : (1 + c) ^ 4 - c ^ 4 ≠ 0 := (be4Inv_denom_pos hc).ne'
  obtain ⟨h0, h1, h2, h3⟩ := be4Inv_apply_fin4 c y; ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, L, periodicConservativeRhs_rusanov_id_one]
  fin_cases j <;> dsimp
  · rw [pPrev (0 : Fin 4) 3, h0, h3]; field_simp [hD]; ring
  · rw [pPrev (1 : Fin 4) 0, h1, h0]; field_simp [hD]; ring
  · rw [pPrev (2 : Fin 4) 1, h2, h1]; field_simp [hD]; ring
  · rw [pPrev (3 : Fin 4) 2, h3, h2]; field_simp [hD]; ring
private lemma dirk3_fin4_stage_solution {dt : ℝ} (hdt : 0 < dt) (u : Fin 4 → ℝ) :
    let L := periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))
    let c := dirk3Nu * dt; let U0 := be4Inv c u
    let rhs1 := u + ((dirk3Tau2 - dirk3Nu) * dt) • L U0; let U1 := be4Inv c rhs1
    let rhs2 := u + (dirk3Beta1 * dt) • L U0 + (dirk3Beta2 * dt) • L U1; let U2 := be4Inv c rhs2
    let U : Fin 3 → Fin 4 → ℝ := fun i ↦ if i = 0 then U0 else if i = 1 then U1 else U2
    dirk3Tableau.IsStageSolution L dt u U ∧
      U1 = (U0 + ((dirk3Tau2 - 2 * dirk3Nu) * dt) • L U0) + (dirk3Nu * dt) • L U1 := by
  intro L c U0 rhs1 U1 rhs2 U2 U; have hc_pos : 0 ≤ c := (mul_pos dirk3Nu_pos hdt).le
  have hU0_eq : U0 = u + c • L U0 := be4Inv_spec hc_pos u
  have hU1_eq : U1 = rhs1 + c • L U1 := be4Inv_spec hc_pos rhs1
  have hU2_eq : U2 = rhs2 + c • L U2 := be4Inv_spec hc_pos rhs2
  refine ⟨?_, ?_⟩
  · rw [ButcherTableau.isStageSolution_iff_forall]; intro i; rw [Fin.sum_univ_three]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      dirk3Tableau_matrix_zero_zero, dirk3Tableau_matrix_zero_one, dirk3Tableau_matrix_zero_two,
      dirk3Tableau_matrix_one_zero, dirk3Tableau_matrix_one_one, dirk3Tableau_matrix_one_two,
      dirk3Tableau_matrix_two_zero, dirk3Tableau_matrix_two_one, dirk3Tableau_matrix_two_two,
      zero_smul, add_zero, U, ↓reduceIte, Fin.reduceEq]
    · rw [smul_smul, mul_comm dt dirk3Nu]; exact hU0_eq.symm
    · rw [← dirk3Tau2_sub_dirk3Nu_eq, smul_add, smul_smul, smul_smul, mul_comm dt, mul_comm dt,
        ← add_assoc]; exact hU1_eq.symm
    · rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, mul_comm dt dirk3Beta1,
        mul_comm dt dirk3Beta2, mul_comm dt dirk3Nu, ← add_assoc, ← add_assoc]; exact hU2_eq.symm
  · have hsplit : rhs1 = U0 + ((dirk3Tau2 - 2 * dirk3Nu) * dt) • L U0 := by
      dsimp only [rhs1]; nth_rw 2 [hU0_eq]; rw [add_assoc, ← add_smul]; congr 2; dsimp [c]; ring
    rw [← hsplit]; exact hU1_eq

/-- **Stage-2 Backward-Step Non-TVD Witness on `Fin 4`** (`main.tex:182–189`). -/
theorem dirk3_stage2_backwardStep_not_tvd_fin4 {dt : ℝ} (hdt : 0 < dt) :
    let u : Fin 4 → ℝ := ![1, 0, 0, 0]
    let L := periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))
    ∃ U : Fin 3 → Fin 4 → ℝ, dirk3Tableau.IsStageSolution L dt u U ∧
      let wBack : Fin 4 → ℝ := U 0 + ((dirk3Tau2 - 2 * dirk3Nu) * dt) • L (U 0)
      U 1 = wBack + (dirk3Nu * dt) • L (U 1) ∧
      periodicTotalVariation (U 0) < periodicTotalVariation wBack ∧
      wBack 3 < U 0 3 ∧ U 0 0 < wBack 0 := by
  intro u L; obtain ⟨hstage, hw_step⟩ := dirk3_fin4_stage_solution hdt u
  set c := dirk3Nu * dt; have hc_pos : 0 < c := mul_pos dirk3Nu_pos hdt
  set U0 := be4Inv c u; set rhs1 := u + ((dirk3Tau2 - dirk3Nu) * dt) • L U0; set U1 := be4Inv c rhs1
  set rhs2 := u + (dirk3Beta1 * dt) • L U0 + (dirk3Beta2 * dt) • L U1; set U2 := be4Inv c rhs2
  let U : Fin 3 → Fin 4 → ℝ := fun i ↦ if i = 0 then U0 else if i = 1 then U1 else U2
  have hU0_eq : U 0 = U0 := by simp [U]
  have hU1_eq : U 1 = U1 := by simp [U]
  refine ⟨U, hstage, ?_⟩; dsimp only
  set wBack : Fin 4 → ℝ := U 0 + ((dirk3Tau2 - 2 * dirk3Nu) * dt) • L (U 0)
  have hw_eq : U 1 = wBack + (dirk3Nu * dt) • L (U 1) := by
    simpa [U, wBack, hU0_eq, hU1_eq] using hw_step
  set D := (1 + c) ^ 4 - c ^ 4; have hD_pos : 0 < D := be4Inv_denom_pos hc_pos.le
  set e := (2 * dirk3Nu - dirk3Tau2) * dt
  have he_pos : 0 < e := mul_pos (by linarith [dirk3Tau2_sub_two_mul_dirk3Nu_neg]) hdt
  have hce_pos : 0 < c - e := by
    rw [show c - e = ((1 - dirk3Nu) / 2) * dt by dsimp [c, e]; rw [dirk3Tau2_def]; ring]
    exact mul_pos (by linarith [dirk3Nu_mem_Icc.2]) hdt
  obtain ⟨hb0, hb1, hb2, hb3⟩ := be4Inv_apply_fin4 c u
  have hU0_0 : U 0 0 = (1 + c) ^ 3 / D := by rw [hU0_eq]; simp [U0, hb0, u, D]
  have hU0_1 : U 0 1 = c * (1 + c) ^ 2 / D := by rw [hU0_eq]; simp [U0, hb1, u, D]
  have hU0_2 : U 0 2 = c ^ 2 * (1 + c) / D := by rw [hU0_eq]; simp [U0, hb2, u, D]
  have hU0_3 : U 0 3 = c ^ 3 / D := by rw [hU0_eq]; simp [U0, hb3, u, D]
  have hw_comp : ∀ j : Fin 4, wBack j = U 0 j - e * (U 0 (periodicPrev j) - U 0 j) := fun j ↦ by
    dsimp only [wBack]; rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    dsimp only [L]; rw [periodicConservativeRhs_rusanov_id_one]; dsimp only [e]; ring
  have hw0 : wBack 0 = ((1 + c) ^ 3 + e * ((1 + c) ^ 3 - c ^ 3)) / D := by
    rw [hw_comp 0, pPrev (0 : Fin 4) 3, hU0_0, hU0_3]; ring
  have hw1 : wBack 1 = ((c - e) * (1 + c) ^ 2) / D := by
    rw [hw_comp 1, pPrev (1 : Fin 4) 0, hU0_1, hU0_0]; ring
  have hw2 : wBack 2 = ((c - e) * c * (1 + c)) / D := by
    rw [hw_comp 2, pPrev (2 : Fin 4) 1, hU0_2, hU0_1]; ring
  have hw3 : wBack 3 = ((c - e) * c ^ 2) / D := by
    rw [hw_comp 3, pPrev (3 : Fin 4) 2, hU0_3, hU0_2]; ring
  have hop_ge : c ≤ 1 + c := by linarith
  have hU0_order : U 0 3 ≤ U 0 2 ∧ U 0 2 ≤ U 0 1 ∧ U 0 1 ≤ U 0 0 := by
    have h32 : c ^ 3 ≤ c ^ 2 * (1 + c) := by nlinarith only [sq_nonneg c, hop_ge]
    have h21 : c ^ 2 * (1 + c) ≤ c * (1 + c) ^ 2 := by nlinarith only [hc_pos, hop_ge]
    have h10 : c * (1 + c) ^ 2 ≤ (1 + c) ^ 3 := by nlinarith only [sq_nonneg (1 + c), hop_ge]
    rw [hU0_0, hU0_1, hU0_2, hU0_3]
    exact ⟨div_le_div_of_nonneg_right h32 hD_pos.le, div_le_div_of_nonneg_right h21 hD_pos.le,
      div_le_div_of_nonneg_right h10 hD_pos.le⟩
  have hw_order : wBack 3 ≤ wBack 2 ∧ wBack 2 ≤ wBack 1 ∧ wBack 1 ≤ wBack 0 := by
    have hsub : 0 ≤ (1 + c) ^ 3 - c ^ 3 := sub_nonneg.mpr (pow_le_pow_left₀ hc_pos.le hop_ge 3)
    have hw32 : (c - e) * c ^ 2 ≤ (c - e) * c * (1 + c) := by nlinarith only [hc_pos, hce_pos]
    have hw21 : (c - e) * c * (1 + c) ≤ (c - e) * (1 + c) ^ 2 := by
      nlinarith only [hc_pos, hce_pos]
    have hw10 : (c - e) * (1 + c) ^ 2 ≤ (1 + c) ^ 3 + e * ((1 + c) ^ 3 - c ^ 3) := by
      nlinarith only [sq_nonneg (1 + c), he_pos, hsub]
    rw [hw0, hw1, hw2, hw3]
    exact ⟨div_le_div_of_nonneg_right hw32 hD_pos.le, div_le_div_of_nonneg_right hw21 hD_pos.le,
      div_le_div_of_nonneg_right hw10 hD_pos.le⟩
  have htv_dec : ∀ {v : Fin 4 → ℝ}, v 3 ≤ v 2 ∧ v 2 ≤ v 1 ∧ v 1 ≤ v 0 →
      periodicTotalVariation v = 2 * (v 0 - v 3) := fun h ↦ by
    rw [periodicTotalVariation_fin4, abs_of_nonpos (sub_nonpos.mpr h.2.2),
      abs_of_nonpos (sub_nonpos.mpr h.2.1), abs_of_nonpos (sub_nonpos.mpr h.1),
      abs_of_nonneg (sub_nonneg.mpr (h.1.trans (h.2.1.trans h.2.2)))]; ring
  have htv_U0 := htv_dec hU0_order; have htv_w := htv_dec hw_order
  have hw3_lt : wBack 3 < U 0 3 := by
    rw [hw3, hU0_3]
    exact div_lt_div_of_pos_right (by nlinarith only [he_pos, pow_pos hc_pos 2]) hD_pos
  have hw0_gt : U 0 0 < wBack 0 := by
    have hsub : 0 < (1 + c) ^ 3 - c ^ 3 :=
      sub_pos.mpr (pow_lt_pow_left₀ (by linarith) hc_pos.le (by decide))
    rw [hw0, hU0_0]; exact div_lt_div_of_pos_right (by nlinarith only [he_pos, hsub]) hD_pos
  exact ⟨hw_eq, by linarith, hw3_lt, hw0_gt⟩

/-- **Unconditional Backward-Step Non-TVD Witness on `Fin 4`** (`main.tex:189`). -/
theorem dirk3_backwardEulerStep_not_tvd_fin4 {dt : ℝ} (hdt : 0 < dt) :
    let u : Fin 4 → ℝ := ![1, 0, 0, 0]
    let L := periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))
    let w := forwardEulerStep L ((dirk3Tau2 - 2 * dirk3Nu) * dt) u
    periodicTotalVariation u < periodicTotalVariation w ∧ w 1 < 0 ∧ 1 < w 0 := by
  intro u L w; set e := (2 * dirk3Nu - dirk3Tau2) * dt
  have he_pos : 0 < e := mul_pos (by linarith [dirk3Tau2_sub_two_mul_dirk3Nu_neg]) hdt
  have hcomp : ∀ j : Fin 4, w j = u j + ((dirk3Tau2 - 2 * dirk3Nu) * dt) *
      (u (periodicPrev j) - u j) := fun j ↦ by
    dsimp only [w]; rw [forwardEulerStep_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    dsimp only [L]; rw [periodicConservativeRhs_rusanov_id_one]
  have hw0 : w 0 = 1 + e := by rw [hcomp 0, pPrev (0 : Fin 4) 3]; dsimp [u, e]; ring
  have hw1 : w 1 = -e := by rw [hcomp 1, pPrev (1 : Fin 4) 0]; dsimp [u, e]; ring
  have hw2 : w 2 = 0 := by rw [hcomp 2, pPrev (2 : Fin 4) 1]; simp [u]
  have hw3 : w 3 = 0 := by rw [hcomp 3, pPrev (3 : Fin 4) 2]; simp [u]
  have htv_u : periodicTotalVariation u = 2 := by rw [periodicTotalVariation_fin4]; norm_num [u]
  have htv_w : periodicTotalVariation w = 2 + 4 * e := by
    rw [periodicTotalVariation_fin4, hw0, hw1, hw2, hw3, abs_of_neg (by linarith),
      abs_of_pos (by linarith), sub_self, abs_zero, abs_of_pos (by linarith)]; ring
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma mul_Icc_nn {a a0 a1 b b0 b1 : ℝ}
    (ha : a ∈ Set.Icc a0 a1) (hb : b ∈ Set.Icc b0 b1) (ha0 : 0 ≤ a0) (hb0 : 0 ≤ b0) :
    a0 * b0 ≤ a * b ∧ a * b ≤ a1 * b1 :=
  ⟨mul_le_mul ha.1 hb.1 hb0 (ha0.trans ha.1),
    mul_le_mul ha.2 hb.2 (hb0.trans hb.1) (ha0.trans (ha.1.trans ha.2))⟩
private lemma mul_Icc_np {a a0 a1 b b0 b1 : ℝ}
    (ha : a ∈ Set.Icc a0 a1) (hb : b ∈ Set.Icc b0 b1) (ha0 : 0 ≤ a0) (hb1 : b1 ≤ 0) :
    a1 * b0 ≤ a * b ∧ a * b ≤ a0 * b1 := by
  have h := mul_Icc_nn ha ⟨neg_le_neg hb.2, neg_le_neg hb.1⟩ ha0 (neg_nonneg.mpr hb1)
  exact ⟨by linarith [h.2], by linarith [h.1]⟩
private lemma mul_Icc_nn_bd {a a0 a1 b b0 b1 lo hi : ℝ} (ha : a ∈ Set.Icc a0 a1)
    (hb : b ∈ Set.Icc b0 b1) (ha0 : 0 ≤ a0 := by norm_num) (hb0 : 0 ≤ b0 := by norm_num)
    (hlo : lo ≤ a0 * b0 := by norm_num) (hhi : a1 * b1 ≤ hi := by norm_num) :
    a * b ∈ Set.Icc lo hi :=
  let h := mul_Icc_nn ha hb ha0 hb0; ⟨hlo.trans h.1, h.2.trans hhi⟩
private lemma mul_Icc_sub_nn {a a0 a1 x x0 x1 y y0 y1 : ℝ}
    (ha : a ∈ Set.Icc a0 a1) (hx : x ∈ Set.Icc x0 x1) (hy : y ∈ Set.Icc y0 y1)
    (ha0 : 0 ≤ a0 := by norm_num) (hd0 : 0 ≤ x0 - y1 := by norm_num) :
    a0 * (x0 - y1) ≤ a * (x - y) ∧ a * (x - y) ≤ a1 * (x1 - y0) :=
  mul_Icc_nn ha ⟨by linarith only [hx.1, hy.2], by linarith only [hx.2, hy.1]⟩ ha0 hd0
private lemma mul_Icc_sub_np {a a0 a1 x x0 x1 y y0 y1 : ℝ}
    (ha : a ∈ Set.Icc a0 a1) (hx : x ∈ Set.Icc x0 x1) (hy : y ∈ Set.Icc y0 y1)
    (ha0 : 0 ≤ a0 := by norm_num) (hd1 : x1 - y0 ≤ 0 := by norm_num) :
    a1 * (x0 - y1) ≤ a * (x - y) ∧ a * (x - y) ≤ a0 * (x1 - y0) :=
  mul_Icc_np ha ⟨by linarith only [hx.1, hy.2], by linarith only [hx.2, hy.1]⟩ ha0 hd1
private lemma div_Icc_D_bd {x D lo hi a b : ℝ} (hD : D ∈ Set.Icc (47.409 : ℝ) 47.412)
    (hD_pos : 0 < D) (hx : x ∈ Set.Icc lo hi) (hlo : 0 ≤ lo := by norm_num)
    (ha : a ≤ lo / 47.412 := by norm_num) (hb : hi / 47.409 ≤ b := by norm_num) :
    x / D ∈ Set.Icc a b :=
  ⟨ha.trans (div_le_div₀ (hlo.trans hx.1) hx.1 hD_pos hD.2),
   (div_le_div₀ (hlo.trans (hx.1.trans hx.2)) hx.2 (by norm_num) hD.1).trans hb⟩

private lemma dirk3_fin4_dt4_weights :
    let c := dirk3Nu * 4; let D := (1 + c) ^ 4 - c ^ 4
    dirk3Nu ∈ Set.Icc (0.4358665 : ℝ) 0.4358666 ∧ (1 + c) ^ 3 ∈ Set.Icc (20.648 : ℝ) 20.65 ∧
      c * (1 + c) ^ 2 ∈ Set.Icc (13.122 : ℝ) 13.123 ∧
      c ^ 2 * (1 + c) ∈ Set.Icc (8.338 : ℝ) 8.34 ∧ c ^ 3 ∈ Set.Icc (5.2994 : ℝ) 5.2997 ∧
      D ∈ Set.Icc (47.409 : ℝ) 47.412 := by
  intro c D
  have hnu : dirk3Nu ∈ Set.Icc (0.4358665 : ℝ) 0.4358666 :=
    ⟨(lt_trans (by norm_num) dirk3Nu_gt).le, (lt_trans dirk3Nu_lt (by norm_num)).le⟩
  have hc : c ∈ Set.Icc (1.743466 : ℝ) 1.7434664 :=
    ⟨by dsimp [c]; linarith only [hnu.1], by dsimp [c]; linarith only [hnu.2]⟩
  have hc2 : c ^ 2 ∈ Set.Icc (3.0396 : ℝ) 3.0397 := by rw [sq]; exact mul_Icc_nn_bd hc hc
  have hc3 : c ^ 3 ∈ Set.Icc (5.2994 : ℝ) 5.2997 := by rw [pow_succ]; exact mul_Icc_nn_bd hc2 hc
  have hop : 1 + c ∈ Set.Icc (2.743466 : ℝ) 2.7434664 :=
    ⟨by linarith only [hc.1], by linarith only [hc.2]⟩
  have hop2 : (1 + c) ^ 2 ∈ Set.Icc (7.5266 : ℝ) 7.5267 := by rw [sq]; exact mul_Icc_nn_bd hop hop
  have hop3 : (1 + c) ^ 3 ∈ Set.Icc (20.648 : ℝ) 20.65 := by
    rw [pow_succ]; exact mul_Icc_nn_bd hop2 hop
  have hw1 : c * (1 + c) ^ 2 ∈ Set.Icc (13.122 : ℝ) 13.123 := mul_Icc_nn_bd hc hop2
  have hw2 : c ^ 2 * (1 + c) ∈ Set.Icc (8.338 : ℝ) 8.34 := mul_Icc_nn_bd hc2 hop
  have hD : D ∈ Set.Icc (47.409 : ℝ) 47.412 := by
    rw [show D = 4 * c ^ 3 + 6 * c ^ 2 + 4 * c + 1 by dsimp [D]; ring]
    exact ⟨by linarith only [hc3.1, hc2.1, hc.1], by linarith only [hc3.2, hc2.2, hc.2]⟩
  exact ⟨hnu, hop3, hw1, hw2, hc3, hD⟩

private lemma dirk3_fin4_dt4_u0_u1_bounds :
    let u : Fin 4 → ℝ := ![1, 0, 0, 0]
    let L := periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))
    let c := dirk3Nu * 4; let U0 := be4Inv c u
    let rhs1 := u + ((dirk3Tau2 - dirk3Nu) * 4) • L U0; let U1 := be4Inv c rhs1
    (U0 0 ∈ Set.Icc (0.4354 : ℝ) 0.4357 ∧ U0 1 ∈ Set.Icc (0.2767 : ℝ) 0.2769 ∧
      U0 2 ∈ Set.Icc (0.1758 : ℝ) 0.176 ∧ U0 3 ∈ Set.Icc (0.1117 : ℝ) 0.1119) ∧
    (U1 0 ∈ Set.Icc (0.3358 : ℝ) 0.3373 ∧ U1 1 ∈ Set.Icc (0.2784 : ℝ) 0.28 ∧
      U1 2 ∈ Set.Icc (0.2181 : ℝ) 0.2197 ∧ U1 3 ∈ Set.Icc (0.1647 : ℝ) 0.1662) := by
  intro u L c U0 rhs1 U1
  obtain ⟨hnu, hop3, hw1, hw2, hc3, hD⟩ := dirk3_fin4_dt4_weights
  set D := (1 + c) ^ 4 - c ^ 4
  have hD_pos : 0 < D := be4Inv_denom_pos (mul_pos dirk3Nu_pos (by norm_num : (0 : ℝ) < 4)).le
  have hcomb : ∀ {s0 s1 s2 s3 a0 b0 a1 b1 a2 b2 a3 b3 lo hi : ℝ},
      s0 ∈ Set.Icc a0 b0 → s1 ∈ Set.Icc a1 b1 → s2 ∈ Set.Icc a2 b2 → s3 ∈ Set.Icc a3 b3 →
      (ha0 : 0 ≤ a0 := by norm_num) → (ha1 : 0 ≤ a1 := by norm_num) →
      (ha2 : 0 ≤ a2 := by norm_num) → (ha3 : 0 ≤ a3 := by norm_num) →
      (hlo : lo ≤ (20.648 * a0 + 13.122 * a3 + 8.338 * a2 + 5.2994 * a1) / 47.412 := by norm_num) →
      (hhi : (20.65 * b0 + 13.123 * b3 + 8.34 * b2 + 5.2997 * b1) / 47.409 ≤ hi := by norm_num) →
      ((1 + c) ^ 3 * s0 + c * (1 + c) ^ 2 * s3 + c ^ 2 * (1 + c) * s2 + c ^ 3 * s1) / D ∈
        Set.Icc lo hi := by
    intro s0 s1 s2 s3 a0 b0 a1 b1 a2 b2 a3 b3 lo hi hs0 hs1 hs2 hs3 ha0 ha1 ha2 ha3 hlo hhi
    have m0 := mul_Icc_nn hop3 hs0 (by norm_num) ha0
    have m3 := mul_Icc_nn hw1 hs3 (by norm_num) ha3
    have m2 := mul_Icc_nn hw2 hs2 (by norm_num) ha2; have m1 := mul_Icc_nn hc3 hs1 (by norm_num) ha1
    exact div_Icc_D_bd hD hD_pos ⟨by linarith only [m0.1, m3.1, m2.1, m1.1],
      by linarith only [m0.2, m3.2, m2.2, m1.2]⟩ (by positivity) hlo hhi
  obtain ⟨hb00, hb01, hb02, hb03⟩ := be4Inv_apply_fin4 c u
  have hu0 : u 0 = 1 := rfl; have hu1 : u 1 = 0 := rfl
  have hu2 : u 2 = 0 := rfl; have hu3 : u 3 = 0 := rfl
  have hU0_0 : U0 0 ∈ Set.Icc (0.4354 : ℝ) 0.4357 := by
    simpa [U0, hb00, hu0, hu1, hu2, hu3] using div_Icc_D_bd hD hD_pos hop3
  have hU0_1 : U0 1 ∈ Set.Icc (0.2767 : ℝ) 0.2769 := by
    simpa [U0, hb01, hu0, hu1, hu2, hu3] using div_Icc_D_bd hD hD_pos hw1
  have hU0_2 : U0 2 ∈ Set.Icc (0.1758 : ℝ) 0.176 := by
    simpa [U0, hb02, hu0, hu1, hu2, hu3] using div_Icc_D_bd hD hD_pos hw2
  have hU0_3 : U0 3 ∈ Set.Icc (0.1117 : ℝ) 0.1119 := by
    simpa [U0, hb03, hu0, hu1, hu2, hu3] using div_Icc_D_bd hD hD_pos hc3
  have hk : (dirk3Tau2 - dirk3Nu) * 4 ∈ Set.Icc (1.1282 : ℝ) 1.1283 := by
    rw [dirk3Tau2_def]; exact ⟨by linarith only [hnu.2], by linarith only [hnu.1]⟩
  have hr1_eq : ∀ j : Fin 4,
      rhs1 j = u j + ((dirk3Tau2 - dirk3Nu) * 4) * (U0 (periodicPrev j) - U0 j) := fun j ↦ by
    dsimp only [rhs1]; rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    dsimp only [L]; rw [periodicConservativeRhs_rusanov_id_one]
  have hr1_0 : rhs1 0 ∈ Set.Icc (0.634 : ℝ) 0.6355 := by
    rw [hr1_eq 0, hu0, pPrev (0 : Fin 4) 3]
    have h := mul_Icc_sub_np hk hU0_3 hU0_0; exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hr1_nn : ∀ {j : Fin 4} {uj x y x0 x1 y0 y1 lo hi : ℝ},
      rhs1 j = uj + ((dirk3Tau2 - dirk3Nu) * 4) * (x - y) → x ∈ Set.Icc x0 x1 →
      y ∈ Set.Icc y0 y1 → (hd : 0 ≤ x0 - y1 := by norm_num) →
      (hlo : lo ≤ uj + 1.1282 * (x0 - y1) := by norm_num) →
      (hhi : uj + 1.1283 * (x1 - y0) ≤ hi := by norm_num) → rhs1 j ∈ Set.Icc lo hi := by
    intro j uj x y x0 x1 y0 y1 lo hi hj hx hy hd hlo hhi
    have h := mul_Icc_sub_nn hk hx hy (by norm_num) hd
    rw [hj]; exact ⟨by linarith only [h.1, hlo], by linarith only [h.2, hhi]⟩
  have hr1_1 : rhs1 1 ∈ Set.Icc (0.1785 : ℝ) 0.18 :=
    hr1_nn (by rw [hr1_eq 1, hu1, pPrev (1 : Fin 4) 0]) hU0_0 hU0_1
  have hr1_2 : rhs1 2 ∈ Set.Icc (0.113 : ℝ) 0.1145 :=
    hr1_nn (by rw [hr1_eq 2, hu2, pPrev (2 : Fin 4) 1]) hU0_1 hU0_2
  have hr1_3 : rhs1 3 ∈ Set.Icc (0.072 : ℝ) 0.073 :=
    hr1_nn (by rw [hr1_eq 3, hu3, pPrev (3 : Fin 4) 2]) hU0_2 hU0_3
  obtain ⟨hb10, hb11, hb12, hb13⟩ := be4Inv_apply_fin4 c rhs1
  refine ⟨⟨hU0_0, hU0_1, hU0_2, hU0_3⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · dsimp [U1]; rw [hb10]; exact hcomb hr1_0 hr1_1 hr1_2 hr1_3
  · dsimp [U1]; rw [hb11]; exact hcomb hr1_1 hr1_2 hr1_3 hr1_0
  · dsimp [U1]; rw [hb12]; exact hcomb hr1_2 hr1_3 hr1_0 hr1_1
  · dsimp [U1]; rw [hb13]; exact hcomb hr1_3 hr1_0 hr1_1 hr1_2

/-- **Stage-3 vs Stage-2 Total-Variation Amplification Witness on `Fin 4`**. -/
theorem dirk3_stage3_tv_increase_over_stage2_fin4 :
    let u : Fin 4 → ℝ := ![1, 0, 0, 0]
    let L := periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))
    ∃ U : Fin 3 → Fin 4 → ℝ,
      dirk3Tableau.IsStageSolution L 4 u U ∧
      periodicTotalVariation (U 1) < periodicTotalVariation (U 2) := by
  intro u L; obtain ⟨hstage, _⟩ := dirk3_fin4_stage_solution (by norm_num : (0 : ℝ) < 4) u
  set c := dirk3Nu * 4; set U0 := be4Inv c u; set rhs1 := u + ((dirk3Tau2 - dirk3Nu) * 4) • L U0
  set U1 := be4Inv c rhs1; set rhs2 := u + (dirk3Beta1 * 4) • L U0 + (dirk3Beta2 * 4) • L U1
  set U2 := be4Inv c rhs2
  let U : Fin 3 → Fin 4 → ℝ := fun i ↦ if i = 0 then U0 else if i = 1 then U1 else U2
  refine ⟨U, hstage, ?_⟩
  obtain ⟨hnu, hop3, hw1, hw2, hc3, hD⟩ := dirk3_fin4_dt4_weights
  obtain ⟨⟨hU0_0, hU0_1, hU0_2, hU0_3⟩, ⟨hU1_0, hU1_1, hU1_2, hU1_3⟩⟩ := dirk3_fin4_dt4_u0_u1_bounds
  set D := (1 + c) ^ 4 - c ^ 4
  have hD_pos : 0 < D := be4Inv_denom_pos (mul_pos dirk3Nu_pos (by norm_num : (0 : ℝ) < 4)).le
  have hu0 : u 0 = 1 := rfl; have hu1 : u 1 = 0 := rfl
  have hu2 : u 2 = 0 := rfl; have hu3 : u 3 = 0 := rfl
  have htv_U1 : periodicTotalVariation (U 1) ≤ 0.346 := by
    have heq : U 1 = U1 := by simp [U]
    rw [heq, periodicTotalVariation_fin4, abs_of_nonpos (by linarith only [hU1_1.2, hU1_0.1]),
      abs_of_nonpos (by linarith only [hU1_2.2, hU1_1.1]),
      abs_of_nonpos (by linarith only [hU1_3.2, hU1_2.1]),
      abs_of_nonneg (by linarith only [hU1_0.1, hU1_3.2])]
    linarith only [hU1_0.2, hU1_3.1]
  have hnu2 : dirk3Nu ^ 2 ∈ Set.Icc (0.18997 : ℝ) 0.18999 := by rw [sq]; exact mul_Icc_nn_bd hnu hnu
  have hb1 : dirk3Beta1 * 4 ∈ Set.Icc (4.8339 : ℝ) 4.8341 := by
    rw [dirk3Beta1_def]; exact ⟨by linarith only [hnu2.2, hnu.1], by linarith only [hnu2.1, hnu.2]⟩
  have hnb2 : -(dirk3Beta2 * 4) ∈ Set.Icc (2.5773 : ℝ) 2.5776 := by
    rw [dirk3Beta2_def]; exact ⟨by linarith only [hnu2.2, hnu.1], by linarith only [hnu2.1, hnu.2]⟩
  have hr2_eq : ∀ j : Fin 4, rhs2 j = u j + (dirk3Beta1 * 4) * (U0 (periodicPrev j) - U0 j) -
      (-(dirk3Beta2 * 4)) * (U1 (periodicPrev j) - U1 j) := fun j ↦ by
    dsimp only [rhs2]; rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]; dsimp only [L]
    rw [periodicConservativeRhs_rusanov_id_one, periodicConservativeRhs_rusanov_id_one]; ring
  have hr2_0 : rhs2 0 ∈ Set.Icc (-0.13 : ℝ) (-0.115) := by
    rw [hr2_eq 0, hu0, pPrev (0 : Fin 4) 3]
    have h0 := mul_Icc_sub_np hb1 hU0_3 hU0_0; have h1 := mul_Icc_sub_np hnb2 hU1_3 hU1_0
    exact ⟨by linarith only [h0.1, h1.2], by linarith only [h0.2, h1.1]⟩
  have hr2_nn : ∀ {j : Fin 4} {uj x0 y0 x00 x01 y00 y01 x1 y1 x10 x11 y10 y11 lo hi : ℝ},
      rhs2 j = uj + (dirk3Beta1 * 4) * (x0 - y0) - (-(dirk3Beta2 * 4)) * (x1 - y1) →
      x0 ∈ Set.Icc x00 x01 → y0 ∈ Set.Icc y00 y01 →
      x1 ∈ Set.Icc x10 x11 → y1 ∈ Set.Icc y10 y11 →
      (hd0 : 0 ≤ x00 - y01 := by norm_num) → (hd1 : 0 ≤ x10 - y11 := by norm_num) →
      (hlo : lo ≤ uj + 4.8339 * (x00 - y01) - 2.5776 * (x11 - y10) := by norm_num) →
      (hhi : uj + 4.8341 * (x01 - y00) - 2.5773 * (x10 - y11) ≤ hi := by norm_num) →
      rhs2 j ∈ Set.Icc lo hi := by
    intro j uj x0 y0 x00 x01 y00 y01 x1 y1 x10 x11 y10 y11 lo hi hj hx0 hy0 hx1 hy1 hd0 hd1 hlo hhi
    have h0 := mul_Icc_sub_nn hb1 hx0 hy0 (by norm_num) hd0
    have h1 := mul_Icc_sub_nn hnb2 hx1 hy1 (by norm_num) hd1
    rw [hj]; exact ⟨by linarith only [h0.1, h1.2, hlo], by linarith only [h0.2, h1.1, hhi]⟩
  have hr2_1 : rhs2 1 ∈ Set.Icc (0.613 : ℝ) 0.625 :=
    hr2_nn (by rw [hr2_eq 1, hu1, pPrev (1 : Fin 4) 0]) hU0_0 hU0_1 hU1_0 hU1_1
  have hr2_2 : rhs2 2 ∈ Set.Icc (0.327 : ℝ) 0.338 :=
    hr2_nn (by rw [hr2_eq 2, hu2, pPrev (2 : Fin 4) 1]) hU0_1 hU0_2 hU1_1 hU1_2
  have hr2_3 : rhs2 3 ∈ Set.Icc (0.167 : ℝ) 0.178 :=
    hr2_nn (by rw [hr2_eq 3, hu3, pPrev (3 : Fin 4) 2]) hU0_2 hU0_3 hU1_2 hU1_3
  obtain ⟨hb20, _, hb22, _⟩ := be4Inv_apply_fin4 c rhs2
  have hU2_0 : U2 0 ≤ 0.129 := by
    have hnum : (1 + c) ^ 3 * rhs2 0 + c * (1 + c) ^ 2 * rhs2 3 +
        c ^ 2 * (1 + c) * rhs2 2 + c ^ 3 * rhs2 1 ≤ 6.11 := by
      linarith only [(mul_Icc_np hop3 hr2_0 (by norm_num) (by norm_num)).2,
        (mul_Icc_nn hw1 hr2_3 (by norm_num) (by norm_num)).2,
        (mul_Icc_nn hw2 hr2_2 (by norm_num) (by norm_num)).2,
        (mul_Icc_nn hc3 hr2_1 (by norm_num) (by norm_num)).2]
    dsimp [U2]; rw [hb20, div_le_iff₀ hD_pos]; linarith only [hnum, hD.1]
  have hU2_2 : 0.307 ≤ U2 2 := by
    have hnum : 14.56 ≤ (1 + c) ^ 3 * rhs2 2 + c * (1 + c) ^ 2 * rhs2 1 +
        c ^ 2 * (1 + c) * rhs2 0 + c ^ 3 * rhs2 3 := by
      linarith only [(mul_Icc_nn hop3 hr2_2 (by norm_num) (by norm_num)).1,
        (mul_Icc_nn hw1 hr2_1 (by norm_num) (by norm_num)).1,
        (mul_Icc_np hw2 hr2_0 (by norm_num) (by norm_num)).1,
        (mul_Icc_nn hc3 hr2_3 (by norm_num) (by norm_num)).1]
    dsimp [U2]; rw [hb22, le_div_iff₀ hD_pos]; linarith only [hnum, hD.2]
  have htv_U2 : 2 * (U2 2 - U2 0) ≤ periodicTotalVariation (U 2) := by
    have heq : U 2 = U2 := by simp [U]
    rw [heq, periodicTotalVariation_fin4]
    linarith only [le_abs_self (U2 2 - U2 1), le_abs_self (U2 1 - U2 0),
      neg_le_abs (U2 3 - U2 2), neg_le_abs (U2 0 - U2 3)]
  linarith only [htv_U1, hU2_0, hU2_2, htv_U2]

end Dirk3Analysis

/-! ## 3. Uniform-$\theta$ Family, `IE-IE-IE`, and 1D Spatially-Varying `L-DIRK3` -/

section UniformThetaAndIE3

/-- One-parameter uniform-$\theta$ family `\eqref{eq:uniform theta}` interpolating
`ieThreeTableau` (`θ = 0`) and `dirk3Tableau` (`θ = 1`). -/
noncomputable def uniformThetaTableau (θ : ℝ) : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => dirk3Nu | 1, 0 => dirk3Nu + θ * (dirk3Tau2 - 2 * dirk3Nu)
    | 1, 1 => (1 - dirk3Nu) / 2 + θ * ((3 * dirk3Nu - 1) / 2)
    | 2, 0 => dirk3Nu + θ * (dirk3Beta1 - dirk3Nu)
    | 2, 1 => (1 - dirk3Nu) / 2 + θ * (dirk3Beta2 - (1 - dirk3Nu) / 2)
    | 2, 2 => (1 - dirk3Nu) / 2 + θ * ((3 * dirk3Nu - 1) / 2) | _, _ => 0
  weights := fun i ↦ match i.1 with
    | 0 => dirk3Nu + θ * (dirk3Beta1 - dirk3Nu)
    | 1 => (1 - dirk3Nu) / 2 + θ * (dirk3Beta2 - (1 - dirk3Nu) / 2)
    | _ => (1 - dirk3Nu) / 2 + θ * ((3 * dirk3Nu - 1) / 2)
  nodes := fun i ↦ match i.1 with | 0 => dirk3Nu | 1 => dirk3Tau2 | _ => 1

/-- Definitional unfolding of `uniformThetaTableau`. -/
lemma uniformThetaTableau_def (θ : ℝ) :
    uniformThetaTableau θ =
      ⟨(uniformThetaTableau θ).matrix, (uniformThetaTableau θ).weights,
        (uniformThetaTableau θ).nodes⟩ := by rfl
/-- Three-stage unconditionally SSP successive backward-Euler Butcher tableau `IE-IE-IE`
(`\eqref{eq:IE}`). -/
noncomputable def ieThreeTableau : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => dirk3Nu | 1, 0 => dirk3Nu | 1, 1 => (1 - dirk3Nu) / 2
    | 2, 0 => dirk3Nu | 2, 1 => (1 - dirk3Nu) / 2 | 2, 2 => (1 - dirk3Nu) / 2 | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => dirk3Nu | _ => (1 - dirk3Nu) / 2
  nodes := fun i ↦ match i.1 with | 0 => dirk3Nu | 1 => dirk3Tau2 | _ => 1
/-- Definitional unfolding of `ieThreeTableau`. -/
lemma ieThreeTableau_def :
    ieThreeTableau =
      ⟨ieThreeTableau.matrix, ieThreeTableau.weights, ieThreeTableau.nodes⟩ := by rfl
/-- `uniformThetaTableau 1 = dirk3Tableau`. -/
theorem uniformThetaTableau_one : uniformThetaTableau 1 = dirk3Tableau := by
  ext i j
  · fin_cases i <;> fin_cases j <;> simp [uniformThetaTableau, dirk3Tau2_def] <;> ring
  · fin_cases i <;> simp [uniformThetaTableau]; ring
  · fin_cases i <;> simp [uniformThetaTableau, dirk3Tau2_def]
/-- `uniformThetaTableau 0 = ieThreeTableau`. -/
theorem uniformThetaTableau_zero : uniformThetaTableau 0 = ieThreeTableau := by
  ext i j <;> (fin_cases i <;> try fin_cases j) <;> simp [uniformThetaTableau, ieThreeTableau]
/-- `uniformThetaTableau θ` is node-consistent for every `θ : ℝ`. -/
theorem uniformThetaTableau_isNodeConsistent (θ : ℝ) :
    (uniformThetaTableau θ).IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; rw [Fin.sum_univ_three]
  fin_cases i <;> simp [uniformThetaTableau, dirk3Tau2_def, dirk3Beta1_def, dirk3Beta2_def] <;> ring
/-- `uniformThetaTableau θ` is diagonally implicit for every `θ : ℝ`. -/
theorem uniformThetaTableau_isDiagonallyImplicit (θ : ℝ) :
    (uniformThetaTableau θ).IsDiagonallyImplicit := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [uniformThetaTableau]
/-- `uniformThetaTableau θ` is stiffly accurate for every `θ : ℝ`. -/
theorem uniformThetaTableau_isStifflyAccurate (θ : ℝ) :
    (uniformThetaTableau θ).IsStifflyAccurate := fun j ↦ by fin_cases j <;> rfl
/-- `uniformThetaTableau θ` satisfies the order-1 Butcher condition for every `θ : ℝ`. -/
theorem uniformThetaTableau_isOrderOne (θ : ℝ) : (uniformThetaTableau θ).IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_three]
  simp [uniformThetaTableau, dirk3Beta1_def, dirk3Beta2_def]; ring

/-- `uniformThetaTableau θ` satisfies the order-2 Butcher conditions iff `θ = 1`. -/
theorem uniformThetaTableau_isOrderTwo_iff {θ : ℝ} :
    (uniformThetaTableau θ).IsOrderTwo ↔ θ = 1 := by
  rw [ButcherTableau.isOrderTwo_iff]
  refine ⟨fun ⟨_, h2⟩ ↦ ?_,
    fun h ↦ by rw [h, uniformThetaTableau_one]; exact dirk3Tableau_isOrderThree.isOrderTwo⟩
  rw [Fin.sum_univ_three] at h2
  have hdirk := (ButcherTableau.isOrderTwo_iff.mp dirk3Tableau_isOrderThree.isOrderTwo).2
  rw [Fin.sum_univ_three] at hdirk
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, uniformThetaTableau,
    dirk3Tau2_def] at h2
  simp only [Fin.isValue, dirk3Tableau_weights_zero, dirk3Tableau_weights_one,
    dirk3Tableau_weights_two, dirk3Tableau_nodes_zero, dirk3Tableau_nodes_one,
    dirk3Tableau_nodes_two] at hdirk
  have hdiff : (1 - θ) * ((3 * dirk3Nu ^ 2 - 2 * dirk3Nu + 1) / 4) = 0 := by
    linear_combination h2 - θ * hdirk
  have hpos : 0 < (3 * dirk3Nu ^ 2 - 2 * dirk3Nu + 1) / 4 := by
    linarith [sq_nonneg (dirk3Nu - 1 / 3),
      show 3 * dirk3Nu ^ 2 - 2 * dirk3Nu + 1 = 3 * (dirk3Nu - 1 / 3) ^ 2 + 2 / 3 by ring]
  linarith [(mul_eq_zero.mp hdiff).resolve_right hpos.ne']

/-- `uniformThetaTableau θ` satisfies the order-3 Butcher conditions iff `θ = 1`. -/
theorem uniformThetaTableau_isOrderThree_iff {θ : ℝ} :
    (uniformThetaTableau θ).IsOrderThree ↔ θ = 1 :=
  ⟨fun h ↦ uniformThetaTableau_isOrderTwo_iff.mp h.isOrderTwo,
    fun h ↦ by rw [h, uniformThetaTableau_one]; exact dirk3Tableau_isOrderThree⟩

/-- Algebraic reduction of `ieThreeTableau` stages to three successive backward-Euler substeps. -/
theorem ieThreeTableau_stage_eq_succ_backwardEuler {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : V → V} {dt : ℝ} {u₀ : V} {U : Fin 3 → V}
    (hU : ieThreeTableau.IsStageSolution L dt u₀ U) :
    U 0 = u₀ + (dirk3Nu * dt) • L (U 0) ∧
      U 1 = U 0 + (((1 - dirk3Nu) / 2) * dt) • L (U 1) ∧
      U 2 = U 1 + (((1 - dirk3Nu) / 2) * dt) • L (U 2) ∧
      ieThreeTableau.stageOut L dt u₀ U = U 2 := by
  have h := ButcherTableau.isStageSolution_iff_forall.mp hU
  have h0 : U 0 = u₀ + (dirk3Nu * dt) • L (U 0) := by
    have hi := (h 0).symm; rw [Fin.sum_univ_three] at hi
    simpa [ieThreeTableau, smul_smul, mul_comm] using hi
  have h1 : U 1 = U 0 + (((1 - dirk3Nu) / 2) * dt) • L (U 1) := by
    have hi := (h 1).symm; rw [Fin.sum_univ_three] at hi
    simp only [Fin.isValue, Fin.val_one, Fin.val_zero, Fin.val_two, ieThreeTableau,
      Matrix.of_apply, zero_smul, add_zero, smul_add, smul_smul] at hi
    nth_rw 1 [hi]; nth_rw 2 [h0]; rw [mul_comm dirk3Nu dt, mul_comm ((1 - dirk3Nu) / 2) dt]; abel
  have h2 : U 2 = U 1 + (((1 - dirk3Nu) / 2) * dt) • L (U 2) := by
    have hi := (h 2).symm; rw [Fin.sum_univ_three] at hi
    simp only [Fin.isValue, Fin.val_two, Fin.val_zero, Fin.val_one, ieThreeTableau,
      Matrix.of_apply, smul_add, smul_smul] at hi
    nth_rw 1 [hi]; nth_rw 2 [h1]; nth_rw 2 [h0]
    rw [mul_comm dirk3Nu dt, mul_comm ((1 - dirk3Nu) / 2) dt]; abel
  exact ⟨h0, h1, h2, ieThreeTableau.stageOut_eq_last_of_isStageSolution
    (uniformThetaTableau_zero ▸ uniformThetaTableau_isStifflyAccurate 0) hU⟩

private lemma det_ieThreeTableau_stabilityPencil (z : ℂ) :
    (ieThreeTableau.stabilityPencil z).det =
      (1 - (dirk3Nu : ℂ) * z) * (1 - (((1 - dirk3Nu) / 2 : ℝ) : ℂ) * z) ^ 2 := by
  rw [Matrix.det_fin_three]; simp [ButcherTableau.stabilityPencil_apply, ieThreeTableau]; ring

/-- Explicit rational stability function of `ieThreeTableau`. -/
theorem ieThreeTableau_stabilityFunction {z : ℂ} (hz1 : 1 - (dirk3Nu : ℂ) * z ≠ 0)
    (hz2 : 1 - (((1 - dirk3Nu) / 2 : ℝ) : ℂ) * z ≠ 0) :
    ieThreeTableau.stabilityFunction z =
      1 / ((1 - (dirk3Nu : ℂ) * z) * (1 - (((1 - dirk3Nu) / 2 : ℝ) : ℂ) * z) ^ 2) := by
  have hdet : (ieThreeTableau.stabilityPencil z).det ≠ 0 := by
    rw [det_ieThreeTableau_stabilityPencil]; exact mul_ne_zero hz1 (pow_ne_zero 2 hz2)
  rw [ieThreeTableau.stabilityFunction_eq_det_div hdet, det_ieThreeTableau_stabilityPencil]
  congr 1; rw [Matrix.det_fin_three]
  simp [ButcherTableau.stabilityPencil_apply, ButcherTableau.complexWeights_apply, ieThreeTableau]

/-- `ieThreeTableau` is $A$-stable. -/
theorem ieThreeTableau_isAStable : ieThreeTableau.IsAStable := by
  rw [ButcherTableau.isAStable_iff]; intro z hz
  have hμ : 0 < (1 - dirk3Nu) / 2 := by linarith [dirk3Nu_mem_Icc.2]
  have hre1 : 1 ≤ (1 - (dirk3Nu : ℂ) * z).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]; nlinarith [dirk3Nu_pos]
  have hre2 : 1 ≤ (1 - (((1 - dirk3Nu) / 2 : ℝ) : ℂ) * z).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]; nlinarith [hμ]
  have hn1 := hre1.trans (Complex.re_le_norm (1 - (dirk3Nu : ℂ) * z))
  have hn2 := hre2.trans (Complex.re_le_norm (1 - (((1 - dirk3Nu) / 2 : ℝ) : ℂ) * z))
  have hne1 : 1 - (dirk3Nu : ℂ) * z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hn1; linarith
  have hne2 : 1 - (((1 - dirk3Nu) / 2 : ℝ) : ℂ) * z ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hn2; linarith
  refine ⟨by rw [det_ieThreeTableau_stabilityPencil]; exact mul_ne_zero hne1 (pow_ne_zero 2 hne2),
    ?_⟩
  rw [ieThreeTableau_stabilityFunction hne1 hne2, one_div, norm_inv]
  exact inv_le_one_of_one_le₀ (by rw [norm_mul, norm_pow]; nlinarith [one_le_pow₀ (n := 2) hn2])

/-- `ieThreeTableau` is $L$-stable and strongly $S$-stable. -/
theorem ieThreeTableau_isLStable_and_stronglySStable :
    ieThreeTableau.IsLStable ∧ ieThreeTableau.IsStronglySStable := by
  have hdet_eq : ieThreeTableau.matrix.det = dirk3Nu * ((1 - dirk3Nu) / 2) ^ 2 := by
    rw [Matrix.det_fin_three]; simp only [ieThreeTableau, Matrix.of_apply, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two]; ring
  have hdet_unit : IsUnit ieThreeTableau.matrix.det := by
    rw [hdet_eq, isUnit_iff_ne_zero]
    exact mul_ne_zero dirk3Nu_ne_zero (pow_ne_zero 2 (by linarith [dirk3Nu_mem_Icc.2]))
  refine ⟨⟨ieThreeTableau_isAStable,
      ieThreeTableau.tendsto_stabilityFunction_cobounded_zero hdet_unit ⟨Fin.last 2, fun j ↦ ?_⟩⟩,
    ieThreeTableau.isStronglySStable_of_isStifflyAccurate_of_isOrderOne
      (uniformThetaTableau_zero ▸ uniformThetaTableau_isStifflyAccurate 0) hdet_unit
      (uniformThetaTableau_zero ▸ uniformThetaTableau_isNodeConsistent 0)
      (uniformThetaTableau_zero ▸ uniformThetaTableau_isOrderOne 0)⟩
  fin_cases j <;> rfl

private lemma isPeriodicImplicitConservativeFVStep_of_backwardEuler {N : ℕ} [NeZero N]
    {dx τ : ℝ} {fHat : ℝ → ℝ → ℝ} {u v : Fin N → ℝ}
    (hv : v = u + τ • periodicConservativeRhs dx (twoPointPeriodicFlux fHat) v) :
    IsPeriodicImplicitConservativeFVStep (τ / dx) fHat u v := by
  rw [isPeriodicImplicitConservativeFVStep_iff]; intro j; have hj := congrFun hv j
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, periodicConservativeRhs_apply,
    twoPointPeriodicFlux_apply, twoPointPeriodicFlux_apply, periodicNext_periodicPrev] at hj
  nth_rw 1 [hj]; ring
private lemma isImplicitConservativeFVStep_of_backwardEuler {dx τ : ℝ} {fHat : ℝ → ℝ → ℝ}
    {u v : ℤ → ℝ} (hv : v = u + τ • intConservativeRhs dx (twoPointIntFlux fHat) v) :
    IsImplicitConservativeFVStep (τ / dx) fHat u v := by
  rw [isImplicitConservativeFVStep_iff]; intro j; have hj := congrFun hv j
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, intConservativeRhs_apply,
    twoPointIntFlux_apply, twoPointIntFlux_apply, sub_add_cancel] at hj
  nth_rw 1 [hj]; ring

/-- **Unconditional Periodic TVD & Maximum Principle for `IE-IE-IE` (`θ = 0`)**. -/
theorem ieThreeTableau_periodic_rusanov_tvd_and_bounds {N : ℕ} [NeZero N]
    {f : ℝ → ℝ} {aMax α dx dt : ℝ} (hf : ∀ a b : ℝ, |f b - f a| ≤ aMax * |b - a|)
    (hα : aMax ≤ α) (hdx : 0 < dx) (hdt : 0 ≤ dt) {u₀ : Fin N → ℝ} {U : Fin 3 → Fin N → ℝ}
    (hU : ieThreeTableau.IsStageSolution
      (periodicConservativeRhs dx (twoPointPeriodicFlux (rusanovFlux f α))) dt u₀ U) :
    periodicTotalVariation (ieThreeTableau.stageOut
      (periodicConservativeRhs dx (twoPointPeriodicFlux (rusanovFlux f α))) dt u₀ U) ≤
        periodicTotalVariation u₀ ∧
      ∀ {m M : ℝ}, (∀ k : Fin N, m ≤ u₀ k ∧ u₀ k ≤ M) → ∀ j : Fin N,
        m ≤ ieThreeTableau.stageOut
          (periodicConservativeRhs dx (twoPointPeriodicFlux (rusanovFlux f α))) dt u₀ U j ∧
        ieThreeTableau.stageOut
          (periodicConservativeRhs dx (twoPointPeriodicFlux (rusanovFlux f α))) dt u₀ U j ≤ M := by
  obtain ⟨h0, h1, h2, hout⟩ := ieThreeTableau_stage_eq_succ_backwardEuler hU
  have hl0 : 0 ≤ dirk3Nu * dt / dx := div_nonneg (mul_nonneg dirk3Nu_pos.le hdt) hdx.le
  have hl1 : 0 ≤ (1 - dirk3Nu) / 2 * dt / dx :=
    div_nonneg (mul_nonneg (by linarith [dirk3Nu_mem_Icc.2]) hdt) hdx.le
  rw [hout]
  exact ⟨(periodicTotalVariation_le_of_implicitRusanov hf hα hl1
        (isPeriodicImplicitConservativeFVStep_of_backwardEuler h2)).trans
      ((periodicTotalVariation_le_of_implicitRusanov hf hα hl1
        (isPeriodicImplicitConservativeFVStep_of_backwardEuler h1)).trans
      (periodicTotalVariation_le_of_implicitRusanov hf hα hl0
        (isPeriodicImplicitConservativeFVStep_of_backwardEuler h0))),
    fun hbdd j ↦ isPeriodicImplicitConservativeFVStep_rusanovFlux_bounds hf hα hl1
      (isPeriodicImplicitConservativeFVStep_of_backwardEuler h2)
      (isPeriodicImplicitConservativeFVStep_rusanovFlux_bounds hf hα hl1
        (isPeriodicImplicitConservativeFVStep_of_backwardEuler h1)
        (isPeriodicImplicitConservativeFVStep_rusanovFlux_bounds hf hα hl0
          (isPeriodicImplicitConservativeFVStep_of_backwardEuler h0) hbdd)) j⟩

/-- **Unconditional Integer-Grid TVD & Maximum Principle for `IE-IE-IE` (`θ = 0`)**. -/
theorem ieThreeTableau_int_rusanov_tvd_and_bounds {f : ℝ → ℝ} {aMax α dx dt : ℝ}
    (hf : ∀ a b : ℝ, |f b - f a| ≤ aMax * |b - a|) (hα : aMax ≤ α) (hdx : 0 < dx) (hdt : 0 ≤ dt)
    {u₀ : ℤ → ℝ} {U : Fin 3 → ℤ → ℝ} (hu2 : HasBoundedDiscreteTV (U 2))
    (hU : ieThreeTableau.IsStageSolution
      (intConservativeRhs dx (twoPointIntFlux (rusanovFlux f α))) dt u₀ U) :
    discreteTotalVariation (ieThreeTableau.stageOut
      (intConservativeRhs dx (twoPointIntFlux (rusanovFlux f α))) dt u₀ U) ≤
        discreteTotalVariation u₀ ∧
      ∀ {m M : ℝ}, (∀ k : ℤ, m ≤ u₀ k ∧ u₀ k ≤ M) → ∀ j : ℤ,
        m ≤ ieThreeTableau.stageOut
          (intConservativeRhs dx (twoPointIntFlux (rusanovFlux f α))) dt u₀ U j ∧
        ieThreeTableau.stageOut
          (intConservativeRhs dx (twoPointIntFlux (rusanovFlux f α))) dt u₀ U j ≤ M := by
  obtain ⟨h0, h1, h2, hout⟩ := ieThreeTableau_stage_eq_succ_backwardEuler hU
  have hs0 := isImplicitConservativeFVStep_of_backwardEuler h0
  have hs1 := isImplicitConservativeFVStep_of_backwardEuler h1
  have hs2 := isImplicitConservativeFVStep_of_backwardEuler h2
  have hl0 : 0 ≤ dirk3Nu * dt / dx := div_nonneg (mul_nonneg dirk3Nu_pos.le hdt) hdx.le
  have hl1 : 0 ≤ (1 - dirk3Nu) / 2 * dt / dx :=
    div_nonneg (mul_nonneg (by linarith [dirk3Nu_mem_Icc.2]) hdt) hdx.le
  have hu1 := hasBoundedDiscreteTV_of_isImplicitConservativeFVStep_rusanovFlux hf hα hl1 hu2 hs2
  have hu0 := hasBoundedDiscreteTV_of_isImplicitConservativeFVStep_rusanovFlux hf hα hl1 hu1 hs1
  rw [hout]
  exact ⟨(discreteTotalVariation_le_of_isImplicitConservativeFVStep_rusanovFlux
      hf hα hl1 hu2 hs2).trans
    ((discreteTotalVariation_le_of_isImplicitConservativeFVStep_rusanovFlux
        hf hα hl1 hu1 hs1).trans
      (discreteTotalVariation_le_of_isImplicitConservativeFVStep_rusanovFlux
        hf hα hl0 hu0 hs0)),
    fun hbdd j ↦ isImplicitConservativeFVStep_rusanovFlux_bounds hf hα hl1 hu2 hs2
      (isImplicitConservativeFVStep_rusanovFlux_bounds hf hα hl1 hu1 hs1
        (isImplicitConservativeFVStep_rusanovFlux_bounds hf hα hl0 hu0 hs0 hbdd)) j⟩

end UniformThetaAndIE3

section LDirk31D

/-- Limited stage-2 weight on stage-1 flux: `α + θ * (τ₂ - 2α)`. -/
noncomputable def ldirk3A21 (θ : ℝ) : ℝ := dirk3Nu + θ * (dirk3Tau2 - 2 * dirk3Nu)
/-- Definitional unfolding of `ldirk3A21`. -/
lemma ldirk3A21_def (θ : ℝ) : ldirk3A21 θ = dirk3Nu + θ * (dirk3Tau2 - 2 * dirk3Nu) := by rfl
/-- Limited stage-2 weight on stage-2 flux: `(1 - α)/2 + θ * (3α - 1)/2`. -/
noncomputable def ldirk3A22 (θ : ℝ) : ℝ := (1 - dirk3Nu) / 2 + θ * ((3 * dirk3Nu - 1) / 2)
/-- Definitional unfolding of `ldirk3A22`. -/
lemma ldirk3A22_def (θ : ℝ) : ldirk3A22 θ = (1 - dirk3Nu) / 2 + θ * ((3 * dirk3Nu - 1) / 2) := by
  rfl
/-- Limited stage-3 weight on stage-1 flux: `α + θ * (b₁ - α)`. -/
noncomputable def ldirk3A31 (θ : ℝ) : ℝ := dirk3Nu + θ * (dirk3Beta1 - dirk3Nu)
/-- Definitional unfolding of `ldirk3A31`. -/
lemma ldirk3A31_def (θ : ℝ) : ldirk3A31 θ = dirk3Nu + θ * (dirk3Beta1 - dirk3Nu) := by rfl
/-- Limited stage-3 weight on stage-2 flux: `(1 - α)/2 + θ * (b₂ - (1 - α)/2)`. -/
noncomputable def ldirk3A32 (θ : ℝ) : ℝ := (1 - dirk3Nu) / 2 + θ * (dirk3Beta2 - (1 - dirk3Nu) / 2)
/-- Definitional unfolding of `ldirk3A32`. -/
lemma ldirk3A32_def (θ : ℝ) :
    ldirk3A32 θ = (1 - dirk3Nu) / 2 + θ * (dirk3Beta2 - (1 - dirk3Nu) / 2) := by rfl
/-- Limited stage-3 weight on stage-3 flux: `(1 - α)/2 + θ * (3α - 1)/2`. -/
noncomputable def ldirk3A33 (θ : ℝ) : ℝ := (1 - dirk3Nu) / 2 + θ * ((3 * dirk3Nu - 1) / 2)
/-- Definitional unfolding of `ldirk3A33`. -/
lemma ldirk3A33_def (θ : ℝ) : ldirk3A33 θ = (1 - dirk3Nu) / 2 + θ * ((3 * dirk3Nu - 1) / 2) := by
  rfl
@[simp, grind =] lemma ldirk3A21_zero : ldirk3A21 0 = dirk3Nu := by simp [ldirk3A21_def]
@[simp, grind =] lemma ldirk3A22_zero : ldirk3A22 0 = (1 - dirk3Nu) / 2 := by simp [ldirk3A22_def]
@[simp, grind =] lemma ldirk3A31_zero : ldirk3A31 0 = dirk3Nu := by simp [ldirk3A31_def]
@[simp, grind =] lemma ldirk3A32_zero : ldirk3A32 0 = (1 - dirk3Nu) / 2 := by simp [ldirk3A32_def]
@[simp, grind =] lemma ldirk3A33_zero : ldirk3A33 0 = (1 - dirk3Nu) / 2 := by simp [ldirk3A33_def]
@[simp, grind =] lemma ldirk3A21_one : ldirk3A21 1 = dirk3Tableau.matrix 1 0 := by
  simp [ldirk3A21_def, dirk3Tau2_def]; ring
@[simp, grind =] lemma ldirk3A22_one : ldirk3A22 1 = dirk3Tableau.matrix 1 1 := by
  simp [ldirk3A22_def]; ring
@[simp, grind =] lemma ldirk3A31_one : ldirk3A31 1 = dirk3Tableau.matrix 2 0 := by
  simp [ldirk3A31_def]
@[simp, grind =] lemma ldirk3A32_one : ldirk3A32 1 = dirk3Tableau.matrix 2 1 := by
  simp [ldirk3A32_def]
@[simp, grind =] lemma ldirk3A33_one : ldirk3A33 1 = dirk3Tableau.matrix 2 2 := by
  simp [ldirk3A33_def]; ring

/-- Diagonal stage weights `ldirk3A22 θ = ldirk3A33 θ` are strictly positive for `θ ∈ [0, 1]`. -/
theorem ldirk3A22_pos {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) : 0 < ldirk3A22 θ := by
  rw [ldirk3A22_def]
  have h0 : 0 < (1 - dirk3Nu) / 2 := by linarith [dirk3Nu_mem_Icc.2]
  have h1 : 0 < (3 * dirk3Nu - 1) / 2 := by linarith [dirk3Nu_gt]
  nlinarith [hθ.1]

/-- Periodic cell-interface limiter average `θ_{j+1/2} = (θ_j + θ_{j+1}) / 2`. -/
noncomputable def periodicFaceLimiter {N : ℕ} [NeZero N] (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  (θ j + θ (periodicNext j)) / 2
/-- Definitional unfolding of `periodicFaceLimiter`. -/
lemma periodicFaceLimiter_def {N : ℕ} [NeZero N] (θ : Fin N → ℝ) :
    periodicFaceLimiter θ = fun j ↦ (θ j + θ (periodicNext j)) / 2 := by rfl
/-- Pointwise evaluation of `periodicFaceLimiter`. -/
@[simp, grind =] lemma periodicFaceLimiter_apply {N : ℕ} [NeZero N] (θ : Fin N → ℝ) (j : Fin N) :
    periodicFaceLimiter θ j = (θ j + θ (periodicNext j)) / 2 := by rfl
/-- `periodicFaceLimiter` preserves `[0, 1]`. -/
lemma periodicFaceLimiter_mem_Icc {N : ℕ} [NeZero N] {θ : Fin N → ℝ}
    (hθ : ∀ k, θ k ∈ Set.Icc 0 1) (j : Fin N) : periodicFaceLimiter θ j ∈ Set.Icc 0 1 :=
  ⟨by rw [periodicFaceLimiter_apply]; linarith [(hθ j).1, (hθ (periodicNext j)).1],
   by rw [periodicFaceLimiter_apply]; linarith [(hθ j).2, (hθ (periodicNext j)).2]⟩

/-- Integer-grid cell-interface limiter average `θ_{j+1/2} = (θ_j + θ_{j+1}) / 2`. -/
noncomputable def intFaceLimiter (θ : ℤ → ℝ) (j : ℤ) : ℝ := (θ j + θ (j + 1)) / 2
/-- Definitional unfolding of `intFaceLimiter`. -/
lemma intFaceLimiter_def (θ : ℤ → ℝ) : intFaceLimiter θ = fun j ↦ (θ j + θ (j + 1)) / 2 := by rfl
/-- Pointwise evaluation of `intFaceLimiter`. -/
@[simp, grind =] lemma intFaceLimiter_apply (θ : ℤ → ℝ) (j : ℤ) :
    intFaceLimiter θ j = (θ j + θ (j + 1)) / 2 := by rfl
/-- `intFaceLimiter` preserves `[0, 1]`. -/
lemma intFaceLimiter_mem_Icc {θ : ℤ → ℝ} (hθ : ∀ k, θ k ∈ Set.Icc 0 1) (j : ℤ) :
    intFaceLimiter θ j ∈ Set.Icc 0 1 :=
  ⟨by rw [intFaceLimiter_apply]; linarith [(hθ j).1, (hθ (j + 1)).1],
   by rw [intFaceLimiter_apply]; linarith [(hθ j).2, (hθ (j + 1)).2]⟩

/-- Full 3-stage 1D periodic `L-DIRK3` step `\eqref{eq:L-DIRK3}`. -/
def IsPeriodicLDirk3Step {N : ℕ} [NeZero N] (dx dt : ℝ)
    (fHat : (Fin N → ℝ) → Fin N → ℝ) (θ1 θ2 u0 u1 u2 u3 : Fin N → ℝ) : Prop :=
  let τ := dt / dx; let t1 := periodicFaceLimiter θ1; let t2 := periodicFaceLimiter θ2
  (∀ j : Fin N, u1 j = u0 j - τ * dirk3Nu * (fHat u1 j - fHat u1 (periodicPrev j))) ∧
  (∀ j : Fin N, u2 j = u0 j - τ * (
    (ldirk3A21 (t1 j) * fHat u1 j - ldirk3A21 (t1 (periodicPrev j)) * fHat u1 (periodicPrev j)) +
    (ldirk3A22 (t1 j) * fHat u2 j -
      ldirk3A22 (t1 (periodicPrev j)) * fHat u2 (periodicPrev j)))) ∧
  (∀ j : Fin N, u3 j = u0 j - τ * (
    (ldirk3A31 (t2 j) * fHat u1 j - ldirk3A31 (t2 (periodicPrev j)) * fHat u1 (periodicPrev j)) +
    (ldirk3A32 (t2 j) * fHat u2 j - ldirk3A32 (t2 (periodicPrev j)) * fHat u2 (periodicPrev j)) +
    (ldirk3A33 (t2 j) * fHat u3 j - ldirk3A33 (t2 (periodicPrev j)) * fHat u3 (periodicPrev j))))

/-- Definitional unfolding of `IsPeriodicLDirk3Step`. -/
lemma isPeriodicLDirk3Step_def {N : ℕ} [NeZero N] (dx dt : ℝ)
    (fHat : (Fin N → ℝ) → Fin N → ℝ) (θ1 θ2 u0 u1 u2 u3 : Fin N → ℝ) :
    IsPeriodicLDirk3Step dx dt fHat θ1 θ2 u0 u1 u2 u3 =
      let τ := dt / dx; let t1 := periodicFaceLimiter θ1; let t2 := periodicFaceLimiter θ2
      ((∀ j : Fin N, u1 j = u0 j - τ * dirk3Nu * (fHat u1 j - fHat u1 (periodicPrev j))) ∧
      (∀ j : Fin N, u2 j = u0 j - τ * (
        (ldirk3A21 (t1 j) * fHat u1 j -
          ldirk3A21 (t1 (periodicPrev j)) * fHat u1 (periodicPrev j)) +
        (ldirk3A22 (t1 j) * fHat u2 j -
          ldirk3A22 (t1 (periodicPrev j)) * fHat u2 (periodicPrev j)))) ∧
      (∀ j : Fin N, u3 j = u0 j - τ * (
        (ldirk3A31 (t2 j) * fHat u1 j -
          ldirk3A31 (t2 (periodicPrev j)) * fHat u1 (periodicPrev j)) +
        (ldirk3A32 (t2 j) * fHat u2 j -
          ldirk3A32 (t2 (periodicPrev j)) * fHat u2 (periodicPrev j)) +
        (ldirk3A33 (t2 j) * fHat u3 j -
          ldirk3A33 (t2 (periodicPrev j)) * fHat u3 (periodicPrev j))))) := by rfl

/-- Equivalence characterization of `IsPeriodicLDirk3Step`. -/
@[simp, grind =] lemma isPeriodicLDirk3Step_iff {N : ℕ} [NeZero N] {dx dt : ℝ}
    {fHat : (Fin N → ℝ) → Fin N → ℝ} {θ1 θ2 u0 u1 u2 u3 : Fin N → ℝ} :
    IsPeriodicLDirk3Step dx dt fHat θ1 θ2 u0 u1 u2 u3 ↔
      let τ := dt / dx; let t1 := periodicFaceLimiter θ1; let t2 := periodicFaceLimiter θ2
      (∀ j : Fin N, u1 j = u0 j - τ * dirk3Nu * (fHat u1 j - fHat u1 (periodicPrev j))) ∧
      (∀ j : Fin N, u2 j = u0 j - τ * (
        (ldirk3A21 (t1 j) * fHat u1 j -
          ldirk3A21 (t1 (periodicPrev j)) * fHat u1 (periodicPrev j)) +
        (ldirk3A22 (t1 j) * fHat u2 j -
          ldirk3A22 (t1 (periodicPrev j)) * fHat u2 (periodicPrev j)))) ∧
      (∀ j : Fin N, u3 j = u0 j - τ * (
        (ldirk3A31 (t2 j) * fHat u1 j -
          ldirk3A31 (t2 (periodicPrev j)) * fHat u1 (periodicPrev j)) +
        (ldirk3A32 (t2 j) * fHat u2 j -
          ldirk3A32 (t2 (periodicPrev j)) * fHat u2 (periodicPrev j)) +
        (ldirk3A33 (t2 j) * fHat u3 j -
          ldirk3A33 (t2 (periodicPrev j)) * fHat u3 (periodicPrev j)))) := by rfl

/-- Full 3-stage 1D integer-grid `L-DIRK3` step `\eqref{eq:L-DIRK3}` on `ℤ → ℝ`. -/
def IsIntLDirk3Step (dx dt : ℝ) (fHat : (ℤ → ℝ) → ℤ → ℝ)
    (θ1 θ2 u0 u1 u2 u3 : ℤ → ℝ) : Prop :=
  let τ := dt / dx; let t1 := intFaceLimiter θ1; let t2 := intFaceLimiter θ2
  (∀ j : ℤ, u1 j = u0 j - τ * dirk3Nu * (fHat u1 j - fHat u1 (j - 1))) ∧
  (∀ j : ℤ, u2 j = u0 j - τ * (
    (ldirk3A21 (t1 j) * fHat u1 j - ldirk3A21 (t1 (j - 1)) * fHat u1 (j - 1)) +
    (ldirk3A22 (t1 j) * fHat u2 j - ldirk3A22 (t1 (j - 1)) * fHat u2 (j - 1)))) ∧
  (∀ j : ℤ, u3 j = u0 j - τ * (
    (ldirk3A31 (t2 j) * fHat u1 j - ldirk3A31 (t2 (j - 1)) * fHat u1 (j - 1)) +
    (ldirk3A32 (t2 j) * fHat u2 j - ldirk3A32 (t2 (j - 1)) * fHat u2 (j - 1)) +
    (ldirk3A33 (t2 j) * fHat u3 j - ldirk3A33 (t2 (j - 1)) * fHat u3 (j - 1))))

/-- Definitional unfolding of `IsIntLDirk3Step`. -/
lemma isIntLDirk3Step_def (dx dt : ℝ) (fHat : (ℤ → ℝ) → ℤ → ℝ)
    (θ1 θ2 u0 u1 u2 u3 : ℤ → ℝ) :
    IsIntLDirk3Step dx dt fHat θ1 θ2 u0 u1 u2 u3 =
      let τ := dt / dx; let t1 := intFaceLimiter θ1; let t2 := intFaceLimiter θ2
      ((∀ j : ℤ, u1 j = u0 j - τ * dirk3Nu * (fHat u1 j - fHat u1 (j - 1))) ∧
      (∀ j : ℤ, u2 j = u0 j - τ * (
        (ldirk3A21 (t1 j) * fHat u1 j - ldirk3A21 (t1 (j - 1)) * fHat u1 (j - 1)) +
        (ldirk3A22 (t1 j) * fHat u2 j - ldirk3A22 (t1 (j - 1)) * fHat u2 (j - 1)))) ∧
      (∀ j : ℤ, u3 j = u0 j - τ * (
        (ldirk3A31 (t2 j) * fHat u1 j - ldirk3A31 (t2 (j - 1)) * fHat u1 (j - 1)) +
        (ldirk3A32 (t2 j) * fHat u2 j - ldirk3A32 (t2 (j - 1)) * fHat u2 (j - 1)) +
        (ldirk3A33 (t2 j) * fHat u3 j - ldirk3A33 (t2 (j - 1)) * fHat u3 (j - 1))))) := by rfl

/-- Equivalence characterization of `IsIntLDirk3Step`. -/
@[simp, grind =] lemma isIntLDirk3Step_iff {dx dt : ℝ} {fHat : (ℤ → ℝ) → ℤ → ℝ}
    {θ1 θ2 u0 u1 u2 u3 : ℤ → ℝ} :
    IsIntLDirk3Step dx dt fHat θ1 θ2 u0 u1 u2 u3 ↔
      let τ := dt / dx; let t1 := intFaceLimiter θ1; let t2 := intFaceLimiter θ2
      (∀ j : ℤ, u1 j = u0 j - τ * dirk3Nu * (fHat u1 j - fHat u1 (j - 1))) ∧
      (∀ j : ℤ, u2 j = u0 j - τ * (
        (ldirk3A21 (t1 j) * fHat u1 j - ldirk3A21 (t1 (j - 1)) * fHat u1 (j - 1)) +
        (ldirk3A22 (t1 j) * fHat u2 j - ldirk3A22 (t1 (j - 1)) * fHat u2 (j - 1)))) ∧
      (∀ j : ℤ, u3 j = u0 j - τ * (
        (ldirk3A31 (t2 j) * fHat u1 j - ldirk3A31 (t2 (j - 1)) * fHat u1 (j - 1)) +
        (ldirk3A32 (t2 j) * fHat u2 j - ldirk3A32 (t2 (j - 1)) * fHat u2 (j - 1)) +
        (ldirk3A33 (t2 j) * fHat u3 j - ldirk3A33 (t2 (j - 1)) * fHat u3 (j - 1)))) := by rfl

/-- Exact discrete mass conservation across all three stages of 1D periodic `L-DIRK3`. -/
theorem sum_periodicLDirk3Step_eq {N : ℕ} [NeZero N] {dx dt : ℝ}
    {fHat : (Fin N → ℝ) → Fin N → ℝ} {θ1 θ2 u0 u1 u2 u3 : Fin N → ℝ}
    (hstep : IsPeriodicLDirk3Step dx dt fHat θ1 θ2 u0 u1 u2 u3) :
    (∑ j : Fin N, u1 j = ∑ j : Fin N, u0 j) ∧ (∑ j : Fin N, u2 j = ∑ j : Fin N, u0 j) ∧
      (∑ j : Fin N, u3 j = ∑ j : Fin N, u0 j) := by
  have htel : ∀ g : Fin N → ℝ, ∑ j : Fin N, (g j - g (periodicPrev j)) = 0 := fun g ↦ by
    rw [Finset.sum_sub_distrib, sum_periodicPrev, sub_self]
  rcases hstep with ⟨h1, h2, h3⟩; refine ⟨?_, ?_, ?_⟩
  · simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, htel, mul_zero, sub_zero]
  · simp_rw [h2, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, htel,
      add_zero, mul_zero, sub_zero]
  · simp_rw [h3, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, htel,
      add_zero, mul_zero, sub_zero]

/-- Exact finite-window telescoping conservation law for integer-grid `L-DIRK3`. -/
theorem sum_Icc_intLDirk3Step_sub {dx dt : ℝ} {fHat : (ℤ → ℝ) → ℤ → ℝ}
    {θ1 θ2 u0 u1 u2 u3 : ℤ → ℝ} (hstep : IsIntLDirk3Step dx dt fHat θ1 θ2 u0 u1 u2 u3)
    {jMin jMax : ℤ} (h : jMin ≤ jMax) :
    ∑ j ∈ Finset.Icc jMin jMax, u3 j =
      (∑ j ∈ Finset.Icc jMin jMax, u0 j) - (dt / dx) *
        ((ldirk3A31 (intFaceLimiter θ2 jMax) * fHat u1 jMax -
            ldirk3A31 (intFaceLimiter θ2 (jMin - 1)) * fHat u1 (jMin - 1)) +
          (ldirk3A32 (intFaceLimiter θ2 jMax) * fHat u2 jMax -
            ldirk3A32 (intFaceLimiter θ2 (jMin - 1)) * fHat u2 (jMin - 1)) +
          (ldirk3A33 (intFaceLimiter θ2 jMax) * fHat u3 jMax -
            ldirk3A33 (intFaceLimiter θ2 (jMin - 1)) * fHat u3 (jMin - 1))) := by
  have h3 := hstep.2.2; simp_rw [h3, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 2; rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_Icc_sub_pred_int (F := fun k ↦ ldirk3A31 (intFaceLimiter θ2 k) * fHat u1 k) h,
    sum_Icc_sub_pred_int (F := fun k ↦ ldirk3A32 (intFaceLimiter θ2 k) * fHat u2 k) h,
    sum_Icc_sub_pred_int (F := fun k ↦ ldirk3A33 (intFaceLimiter θ2 k) * fHat u3 k) h]

/-- Constant-state consistency of 1D periodic `L-DIRK3` for arbitrary spatially varying limiters. -/
theorem isPeriodicLDirk3Step_const {N : ℕ} [NeZero N] (dx dt : ℝ) (fHat : ℝ → ℝ → ℝ)
    (θ1 θ2 : Fin N → ℝ) (c : ℝ) :
    IsPeriodicLDirk3Step dx dt (twoPointPeriodicFlux fHat) θ1 θ2
      (fun _ ↦ c) (fun _ ↦ c) (fun _ ↦ c) (fun _ ↦ c) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;>
    simp only [twoPointPeriodicFlux_apply, periodicFaceLimiter_apply, periodicNext_periodicPrev,
      sub_self, mul_zero, sub_zero]
  · simp [ldirk3A21_def, ldirk3A22_def, dirk3Tau2_def]; ring
  · simp [ldirk3A31_def, ldirk3A32_def, ldirk3A33_def, dirk3Beta1_def, dirk3Beta2_def]; ring

/-- For uniform scalar limiter `θ`, `IsPeriodicLDirk3Step` reduces to `uniformThetaTableau θ`. -/
theorem isPeriodicLDirk3Step_uniform_iff_uniformTheta {N : ℕ} [NeZero N] (dx dt θ : ℝ)
    (fHat : (Fin N → ℝ) → Fin N → ℝ) (u0 u1 u2 u3 : Fin N → ℝ) :
    IsPeriodicLDirk3Step dx dt fHat (fun _ ↦ θ) (fun _ ↦ θ) u0 u1 u2 u3 ↔
      ((uniformThetaTableau θ).IsStageSolution (periodicConservativeRhs dx fHat) dt u0
          ![u1, u2, u3] ∧
        u3 = (uniformThetaTableau θ).stageOut (periodicConservativeRhs dx fHat) dt u0
          ![u1, u2, u3]) := by
  let L := periodicConservativeRhs dx fHat
  have htf : ∀ j, periodicFaceLimiter (fun _ : Fin N ↦ θ) j = θ := fun _ ↦ by
    simp [periodicFaceLimiter_apply]
  have hSA := uniformThetaTableau_isStifflyAccurate θ
  have hv0 : (![u1, u2, u3] : Fin 3 → Fin N → ℝ) 0 = u1 := rfl
  have hv1 : (![u1, u2, u3] : Fin 3 → Fin N → ℝ) 1 = u2 := rfl
  have hv2 : (![u1, u2, u3] : Fin 3 → Fin N → ℝ) 2 = u3 := rfl
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hs : (uniformThetaTableau θ).IsStageSolution L dt u0 ![u1, u2, u3] := by
      rw [ButcherTableau.isStageSolution_iff_forall]; intro i
      rw [Fin.sum_univ_three, hv0, hv1, hv2]; ext j
      simp only [Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fin_cases i
      · change _ = (![u1, u2, u3] : Fin 3 → Fin N → ℝ) 0 j; rw [hv0]
        have hj := h1 j; simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          uniformThetaTableau, Matrix.of_apply, zero_mul, add_zero, L,
          periodicConservativeRhs_apply] at hj ⊢; rw [hj]; ring
      · change _ = (![u1, u2, u3] : Fin 3 → Fin N → ℝ) 1 j; rw [hv1]
        have hj := h2 j; simp only [Fin.isValue, Fin.val_one, Fin.val_zero, Fin.val_two,
          uniformThetaTableau, Matrix.of_apply, zero_mul, add_zero, htf, ldirk3A21_def,
          ldirk3A22_def, L, periodicConservativeRhs_apply] at hj ⊢; rw [hj]; ring
      · change _ = (![u1, u2, u3] : Fin 3 → Fin N → ℝ) 2 j; rw [hv2]
        have hj := h3 j; simp only [Fin.isValue, Fin.val_two, Fin.val_zero, Fin.val_one,
          uniformThetaTableau, Matrix.of_apply, htf, ldirk3A31_def, ldirk3A32_def, ldirk3A33_def,
          L, periodicConservativeRhs_apply] at hj ⊢; rw [hj]; ring
    exact ⟨hs, ((uniformThetaTableau θ).stageOut_eq_last_of_isStageSolution hSA hs).symm⟩
  · rintro ⟨hs, _⟩; have h := ButcherTableau.isStageSolution_iff_forall.mp hs
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · have hj := congrFun (h 0).symm j; rw [Fin.sum_univ_three, hv0] at hj
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, uniformThetaTableau, Matrix.of_apply, zero_mul, add_zero,
        periodicConservativeRhs_apply] at hj; rw [hj]; ring
    · have hj := congrFun (h 1).symm j; rw [Fin.sum_univ_three, hv0, hv1] at hj
      simp only [Fin.isValue, Fin.val_one, Fin.val_zero, Fin.val_two, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, uniformThetaTableau, Matrix.of_apply, zero_mul, add_zero,
        periodicConservativeRhs_apply] at hj
      simp only [htf, ldirk3A21_def, ldirk3A22_def]; rw [hj]; ring
    · have hj := congrFun (h 2).symm j; rw [Fin.sum_univ_three, hv0, hv1, hv2] at hj
      simp only [Fin.isValue, Fin.val_two, Fin.val_zero, Fin.val_one, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, uniformThetaTableau, Matrix.of_apply, periodicConservativeRhs_apply] at hj
      simp only [htf, ldirk3A31_def, ldirk3A32_def, ldirk3A33_def]; rw [hj]; ring

/-- Uniform `θ ≡ 1` reduction of 1D periodic `L-DIRK3` to Alexander's `dirk3Tableau`. -/
theorem isPeriodicLDirk3Step_one_iff_dirk3 {N : ℕ} [NeZero N] (dx dt : ℝ)
    (fHat : (Fin N → ℝ) → Fin N → ℝ) (u0 u1 u2 u3 : Fin N → ℝ) :
    IsPeriodicLDirk3Step dx dt fHat (fun _ ↦ 1) (fun _ ↦ 1) u0 u1 u2 u3 ↔
      (dirk3Tableau.IsStageSolution (periodicConservativeRhs dx fHat) dt u0 ![u1, u2, u3] ∧
        u3 = dirk3Tableau.stageOut (periodicConservativeRhs dx fHat) dt u0 ![u1, u2, u3]) := by
  simpa [uniformThetaTableau_one] using
    isPeriodicLDirk3Step_uniform_iff_uniformTheta dx dt 1 fHat u0 u1 u2 u3

/-- Uniform `θ ≡ 0` reduction of 1D periodic `L-DIRK3` to `ieThreeTableau` (`IE-IE-IE`). -/
theorem isPeriodicLDirk3Step_zero_iff_ieThree {N : ℕ} [NeZero N] (dx dt : ℝ)
    (fHat : (Fin N → ℝ) → Fin N → ℝ) (u0 u1 u2 u3 : Fin N → ℝ) :
    IsPeriodicLDirk3Step dx dt fHat (fun _ ↦ 0) (fun _ ↦ 0) u0 u1 u2 u3 ↔
      (ieThreeTableau.IsStageSolution (periodicConservativeRhs dx fHat) dt u0 ![u1, u2, u3] ∧
        u3 = ieThreeTableau.stageOut (periodicConservativeRhs dx fHat) dt u0 ![u1, u2, u3]) := by
  simpa [uniformThetaTableau_zero] using
    isPeriodicLDirk3Step_uniform_iff_uniformTheta dx dt 0 fHat u0 u1 u2 u3

/-- **Explicit `L-DIRK3` (`θ ≡ 0`) TVD & `[0, 1]` Witness on `Fin 4`**. -/
theorem ldirk3_zero_periodic_rusanov_tvd_witness_fin4 {dt : ℝ} (hdt : 0 ≤ dt) :
    let u0 : Fin 4 → ℝ := ![1, 0, 0, 0]; let fHat := twoPointPeriodicFlux (rusanovFlux id 1)
    ∃ u1 u2 u3 : Fin 4 → ℝ,
      IsPeriodicLDirk3Step 1 dt fHat (fun _ ↦ 0) (fun _ ↦ 0) u0 u1 u2 u3 ∧
      periodicTotalVariation u3 ≤ periodicTotalVariation u0 ∧ ∀ j : Fin 4, 0 ≤ u3 j ∧ u3 j ≤ 1 := by
  intro u0 fHat; set u1 := be4Inv (dirk3Nu * dt) u0
  set u2 := be4Inv (((1 - dirk3Nu) / 2) * dt) u1; set u3 := be4Inv (((1 - dirk3Nu) / 2) * dt) u2
  have hu1 : u1 = u0 + (dirk3Nu * dt) • periodicConservativeRhs 1 fHat u1 :=
    be4Inv_spec (mul_nonneg dirk3Nu_pos.le hdt) u0
  have hu2 : u2 = u1 + ((1 - dirk3Nu) / 2 * dt) • periodicConservativeRhs 1 fHat u2 :=
    be4Inv_spec (mul_nonneg (by linarith [dirk3Nu_mem_Icc.2]) hdt) u1
  have hu3 : u3 = u2 + ((1 - dirk3Nu) / 2 * dt) • periodicConservativeRhs 1 fHat u3 :=
    be4Inv_spec (mul_nonneg (by linarith [dirk3Nu_mem_Icc.2]) hdt) u2
  have hs : ieThreeTableau.IsStageSolution (periodicConservativeRhs 1 fHat) dt u0
      ![u1, u2, u3] := by
    rw [ButcherTableau.isStageSolution_iff_forall]; intro i; rw [Fin.sum_univ_three]
    fin_cases i
    · simpa [ieThreeTableau, smul_smul, mul_comm] using hu1.symm
    · have h := hu2.symm; nth_rw 1 [hu1] at h
      simp only [Fin.isValue, Fin.val_one, Fin.val_zero, Fin.val_two, ieThreeTableau,
        Matrix.of_apply, zero_smul, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, smul_add,
        smul_smul, mul_comm dt]; simpa [mul_comm, add_assoc] using h
    · have h := hu3.symm; nth_rw 1 [hu2, hu1] at h
      simp only [Fin.isValue, Fin.val_two, Fin.val_zero, Fin.val_one, ieThreeTableau,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, smul_add,
        smul_smul, mul_comm dt]; simpa [mul_comm, add_assoc] using h
  have hout : u3 = ieThreeTableau.stageOut (periodicConservativeRhs 1 fHat) dt u0 ![u1, u2, u3] :=
    (ieThreeTableau.stageOut_eq_last_of_isStageSolution
      (uniformThetaTableau_zero ▸ uniformThetaTableau_isStifflyAccurate 0) hs).symm
  have htvd := ieThreeTableau_periodic_rusanov_tvd_and_bounds (f := id) (aMax := 1) (α := 1)
    (dx := 1) (dt := dt) (fun a b ↦ by simp) le_rfl one_pos hdt hs
  rw [← hout] at htvd
  exact ⟨u1, u2, u3, (isPeriodicLDirk3Step_zero_iff_ieThree 1 dt fHat u0 u1 u2 u3).mpr ⟨hs, hout⟩,
    htvd.1, htvd.2 fun k ↦ by fin_cases k <;> norm_num [u0]⟩

private noncomputable def cyclic4Solve (d r : Fin 4 → ℝ) (j : Fin 4) : ℝ :=
  let p : Fin 4 → ℝ := fun k ↦ 1 + d k
  let D : ℝ := p 0 * p 1 * p 2 * p 3 - d 0 * d 1 * d 2 * d 3
  let j1 := periodicPrev j; let j2 := periodicPrev j1; let j3 := periodicPrev j2
  (p j1 * p j2 * p j3 * r j + d j1 * p j2 * p j3 * r j1 +
    d j1 * d j2 * p j3 * r j2 + d j1 * d j2 * d j3 * r j3) / D

private lemma cyclic4Solve_spec {d : Fin 4 → ℝ} (hd : ∀ j : Fin 4, 0 ≤ d j) (r : Fin 4 → ℝ) :
    ∀ j : Fin 4,
      (1 + d j) * cyclic4Solve d r j - d (periodicPrev j) * cyclic4Solve d r (periodicPrev j) =
        r j := by
  have hD_pos : 0 < (1 + d 0) * (1 + d 1) * (1 + d 2) * (1 + d 3) - d 0 * d 1 * d 2 * d 3 := by
    have h01 : d 0 * d 1 < (1 + d 0) * (1 + d 1) := by nlinarith [hd 0, hd 1]
    have h23 : d 2 * d 3 < (1 + d 2) * (1 + d 3) := by nlinarith [hd 2, hd 3]
    have h01_nn : 0 ≤ d 0 * d 1 := mul_nonneg (hd 0) (hd 1)
    have h23_nn : 0 ≤ d 2 * d 3 := mul_nonneg (hd 2) (hd 3)
    have hp01 : 0 < (1 + d 0) * (1 + d 1) := by linarith
    nlinarith
  have hD : (1 + d 0) * (1 + d 1) * (1 + d 2) * (1 + d 3) - d 0 * d 1 * d 2 * d 3 ≠ 0 := hD_pos.ne'
  intro j; fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, cyclic4Solve,
      pPrev (0 : Fin 4) 3, pPrev (1 : Fin 4) 0, pPrev (2 : Fin 4) 1, pPrev (3 : Fin 4) 2] <;>
    (rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_eq_iff hD]; ring)

/-- **Non-Uniform Spatially-Varying Local-Limiter `L-DIRK3` Witness on `Fin 4`**:
for `u0 = ![1, 0, 0, 0]`, unit-speed Rusanov flux `rusanovFlux id 1`, any `dt > 0`, and
spatially varying `[0, 1]` local limiters `θ1 = ![1, 1, 0, 0]` and `θ2 = ![0, 1, 1, 0]`
(with distinct interface values `periodicFaceLimiter θ1 0 ≠ periodicFaceLimiter θ1 2` and
`periodicFaceLimiter θ2 1 ≠ periodicFaceLimiter θ2 3`), an exact 3-stage `IsPeriodicLDirk3Step`
solution `(u1, u2, u3)` exists and conserves total discrete mass across all three stages. -/
theorem ldirk3_nonuniform_local_limiter_witness_fin4 {dt : ℝ} (hdt : 0 ≤ dt) :
    let u0 : Fin 4 → ℝ := ![1, 0, 0, 0]
    let fHat := twoPointPeriodicFlux (rusanovFlux id 1)
    let θ1 : Fin 4 → ℝ := ![1, 1, 0, 0]
    let θ2 : Fin 4 → ℝ := ![0, 1, 1, 0]
    (∀ k : Fin 4, θ1 k ∈ Set.Icc 0 1 ∧ θ2 k ∈ Set.Icc 0 1) ∧
      periodicFaceLimiter θ1 0 ≠ periodicFaceLimiter θ1 2 ∧
      periodicFaceLimiter θ2 1 ≠ periodicFaceLimiter θ2 3 ∧
      ∃ u1 u2 u3 : Fin 4 → ℝ,
        IsPeriodicLDirk3Step 1 dt fHat θ1 θ2 u0 u1 u2 u3 ∧
        (∑ j : Fin 4, u1 j = ∑ j : Fin 4, u0 j) ∧
        (∑ j : Fin 4, u2 j = ∑ j : Fin 4, u0 j) ∧
        (∑ j : Fin 4, u3 j = ∑ j : Fin 4, u0 j) := by
  intro u0 fHat θ1 θ2
  have hθ_mem : ∀ k : Fin 4, θ1 k ∈ Set.Icc 0 1 ∧ θ2 k ∈ Set.Icc 0 1 := fun k ↦ by
    fin_cases k <;> norm_num [θ1, θ2]
  have hf_id : ∀ (v : Fin 4 → ℝ) (j : Fin 4), fHat v j = v j := fun v j ↦ by
    simp only [fHat, twoPointPeriodicFlux_apply, rusanovFlux_def, id_eq]; ring
  let t1 := periodicFaceLimiter θ1
  let t2 := periodicFaceLimiter θ2
  have ht1_mem : ∀ j : Fin 4, t1 j ∈ Set.Icc 0 1 :=
    fun j ↦ periodicFaceLimiter_mem_Icc (fun k ↦ (hθ_mem k).1) j
  have ht2_mem : ∀ j : Fin 4, t2 j ∈ Set.Icc 0 1 :=
    fun j ↦ periodicFaceLimiter_mem_Icc (fun k ↦ (hθ_mem k).2) j
  let d1 : Fin 4 → ℝ := fun _ ↦ dt * dirk3Nu
  let u1 : Fin 4 → ℝ := cyclic4Solve d1 u0
  let d2 : Fin 4 → ℝ := fun j ↦ dt * ldirk3A22 (t1 j)
  let r2 : Fin 4 → ℝ := fun j ↦
    u0 j - dt * (ldirk3A21 (t1 j) * u1 j - ldirk3A21 (t1 (periodicPrev j)) * u1 (periodicPrev j))
  let u2 : Fin 4 → ℝ := cyclic4Solve d2 r2
  let d3 : Fin 4 → ℝ := fun j ↦ dt * ldirk3A33 (t2 j)
  let r3 : Fin 4 → ℝ := fun j ↦
    u0 j - dt * ((ldirk3A31 (t2 j) * u1 j -
        ldirk3A31 (t2 (periodicPrev j)) * u1 (periodicPrev j)) +
      (ldirk3A32 (t2 j) * u2 j - ldirk3A32 (t2 (periodicPrev j)) * u2 (periodicPrev j)))
  let u3 : Fin 4 → ℝ := cyclic4Solve d3 r3
  have hd1 : ∀ j, 0 ≤ d1 j := fun _ ↦ mul_nonneg hdt dirk3Nu_pos.le
  have hd2 : ∀ j, 0 ≤ d2 j := fun j ↦ mul_nonneg hdt (ldirk3A22_pos (ht1_mem j)).le
  have hd3 : ∀ j, 0 ≤ d3 j := fun j ↦ by
    dsimp [d3]; rw [ldirk3A33_def, ← ldirk3A22_def]
    exact mul_nonneg hdt (ldirk3A22_pos (ht2_mem j)).le
  have hstep : IsPeriodicLDirk3Step 1 dt fHat θ1 θ2 u0 u1 u2 u3 := by
    rw [isPeriodicLDirk3Step_iff]; refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · have hj := cyclic4Solve_spec hd1 u0 j
      simp only [d1, u1, div_one, hf_id] at hj ⊢; linarith
    · have hj := cyclic4Solve_spec hd2 r2 j
      simp only [d2, u2, r2, t1, div_one, hf_id] at hj ⊢; linarith
    · have hj := cyclic4Solve_spec hd3 r3 j
      simp only [d3, u3, r3, t2, div_one, hf_id] at hj ⊢; linarith
  have hmass := sum_periodicLDirk3Step_eq hstep
  refine ⟨hθ_mem, ?_, ?_, u1, u2, u3, hstep, hmass.1, hmass.2.1, hmass.2.2⟩
  · simp only [periodicFaceLimiter_apply, pNext (0 : Fin 4) 1, pNext (2 : Fin 4) 3, θ1]; norm_num
  · simp only [periodicFaceLimiter_apply, pNext (1 : Fin 4) 2, pNext (3 : Fin 4) 0, θ2]; norm_num

end LDirk31D

end Papers.arxiv_2210_14075
