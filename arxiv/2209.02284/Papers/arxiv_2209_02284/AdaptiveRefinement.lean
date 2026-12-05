module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Tan, Dimos V. Dimarogonas,
   "Compatibility checking of multiple control barrier functions for input constrained systems",
   arXiv:2209.02284 (v1), https://arxiv.org/abs/2209.02284. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02284.Verification

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Adaptive Refinement and Local Lipschitz Bounds (Section IV.D)

This module formalizes Section IV.D ("Other improvements") of Xiao Tan and Dimos V. Dimarogonas,
"Compatibility checking of multiple control barrier functions for input constrained systems"
(`arXiv:2209.02284v1`), under standard Lean axioms.

## Main declarations

1. **Local Lipschitz bounds on individual $n$-cubes**:
   `localExpandRadius_ge_global`, `localExpandRadiusReal_ge_global`,
   `proposition3_local_probe_and_expand`, and `local_lipschitz_of_global_subset`.
2. **Adaptive step-size refinement $r' \leftarrow \min(\rho, \lambda r)$**:
   `adaptiveStepRadius`, `adaptiveStepRadius_pos`, `adaptiveStepRadius_le_min_of_nonneg`,
   `adaptiveActiveCells`, `adaptiveAlgReturnsFalseAt`, `adaptiveAlgReturnsTrueAt`,
   `adaptiveAlgLBCaseCAt`, `adaptive_theorem1_part1_sound_true`,
   `adaptive_theorem1_part1_sound_false`, `adaptive_theorem1_part2_termination`, and
   `adaptive_theorem1_part3_lower_bound`.

## Source correspondence

- `main.tex` Section IV.D, paragraph 1 (lines 535--536): using tighter local Lipschitz bounds
  $L_{A,\infty}, L_{b,\infty}$ on $B(x, r)$ yields a larger or equal guaranteed radius $\rho(x)$
  while preserving the probe-and-expand certificate (`localExpandRadius_ge_global`,
  `proposition3_local_probe_and_expand`).
- `main.tex` Section IV.D, paragraph 2 (lines 537--538): replacing the fixed child lattice size
  $r' \leftarrow \lambda r$ in Line 11 of Algorithm 2 with the adaptive update
  $r' \leftarrow \min(\rho(x), \lambda r)$ preserves all three parts of Theorem 1
  (`adaptive_theorem1_part1_sound_true`, `adaptive_theorem1_part1_sound_false`,
  `adaptive_theorem1_part2_termination`, `adaptive_theorem1_part3_lower_bound`).

## Mathematical remark

- In Section IV.D (line 537), when the compatibility margin satisfies $c(x) = 0$, the guaranteed
  compatible cube side length vanishes ($\rho(x) = 0$), so $\min(\rho(x), \lambda r) = 0$ even
  though $\lambda r > 0$. Under strict positivity $c(x) > 0$ (and in particular under robust
  compatibility $\eta > 0$), $\min(\rho(x), \lambda r) > 0$ holds at every refinement step
  (`adaptiveStepRadius_pos`).
-/

@[expose] public section

open Filter Metric Set
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2209_02284

/-! ## 1. Local Lipschitz Bounds on Individual $n$-Cubes -/

section LocalLipschitz

/-- Tighter local Lipschitz constants `LA_loc ≤ LA_glob` and `Lb_loc ≤ Lb_glob` yield a larger or
equal guaranteed compatible cube side length `expandRadius` in `WithTop ℝ`. -/
theorem localExpandRadius_ge_global {LA_loc Lb_loc LA_glob Lb_glob c uNorm : ℝ}
    (hLA₀ : 0 ≤ LA_loc) (hLb₀ : 0 ≤ Lb_loc)
    (hLA : LA_loc ≤ LA_glob) (hLb : Lb_loc ≤ Lb_glob)
    (hc : 0 ≤ c) (hu : 0 ≤ uNorm) :
    expandRadius LA_glob Lb_glob c uNorm ≤ expandRadius LA_loc Lb_loc c uNorm := by
  have hden_le : LA_loc * uNorm + Lb_loc ≤ LA_glob * uNorm + Lb_glob :=
    add_le_add (mul_le_mul_of_nonneg_right hLA hu) hLb
  have hden_loc_nonneg : 0 ≤ LA_loc * uNorm + Lb_loc := by positivity
  rw [expandRadius_def, expandRadius_def]
  by_cases h0_glob : LA_glob * uNorm + Lb_glob = 0
  · have h0_loc : LA_loc * uNorm + Lb_loc = 0 := by linarith
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h0_glob h,
      ite_eq_left_iff.mpr fun h ↦ absurd h0_loc h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0_glob]
    by_cases h0_loc : LA_loc * uNorm + Lb_loc = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0_loc h]
      rcases hc.eq_or_lt with rfl | hc_pos
      · rw [ite_eq_right_iff.mpr (by norm_num)]
        norm_num
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc_pos h]
        exact le_top
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0_loc]
      have hden_loc_pos : 0 < LA_loc * uNorm + Lb_loc :=
        lt_of_le_of_ne hden_loc_nonneg (Ne.symm h0_loc)
      exact WithTop.coe_le_coe.mpr (div_le_div_of_nonneg_left (by linarith) hden_loc_pos hden_le)

/-- Tighter local Lipschitz constants `LA_loc ≤ LA_glob` and `Lb_loc ≤ Lb_glob` yield a larger or
equal real-valued guaranteed radius `expandRadiusReal` whenever the local denominator is nonzero. -/
theorem localExpandRadiusReal_ge_global {LA_loc Lb_loc LA_glob Lb_glob c uNorm : ℝ}
    (hLA₀ : 0 ≤ LA_loc) (hLb₀ : 0 ≤ Lb_loc)
    (hLA : LA_loc ≤ LA_glob) (hLb : Lb_loc ≤ Lb_glob)
    (hc : 0 ≤ c) (hu : 0 ≤ uNorm) (hden_loc : LA_loc * uNorm + Lb_loc ≠ 0) :
    expandRadiusReal LA_glob Lb_glob c uNorm ≤ expandRadiusReal LA_loc Lb_loc c uNorm := by
  have hden_le : LA_loc * uNorm + Lb_loc ≤ LA_glob * uNorm + Lb_glob :=
    add_le_add (mul_le_mul_of_nonneg_right hLA hu) hLb
  have hden_loc_nonneg : 0 ≤ LA_loc * uNorm + Lb_loc := by positivity
  have hden_loc_pos : 0 < LA_loc * uNorm + Lb_loc :=
    lt_of_le_of_ne hden_loc_nonneg (Ne.symm hden_loc)
  have hden_glob : LA_glob * uNorm + Lb_glob ≠ 0 := by linarith
  rw [expandRadiusReal_def, expandRadiusReal_def,
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hden_glob,
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hden_loc]
  exact div_le_div_of_nonneg_left (by linarith) hden_loc_pos hden_le

/-- Global Lipschitz bounds on `boundBox C r₀` automatically restrict to local Lipschitz bounds on
`nCube x r ∩ boundBox C r₀`. -/
theorem local_lipschitz_of_global_subset {n m N : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {C : Set (Fin n → ℝ)} {r₀ LA Lb : ℝ}
    (hlip : HasCbfLipschitzBoundsOn f g h α (boundBox C r₀) LA Lb) (x : Fin n → ℝ) (r : ℝ) :
    HasCbfLipschitzBoundsOn f g h α (nCube x r ∩ boundBox C r₀) LA Lb :=
  hlip.mono Set.inter_subset_right

/-- **Local probe-and-expand certificate**: using local Lipschitz constants `LA_loc, Lb_loc` on
`nCube x r ∩ S` certifies CBF admissibility throughout `nCube x r ∩ S` within `expandRadius`. -/
theorem proposition3_local_probe_and_expand {n m N : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} {S : Set (Fin n → ℝ)}
    {x x' : Fin n → ℝ} {r LA_loc Lb_loc c : ℝ} (hr : 0 ≤ r)
    (hlip_loc : HasCbfLipschitzBoundsOn f g h α (nCube x r ∩ S) LA_loc Lb_loc)
    (hx : x ∈ S) (hx' : x' ∈ nCube x r ∩ S) {uStar : Fin m → ℝ} (hu : uStar ∈ U) (hc : 0 < c)
    (hmargin : ∀ i, c ≤ (cbfMatrix g h x *ᵥ uStar + cbfVector f h α x) i)
    (hrad : ((2 * ‖x' - x‖ : ℝ) : WithTop ℝ) ≤ expandRadius LA_loc Lb_loc c ‖uStar‖) :
    uStar ∈ cbfAdmissibleSet f g h α U x' :=
  proposition3_probe_and_expand hlip_loc ⟨self_mem_nCube x hr, hx⟩ hx' hu hc hmargin hrad

end LocalLipschitz

/-! ## 2. Adaptive Lattice Step Size $r' \leftarrow \min(\rho, \lambda r)$ -/

section AdaptiveStep

/-- Adaptive child cube size $r' = \min(\rho(x), \lambda r)$ proposed in Section IV.D. -/
noncomputable def adaptiveStepRadius (LA Lb c uNorm lam r : ℝ) : ℝ :=
  min (expandRadiusReal LA Lb c uNorm) (lam * r)

/-- Defining equality for `adaptiveStepRadius`. -/
theorem adaptiveStepRadius_def (LA Lb c uNorm lam r : ℝ) :
    adaptiveStepRadius LA Lb c uNorm lam r =
      min (expandRadiusReal LA Lb c uNorm) (lam * r) :=
  rfl

/-- `adaptiveStepRadius` never exceeds the standard geometric step `lam * r`. -/
theorem adaptiveStepRadius_le_mul (LA Lb c uNorm lam r : ℝ) :
    adaptiveStepRadius LA Lb c uNorm lam r ≤ lam * r :=
  min_le_right _ _

/-- `adaptiveStepRadius` never exceeds `expandRadiusReal LA Lb c uNorm`. -/
theorem adaptiveStepRadius_le_expandRadiusReal (LA Lb c uNorm lam r : ℝ) :
    adaptiveStepRadius LA Lb c uNorm lam r ≤ expandRadiusReal LA Lb c uNorm :=
  min_le_left _ _

/-- Nonnegativity of `adaptiveStepRadius` under nonnegative parameters. -/
theorem adaptiveStepRadius_nonneg {LA Lb c uNorm lam r : ℝ}
    (hLA : 0 ≤ LA) (hLb : 0 ≤ Lb) (hc : 0 ≤ c) (hu : 0 ≤ uNorm)
    (hlam : 0 ≤ lam) (hr : 0 ≤ r) :
    0 ≤ adaptiveStepRadius LA Lb c uNorm lam r :=
  le_min (expandRadiusReal_nonneg hLA hLb hc hu) (mul_nonneg hlam hr)

/-- Strict positivity of `adaptiveStepRadius` when `0 < c`, `0 < lam`, `0 < r`, and
`0 < LA * uNorm + Lb`. -/
theorem adaptiveStepRadius_pos {LA Lb c uNorm lam r : ℝ}
    (hc : 0 < c) (hden : 0 < LA * uNorm + Lb) (hlam : 0 < lam) (hr : 0 < r) :
    0 < adaptiveStepRadius LA Lb c uNorm lam r := by
  rw [adaptiveStepRadius_def, expandRadiusReal_def,
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hden.ne']
  exact lt_min (div_pos (by linarith) hden) (mul_pos hlam hr)

/-- Boundary behavior at zero margin `c = 0` when `0 ≤ lam * r`: `adaptiveStepRadius` vanishes. -/
theorem adaptiveStepRadius_eq_zero_of_margin_eq_zero {LA Lb uNorm lam r : ℝ}
    (hlr : 0 ≤ lam * r) :
    adaptiveStepRadius LA Lb 0 uNorm lam r = 0 := by
  have h0 : expandRadiusReal LA Lb 0 uNorm = 0 := by
    rw [expandRadiusReal_def]
    split_ifs <;> ring
  rw [adaptiveStepRadius_def, h0]
  exact min_eq_left hlr

/-- Round-by-round active `(center, radius)` cells for Algorithm 2 with the adaptive child radius
$r' \leftarrow \min(\rho(x), \lambda r)$ from Section IV.D. -/
noncomputable def adaptiveActiveCells {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (C : Set (Fin n → ℝ))
    (r₀ lam LA Lb : ℝ) : ℕ → Set ((Fin n → ℝ) × ℝ)
  | 0 => gridSampling C r₀
  | k + 1 =>
    ⋃ cell ∈ {cell ∈ adaptiveActiveCells f g h α U C r₀ lam LA Lb k |
      0 ≤ compatMargin f g h α U cell.1 ∧
      ¬ ((cell.2 : ℝ) : WithTop ℝ) ≤
        expandRadius LA Lb (compatMargin f g h α U cell.1) ‖optimalInput f g h α U cell.1‖},
      gridSampling
        (closure ((nCube cell.1 cell.2 ∩ checkingKernel C r₀ lam) \
          nCube cell.1 (expandRadiusReal LA Lb (compatMargin f g h α U cell.1)
            ‖optimalInput f g h α U cell.1‖)))
        (adaptiveStepRadius LA Lb (compatMargin f g h α U cell.1)
          ‖optimalInput f g h α U cell.1‖ lam cell.2)

/-- Round-`0` equation for `adaptiveActiveCells`. -/
theorem adaptiveActiveCells_zero {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (C : Set (Fin n → ℝ))
    (r₀ lam LA Lb : ℝ) :
    adaptiveActiveCells f g h α U C r₀ lam LA Lb 0 = gridSampling C r₀ :=
  rfl

/-- Successor-round equation for `adaptiveActiveCells`. -/
theorem adaptiveActiveCells_succ {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (C : Set (Fin n → ℝ))
    (r₀ lam LA Lb : ℝ) (k : ℕ) :
    adaptiveActiveCells f g h α U C r₀ lam LA Lb (k + 1) =
      ⋃ cell ∈ {cell ∈ adaptiveActiveCells f g h α U C r₀ lam LA Lb k |
        0 ≤ compatMargin f g h α U cell.1 ∧
        ¬ ((cell.2 : ℝ) : WithTop ℝ) ≤
          expandRadius LA Lb (compatMargin f g h α U cell.1) ‖optimalInput f g h α U cell.1‖},
        gridSampling
          (closure ((nCube cell.1 cell.2 ∩ checkingKernel C r₀ lam) \
            nCube cell.1 (expandRadiusReal LA Lb (compatMargin f g h α U cell.1)
              ‖optimalInput f g h α U cell.1‖)))
          (adaptiveStepRadius LA Lb (compatMargin f g h α U cell.1)
            ‖optimalInput f g h α U cell.1‖ lam cell.2) :=
  rfl

/-- Every active cell `(x, r)` at round `k` has `0 ≤ r ≤ lam ^ k * r₀` and `x ∈ boundBox C r₀`. -/
theorem adaptiveActiveCells_props {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) {C : Set (Fin n → ℝ)} (hC : IsCompact C)
    {r₀ lam LA Lb : ℝ} (hr₀ : 0 < r₀) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hLA : 0 ≤ LA) (hLb : 0 ≤ Lb) (k : ℕ) :
    ∀ cell ∈ adaptiveActiveCells f g h α U C r₀ lam LA Lb k,
      0 ≤ cell.2 ∧ cell.2 ≤ lam ^ k * r₀ ∧ cell.1 ∈ boundBox C r₀ := by
  induction k with
  | zero =>
      intro cell hcell
      rw [adaptiveActiveCells_zero, mem_gridSampling_iff] at hcell
      refine ⟨hcell.2 ▸ hr₀.le, ?_, gridPoints_subset_boundBox C r₀ hcell.1⟩
      rw [hcell.2, pow_zero, one_mul]
  | succ k ih =>
      intro cell hcell
      rw [adaptiveActiveCells_succ] at hcell
      rcases Set.mem_iUnion₂.mp hcell with ⟨parent, hparent_filt, hcell_gs⟩
      obtain ⟨hr_nonneg, hr_le, _⟩ := ih parent hparent_filt.1
      rw [mem_gridSampling_iff] at hcell_gs
      have hr'_nonneg : 0 ≤ cell.2 := hcell_gs.2 ▸
        adaptiveStepRadius_nonneg hLA hLb hparent_filt.2.1 (norm_nonneg _) hlam₀ hr_nonneg
      have hr'_le_mul : cell.2 ≤ lam * parent.2 :=
        hcell_gs.2 ▸ adaptiveStepRadius_le_mul _ _ _ _ _ _
      have hr'_le : cell.2 ≤ lam ^ (k + 1) * r₀ := by
        calc cell.2 ≤ lam * parent.2 := hr'_le_mul
          _ ≤ lam * (lam ^ k * r₀) := mul_le_mul_of_nonneg_left hr_le hlam₀
          _ = lam ^ (k + 1) * r₀ := by rw [pow_succ']; ring
      have hsub : closure ((nCube parent.1 parent.2 ∩ checkingKernel C r₀ lam) \
          nCube parent.1 (expandRadiusReal LA Lb (compatMargin f g h α U parent.1)
            ‖optimalInput f g h α U parent.1‖)) ⊆ checkingKernel C r₀ lam :=
        closure_minimal
          (Set.sdiff_subset.trans Set.inter_subset_right)
          (isClosed_checkingKernel hC hr₀ lam)
      have hr'_le_lr₀ : cell.2 ≤ lam * r₀ := by
        calc cell.2 ≤ lam ^ (k + 1) * r₀ := hr'_le
          _ = lam ^ k * (lam * r₀) := by rw [pow_succ']; ring
          _ ≤ 1 * (lam * r₀) :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hlam₀ hlam₁) (mul_nonneg hlam₀ hr₀.le)
          _ = lam * r₀ := one_mul _
      have hcell_gp : cell.1 ∈ gridPoints
          (closure ((nCube parent.1 parent.2 ∩ checkingKernel C r₀ lam) \
            nCube parent.1 (expandRadiusReal LA Lb (compatMargin f g h α U parent.1)
              ‖optimalInput f g h α U parent.1‖))) cell.2 := by
        rw [hcell_gs.2]
        exact hcell_gs.1
      exact ⟨hr'_nonneg, hr'_le, gridPoints_child_subset_boundBox hsub hr'_le_lr₀ hcell_gp⟩

/-- Round-by-round coverage invariant for the adaptive refinement algorithm whenever every
unterminated parent cell has strictly positive margin `0 < compatMargin` (so `0 < r'`). -/
theorem adaptive_checkingKernel_coverage {n m N : ℕ} [NeZero N] {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {C : Set (Fin n → ℝ)} (hC : IsCompact C) {r₀ lam LA Lb : ℝ} (hr₀ : 0 < r₀)
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hlip : HasCbfLipschitzBoundsOn f g h α (boundBox C r₀) LA Lb) (k : ℕ)
    (hpos : ∀ j < k, ∀ cell ∈ adaptiveActiveCells f g h α U C r₀ lam LA Lb j,
      0 < compatMargin f g h α U cell.1) :
    (∀ cell ∈ adaptiveActiveCells f g h α U C r₀ lam LA Lb k, 0 < cell.2) ∧
    ∀ y ∈ checkingKernel C r₀ lam,
      (cbfAdmissibleSet f g h α U y).Nonempty ∨
        y ∈ ⋃ cell ∈ adaptiveActiveCells f g h α U C r₀ lam LA Lb k, nCube cell.1 cell.2 := by
  induction k with
  | zero =>
      refine ⟨fun cell hcell ↦ ?_, fun y hy ↦ Or.inr ?_⟩
      · rw [adaptiveActiveCells_zero, mem_gridSampling_iff] at hcell
        exact hcell.2 ▸ hr₀
      · rcases Set.mem_iUnion₂.mp hy.1 with ⟨p, hp, hyp⟩
        exact Set.mem_iUnion₂.mpr ⟨(p, r₀), mem_gridSampling_iff.mpr ⟨hp, rfl⟩, hyp⟩
  | succ k ih =>
      have hprev : ∀ j < k, ∀ cell ∈ adaptiveActiveCells f g h α U C r₀ lam LA Lb j,
          0 < compatMargin f g h α U cell.1 := fun j hj ↦ hpos j (Nat.lt_succ_of_lt hj)
      obtain ⟨hrk_pos_all, hcov_k⟩ := ih hprev
      refine ⟨fun child hchild ↦ ?_, fun y hy ↦ ?_⟩
      · rw [adaptiveActiveCells_succ] at hchild
        rcases Set.mem_iUnion₂.mp hchild with ⟨parent, hparent_filt, hchild_gs⟩
        rw [mem_gridSampling_iff] at hchild_gs
        have hc_pos : 0 < compatMargin f g h α U parent.1 :=
          hpos k (Nat.lt_succ_self k) parent hparent_filt.1
        have hnot : ¬ ((parent.2 : ℝ) : WithTop ℝ) ≤
            expandRadius LA Lb (compatMargin f g h α U parent.1)
              ‖optimalInput f g h α U parent.1‖ := hparent_filt.2.2
        have hden_ne : LA * ‖optimalInput f g h α U parent.1‖ + Lb ≠ 0 := by
          intro h0
          have htop : expandRadius LA Lb (compatMargin f g h α U parent.1)
              ‖optimalInput f g h α U parent.1‖ = ⊤ := by
            rw [expandRadius_def, ite_eq_left_iff.mpr fun hnot' ↦ absurd h0 hnot',
              ite_eq_left_iff.mpr fun hnot' ↦ absurd hc_pos hnot']
          exact hnot (htop ▸ le_top)
        have hden_pos : 0 < LA * ‖optimalInput f g h α U parent.1‖ + Lb :=
          lt_of_le_of_ne (by have := hlip.1; have := hlip.2.1; positivity) hden_ne.symm
        rw [hchild_gs.2]
        exact adaptiveStepRadius_pos hc_pos hden_pos hlam₀ (hrk_pos_all parent hparent_filt.1)
      · rcases hcov_k y hy with hadm | hcov
        · exact Or.inl hadm
        · rcases Set.mem_iUnion₂.mp hcov with ⟨cell, hcell_act, hy_cube⟩
          have hcell_props :=
            adaptiveActiveCells_props f g h α U hC hr₀ hlam₀.le hlam₁.le hlip.1 hlip.2.1 k
              cell hcell_act
          have hx_box : cell.1 ∈ boundBox C r₀ := hcell_props.2.2
          have hy_box : y ∈ boundBox C r₀ := checkingKernel_subset_boundBox C hr₀.le hlam₀.le hy
          have hc_pos : 0 < compatMargin f g h α U cell.1 :=
            hpos k (Nat.lt_succ_self k) cell hcell_act
          let c : ℝ := compatMargin f g h α U cell.1
          let uStar : Fin m → ℝ := optimalInput f g h α U cell.1
          have hr_pos : 0 < cell.2 := hrk_pos_all cell hcell_act
          by_cases hfull : ((cell.2 : ℝ) : WithTop ℝ) ≤ expandRadius LA Lb c ‖uStar‖
          · left
            have hnorm : ((2 * ‖y - cell.1‖ : ℝ) : WithTop ℝ) ≤ expandRadius LA Lb c ‖uStar‖ := by
              have hle_r : 2 * ‖y - cell.1‖ ≤ cell.2 := by
                have := (mem_nCube_iff_norm_sub_le hr_pos.le).mp hy_cube
                linarith
              exact (WithTop.coe_le_coe.mpr hle_r).trans hfull
            exact ⟨uStar, proposition3_optimal hU_ne hU_comp hlip hx_box hy_box hc_pos hnorm⟩
          · have hcell_filt : cell ∈ {cell ∈ adaptiveActiveCells f g h α U C r₀ lam LA Lb k |
                0 ≤ compatMargin f g h α U cell.1 ∧
                ¬ ((cell.2 : ℝ) : WithTop ℝ) ≤
                  expandRadius LA Lb (compatMargin f g h α U cell.1)
                    ‖optimalInput f g h α U cell.1‖} :=
              ⟨hcell_act, hc_pos.le, hfull⟩
            let ρ : ℝ := expandRadiusReal LA Lb c ‖uStar‖
            by_cases hy_ρ : y ∈ nCube cell.1 ρ
            · left
              have hden_ne : LA * ‖uStar‖ + Lb ≠ 0 := by
                intro h0
                have htop : expandRadius LA Lb c ‖uStar‖ = ⊤ := by
                  rw [expandRadius_def, ite_eq_left_iff.mpr fun hnot' ↦ absurd h0 hnot',
                    ite_eq_left_iff.mpr fun hnot' ↦ absurd hc_pos hnot']
                exact hfull (htop ▸ le_top)
              have hden_pos : 0 < LA * ‖uStar‖ + Lb :=
                lt_of_le_of_ne (by have := hlip.1; have := hlip.2.1; positivity) hden_ne.symm
              exact ⟨uStar, proposition3_optimal_real hU_ne hU_comp hlip hx_box hy_box hc_pos
                hden_pos hy_ρ⟩
            · right
              let S_rem : Set (Fin n → ℝ) :=
                closure ((nCube cell.1 cell.2 ∩ checkingKernel C r₀ lam) \ nCube cell.1 ρ)
              have hS_comp : IsCompact S_rem :=
                (isCompact_nCube cell.1 cell.2).of_isClosed_subset isClosed_closure
                  (closure_minimal (Set.sdiff_subset.trans Set.inter_subset_left)
                    (isClosed_nCube _ _))
              have hy_rem : y ∈ S_rem := subset_closure ⟨⟨hy_cube, hy⟩, hy_ρ⟩
              let r' : ℝ := adaptiveStepRadius LA Lb c ‖uStar‖ lam cell.2
              have hden_ne : LA * ‖uStar‖ + Lb ≠ 0 := by
                intro h0
                have htop : expandRadius LA Lb c ‖uStar‖ = ⊤ := by
                  rw [expandRadius_def, ite_eq_left_iff.mpr fun hnot' ↦ absurd h0 hnot',
                    ite_eq_left_iff.mpr fun hnot' ↦ absurd hc_pos hnot']
                exact hfull (htop ▸ le_top)
              have hden_pos : 0 < LA * ‖uStar‖ + Lb :=
                lt_of_le_of_ne (by have := hlip.1; have := hlip.2.1; positivity) hden_ne.symm
              have hr'_pos : 0 < r' := adaptiveStepRadius_pos hc_pos hden_pos hlam₀ hr_pos
              have hy_cov := subset_iUnion_nCube_gridPoints hS_comp hr'_pos hy_rem
              rcases Set.mem_iUnion₂.mp hy_cov with ⟨p, hp_grid, hyp⟩
              refine Set.mem_iUnion₂.mpr ⟨(p, r'), ?_, hyp⟩
              rw [adaptiveActiveCells_succ]
              exact Set.mem_biUnion hcell_filt (mem_gridSampling_iff.mpr ⟨hp_grid, rfl⟩)

/-- Predicate stating that the adaptive compatibility checking algorithm returns `False` at round
`k`. -/
def adaptiveAlgReturnsFalseAt {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (C : Set (Fin n → ℝ))
    (r₀ lam LA Lb : ℝ) (k : ℕ) : Prop :=
  (∀ j < k, ∀ cell ∈ adaptiveActiveCells f g h α U C r₀ lam LA Lb j,
    0 < compatMargin f g h α U cell.1) ∧
  ∃ cell ∈ adaptiveActiveCells f g h α U C r₀ lam LA Lb k, compatMargin f g h α U cell.1 < 0

/-- Predicate stating that the adaptive compatibility checking algorithm returns `True` at round
`k`. -/
def adaptiveAlgReturnsTrueAt {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (C : Set (Fin n → ℝ))
    (r₀ lam LA Lb : ℝ) (k : ℕ) : Prop :=
  (∀ j < k, ∀ cell ∈ adaptiveActiveCells f g h α U C r₀ lam LA Lb j,
    0 < compatMargin f g h α U cell.1) ∧
  adaptiveActiveCells f g h α U C r₀ lam LA Lb k = ∅

/-- Predicate stating that the lattice-lower-bounded adaptive algorithm stops at round `M` because
some remaining cell reaches radius `r ≤ r_lb` while all active cells in rounds `< M` had radius
`> r_lb` and positive margin. -/
def adaptiveAlgLBCaseCAt {n m N : ℕ} [NeZero N] (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (C : Set (Fin n → ℝ))
    (r₀ lam LA Lb r_lb : ℝ) (M : ℕ) : Prop :=
  (∀ j < M, ∀ cell ∈ adaptiveActiveCells f g h α U C r₀ lam LA Lb j,
    r_lb < cell.2 ∧ 0 < compatMargin f g h α U cell.1) ∧
  ∃ cell ∈ adaptiveActiveCells f g h α U C r₀ lam LA Lb M, cell.2 ≤ r_lb

/-- **Adaptive Theorem 1, Part 1 (`True` soundness)**: `adaptiveAlgReturnsTrueAt M` certifies
compatibility with `α` on `interior (checkingKernel C r₀ lam)`. -/
theorem adaptive_theorem1_part1_sound_true {n m N : ℕ} [NeZero N] {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {C : Set (Fin n → ℝ)} (hC : IsCompact C) {r₀ lam LA Lb : ℝ} (hr₀ : 0 < r₀)
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hlip : HasCbfLipschitzBoundsOn f g h α (boundBox C r₀) LA Lb) {M : ℕ}
    (htrue : adaptiveAlgReturnsTrueAt f g h α U C r₀ lam LA Lb M) :
    AreCompatibleCBFsWithAlphaOn f g h α U (interior (checkingKernel C r₀ lam)) := by
  intro y hy
  rcases (adaptive_checkingKernel_coverage hU_ne hU_comp hC hr₀ hlam₀ hlam₁ hlip M htrue.1).2
      y (interior_subset hy) with hadm | hcov
  · exact hadm
  · rw [htrue.2] at hcov
    simp at hcov

/-- **Adaptive Theorem 1, Part 1 (`False` soundness)**: `adaptiveAlgReturnsFalseAt M` produces an
incompatible witness `x ∈ boundBox C r₀`. -/
theorem adaptive_theorem1_part1_sound_false {n m N : ℕ} [NeZero N] {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {C : Set (Fin n → ℝ)} (hC : IsCompact C) {r₀ lam LA Lb : ℝ} (hr₀ : 0 < r₀)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hLA : 0 ≤ LA) (hLb : 0 ≤ Lb) {M : ℕ}
    (hfalse : adaptiveAlgReturnsFalseAt f g h α U C r₀ lam LA Lb M) :
    ∃ x ∈ boundBox C r₀, compatMargin f g h α U x < 0 ∧ cbfAdmissibleSet f g h α U x = ∅ := by
  rcases hfalse.2 with ⟨cell, hcell_act, hcell_neg⟩
  have hx_box : cell.1 ∈ boundBox C r₀ :=
    (adaptiveActiveCells_props f g h α U hC hr₀ hlam₀ hlam₁ hLA hLb M cell hcell_act).2.2
  have hemp : cbfAdmissibleSet f g h α U cell.1 = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty, ← compatMargin_nonneg_iff hU_ne hU_comp]
    exact not_le_of_gt hcell_neg
  exact ⟨cell.1, hx_box, hcell_neg, hemp⟩

/-- **Adaptive Theorem 1, Part 2 (Finite-step termination under robust compatibility)**: replacing
$r' \leftarrow \lambda r$ by $r' \leftarrow \min(\rho, \lambda r)$ still terminates in finitely
many steps whenever `compatMargin ≥ η > 0` on `boundBox C r₀`. -/
theorem adaptive_theorem1_part2_termination {n m N : ℕ} [NeZero N] {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {C : Set (Fin n → ℝ)} (hC : IsCompact C) {r₀ lam LA Lb η : ℝ} (hr₀ : 0 < r₀)
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hlip : HasCbfLipschitzBoundsOn f g h α (boundBox C r₀) LA Lb)
    (hη : 0 < η) (hrob : ∀ x ∈ boundBox C r₀, η ≤ compatMargin f g h α U x) :
    ∃ M : ℕ, adaptiveAlgReturnsTrueAt f g h α U C r₀ lam LA Lb M ∧
      AreCompatibleCBFsWithAlphaOn f g h α U (interior (checkingKernel C r₀ lam)) := by
  let R_U : ℝ := sSup ((fun u : Fin m → ℝ ↦ ‖u‖) '' U)
  have hbddU : BddAbove ((fun u : Fin m → ℝ ↦ ‖u‖) '' U) :=
    (hU_comp.image continuous_norm).bddAbove
  have hRU_le : ∀ u ∈ U, ‖u‖ ≤ R_U := fun u hu ↦ le_csSup hbddU ⟨u, hu, rfl⟩
  have hK : ∃ K : ℕ, 0 < LA * R_U + Lb → lam ^ K * r₀ ≤ 2 * η / (LA * R_U + Lb) := by
    by_cases hdenom : 0 < LA * R_U + Lb
    · have htarget : 0 < (2 * η / (LA * R_U + Lb)) / r₀ := by positivity
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one htarget hlam₁
      refine ⟨K, fun _ ↦ ?_⟩
      rw [lt_div_iff₀ hr₀] at hK
      exact hK.le
    · exact ⟨0, fun hpos ↦ absurd hpos hdenom⟩
  obtain ⟨K, hK⟩ := hK
  have hpos : ∀ j, ∀ cell ∈ adaptiveActiveCells f g h α U C r₀ lam LA Lb j,
      0 < compatMargin f g h α U cell.1 := fun j cell hcell ↦
    hη.trans_le
      (hrob cell.1
        (adaptiveActiveCells_props f g h α U hC hr₀ hlam₀.le hlam₁.le hlip.1 hlip.2.1 j
          cell hcell).2.2)
  have hemp : adaptiveActiveCells f g h α U C r₀ lam LA Lb (K + 1) = ∅ := by
    rw [adaptiveActiveCells_succ, Set.eq_empty_iff_forall_notMem]
    intro child hchild
    rcases Set.mem_iUnion₂.mp hchild with ⟨cell, hcell_filt, _⟩
    have hcell_act : cell ∈ adaptiveActiveCells f g h α U C r₀ lam LA Lb K := hcell_filt.1
    have hnot : ¬ ((cell.2 : ℝ) : WithTop ℝ) ≤
        expandRadius LA Lb (compatMargin f g h α U cell.1) ‖optimalInput f g h α U cell.1‖ :=
      hcell_filt.2.2
    have hcell_props :=
      adaptiveActiveCells_props f g h α U hC hr₀ hlam₀.le hlam₁.le hlip.1 hlip.2.1 K
        cell hcell_act
    have hle_rad : ((cell.2 : ℝ) : WithTop ℝ) ≤
        expandRadius LA Lb (compatMargin f g h α U cell.1) ‖optimalInput f g h α U cell.1‖ := by
      rw [expandRadius_def]
      by_cases h0 : LA * ‖optimalInput f g h α U cell.1‖ + Lb = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h,
          ite_eq_left_iff.mpr fun h ↦ absurd (hpos K cell hcell_act) h]
        exact le_top
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
        have hden_pos : 0 < LA * ‖optimalInput f g h α U cell.1‖ + Lb :=
          lt_of_le_of_ne (by have := hlip.1; have := hlip.2.1; positivity) (Ne.symm h0)
        have hden_le : LA * ‖optimalInput f g h α U cell.1‖ + Lb ≤ LA * R_U + Lb :=
          add_le_add
            (mul_le_mul_of_nonneg_left (hRU_le _ (optimalInput_mem f g h α hU_ne hU_comp cell.1))
              hlip.1)
            le_rfl
        have hRU_pos : 0 < LA * R_U + Lb := hden_pos.trans_le hden_le
        have h1 : 2 * η / (LA * R_U + Lb) ≤ 2 * η / (LA * ‖optimalInput f g h α U cell.1‖ + Lb) :=
          div_le_div_of_nonneg_left (by linarith) hden_pos hden_le
        have h2 : 2 * η / (LA * ‖optimalInput f g h α U cell.1‖ + Lb) ≤
            2 * compatMargin f g h α U cell.1 /
              (LA * ‖optimalInput f g h α U cell.1‖ + Lb) :=
          div_le_div_of_nonneg_right (by linarith [hrob cell.1 hcell_props.2.2]) hden_pos.le
        exact WithTop.coe_le_coe.mpr ((hcell_props.2.1.trans (hK hRU_pos)).trans (h1.trans h2))
    exact hnot hle_rad
  have htrue : adaptiveAlgReturnsTrueAt f g h α U C r₀ lam LA Lb (K + 1) :=
    ⟨fun j _ ↦ hpos j, hemp⟩
  exact ⟨K + 1, htrue,
    adaptive_theorem1_part1_sound_true hU_ne hU_comp hC hr₀ hlam₀ hlam₁ hlip htrue⟩

/-- **Adaptive Theorem 1, Part 3 (Lower-bound termination)**: if the adaptive algorithm stops at
round `M ≥ 1` via `adaptiveAlgLBCaseCAt` (reaching `cell.2 ≤ r_lb` while all earlier rounds had
radius `> r_lb` and positive margin), then the CBFs are not robustly compatible on `boundBox C r₀`
with robustness level strictly greater than `η' = lam⁻¹ * r_lb * (LA * R_U + Lb) / 2`. -/
theorem adaptive_theorem1_part3_lower_bound {n m N : ℕ} [NeZero N] {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    {C : Set (Fin n → ℝ)} (hC : IsCompact C) {r₀ lam LA Lb r_lb : ℝ} (hr₀ : 0 < r₀)
    (hr_lb0 : 0 < r_lb) (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hlip : HasCbfLipschitzBoundsOn f g h α (boundBox C r₀) LA Lb) {M : ℕ} (hM : 1 ≤ M)
    (hcaseC : adaptiveAlgLBCaseCAt f g h α U C r₀ lam LA Lb r_lb M) :
    let R_U := sSup ((fun u : Fin m → ℝ ↦ ‖u‖) '' U)
    let η' := lam⁻¹ * r_lb * (LA * R_U + Lb) / 2
    ¬ (∀ x ∈ boundBox C r₀, η' < compatMargin f g h α U x) := by
  dsimp only
  let R_U := sSup ((fun u : Fin m → ℝ ↦ ‖u‖) '' U)
  let η' := lam⁻¹ * r_lb * (LA * R_U + Lb) / 2
  have hbddU : BddAbove ((fun u : Fin m → ℝ ↦ ‖u‖) '' U) :=
    (hU_comp.image continuous_norm).bddAbove
  have hRU_le : ∀ u ∈ U, ‖u‖ ≤ R_U := fun u hu ↦ le_csSup hbddU ⟨u, hu, rfl⟩
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hM)
  rw [hk_eq] at hcaseC
  obtain ⟨hprev, child, hchild_act, hchild_le⟩ := hcaseC
  rw [adaptiveActiveCells_succ] at hchild_act
  rcases Set.mem_iUnion₂.mp hchild_act with ⟨parent, hparent_filt, hchild_gs⟩
  rw [mem_gridSampling_iff] at hchild_gs
  have hparent_gt : r_lb < parent.2 := (hprev k (Nat.lt_succ_self k) parent hparent_filt.1).1
  have hnot : ¬ ((parent.2 : ℝ) : WithTop ℝ) ≤
      expandRadius LA Lb (compatMargin f g h α U parent.1) ‖optimalInput f g h α U parent.1‖ :=
    hparent_filt.2.2
  have hparent_box : parent.1 ∈ boundBox C r₀ :=
    (adaptiveActiveCells_props f g h α U hC hr₀ hlam₀.le hlam₁.le hlip.1 hlip.2.1 k
      parent hparent_filt.1).2.2
  have hmin_le : min (expandRadiusReal LA Lb (compatMargin f g h α U parent.1)
      ‖optimalInput f g h α U parent.1‖) (lam * parent.2) ≤ r_lb := by
    rw [hchild_gs.2, adaptiveStepRadius_def] at hchild_le
    exact hchild_le
  intro hgt
  have hcx_gt : η' < compatMargin f g h α U parent.1 := hgt parent.1 hparent_box
  have hη'_nonneg : 0 ≤ η' := by
    have hLA0 := hlip.1
    have hLb0 := hlip.2.1
    have hRU0 : 0 ≤ R_U :=
      (norm_nonneg (optimalInput f g h α U parent.1)).trans
        (hRU_le _ (optimalInput_mem f g h α hU_ne hU_comp parent.1))
    dsimp [η']; positivity
  have hcx_pos : 0 < compatMargin f g h α U parent.1 := hη'_nonneg.trans_lt hcx_gt
  have hden_ne : LA * ‖optimalInput f g h α U parent.1‖ + Lb ≠ 0 := by
    intro h0
    have htop : expandRadius LA Lb (compatMargin f g h α U parent.1)
        ‖optimalInput f g h α U parent.1‖ = ⊤ := by
      rw [expandRadius_def, ite_eq_left_iff.mpr fun hnot' ↦ absurd h0 hnot',
        ite_eq_left_iff.mpr fun hnot' ↦ absurd hcx_pos hnot']
    exact hnot (htop ▸ le_top)
  have hden_pos : 0 < LA * ‖optimalInput f g h α U parent.1‖ + Lb :=
    lt_of_le_of_ne (by have := hlip.1; have := hlip.2.1; positivity) hden_ne.symm
  have hden_le : LA * ‖optimalInput f g h α U parent.1‖ + Lb ≤ LA * R_U + Lb :=
    add_le_add
      (mul_le_mul_of_nonneg_left (hRU_le _ (optimalInput_mem f g h α hU_ne hU_comp parent.1))
        hlip.1)
      le_rfl
  have hRU_pos : 0 < LA * R_U + Lb := hden_pos.trans_le hden_le
  have hrho_gt : lam⁻¹ * r_lb <
      expandRadiusReal LA Lb (compatMargin f g h α U parent.1)
        ‖optimalInput f g h α U parent.1‖ := by
    rw [expandRadiusReal_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hden_ne]
    have h1 : lam⁻¹ * r_lb = 2 * η' / (LA * R_U + Lb) := by
      dsimp [η']; field_simp [hRU_pos.ne']
    have h2 : 2 * η' / (LA * R_U + Lb) ≤
        2 * η' / (LA * ‖optimalInput f g h α U parent.1‖ + Lb) :=
      div_le_div_of_nonneg_left (by linarith) hden_pos hden_le
    have h3 : 2 * η' / (LA * ‖optimalInput f g h α U parent.1‖ + Lb) <
        2 * compatMargin f g h α U parent.1 /
          (LA * ‖optimalInput f g h α U parent.1‖ + Lb) :=
      div_lt_div_of_pos_right (by linarith) hden_pos
    exact (h1.trans_le h2).trans_lt h3
  rcases min_le_iff.mp hmin_le with hρ_le | hlr_le
  · have h1_lt_inv : 1 < lam⁻¹ := one_lt_inv₀ hlam₀ |>.mpr hlam₁
    have hr_lt : r_lb < lam⁻¹ * r_lb := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right h1_lt_inv hr_lb0
    exact not_lt_of_ge (hρ_le.trans hr_lt.le) hrho_gt
  · have hp_le : parent.2 ≤ lam⁻¹ * r_lb := by
      calc parent.2 = lam⁻¹ * (lam * parent.2) := by
            rw [← mul_assoc, inv_mul_cancel₀ hlam₀.ne', one_mul]
        _ ≤ lam⁻¹ * r_lb := mul_le_mul_of_nonneg_left hlr_le (inv_nonneg.mpr hlam₀.le)
    have hρ_le_p : expandRadiusReal LA Lb (compatMargin f g h α U parent.1)
        ‖optimalInput f g h α U parent.1‖ ≤ parent.2 := by
      by_contra hgt_p
      push Not at hgt_p
      have hwt : ((parent.2 : ℝ) : WithTop ℝ) ≤
          expandRadius LA Lb (compatMargin f g h α U parent.1)
            ‖optimalInput f g h α U parent.1‖ := by
        rw [expandRadius_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hden_ne]
        rw [expandRadiusReal_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hden_ne] at hgt_p
        exact WithTop.coe_le_coe.mpr hgt_p.le
      exact hnot hwt
    exact not_lt_of_ge (hρ_le_p.trans hp_le) hrho_gt

end AdaptiveStep

end Papers.arxiv_2209_02284
