module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longmei Shu, Feng Fu, "Eco-Evolutionary
   Dynamics of Bimatrix Games", arXiv:2208.13306, https://arxiv.org/abs/2208.13306v2, DOI:
   https://doi.org/10.1098/rspa.2022.0567. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13306.SharedManifoldTrapping

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed-Configuration Trapping Regions and Subregion Periodic Loops

Section 6 mixed-configuration trapping regions (`\eqref{extra}`, Fig. 11 `\label{mixed}`),
including the two green triangular ears, the red bridge, their strictly non-convex bounded union,
exact union and compactness properties, and individual periodic switched linear saddle loops in
each of the three subregions, proved under standard Lean axioms.

## Main declarations

* **Mixed regions and geometry**: `mixedGreenLeft`, `mixedGreenLeftOpen`, `mixedGreenRight`,
  `mixedGreenRightOpen`, `mixedRedBridge`, `mixedRedBridgeOpen`, `mixedCombined`,
  `mixedCombinedOpen`, `mixedRegions_union_eq`, `mixedCombined_geometry`,
  `not_convex_mixedCombinedOpen`, `not_convex_mixedCombined`.
* **Subregion loops**: `exists_isPeriodicSwitchedLinearLoop_mixedRedBridgeOpen`,
  `exists_isPeriodicSwitchedLinearLoop_mixedGreenLeftOpen`,
  `exists_isPeriodicSwitchedLinearLoop_mixedGreenRightOpen`.

## Source correspondence

* `main.tex` (`arXiv:2208.13306v2`, Section 6, lines 799–821:
  `\label{extra}`, Fig. 11 `\label{mixed}`).

## Formalization Notes

* None in this module.
-/

public section

namespace Papers.arxiv_2208_13306

open Filter Matrix Metric Set Topology

/-! ### 1. Mixed-Configuration Trapping Regions -/

/-- Closed left green triangular ear `{z | 0 ≤ saddleU E₁ m₁ z ∧ 0 ≤ saddleS E₁ m₁ z ∧
saddleS E₂ m₂ z ≤ 0}` in the canonical upper-left mixed configuration. -/
def mixedGreenLeft (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ saddleU E₁ m₁ z ∧ 0 ≤ saddleS E₁ m₁ z ∧ saddleS E₂ m₂ z ≤ 0}

theorem mixedGreenLeft_def (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    mixedGreenLeft E₁ m₁ E₂ m₂ =
      {z | 0 ≤ saddleU E₁ m₁ z ∧ 0 ≤ saddleS E₁ m₁ z ∧ saddleS E₂ m₂ z ≤ 0} := by rfl

@[simp, grind =]
theorem mem_mixedGreenLeft_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ} {z : ℝ × ℝ} :
    z ∈ mixedGreenLeft E₁ m₁ E₂ m₂ ↔
      0 ≤ saddleU E₁ m₁ z ∧ 0 ≤ saddleS E₁ m₁ z ∧ saddleS E₂ m₂ z ≤ 0 := by rfl

/-- Open left green triangular ear `{z | 0 < saddleU E₁ m₁ z ∧ 0 < saddleS E₁ m₁ z ∧
saddleS E₂ m₂ z < 0}` in the canonical upper-left mixed configuration. -/
def mixedGreenLeftOpen (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < saddleU E₁ m₁ z ∧ 0 < saddleS E₁ m₁ z ∧ saddleS E₂ m₂ z < 0}

theorem mixedGreenLeftOpen_def (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    mixedGreenLeftOpen E₁ m₁ E₂ m₂ =
      {z | 0 < saddleU E₁ m₁ z ∧ 0 < saddleS E₁ m₁ z ∧ saddleS E₂ m₂ z < 0} := by rfl

@[simp, grind =]
theorem mem_mixedGreenLeftOpen_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ} {z : ℝ × ℝ} :
    z ∈ mixedGreenLeftOpen E₁ m₁ E₂ m₂ ↔
      0 < saddleU E₁ m₁ z ∧ 0 < saddleS E₁ m₁ z ∧ saddleS E₂ m₂ z < 0 := by rfl

/-- Closed right green triangular ear `{z | saddleS E₁ m₁ z ≤ 0 ∧ 0 ≤ saddleS E₂ m₂ z ∧
saddleU E₂ m₂ z ≤ 0}` in the canonical upper-left mixed configuration. -/
def mixedGreenRight (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Set (ℝ × ℝ) :=
  {z | saddleS E₁ m₁ z ≤ 0 ∧ 0 ≤ saddleS E₂ m₂ z ∧ saddleU E₂ m₂ z ≤ 0}

theorem mixedGreenRight_def (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    mixedGreenRight E₁ m₁ E₂ m₂ =
      {z | saddleS E₁ m₁ z ≤ 0 ∧ 0 ≤ saddleS E₂ m₂ z ∧ saddleU E₂ m₂ z ≤ 0} := by rfl

@[simp, grind =]
theorem mem_mixedGreenRight_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ} {z : ℝ × ℝ} :
    z ∈ mixedGreenRight E₁ m₁ E₂ m₂ ↔
      saddleS E₁ m₁ z ≤ 0 ∧ 0 ≤ saddleS E₂ m₂ z ∧ saddleU E₂ m₂ z ≤ 0 := by rfl

/-- Open right green triangular ear `{z | saddleS E₁ m₁ z < 0 ∧ 0 < saddleS E₂ m₂ z ∧
saddleU E₂ m₂ z < 0}` in the canonical upper-left mixed configuration. -/
def mixedGreenRightOpen (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Set (ℝ × ℝ) :=
  {z | saddleS E₁ m₁ z < 0 ∧ 0 < saddleS E₂ m₂ z ∧ saddleU E₂ m₂ z < 0}

theorem mixedGreenRightOpen_def (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    mixedGreenRightOpen E₁ m₁ E₂ m₂ =
      {z | saddleS E₁ m₁ z < 0 ∧ 0 < saddleS E₂ m₂ z ∧ saddleU E₂ m₂ z < 0} := by rfl

@[simp, grind =]
theorem mem_mixedGreenRightOpen_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ} {z : ℝ × ℝ} :
    z ∈ mixedGreenRightOpen E₁ m₁ E₂ m₂ ↔
      saddleS E₁ m₁ z < 0 ∧ 0 < saddleS E₂ m₂ z ∧ saddleU E₂ m₂ z < 0 := by rfl

/-- Closed red bridge quadrilateral `{z | 0 ≤ saddleU E₁ m₁ z ∧ 0 ≤ saddleS E₁ m₁ z ∧
0 ≤ saddleS E₂ m₂ z ∧ saddleU E₂ m₂ z ≤ 0}` connecting the two green ears. -/
def mixedRedBridge (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ saddleU E₁ m₁ z ∧ 0 ≤ saddleS E₁ m₁ z ∧
    0 ≤ saddleS E₂ m₂ z ∧ saddleU E₂ m₂ z ≤ 0}

theorem mixedRedBridge_def (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    mixedRedBridge E₁ m₁ E₂ m₂ = {z | 0 ≤ saddleU E₁ m₁ z ∧ 0 ≤ saddleS E₁ m₁ z ∧
      0 ≤ saddleS E₂ m₂ z ∧ saddleU E₂ m₂ z ≤ 0} := by rfl

@[simp, grind =]
theorem mem_mixedRedBridge_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ} {z : ℝ × ℝ} :
    z ∈ mixedRedBridge E₁ m₁ E₂ m₂ ↔ 0 ≤ saddleU E₁ m₁ z ∧ 0 ≤ saddleS E₁ m₁ z ∧
      0 ≤ saddleS E₂ m₂ z ∧ saddleU E₂ m₂ z ≤ 0 := by rfl

/-- Open red bridge quadrilateral `{z | 0 < saddleU E₁ m₁ z ∧ 0 < saddleS E₁ m₁ z ∧
0 < saddleS E₂ m₂ z ∧ saddleU E₂ m₂ z < 0}` connecting the two green ears. -/
def mixedRedBridgeOpen (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < saddleU E₁ m₁ z ∧ 0 < saddleS E₁ m₁ z ∧
    0 < saddleS E₂ m₂ z ∧ saddleU E₂ m₂ z < 0}

theorem mixedRedBridgeOpen_def (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    mixedRedBridgeOpen E₁ m₁ E₂ m₂ = {z | 0 < saddleU E₁ m₁ z ∧ 0 < saddleS E₁ m₁ z ∧
      0 < saddleS E₂ m₂ z ∧ saddleU E₂ m₂ z < 0} := by rfl

@[simp, grind =]
theorem mem_mixedRedBridgeOpen_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ} {z : ℝ × ℝ} :
    z ∈ mixedRedBridgeOpen E₁ m₁ E₂ m₂ ↔ 0 < saddleU E₁ m₁ z ∧ 0 < saddleS E₁ m₁ z ∧
      0 < saddleS E₂ m₂ z ∧ saddleU E₂ m₂ z < 0 := by rfl

/-- Closed non-convex combined trapping region `{z | 0 ≤ saddleU E₁ m₁ z ∧ saddleU E₂ m₂ z ≤ 0 ∧
(0 ≤ saddleS E₁ m₁ z ∨ 0 ≤ saddleS E₂ m₂ z)}`. -/
def mixedCombined (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ saddleU E₁ m₁ z ∧ saddleU E₂ m₂ z ≤ 0 ∧
    (0 ≤ saddleS E₁ m₁ z ∨ 0 ≤ saddleS E₂ m₂ z)}

theorem mixedCombined_def (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    mixedCombined E₁ m₁ E₂ m₂ = {z | 0 ≤ saddleU E₁ m₁ z ∧ saddleU E₂ m₂ z ≤ 0 ∧
      (0 ≤ saddleS E₁ m₁ z ∨ 0 ≤ saddleS E₂ m₂ z)} := by rfl

@[simp, grind =]
theorem mem_mixedCombined_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ} {z : ℝ × ℝ} :
    z ∈ mixedCombined E₁ m₁ E₂ m₂ ↔ 0 ≤ saddleU E₁ m₁ z ∧ saddleU E₂ m₂ z ≤ 0 ∧
      (0 ≤ saddleS E₁ m₁ z ∨ 0 ≤ saddleS E₂ m₂ z) := by rfl

/-- Open non-convex combined trapping region `{z | 0 < saddleU E₁ m₁ z ∧ saddleU E₂ m₂ z < 0 ∧
(0 < saddleS E₁ m₁ z ∨ 0 < saddleS E₂ m₂ z)}`. -/
def mixedCombinedOpen (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < saddleU E₁ m₁ z ∧ saddleU E₂ m₂ z < 0 ∧
    (0 < saddleS E₁ m₁ z ∨ 0 < saddleS E₂ m₂ z)}

theorem mixedCombinedOpen_def (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    mixedCombinedOpen E₁ m₁ E₂ m₂ = {z | 0 < saddleU E₁ m₁ z ∧ saddleU E₂ m₂ z < 0 ∧
      (0 < saddleS E₁ m₁ z ∨ 0 < saddleS E₂ m₂ z)} := by rfl

@[simp, grind =]
theorem mem_mixedCombinedOpen_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ} {z : ℝ × ℝ} :
    z ∈ mixedCombinedOpen E₁ m₁ E₂ m₂ ↔ 0 < saddleU E₁ m₁ z ∧ saddleU E₂ m₂ z < 0 ∧
      (0 < saddleS E₁ m₁ z ∨ 0 < saddleS E₂ m₂ z) := by rfl

/-! ### 2. Affine Properties, Compactness, Union Identity, and Non-Convexity -/

private lemma continuous_saddleS (E : ℝ × ℝ) (m : ℝ) : Continuous (saddleS E m) := by
  rw [saddleS_def]; fun_prop
private lemma continuous_saddleU (E : ℝ × ℝ) (m : ℝ) : Continuous (saddleU E m) := by
  rw [saddleU_def]; fun_prop

private lemma convex_aff_half {L : ℝ × ℝ → ℝ}
    (haff : ∀ x y a b, a + b = 1 → L (a • x + b • y) = a * L x + b * L y) :
    Convex ℝ {z | L z ≤ 0} ∧ Convex ℝ {z | 0 ≤ L z} ∧
      Convex ℝ {z | L z < 0} ∧ Convex ℝ {z | 0 < L z} :=
  ⟨fun x hx y hy a b ha hb hab ↦ by
      change L _ ≤ 0; rw [haff _ _ _ _ hab]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx)
        (mul_nonpos_of_nonneg_of_nonpos hb hy),
   fun x hx y hy a b ha hb hab ↦ by
      change 0 ≤ L _; rw [haff _ _ _ _ hab]
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy),
   fun x (hx : L x < 0) y (hy : L y < 0) a b ha hb hab ↦ by
      change L _ < 0; rw [haff _ _ _ _ hab]
      nlinarith [max_lt hx hy, le_max_left (L x) (L y), le_max_right (L x) (L y)],
   fun x (hx : 0 < L x) y (hy : 0 < L y) a b ha hb hab ↦ by
      change 0 < L _; rw [haff _ _ _ _ hab]
      nlinarith [lt_min hx hy, min_le_left (L x) (L y), min_le_right (L x) (L y)]⟩

private lemma saddleS_aff (E : ℝ × ℝ) (m : ℝ) (x y : ℝ × ℝ) (a b : ℝ) (hab : a + b = 1) :
    saddleS E m (a • x + b • y) = a * saddleS E m x + b * saddleS E m y := by
  simp only [saddleS_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (E.2 - m * E.1) * hab

private lemma saddleU_aff (E : ℝ × ℝ) (m : ℝ) (x y : ℝ × ℝ) (a b : ℝ) (hab : a + b = 1) :
    saddleU E m (a • x + b • y) = a * saddleU E m x + b * saddleU E m y := by
  simp only [saddleU_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (E.2 + m * E.1) * hab

theorem isOpen_mixedGreenLeftOpen (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    IsOpen (mixedGreenLeftOpen E₁ m₁ E₂ m₂) :=
  (isOpen_lt continuous_const (continuous_saddleU _ _)).inter
    ((isOpen_lt continuous_const (continuous_saddleS _ _)).inter
      (isOpen_lt (continuous_saddleS _ _) continuous_const))

theorem isOpen_mixedGreenRightOpen (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    IsOpen (mixedGreenRightOpen E₁ m₁ E₂ m₂) :=
  (isOpen_lt (continuous_saddleS _ _) continuous_const).inter
    ((isOpen_lt continuous_const (continuous_saddleS _ _)).inter
      (isOpen_lt (continuous_saddleU _ _) continuous_const))

theorem isOpen_mixedRedBridgeOpen (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    IsOpen (mixedRedBridgeOpen E₁ m₁ E₂ m₂) :=
  (isOpen_lt continuous_const (continuous_saddleU _ _)).inter
    ((isOpen_lt continuous_const (continuous_saddleS _ _)).inter
      ((isOpen_lt continuous_const (continuous_saddleS _ _)).inter
        (isOpen_lt (continuous_saddleU _ _) continuous_const)))

theorem isOpen_mixedCombinedOpen (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    IsOpen (mixedCombinedOpen E₁ m₁ E₂ m₂) := by
  rw [mixedCombinedOpen_def]; simp only [ofPred_and, ofPred_or]
  exact (isOpen_lt continuous_const (continuous_saddleU _ _)).inter
    ((isOpen_lt (continuous_saddleU _ _) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_saddleS _ _)).union
        (isOpen_lt continuous_const (continuous_saddleS _ _))))

theorem isClosed_mixedGreenLeft (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    IsClosed (mixedGreenLeft E₁ m₁ E₂ m₂) :=
  (isClosed_le continuous_const (continuous_saddleU _ _)).inter
    ((isClosed_le continuous_const (continuous_saddleS _ _)).inter
      (isClosed_le (continuous_saddleS _ _) continuous_const))

theorem isClosed_mixedGreenRight (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    IsClosed (mixedGreenRight E₁ m₁ E₂ m₂) :=
  (isClosed_le (continuous_saddleS _ _) continuous_const).inter
    ((isClosed_le continuous_const (continuous_saddleS _ _)).inter
      (isClosed_le (continuous_saddleU _ _) continuous_const))

theorem isClosed_mixedRedBridge (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    IsClosed (mixedRedBridge E₁ m₁ E₂ m₂) :=
  (isClosed_le continuous_const (continuous_saddleU _ _)).inter
    ((isClosed_le continuous_const (continuous_saddleS _ _)).inter
      ((isClosed_le continuous_const (continuous_saddleS _ _)).inter
        (isClosed_le (continuous_saddleU _ _) continuous_const)))

theorem isClosed_mixedCombined (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    IsClosed (mixedCombined E₁ m₁ E₂ m₂) := by
  rw [mixedCombined_def]; simp only [ofPred_and, ofPred_or]
  exact (isClosed_le continuous_const (continuous_saddleU _ _)).inter
    ((isClosed_le (continuous_saddleU _ _) continuous_const).inter
      ((isClosed_le continuous_const (continuous_saddleS _ _)).union
        (isClosed_le continuous_const (continuous_saddleS _ _))))

theorem convex_mixedGreenLeft (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    Convex ℝ (mixedGreenLeft E₁ m₁ E₂ m₂) := by
  rw [mixedGreenLeft_def]; simp only [ofPred_and]
  exact (convex_aff_half (saddleU_aff _ _)).2.1.inter
    ((convex_aff_half (saddleS_aff _ _)).2.1.inter (convex_aff_half (saddleS_aff _ _)).1)

theorem convex_mixedGreenLeftOpen (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    Convex ℝ (mixedGreenLeftOpen E₁ m₁ E₂ m₂) := by
  rw [mixedGreenLeftOpen_def]; simp only [ofPred_and]
  exact (convex_aff_half (saddleU_aff _ _)).2.2.2.inter
    ((convex_aff_half (saddleS_aff _ _)).2.2.2.inter (convex_aff_half (saddleS_aff _ _)).2.2.1)

theorem convex_mixedGreenRight (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    Convex ℝ (mixedGreenRight E₁ m₁ E₂ m₂) := by
  rw [mixedGreenRight_def]; simp only [ofPred_and]
  exact (convex_aff_half (saddleS_aff _ _)).1.inter
    ((convex_aff_half (saddleS_aff _ _)).2.1.inter (convex_aff_half (saddleU_aff _ _)).1)

theorem convex_mixedGreenRightOpen (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    Convex ℝ (mixedGreenRightOpen E₁ m₁ E₂ m₂) := by
  rw [mixedGreenRightOpen_def]; simp only [ofPred_and]
  exact (convex_aff_half (saddleS_aff _ _)).2.2.1.inter
    ((convex_aff_half (saddleS_aff _ _)).2.2.2.inter (convex_aff_half (saddleU_aff _ _)).2.2.1)

theorem convex_mixedRedBridge (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    Convex ℝ (mixedRedBridge E₁ m₁ E₂ m₂) := by
  rw [mixedRedBridge_def]; simp only [ofPred_and]
  exact (convex_aff_half (saddleU_aff _ _)).2.1.inter ((convex_aff_half (saddleS_aff _ _)).2.1.inter
    ((convex_aff_half (saddleS_aff _ _)).2.1.inter (convex_aff_half (saddleU_aff _ _)).1))

theorem convex_mixedRedBridgeOpen (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    Convex ℝ (mixedRedBridgeOpen E₁ m₁ E₂ m₂) := by
  rw [mixedRedBridgeOpen_def]; simp only [ofPred_and]
  exact (convex_aff_half (saddleU_aff _ _)).2.2.2.inter
    ((convex_aff_half (saddleS_aff _ _)).2.2.2.inter
      ((convex_aff_half (saddleS_aff _ _)).2.2.2.inter
        (convex_aff_half (saddleU_aff _ _)).2.2.1))

theorem interior_mixedCombined (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    interior (mixedCombined E₁ m₁ E₂ m₂) = mixedCombinedOpen E₁ m₁ E₂ m₂ := by
  refine Subset.antisymm (fun z hz ↦ ?_) (interior_maximal
    (fun _ h ↦ ⟨h.1.le, h.2.1.le, h.2.2.imp le_of_lt le_of_lt⟩)
    (isOpen_mixedCombinedOpen _ _ _ _))
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  have hdn : (z.1, z.2 - r / 2) ∈ mixedCombined E₁ m₁ E₂ m₂ := hb <| by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa using hr, by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]; linarith⟩
  have hup : (z.1, z.2 + r / 2) ∈ mixedCombined E₁ m₁ E₂ m₂ := hb <| by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa using hr, by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]; linarith⟩
  simp only [mem_mixedCombined_iff, saddleU_apply, saddleS_apply] at hdn hup
  simp only [mem_mixedCombinedOpen_iff, saddleU_apply, saddleS_apply]
  refine ⟨by linarith [hdn.1], by linarith [hup.2.1], ?_⟩
  rcases hdn.2.2 with h | h <;> [left; right] <;> linarith

private lemma fst_lt_of_canon {E₁ E₂ : ℝ × ℝ} {m₁ m₂ : ℝ} (hm₁₂ : m₂ < m₁)
    (hlo : m₂ * (E₂.1 - E₁.1) < E₂.2 - E₁.2) (hhi : E₂.2 - E₁.2 < m₁ * (E₂.1 - E₁.1)) :
    E₁.1 < E₂.1 := by nlinarith

theorem saddleU_neg_of_mem_mixedGreenLeft {E₁ E₂ : ℝ × ℝ} {m₁ m₂ : ℝ} (hm₂ : 0 < m₂)
    (hm₁₂ : m₂ < m₁) (hhi : E₂.2 - E₁.2 < m₁ * (E₂.1 - E₁.1)) {z : ℝ × ℝ}
    (hz : z ∈ mixedGreenLeft E₁ m₁ E₂ m₂) :
    z.1 < E₂.1 ∧ z.2 < E₂.2 ∧ saddleU E₂ m₂ z < 0 := by
  obtain ⟨_, hs₁, hs₂⟩ := mem_mixedGreenLeft_iff.mp hz
  simp only [saddleS_apply, saddleU_apply] at hs₁ hs₂ ⊢
  have hdx : z.1 < E₂.1 := by nlinarith
  have hdy : z.2 < E₂.2 := by nlinarith
  exact ⟨hdx, hdy, by nlinarith⟩

theorem saddleU_pos_of_mem_mixedGreenRight {E₁ E₂ : ℝ × ℝ} {m₁ m₂ : ℝ} (hm₂ : 0 < m₂)
    (hm₁₂ : m₂ < m₁) (hlo : m₂ * (E₂.1 - E₁.1) < E₂.2 - E₁.2) {z : ℝ × ℝ}
    (hz : z ∈ mixedGreenRight E₁ m₁ E₂ m₂) :
    E₁.1 < z.1 ∧ E₁.2 < z.2 ∧ 0 < saddleU E₁ m₁ z := by
  obtain ⟨hs₁, hs₂, hu₂⟩ := mem_mixedGreenRight_iff.mp hz
  simp only [saddleS_apply, saddleU_apply] at hs₁ hs₂ hu₂ ⊢
  have hdx : E₁.1 < z.1 := by nlinarith
  have hdy : E₁.2 < z.2 := by nlinarith
  exact ⟨hdx, hdy, by nlinarith⟩

/-- Exact union identity: in the canonical mixed configuration, `mixedCombined` equals the
union of the two green triangular ears and the red bridge. -/
theorem mixedRegions_union_eq {E₁ E₂ : ℝ × ℝ} {m₁ m₂ : ℝ} (hm₂ : 0 < m₂) (hm₁₂ : m₂ < m₁)
    (hlo : m₂ * (E₂.1 - E₁.1) < E₂.2 - E₁.2) (hhi : E₂.2 - E₁.2 < m₁ * (E₂.1 - E₁.1)) :
    mixedGreenLeft E₁ m₁ E₂ m₂ ∪ mixedRedBridge E₁ m₁ E₂ m₂ ∪ mixedGreenRight E₁ m₁ E₂ m₂ =
      mixedCombined E₁ m₁ E₂ m₂ := by
  ext z; constructor
  · rintro ((hz | hz) | hz)
    · have hu := (saddleU_neg_of_mem_mixedGreenLeft hm₂ hm₁₂ hhi hz).2.2
      exact ⟨hz.1, hu.le, Or.inl hz.2.1⟩
    · exact ⟨hz.1, hz.2.2.2, Or.inl hz.2.1⟩
    · have hu := (saddleU_pos_of_mem_mixedGreenRight hm₂ hm₁₂ hlo hz).2.2
      exact ⟨hu.le, hz.2.2, Or.inr hz.2.1⟩
  · rintro ⟨hu₁, hu₂, hs | hs⟩
    · rcases le_or_gt 0 (saddleS E₂ m₂ z) with hs₂ | hs₂
      · exact Or.inl (Or.inr ⟨hu₁, hs, hs₂, hu₂⟩)
      · exact Or.inl (Or.inl ⟨hu₁, hs, hs₂.le⟩)
    · rcases le_or_gt 0 (saddleS E₁ m₁ z) with hs₁ | hs₁
      · exact Or.inl (Or.inr ⟨hu₁, hs₁, hs, hu₂⟩)
      · exact Or.inr ⟨hs₁.le, hs, hu₂⟩

theorem mixedGreenLeftOpen_subset_combined (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ)
    (hm₂ : 0 < m₂) (hm₁₂ : m₂ < m₁) (hhi : E₂.2 - E₁.2 < m₁ * (E₂.1 - E₁.1)) :
    mixedGreenLeftOpen E₁ m₁ E₂ m₂ ⊆ mixedCombinedOpen E₁ m₁ E₂ m₂ := fun _ hz ↦
  ⟨hz.1, (saddleU_neg_of_mem_mixedGreenLeft hm₂ hm₁₂ hhi
    ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩).2.2, Or.inl hz.2.1⟩

theorem mixedGreenRightOpen_subset_combined (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ)
    (hm₂ : 0 < m₂) (hm₁₂ : m₂ < m₁) (hlo : m₂ * (E₂.1 - E₁.1) < E₂.2 - E₁.2) :
    mixedGreenRightOpen E₁ m₁ E₂ m₂ ⊆ mixedCombinedOpen E₁ m₁ E₂ m₂ := fun _ hz ↦
  ⟨(saddleU_pos_of_mem_mixedGreenRight hm₂ hm₁₂ hlo
    ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩).2.2, hz.2.2, Or.inr hz.2.1⟩

theorem mixedRedBridgeOpen_subset_combined (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    mixedRedBridgeOpen E₁ m₁ E₂ m₂ ⊆ mixedCombinedOpen E₁ m₁ E₂ m₂ := fun _ hz ↦
  ⟨hz.1, hz.2.2.2, Or.inl hz.2.1⟩

theorem mixedOpen_pairwise_disjoint (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    Disjoint (mixedGreenLeftOpen E₁ m₁ E₂ m₂) (mixedRedBridgeOpen E₁ m₁ E₂ m₂) ∧
    Disjoint (mixedGreenRightOpen E₁ m₁ E₂ m₂) (mixedRedBridgeOpen E₁ m₁ E₂ m₂) ∧
    Disjoint (mixedGreenLeftOpen E₁ m₁ E₂ m₂) (mixedGreenRightOpen E₁ m₁ E₂ m₂) := by
  refine ⟨Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2.2 h2.2.2.1,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.1 h2.2.1,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2.1 h2.1⟩

theorem isCompact_mixedGreenLeft {E₁ E₂ : ℝ × ℝ} {m₁ m₂ : ℝ} (hm₂ : 0 < m₂) (hm₁₂ : m₂ < m₁)
    (hhi : E₂.2 - E₁.2 < m₁ * (E₂.1 - E₁.1)) :
    IsCompact (mixedGreenLeft E₁ m₁ E₂ m₂) := by
  let L := ((E₂.2 - E₁.2) - m₂ * (E₂.1 - E₁.1)) / (m₁ + m₂)
  refine IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := E₁.1 - L) (b := E₂.1)).prod (isCompact_Icc (a := E₁.2) (b := E₂.2)))
    (isClosed_mixedGreenLeft _ _ _ _) fun z hz ↦ ?_
  have hlt := saddleU_neg_of_mem_mixedGreenLeft hm₂ hm₁₂ hhi hz
  obtain ⟨hu₁, hs₁, hs₂⟩ := mem_mixedGreenLeft_iff.mp hz
  simp only [saddleU_apply, saddleS_apply] at hu₁ hs₁ hs₂
  have h1 : E₁.1 - L ≤ z.1 := by
    have : 0 ≤ (m₁ + m₂) * (z.1 - (E₁.1 - L)) := by
      dsimp [L]; rw [mul_sub, mul_sub, mul_div_cancel₀ _ (by linarith)]; linarith
    nlinarith
  exact ⟨⟨h1, hlt.1.le⟩, ⟨by linarith, hlt.2.1.le⟩⟩

theorem isCompact_mixedGreenRight {E₁ E₂ : ℝ × ℝ} {m₁ m₂ : ℝ} (hm₂ : 0 < m₂) (hm₁₂ : m₂ < m₁)
    (hlo : m₂ * (E₂.1 - E₁.1) < E₂.2 - E₁.2) :
    IsCompact (mixedGreenRight E₁ m₁ E₂ m₂) := by
  refine IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := E₁.1) (b := E₂.1)).prod
      (isCompact_Icc (a := E₁.2) (b := E₁.2 + m₁ * (E₂.1 - E₁.1))))
    (isClosed_mixedGreenRight _ _ _ _) fun z hz ↦ ?_
  have hgt := saddleU_pos_of_mem_mixedGreenRight hm₂ hm₁₂ hlo hz
  obtain ⟨hs₁, hs₂, hu₂⟩ := mem_mixedGreenRight_iff.mp hz
  simp only [saddleS_apply, saddleU_apply] at hs₁ hs₂ hu₂
  have hx2 : z.1 ≤ E₂.1 := by nlinarith
  exact ⟨⟨hgt.1.le, hx2⟩, ⟨hgt.2.1.le, by nlinarith⟩⟩

theorem isCompact_mixedRedBridge {E₁ E₂ : ℝ × ℝ} {m₁ m₂ : ℝ} (hm₂ : 0 < m₂) (hm₁₂ : m₂ < m₁) :
    IsCompact (mixedRedBridge E₁ m₁ E₂ m₂) := by
  let L := ((E₂.2 - E₁.2) + m₂ * (E₂.1 - E₁.1)) / (m₁ - m₂)
  refine IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := E₁.1 - L) (b := E₂.1)).prod
      (isCompact_Icc (a := E₁.2) (b := E₂.2 + m₂ * (E₂.1 - (E₁.1 - L)))))
    (isClosed_mixedRedBridge _ _ _ _) fun z hz ↦ ?_
  obtain ⟨hu₁, hs₁, hs₂, hu₂⟩ := mem_mixedRedBridge_iff.mp hz
  simp only [saddleU_apply, saddleS_apply] at hu₁ hs₁ hs₂ hu₂
  have hx_lo : E₁.1 - L ≤ z.1 := by
    have : 0 ≤ (m₁ - m₂) * (z.1 - (E₁.1 - L)) := by
      dsimp [L]; rw [mul_sub, mul_sub, mul_div_cancel₀ _ (by linarith)]; linarith
    nlinarith
  have hx_hi : z.1 ≤ E₂.1 := by nlinarith
  exact ⟨⟨hx_lo, hx_hi⟩, ⟨by linarith, by nlinarith⟩⟩

theorem isCompact_mixedCombined {E₁ E₂ : ℝ × ℝ} {m₁ m₂ : ℝ} (hm₂ : 0 < m₂) (hm₁₂ : m₂ < m₁)
    (hlo : m₂ * (E₂.1 - E₁.1) < E₂.2 - E₁.2) (hhi : E₂.2 - E₁.2 < m₁ * (E₂.1 - E₁.1)) :
    IsCompact (mixedCombined E₁ m₁ E₂ m₂) := by
  rw [← mixedRegions_union_eq hm₂ hm₁₂ hlo hhi]
  exact ((isCompact_mixedGreenLeft hm₂ hm₁₂ hhi).union
    (isCompact_mixedRedBridge hm₂ hm₁₂)).union (isCompact_mixedGreenRight hm₂ hm₁₂ hlo)

private lemma closure_strict_of_convex {K U : Set (ℝ × ℝ)} (hKc : IsClosed K) (hUK : U ⊆ K)
    (hconv : ∀ z ∈ K, ∀ w ∈ U, ∀ t ∈ Ioc (0 : ℝ) 1, (1 - t) • z + t • w ∈ U) (hne : U.Nonempty) :
    closure U = K := by
  refine Subset.antisymm (closure_minimal hUK hKc) fun z hz ↦ ?_
  obtain ⟨w, hw⟩ := hne
  refine mem_closure_iff_nhds.mpr fun s hs ↦ ?_
  have hc : ContinuousAt (fun t : ℝ ↦ (1 - t) • z + t • w) 0 := by fun_prop
  rw [ContinuousAt, sub_zero, one_smul, zero_smul, add_zero] at hc
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hc.eventually hs)
  let t := min (r / 2) 1
  have ht : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (half_pos hr) zero_lt_one, min_le_right _ _⟩
  refine ⟨_, hball ?_, hconv z hz w hw t ht⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1.le]
  exact (min_le_left _ _).trans_lt (half_lt_self hr)

private lemma mix_witnesses {E₁ E₂ : ℝ × ℝ} {m₁ m₂ : ℝ} (hm₂ : 0 < m₂) (hm₁₂ : m₂ < m₁)
    (hlo : m₂ * (E₂.1 - E₁.1) < E₂.2 - E₁.2) (hhi : E₂.2 - E₁.2 < m₁ * (E₂.1 - E₁.1)) :
    (E₁.1, E₁.2 + ((E₂.2 - E₁.2) - m₂ * (E₂.1 - E₁.1)) / 2) ∈ mixedGreenLeftOpen E₁ m₁ E₂ m₂ ∧
    (E₂.1 - (m₁ * (E₂.1 - E₁.1) - (E₂.2 - E₁.2)) / (2 * m₁), E₂.2) ∈
      mixedGreenRightOpen E₁ m₁ E₂ m₂ ∧
    ((m₁ * E₁.1 + m₂ * E₂.1) / (m₁ + m₂), (m₂ * E₁.2 + m₁ * E₂.2) / (m₁ + m₂)) ∈
      mixedRedBridgeOpen E₁ m₁ E₂ m₂ := by
  have hdx := fst_lt_of_canon hm₁₂ hlo hhi
  refine ⟨?_, ?_, ?_⟩
  · simp only [mem_mixedGreenLeftOpen_iff, saddleU_apply, saddleS_apply]; constructor <;>
      [linarith; constructor <;> linarith]
  · simp only [mem_mixedGreenRightOpen_iff, saddleS_apply, saddleU_apply]
    have h1 : m₁ * (-((m₁ * (E₂.1 - E₁.1) - (E₂.2 - E₁.2)) / (2 * m₁))) =
        -(m₁ * (E₂.1 - E₁.1) - (E₂.2 - E₁.2)) / 2 := by
      field_simp [(hm₂.trans hm₁₂).ne']
    have hs₂ : 0 < E₂.2 - E₂.2 -
        m₂ * (E₂.1 - (m₁ * (E₂.1 - E₁.1) - (E₂.2 - E₁.2)) / (2 * m₁) - E₂.1) := by
      rw [sub_self, zero_sub, sub_sub_cancel_left, mul_neg, neg_neg]
      exact mul_pos hm₂ (div_pos (sub_pos.mpr hhi) (by linarith))
    exact ⟨by nlinarith, hs₂, by linarith⟩
  · simp only [mem_mixedRedBridgeOpen_iff, saddleU_apply, saddleS_apply]
    have hm : 0 < m₁ + m₂ := by linarith
    rw [show (m₂ * E₁.2 + m₁ * E₂.2) / (m₁ + m₂) - E₁.2 +
          m₁ * ((m₁ * E₁.1 + m₂ * E₂.1) / (m₁ + m₂) - E₁.1) =
        (m₁ / (m₁ + m₂)) * ((E₂.2 - E₁.2) + m₂ * (E₂.1 - E₁.1)) by field_simp [hm.ne']; ring,
      show (m₂ * E₁.2 + m₁ * E₂.2) / (m₁ + m₂) - E₁.2 -
          m₁ * ((m₁ * E₁.1 + m₂ * E₂.1) / (m₁ + m₂) - E₁.1) =
        (m₁ / (m₁ + m₂)) * ((E₂.2 - E₁.2) - m₂ * (E₂.1 - E₁.1)) by field_simp [hm.ne']; ring,
      show (m₂ * E₁.2 + m₁ * E₂.2) / (m₁ + m₂) - E₂.2 -
          m₂ * ((m₁ * E₁.1 + m₂ * E₂.1) / (m₁ + m₂) - E₂.1) =
        (m₂ / (m₁ + m₂)) * (m₁ * (E₂.1 - E₁.1) - (E₂.2 - E₁.2)) by field_simp [hm.ne']; ring,
      show (m₂ * E₁.2 + m₁ * E₂.2) / (m₁ + m₂) - E₂.2 +
          m₂ * ((m₁ * E₁.1 + m₂ * E₂.1) / (m₁ + m₂) - E₂.1) =
        -(m₂ / (m₁ + m₂)) * (m₁ * (E₂.1 - E₁.1) + (E₂.2 - E₁.2)) by field_simp [hm.ne']; ring]
    have hc₁ : 0 < m₁ / (m₁ + m₂) := div_pos (hm₂.trans hm₁₂) hm
    have hc₂ : 0 < m₂ / (m₁ + m₂) := div_pos hm₂ hm
    exact ⟨mul_pos hc₁ (by nlinarith), mul_pos hc₁ (by linarith), mul_pos hc₂ (by linarith),
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc₂) (by nlinarith)⟩

private lemma mix_comb_ineq {L : ℝ × ℝ → ℝ}
    (haff : ∀ x y a b, a + b = 1 → L (a • x + b • y) = a * L x + b * L y)
    {z w : ℝ × ℝ} {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (0 ≤ L z → 0 < L w → 0 < L ((1 - t) • z + t • w)) ∧
    (L z ≤ 0 → L w < 0 → L ((1 - t) • z + t • w) < 0) := by
  have h := haff z w (1 - t) t (sub_add_cancel 1 t)
  exact ⟨fun hz hw ↦ by rw [h]; nlinarith [ht.1, ht.2],
    fun hz hw ↦ by rw [h]; nlinarith [ht.1, ht.2]⟩

/-- Closures of the three open mixed-configuration subregions equal their closed definitions. -/
theorem closure_mixedSubregions {E₁ E₂ : ℝ × ℝ} {m₁ m₂ : ℝ} (hm₂ : 0 < m₂) (hm₁₂ : m₂ < m₁)
    (hlo : m₂ * (E₂.1 - E₁.1) < E₂.2 - E₁.2) (hhi : E₂.2 - E₁.2 < m₁ * (E₂.1 - E₁.1)) :
    closure (mixedGreenLeftOpen E₁ m₁ E₂ m₂) = mixedGreenLeft E₁ m₁ E₂ m₂ ∧
    closure (mixedGreenRightOpen E₁ m₁ E₂ m₂) = mixedGreenRight E₁ m₁ E₂ m₂ ∧
    closure (mixedRedBridgeOpen E₁ m₁ E₂ m₂) = mixedRedBridge E₁ m₁ E₂ m₂ := by
  obtain ⟨wL, wR, wB⟩ := mix_witnesses hm₂ hm₁₂ hlo hhi
  exact ⟨closure_strict_of_convex (isClosed_mixedGreenLeft _ _ _ _)
      (fun _ h ↦ ⟨h.1.le, h.2.1.le, h.2.2.le⟩)
      (fun z hz w hw t ht ↦ ⟨(mix_comb_ineq (saddleU_aff _ _) ht).1 hz.1 hw.1,
        (mix_comb_ineq (saddleS_aff _ _) ht).1 hz.2.1 hw.2.1,
        (mix_comb_ineq (saddleS_aff _ _) ht).2 hz.2.2 hw.2.2⟩) ⟨_, wL⟩,
    closure_strict_of_convex (isClosed_mixedGreenRight _ _ _ _)
      (fun _ h ↦ ⟨h.1.le, h.2.1.le, h.2.2.le⟩)
      (fun z hz w hw t ht ↦ ⟨(mix_comb_ineq (saddleS_aff _ _) ht).2 hz.1 hw.1,
        (mix_comb_ineq (saddleS_aff _ _) ht).1 hz.2.1 hw.2.1,
        (mix_comb_ineq (saddleU_aff _ _) ht).2 hz.2.2 hw.2.2⟩) ⟨_, wR⟩,
    closure_strict_of_convex (isClosed_mixedRedBridge _ _ _ _)
      (fun _ h ↦ ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩)
      (fun z hz w hw t ht ↦ ⟨(mix_comb_ineq (saddleU_aff _ _) ht).1 hz.1 hw.1,
        (mix_comb_ineq (saddleS_aff _ _) ht).1 hz.2.1 hw.2.1,
        (mix_comb_ineq (saddleS_aff _ _) ht).1 hz.2.2.1 hw.2.2.1,
        (mix_comb_ineq (saddleU_aff _ _) ht).2 hz.2.2.2 hw.2.2.2⟩) ⟨_, wB⟩⟩

/-- Geometry of the canonical mixed trapping regions: nonemptiness and compact closures of both
green ears, the red bridge, and their combined union `mixedCombinedOpen`, together with
`closure mixedCombinedOpen = mixedCombined` and `E₁, E₂ ∈ frontier mixedCombinedOpen`. -/
theorem mixedCombined_geometry {E₁ E₂ : ℝ × ℝ} {m₁ m₂ : ℝ} (hm₂ : 0 < m₂) (hm₁₂ : m₂ < m₁)
    (hlo : m₂ * (E₂.1 - E₁.1) < E₂.2 - E₁.2) (hhi : E₂.2 - E₁.2 < m₁ * (E₂.1 - E₁.1)) :
    (mixedGreenLeftOpen E₁ m₁ E₂ m₂).Nonempty ∧
    (mixedGreenRightOpen E₁ m₁ E₂ m₂).Nonempty ∧
    (mixedRedBridgeOpen E₁ m₁ E₂ m₂).Nonempty ∧
    IsCompact (closure (mixedGreenLeftOpen E₁ m₁ E₂ m₂)) ∧
    IsCompact (closure (mixedGreenRightOpen E₁ m₁ E₂ m₂)) ∧
    IsCompact (closure (mixedRedBridgeOpen E₁ m₁ E₂ m₂)) ∧
    closure (mixedCombinedOpen E₁ m₁ E₂ m₂) = mixedCombined E₁ m₁ E₂ m₂ ∧
    IsCompact (closure (mixedCombinedOpen E₁ m₁ E₂ m₂)) ∧
    E₁ ∈ frontier (mixedCombinedOpen E₁ m₁ E₂ m₂) ∧
    E₂ ∈ frontier (mixedCombinedOpen E₁ m₁ E₂ m₂) := by
  obtain ⟨wL, wR, wB⟩ := mix_witnesses hm₂ hm₁₂ hlo hhi
  obtain ⟨hclL, hclR, hclB⟩ := closure_mixedSubregions hm₂ hm₁₂ hlo hhi
  have hclC : closure (mixedCombinedOpen E₁ m₁ E₂ m₂) = mixedCombined E₁ m₁ E₂ m₂ := by
    refine Subset.antisymm (closure_minimal (fun _ h ↦ ⟨h.1.le, h.2.1.le,
      h.2.2.imp le_of_lt le_of_lt⟩) (isClosed_mixedCombined _ _ _ _)) ?_
    rw [← mixedRegions_union_eq hm₂ hm₁₂ hlo hhi, ← hclL, ← hclB, ← hclR]
    rintro z ((hz | hz) | hz)
    · exact closure_mono (mixedGreenLeftOpen_subset_combined _ _ _ _ hm₂ hm₁₂ hhi) hz
    · exact closure_mono (mixedRedBridgeOpen_subset_combined _ _ _ _) hz
    · exact closure_mono (mixedGreenRightOpen_subset_combined _ _ _ _ hm₂ hm₁₂ hlo) hz
  have hcL := isCompact_mixedGreenLeft hm₂ hm₁₂ hhi
  have hcR := isCompact_mixedGreenRight hm₂ hm₁₂ hlo
  have hcB := isCompact_mixedRedBridge (E₁ := E₁) (E₂ := E₂) hm₂ hm₁₂
  have hcC := isCompact_mixedCombined hm₂ hm₁₂ hlo hhi
  have hE₁ : E₁ ∈ mixedCombined E₁ m₁ E₂ m₂ :=
    (mixedRegions_union_eq hm₂ hm₁₂ hlo hhi) ▸ Or.inl (Or.inl ⟨(saddleU_self E₁ m₁).ge,
      (saddleS_self E₁ m₁).ge, by simp only [saddleS_apply]; linarith⟩)
  have hE₂ : E₂ ∈ mixedCombined E₁ m₁ E₂ m₂ :=
    (mixedRegions_union_eq hm₂ hm₁₂ hlo hhi) ▸ Or.inr ⟨by simp only [saddleS_apply]; linarith,
      (saddleS_self E₂ m₂).ge, (saddleU_self E₂ m₂).le⟩
  refine ⟨⟨_, wL⟩, ⟨_, wR⟩, ⟨_, wB⟩, hclL ▸ hcL, hclR ▸ hcR, hclB ▸ hcB, hclC, hclC ▸ hcC, ?_, ?_⟩
  · rw [frontier, hclC, (isOpen_mixedCombinedOpen _ _ _ _).interior_eq]
    exact ⟨hE₁, by simp only [mem_mixedCombinedOpen_iff, saddleU_self, lt_self_iff_false,
      false_and, not_false_eq_true]⟩
  · rw [frontier, hclC, (isOpen_mixedCombinedOpen _ _ _ _).interior_eq]
    exact ⟨hE₂, by simp only [mem_mixedCombinedOpen_iff, saddleU_self, lt_self_iff_false,
      and_false, false_and, not_false_eq_true]⟩

/-- Strict non-convexity of `mixedCombinedOpen` (Fig. 11 `\label{mixed}` and `main.tex:817`). -/
theorem not_convex_mixedCombinedOpen {E₁ E₂ : ℝ × ℝ} {m₁ m₂ : ℝ} (hm₂ : 0 < m₂) (hm₁₂ : m₂ < m₁)
    (hlo : m₂ * (E₂.1 - E₁.1) < E₂.2 - E₁.2) (hhi : E₂.2 - E₁.2 < m₁ * (E₂.1 - E₁.1)) :
    ¬ Convex ℝ (mixedCombinedOpen E₁ m₁ E₂ m₂) := by
  intro hconv
  let t := min (((E₂.2 - E₁.2) - m₂ * (E₂.1 - E₁.1)) / (2 * (1 + m₂)))
    ((m₁ * (E₂.1 - E₁.1) - (E₂.2 - E₁.2)) / (2 * (1 + m₁)))
  have ht : 0 < t := lt_min (div_pos (sub_pos.mpr hlo) (by linarith))
    (div_pos (sub_pos.mpr hhi) (by linarith))
  have hmin₁ : t ≤ ((E₂.2 - E₁.2) - m₂ * (E₂.1 - E₁.1)) / (2 * (1 + m₂)) := min_le_left _ _
  have hmin₂ : t ≤ (m₁ * (E₂.1 - E₁.1) - (E₂.2 - E₁.2)) / (2 * (1 + m₁)) := min_le_right _ _
  have ht1 : t * (1 + m₂) ≤ ((E₂.2 - E₁.2) - m₂ * (E₂.1 - E₁.1)) / 2 :=
    (le_div_iff₀ (by linarith : 0 < 1 + m₂)).mp (hmin₁.trans_eq (by rw [div_div]))
  have ht2 : t * (1 + m₁) ≤ (m₁ * (E₂.1 - E₁.1) - (E₂.2 - E₁.2)) / 2 :=
    (le_div_iff₀ (by linarith : 0 < 1 + m₁)).mp (hmin₂.trans_eq (by rw [div_div]))
  let zL : ℝ × ℝ := (E₁.1, E₁.2 + t)
  let zR : ℝ × ℝ := (E₂.1 - t, E₂.2)
  have hzL : zL ∈ mixedCombinedOpen E₁ m₁ E₂ m₂ :=
    mixedGreenLeftOpen_subset_combined _ _ _ _ hm₂ hm₁₂ hhi
      ⟨by simp [zL, ht], by simp [zL, ht], by simp only [zL, saddleS_apply]; nlinarith⟩
  have hzR : zR ∈ mixedCombinedOpen E₁ m₁ E₂ m₂ :=
    mixedGreenRightOpen_subset_combined _ _ _ _ hm₂ hm₁₂ hlo
      ⟨by simp only [zR, saddleS_apply]; nlinarith, by simp [zR, hm₂, ht], by simp [zR, hm₂, ht]⟩
  have hmid := hconv hzL hzR (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  simp only [mem_mixedCombinedOpen_iff, saddleS_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, zL, zR] at hmid
  rcases hmid.2.2 with hs | hs <;> nlinarith

/-- Strict non-convexity of the closed union `mixedCombined`. -/
theorem not_convex_mixedCombined {E₁ E₂ : ℝ × ℝ} {m₁ m₂ : ℝ} (hm₂ : 0 < m₂) (hm₁₂ : m₂ < m₁)
    (hlo : m₂ * (E₂.1 - E₁.1) < E₂.2 - E₁.2) (hhi : E₂.2 - E₁.2 < m₁ * (E₂.1 - E₁.1)) :
    ¬ Convex ℝ (mixedCombined E₁ m₁ E₂ m₂) := fun hconv ↦
  not_convex_mixedCombinedOpen hm₂ hm₁₂ hlo hhi <| by
    rw [← interior_mixedCombined]; exact hconv.interior

/-! ### 3. Individual Periodic Switched Loops in Every Subregion -/

/-- Existence of a periodic switched linear saddle loop strictly inside `mixedRedBridgeOpen`. -/
theorem exists_isPeriodicSwitchedLinearLoop_mixedRedBridgeOpen
    {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hm₁₂ : eigSlope α₂ β₂ < eigSlope α₁ β₁)
    (hlo : eigSlope α₂ β₂ * (E₂.1 - E₁.1) < E₂.2 - E₁.2)
    (hhi : E₂.2 - E₁.2 < eigSlope α₁ β₁ * (E₂.1 - E₁.1)) :
    ∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂
      (mixedRedBridgeOpen E₁ (eigSlope α₁ β₁) E₂ (eigSlope α₂ β₂)) τ₁ τ₂ γ := by
  let m₁ := eigSlope α₁ β₁; let m₂ := eigSlope α₂ β₂
  have hm₁ : 0 < m₁ := eigSlope_pos hα₁ hβ₁; have hm₂ : 0 < m₂ := eigSlope_pos hα₂ hβ₂
  let z₀ : ℝ × ℝ := ((m₁ * E₁.1 + m₂ * E₂.1) / (m₁ + m₂), (m₂ * E₁.2 + m₁ * E₂.2) / (m₁ + m₂))
  have hz₀ := (mix_witnesses hm₂ hm₁₂ hlo hhi).2.2
  have hne : z₀ ≠ E₁ := fun heq ↦ lt_irrefl (0 : ℝ) <| by
    have hmem : z₀ ∈ mixedRedBridgeOpen E₁ m₁ E₂ m₂ := hz₀
    rw [heq, mem_mixedRedBridgeOpen_iff, saddleU_self] at hmem; exact hmem.1
  have hr₁ := (Real.sqrt_pos.mpr (mul_pos hα₁ hβ₁)).ne'
  have hr₂ := (Real.sqrt_pos.mpr (mul_pos hα₂ hβ₂)).ne'
  obtain ⟨hi₁a, hi₁b⟩ := eigSlope_identities hα₁ hβ₁
  obtain ⟨hi₂a, hi₂b⟩ := eigSlope_identities hα₂ hβ₂
  have hanti : (1 / Real.sqrt (α₁ * β₁)) • linearSaddleVec E₁ α₁ β₁ z₀ +
      (1 / Real.sqrt (α₂ * β₂)) • linearSaddleVec E₂ α₂ β₂ z₀ = 0 := by
    have hvα₁ : 1 / Real.sqrt (α₁ * β₁) * α₁ = 1 / m₁ := by
      rw [← hi₁a]; dsimp [m₁]; field_simp [hm₁.ne', hα₁.ne']
    have hvα₂ : 1 / Real.sqrt (α₂ * β₂) * α₂ = 1 / m₂ := by
      rw [← hi₂a]; dsimp [m₂]; field_simp [hm₂.ne', hα₂.ne']
    have hvβ₁ : 1 / Real.sqrt (α₁ * β₁) * β₁ = m₁ := by
      calc 1 / Real.sqrt (α₁ * β₁) * β₁
          = 1 / Real.sqrt (α₁ * β₁) * (Real.sqrt (α₁ * β₁) * m₁) := by rw [hi₁b]
        _ = m₁ := by field_simp [hr₁]
    have hvβ₂ : 1 / Real.sqrt (α₂ * β₂) * β₂ = m₂ := by
      calc 1 / Real.sqrt (α₂ * β₂) * β₂
          = 1 / Real.sqrt (α₂ * β₂) * (Real.sqrt (α₂ * β₂) * m₂) := by rw [hi₂b]
        _ = m₂ := by field_simp [hr₂]
    have hms₁ : m₁ + m₂ ≠ 0 := by positivity
    have hms₂ : m₂ + m₁ ≠ 0 := by positivity
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, linearSaddleVec_fst, Prod.fst_zero,
        ← mul_assoc, hvα₁, hvα₂]
      dsimp only [z₀]; field_simp [hm₁.ne', hm₂.ne', hms₁, hms₂]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, linearSaddleVec_snd, Prod.snd_zero,
        ← mul_assoc, hvβ₁, hvβ₂]
      dsimp only [z₀]; field_simp [hms₁, hms₂]; ring
  exact exists_isPeriodicSwitchedLinearLoop_of_antiAligned hα₁ hβ₁ hα₂ hβ₂
    (isOpen_mixedRedBridgeOpen _ _ _ _) hz₀ hne (by positivity) (by positivity) hanti

/-- Existence of a periodic switched linear saddle loop strictly inside `mixedGreenLeftOpen`. -/
theorem exists_isPeriodicSwitchedLinearLoop_mixedGreenLeftOpen
    {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hm₁₂ : eigSlope α₂ β₂ < eigSlope α₁ β₁)
    (hlo : eigSlope α₂ β₂ * (E₂.1 - E₁.1) < E₂.2 - E₁.2)
    (hhi : E₂.2 - E₁.2 < eigSlope α₁ β₁ * (E₂.1 - E₁.1)) :
    ∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂
      (mixedGreenLeftOpen E₁ (eigSlope α₁ β₁) E₂ (eigSlope α₂ β₂)) τ₁ τ₂ γ := by
  let m₁ := eigSlope α₁ β₁; let m₂ := eigSlope α₂ β₂
  have hm₁ : 0 < m₁ := eigSlope_pos hα₁ hβ₁; have hm₂ : 0 < m₂ := eigSlope_pos hα₂ hβ₂
  let dx := E₂.1 - E₁.1; let dy := E₂.2 - E₁.2
  have hdx : 0 < dx := sub_pos.mpr (fst_lt_of_canon hm₁₂ hlo hhi)
  let zL : ℝ → ℝ × ℝ := fun r ↦
    (E₁.1 + (r * m₂ / (m₁ + r * m₂)) * dx, E₁.2 + (r * m₁ / (m₂ + r * m₁)) * dy)
  have htz : Tendsto zL (𝓝[>] 0) (𝓝 E₁) := by
    have h1 : Tendsto (fun r : ℝ ↦ E₁.1 + (r * m₂ / (m₁ + r * m₂)) * dx) (𝓝[>] 0) (𝓝 E₁.1) := by
      have h : ContinuousAt (fun r : ℝ ↦ E₁.1 + (r * m₂ / (m₁ + r * m₂)) * dx) 0 := by
        fun_prop (disch := linarith)
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun r : ℝ ↦ E₁.2 + (r * m₁ / (m₂ + r * m₁)) * dy) (𝓝[>] 0) (𝓝 E₁.2) := by
      have h : ContinuousAt (fun r : ℝ ↦ E₁.2 + (r * m₁ / (m₂ + r * m₁)) * dy) 0 := by
        fun_prop (disch := linarith)
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    exact h1.prodMk_nhds h2
  have hs₁_lim : 0 < dy / m₂ - (m₂ / m₁) * dx := by
    have h1 : m₂ * dx / m₂ < dy / m₂ := div_lt_div_of_pos_right hlo hm₂
    have h2 : m₂ / m₁ * dx < dx := mul_lt_of_lt_one_left hdx ((div_lt_one hm₁).mpr hm₁₂)
    rw [mul_div_cancel_left₀ _ hm₂.ne'] at h1; linarith
  have hts₁ : Tendsto (fun r ↦ dy / (m₂ + r * m₁) - m₂ / (m₁ + r * m₂) * dx) (𝓝[>] 0)
      (𝓝 (dy / m₂ - (m₂ / m₁) * dx)) := by
    have h : ContinuousAt (fun r ↦ dy / (m₂ + r * m₁) - m₂ / (m₁ + r * m₂) * dx) 0 := by
      fun_prop (disch := linarith)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 < r ∧ 0 < dy / (m₂ + r * m₁) - m₂ / (m₁ + r * m₂) * dx ∧
      saddleS E₂ m₂ (zL r) < 0 :=
    Filter.Eventually.and self_mem_nhdsWithin <|
      (hts₁.eventually (lt_mem_nhds hs₁_lim)).and <|
        ((continuous_saddleS E₂ m₂).continuousAt.tendsto.comp htz).eventually
          (gt_mem_nhds (by simp only [saddleS_apply]; linarith))
  obtain ⟨r, hr, hbr, hs₂⟩ := hev.exists
  have hs₁_pos : 0 < saddleS E₁ m₁ (zL r) := by
    simp only [saddleS_apply, zL, add_sub_cancel_left]
    rw [show r * m₁ / (m₂ + r * m₁) * dy - m₁ * (r * m₂ / (m₁ + r * m₂) * dx) =
        r * m₁ * (dy / (m₂ + r * m₁) - m₂ / (m₁ + r * m₂) * dx) by ring]
    exact mul_pos (mul_pos hr hm₁) hbr
  have hu₁_pos : 0 < saddleU E₁ m₁ (zL r) := by
    simp only [saddleU_apply, zL, add_sub_cancel_left]
    exact add_pos (mul_pos (div_pos (mul_pos hr hm₁) (by positivity)) (by nlinarith))
      (mul_pos hm₁ (mul_pos (div_pos (mul_pos hr hm₂) (by positivity)) hdx))
  have hne : zL r ≠ E₁ := fun heq ↦ lt_irrefl (0 : ℝ) (by simp [heq] at hu₁_pos)
  obtain ⟨hi₁a, hi₁b⟩ := eigSlope_identities hα₁ hβ₁
  obtain ⟨hi₂a, hi₂b⟩ := eigSlope_identities hα₂ hβ₂
  have hanti : (1 / Real.sqrt (α₁ * β₁)) • linearSaddleVec E₁ α₁ β₁ (zL r) +
      (r / Real.sqrt (α₂ * β₂)) • linearSaddleVec E₂ α₂ β₂ (zL r) = 0 := by
    have hr₁ := (Real.sqrt_pos.mpr (mul_pos hα₁ hβ₁)).ne'
    have hr₂ := (Real.sqrt_pos.mpr (mul_pos hα₂ hβ₂)).ne'
    have hvα₁ : 1 / Real.sqrt (α₁ * β₁) * α₁ = 1 / m₁ := by
      rw [← hi₁a]; dsimp [m₁]; field_simp [hm₁.ne', hα₁.ne']
    have hvα₂ : r / Real.sqrt (α₂ * β₂) * α₂ = r / m₂ := by
      rw [← hi₂a]; dsimp [m₂]; field_simp [hm₂.ne', hα₂.ne']
    have hvβ₁ : 1 / Real.sqrt (α₁ * β₁) * β₁ = m₁ := by
      calc 1 / Real.sqrt (α₁ * β₁) * β₁
          = 1 / Real.sqrt (α₁ * β₁) * (Real.sqrt (α₁ * β₁) * m₁) := by rw [hi₁b]
        _ = m₁ := by field_simp [hr₁]
    have hvβ₂ : r / Real.sqrt (α₂ * β₂) * β₂ = r * m₂ := by
      calc r / Real.sqrt (α₂ * β₂) * β₂
          = r / Real.sqrt (α₂ * β₂) * (Real.sqrt (α₂ * β₂) * m₂) := by rw [hi₂b]
        _ = r * m₂ := by field_simp [hr₂]
    have hdm₁ : m₂ + r * m₁ ≠ 0 := by positivity
    have hdm₁' : m₁ * r + m₂ ≠ 0 := by positivity
    have hdm₂ : m₁ + r * m₂ ≠ 0 := by positivity
    have hdm₂' : r * m₂ + m₁ ≠ 0 := by positivity
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, linearSaddleVec_fst, Prod.fst_zero,
        ← mul_assoc, hvα₁, hvα₂]
      dsimp only [zL, dx, dy]; field_simp [hm₁.ne', hm₂.ne', hdm₁, hdm₁']; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, linearSaddleVec_snd, Prod.snd_zero,
        ← mul_assoc, hvβ₁, hvβ₂]
      dsimp only [zL, dx, dy]; field_simp [hdm₂, hdm₂']; ring
  exact exists_isPeriodicSwitchedLinearLoop_of_antiAligned hα₁ hβ₁ hα₂ hβ₂
    (isOpen_mixedGreenLeftOpen _ _ _ _) ⟨hu₁_pos, hs₁_pos, hs₂⟩ hne (by positivity)
    (by positivity) hanti

/-- Existence of a periodic switched linear saddle loop strictly inside `mixedGreenRightOpen`. -/
theorem exists_isPeriodicSwitchedLinearLoop_mixedGreenRightOpen
    {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hm₁₂ : eigSlope α₂ β₂ < eigSlope α₁ β₁)
    (hlo : eigSlope α₂ β₂ * (E₂.1 - E₁.1) < E₂.2 - E₁.2)
    (hhi : E₂.2 - E₁.2 < eigSlope α₁ β₁ * (E₂.1 - E₁.1)) :
    ∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂
      (mixedGreenRightOpen E₁ (eigSlope α₁ β₁) E₂ (eigSlope α₂ β₂)) τ₁ τ₂ γ := by
  let m₁ := eigSlope α₁ β₁; let m₂ := eigSlope α₂ β₂
  have hm₁ : 0 < m₁ := eigSlope_pos hα₁ hβ₁; have hm₂ : 0 < m₂ := eigSlope_pos hα₂ hβ₂
  let dx := E₂.1 - E₁.1; let dy := E₂.2 - E₁.2
  have hdx : 0 < dx := sub_pos.mpr (fst_lt_of_canon hm₁₂ hlo hhi)
  let zR : ℝ → ℝ × ℝ := fun ρ ↦
    (E₂.1 - (ρ * m₁ / (m₂ + ρ * m₁)) * dx, E₂.2 - (ρ * m₂ / (m₁ + ρ * m₂)) * dy)
  have htz : Tendsto zR (𝓝[>] 0) (𝓝 E₂) := by
    have h1 : Tendsto (fun ρ : ℝ ↦ E₂.1 - (ρ * m₁ / (m₂ + ρ * m₁)) * dx) (𝓝[>] 0) (𝓝 E₂.1) := by
      have h : ContinuousAt (fun ρ : ℝ ↦ E₂.1 - (ρ * m₁ / (m₂ + ρ * m₁)) * dx) 0 := by
        fun_prop (disch := linarith)
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun ρ : ℝ ↦ E₂.2 - (ρ * m₂ / (m₁ + ρ * m₂)) * dy) (𝓝[>] 0) (𝓝 E₂.2) := by
      have h : ContinuousAt (fun ρ : ℝ ↦ E₂.2 - (ρ * m₂ / (m₁ + ρ * m₂)) * dy) 0 := by
        fun_prop (disch := linarith)
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    exact h1.prodMk_nhds h2
  have hs₂_lim : 0 < m₁ * dx / m₂ - dy / m₁ := by
    have h1 : dy / m₁ < m₁ * dx / m₁ := div_lt_div_of_pos_right hhi hm₁
    have h2 : m₁ * dx / m₁ < m₁ * dx / m₂ :=
      div_lt_div_of_pos_left (mul_pos hm₁ hdx) hm₂ hm₁₂
    linarith
  have hts₂ : Tendsto (fun ρ ↦ m₁ / (m₂ + ρ * m₁) * dx - dy / (m₁ + ρ * m₂)) (𝓝[>] 0)
      (𝓝 (m₁ * dx / m₂ - dy / m₁)) := by
    have h : ContinuousAt (fun ρ ↦ m₁ / (m₂ + ρ * m₁) * dx - dy / (m₁ + ρ * m₂)) 0 := by
      fun_prop (disch := linarith)
    simpa [div_mul_eq_mul_div] using h.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      0 < ρ ∧ 0 < m₁ / (m₂ + ρ * m₁) * dx - dy / (m₁ + ρ * m₂) ∧
      saddleS E₁ m₁ (zR ρ) < 0 ∧ zR ρ ≠ E₁ :=
    Filter.Eventually.and self_mem_nhdsWithin <|
      (hts₂.eventually (lt_mem_nhds hs₂_lim)).and <|
        (((continuous_saddleS E₁ m₁).continuousAt.tendsto.comp htz).eventually
          (gt_mem_nhds (by simp only [saddleS_apply]; linarith))).and <|
        (htz.eventually (isOpen_ne.mem_nhds
          (by intro heq; simp [dx, heq] at hdx)))
  obtain ⟨ρ, hρ, hbr, hs₁, hne⟩ := hev.exists
  have hs₂_pos : 0 < saddleS E₂ m₂ (zR ρ) := by
    simp only [saddleS_apply, zR, sub_sub_cancel_left]
    rw [show -(ρ * m₂ / (m₁ + ρ * m₂) * dy) - m₂ * -(ρ * m₁ / (m₂ + ρ * m₁) * dx) =
        ρ * m₂ * (m₁ / (m₂ + ρ * m₁) * dx - dy / (m₁ + ρ * m₂)) by ring]
    exact mul_pos (mul_pos hρ hm₂) hbr
  have hu₂_neg : saddleU E₂ m₂ (zR ρ) < 0 := by
    simp only [saddleU_apply, zR, sub_sub_cancel_left]
    have hpos : 0 < ρ * m₂ / (m₁ + ρ * m₂) * dy + m₂ * (ρ * m₁ / (m₂ + ρ * m₁) * dx) :=
      add_pos (mul_pos (div_pos (mul_pos hρ hm₂) (by positivity)) (by nlinarith))
        (mul_pos hm₂ (mul_pos (div_pos (mul_pos hρ hm₁) (by positivity)) hdx))
    linarith
  obtain ⟨hi₁a, hi₁b⟩ := eigSlope_identities hα₁ hβ₁
  obtain ⟨hi₂a, hi₂b⟩ := eigSlope_identities hα₂ hβ₂
  have hanti : (ρ / Real.sqrt (α₁ * β₁)) • linearSaddleVec E₁ α₁ β₁ (zR ρ) +
      (1 / Real.sqrt (α₂ * β₂)) • linearSaddleVec E₂ α₂ β₂ (zR ρ) = 0 := by
    have hr₁ := (Real.sqrt_pos.mpr (mul_pos hα₁ hβ₁)).ne'
    have hr₂ := (Real.sqrt_pos.mpr (mul_pos hα₂ hβ₂)).ne'
    have hvα₁ : ρ / Real.sqrt (α₁ * β₁) * α₁ = ρ / m₁ := by
      rw [← hi₁a]; dsimp [m₁]; field_simp [hm₁.ne', hα₁.ne']
    have hvα₂ : 1 / Real.sqrt (α₂ * β₂) * α₂ = 1 / m₂ := by
      rw [← hi₂a]; dsimp [m₂]; field_simp [hm₂.ne', hα₂.ne']
    have hvβ₁ : ρ / Real.sqrt (α₁ * β₁) * β₁ = ρ * m₁ := by
      calc ρ / Real.sqrt (α₁ * β₁) * β₁
          = ρ / Real.sqrt (α₁ * β₁) * (Real.sqrt (α₁ * β₁) * m₁) := by rw [hi₁b]
        _ = ρ * m₁ := by field_simp [hr₁]
    have hvβ₂ : 1 / Real.sqrt (α₂ * β₂) * β₂ = m₂ := by
      calc 1 / Real.sqrt (α₂ * β₂) * β₂
          = 1 / Real.sqrt (α₂ * β₂) * (Real.sqrt (α₂ * β₂) * m₂) := by rw [hi₂b]
        _ = m₂ := by field_simp [hr₂]
    have hdm₁ : m₁ + ρ * m₂ ≠ 0 := by positivity
    have hdm₁' : ρ * m₂ + m₁ ≠ 0 := by positivity
    have hdm₂ : m₂ + ρ * m₁ ≠ 0 := by positivity
    have hdm₂' : ρ * m₁ + m₂ ≠ 0 := by positivity
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, linearSaddleVec_fst, Prod.fst_zero,
        ← mul_assoc, hvα₁, hvα₂]
      dsimp only [zR, dx, dy]; field_simp [hm₁.ne', hm₂.ne', hdm₁, hdm₁']; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, linearSaddleVec_snd, Prod.snd_zero,
        ← mul_assoc, hvβ₁, hvβ₂]
      dsimp only [zR, dx, dy]; field_simp [hdm₂, hdm₂']; ring
  exact exists_isPeriodicSwitchedLinearLoop_of_antiAligned hα₁ hβ₁ hα₂ hβ₂
    (isOpen_mixedGreenRightOpen _ _ _ _) ⟨hs₁, hs₂_pos, hu₂_neg⟩ hne (by positivity)
    (by positivity) hanti

end Papers.arxiv_2208_13306
