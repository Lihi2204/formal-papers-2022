module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Mariconda, "Avoidance of the
   Lavrentiev gap for one-dimensional non autonomous functionals with state constraints",
   arXiv:2201.07222 (v1), https://arxiv.org/abs/2201.07222. Original paper copyright (c) 2022
   Carlo Mariconda, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2201_07222.Defs

import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Distance-Like Functions, Compatibility Condition (D), and Linear Growth Estimates

This module formalizes distance-like functions on `[t, T] × ℝⁿ × ℝⁿ`, well-inside subsets of the
effective domain `Dom(Λ)`, compatibility Condition (D), uniform divergence at the boundary of
`Dom(Λ)`, and linear growth from below `(G_Λ)` from Sections 2.7, 2.8, and 3.1 of Carlo
Mariconda, *Avoidance of the Lavrentiev gap for one-dimensional non autonomous functionals with
state constraints* (`arXiv:2201.07222v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.07222».IsDistanceLikeOn`, `Papers.«arxiv-2201.07222».setDistLike`,
  `Papers.«arxiv-2201.07222».euclidDistLike`, `Papers.«arxiv-2201.07222».velDistLike`,
  `Papers.«arxiv-2201.07222».IsWellInsideDom`, `Papers.«arxiv-2201.07222».HasConditionDOn`,
  `Papers.«arxiv-2201.07222».TendstoTopAtDomBoundary`,
  `Papers.«arxiv-2201.07222».setDistLike_le_velDistLike`,
  `Papers.«arxiv-2201.07222».hasConditionDOn_euclidDistLike_of_isOpen_subspace`,
  `Papers.«arxiv-2201.07222».exists_open_along_graph_not_hasConditionDOn`,
  `Papers.«arxiv-2201.07222».hasConditionDOn_velDistLike_fin1_of_zero`:
  distance-like functions on `[t, T] × ℝⁿ × ℝⁿ`, well-inside subsets, compatibility Condition
  (D), uniform divergence at `(Dom(Λ))ᶜ`, monotonicity with respect to `velDistLike`, strictness
  examples, openness sufficiency and counterexample for `euclidDistLike`, and the one-dimensional
  star-shaped criterion for `velDistLike`.
* `Papers.«arxiv-2201.07222».HasLinearGrowthBelow`,
  `Papers.«arxiv-2201.07222».lintegral_lagrangian_le_div_of_psi_ge`,
  `Papers.«arxiv-2201.07222».integral_norm_deriv_le_of_hasLinearGrowthBelow`,
  `Papers.«arxiv-2201.07222».norm_le_add_of_hasLinearGrowthBelow`,
  `Papers.«arxiv-2201.07222».exists_counterexample_printed_lemma_linbelow`:
  linear growth from below `(G_Λ)`, integrability of `Λ(s, y(s), y'(s))` under positivity of `Ψ`,
  the derivative `L¹` bound and uniform state bound, and a counterexample to the printed `‖y‖₁`
  inequality.

## Source correspondence

* Section 2.7 (`\label{def:dist}`, `\label{ex:distlike}`, `\label{rem:triangular}`,
  `\eqref{tag:ineq}`, `\eqref{tag:inclusions}`, Examples 2.15–2.17 & 2.20, `\eqref{tag:D}`,
  `\eqref{tag:openD}`):
  `IsDistanceLikeOn`, `setDistLike`, `euclidDistLike`, `velDistLike`,
  `isDistanceLikeOn_euclidDistLike`, `isDistanceLikeOn_velDistLike`,
  `exists_velDistLike_eq_top`, `exists_isDistanceLikeOn_not_triangle`, `IsWellInsideDom`,
  `setDistLike_le_velDistLike`, `exists_wellInside_velDistLike_not_euclidDistLike`,
  `setDistLike_spike_euclid_eq_zero_and_vel_eq_one`, `HasConditionDOn`,
  `hasConditionDOn_of_pos_setDistLike`, `hasConditionDOn_euclidDistLike_of_isOpen_subspace`,
  `hasConditionDOn_velDistLike_fin1_of_zero`.
* Section 2.8 (`\eqref{tag:lingrowth}`, `\label{lemma:linbelow}`):
  `HasLinearGrowthBelow`, `integral_norm_deriv_le_of_hasLinearGrowthBelow`,
  `norm_le_add_of_hasLinearGrowthBelow`, `exists_counterexample_printed_lemma_linbelow`.
* Section 3.1 (Definition 3.1 `\eqref{tag:limitinfinito}`–`\eqref{tag:infinito}`,
  Remark 3.3 `\label{rem:positivity}`, Remark 3.4 `\label{rem:dist2}`,
  Remark 3.5 `Lavrentiev_1DIM_CONVEX2.tex:730`):
  `TendstoTopAtDomBoundary`, `lintegral_lagrangian_le_div_of_psi_ge`,
  `IsWellInsideDom.mono`, `HasConditionDOn.mono`, `TendstoTopAtDomBoundary.mono`,
  `Papers.«arxiv-2201.07222».exists_open_along_graph_not_hasConditionDOn`.

## Formalization notes

In Section 2.8, `\label{lemma:linbelow}` prints `‖y‖₁ ≤ (F(y) + m_{y,Ψ} d (T - t)) / (m_{y,Ψ} α)`
with `‖y‖₁` instead of the derivative `L¹` norm `‖y'‖₁ = ∫_t^T |y'(s)| ds` derived in its proof
and used downstream with `|y(s)| ≤ |y(t)| + ‖y'‖₁`. On `[0, 1]` with `Λ(s, z, v) = |v|` (`α = 1`,
`d = 0`), `Ψ = 1` (`m_{y,Ψ} = 1`), and the constant trajectory `y ≡ 1`, we have `F(y) = 0` while
`‖y‖₁ = 1 > 0` (`exists_counterexample_printed_lemma_linbelow`). Both the sharp derivative bound
(`integral_norm_deriv_le_of_hasLinearGrowthBelow`) and the uniform state bound
(`norm_le_add_of_hasLinearGrowthBelow`) are formalized here.

In Section 3.1, Remark 3.5 (`Lavrentiev_1DIM_CONVEX2.tex:730`) states that for `d = euclidDistLike`,
Condition `(D)` and `(B'_{y,Λ})` hold whenever `Dom(Λ)` is open in `I × y(I) × ℝⁿ` and `Λ` is
bounded on relatively compact subsets of `Dom(Λ)` in `I × y(I) × ℝⁿ`: while `(B'_{y,Λ})` holds
under compact-subset boundedness (`bddOn_wellInside_euclidDistLike_of_bddOn_compact` in
`LavrentievGap.lean`), Condition `(D)` fails if `Dom(Λ)` is open only in `I × y(I) × ℝⁿ` rather
than in `I × ℝⁿ × ℝⁿ` (`exists_open_along_graph_not_hasConditionDOn`), confirming that
`hasConditionDOn_euclidDistLike_of_isOpen_subspace` requires ambient-strip openness.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_07222

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Distance-Like Functions, Well-Inside Subsets, Condition (D), and Boundary Divergence -/

section DistanceLike

/-- A distance-like function `d` on `[t, T] × ℝⁿ × ℝⁿ` is symmetric on pairs with time component
in `Icc t T` and agrees with the Euclidean velocity norm `‖v₂ - v₁‖` on triples sharing
`(s, z)`. -/
def IsDistanceLikeOn (t T : ℝ) {n : ℕ}
    (d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞) : Prop :=
  (∀ ω₁ ω₂, ω₁.1 ∈ Icc t T → ω₂.1 ∈ Icc t T → d ω₁ ω₂ = d ω₂ ω₁) ∧
    ∀ s ∈ Icc t T, ∀ z v₁ v₂ : EuclideanSpace ℝ (Fin n),
      d (s, z, v₁) (s, z, v₂) = ENNReal.ofReal ‖v₂ - v₁‖

theorem isDistanceLikeOn_def (t T : ℝ) {n : ℕ}
    (d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞) :
    IsDistanceLikeOn t T d =
      ((∀ ω₁ ω₂, ω₁.1 ∈ Icc t T → ω₂.1 ∈ Icc t T → d ω₁ ω₂ = d ω₂ ω₁) ∧
        ∀ s ∈ Icc t T, ∀ z v₁ v₂ : EuclideanSpace ℝ (Fin n),
          d (s, z, v₁) (s, z, v₂) = ENNReal.ofReal ‖v₂ - v₁‖) := by
  rfl

@[simp, grind =]
theorem isDistanceLikeOn_iff {t T : ℝ} {n : ℕ}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞} :
    IsDistanceLikeOn t T d ↔
      (∀ ω₁ ω₂, ω₁.1 ∈ Icc t T → ω₂.1 ∈ Icc t T → d ω₁ ω₂ = d ω₂ ω₁) ∧
        ∀ s ∈ Icc t T, ∀ z v₁ v₂ : EuclideanSpace ℝ (Fin n),
          d (s, z, v₁) (s, z, v₂) = ENNReal.ofReal ‖v₂ - v₁‖ := by
  rfl

/-- Distance-like separation `inf {d ω ω' : ω' ∈ A}` from a point `ω` to a set `A`. -/
noncomputable def setDistLike {α : Type*} (d : α → α → ℝ≥0∞) (ω : α) (A : Set α) : ℝ≥0∞ :=
  sInf (d ω '' A)

theorem setDistLike_def {α : Type*} (d : α → α → ℝ≥0∞) :
    setDistLike d = fun ω A ↦ sInf (d ω '' A) := by
  rfl

@[simp, grind =]
theorem setDistLike_apply {α : Type*} (d : α → α → ℝ≥0∞) (ω : α) (A : Set α) :
    setDistLike d ω A = sInf (d ω '' A) := by
  rfl

/-- The Euclidean distance-like function `dist_e` on `ℝ × ℝⁿ × ℝⁿ`. -/
noncomputable def euclidDistLike {n : ℕ}
    (ω₁ ω₂ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal
    (Real.sqrt ((ω₂.1 - ω₁.1) ^ 2 + ‖ω₂.2.1 - ω₁.2.1‖ ^ 2 + ‖ω₂.2.2 - ω₁.2.2‖ ^ 2))

theorem euclidDistLike_def {n : ℕ} :
    euclidDistLike (n := n) = fun ω₁ ω₂ ↦
      ENNReal.ofReal
        (Real.sqrt ((ω₂.1 - ω₁.1) ^ 2 + ‖ω₂.2.1 - ω₁.2.1‖ ^ 2 + ‖ω₂.2.2 - ω₁.2.2‖ ^ 2)) := by
  rfl

@[simp, grind =]
theorem euclidDistLike_apply {n : ℕ}
    (ω₁ ω₂ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    euclidDistLike ω₁ ω₂ =
      ENNReal.ofReal
        (Real.sqrt ((ω₂.1 - ω₁.1) ^ 2 + ‖ω₂.2.1 - ω₁.2.1‖ ^ 2 + ‖ω₂.2.2 - ω₁.2.2‖ ^ 2)) := by
  rfl

/-- The velocity distance-like function `dist_u` on `ℝ × ℝⁿ × ℝⁿ`, equal to `‖v₂ - v₁‖` when
`(s₁, z₁) = (s₂, z₂)` and `⊤` otherwise. -/
noncomputable def velDistLike {n : ℕ}
    (ω₁ ω₂ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  if ω₁.1 = ω₂.1 ∧ ω₁.2.1 = ω₂.2.1 then ENNReal.ofReal ‖ω₂.2.2 - ω₁.2.2‖ else ⊤

theorem velDistLike_def {n : ℕ} :
    velDistLike (n := n) = fun ω₁ ω₂ ↦
      if ω₁.1 = ω₂.1 ∧ ω₁.2.1 = ω₂.2.1 then ENNReal.ofReal ‖ω₂.2.2 - ω₁.2.2‖ else ⊤ := by
  rfl

@[simp, grind =]
theorem velDistLike_apply {n : ℕ}
    (ω₁ ω₂ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    velDistLike ω₁ ω₂ =
      if ω₁.1 = ω₂.1 ∧ ω₁.2.1 = ω₂.2.1 then ENNReal.ofReal ‖ω₂.2.2 - ω₁.2.2‖ else ⊤ := by
  rfl

/-- `euclidDistLike` is a distance-like function on `[t, T] × ℝⁿ × ℝⁿ`. -/
theorem isDistanceLikeOn_euclidDistLike {t T : ℝ} {n : ℕ} :
    IsDistanceLikeOn t T (euclidDistLike (n := n)) := by
  rw [isDistanceLikeOn_iff]
  refine ⟨fun ω₁ ω₂ _ _ ↦ ?_, fun s _ z v₁ v₂ ↦ ?_⟩
  · simp only [euclidDistLike_apply]
    rw [show (ω₁.1 - ω₂.1) ^ 2 = (ω₂.1 - ω₁.1) ^ 2 by ring,
      norm_sub_rev ω₁.2.1 ω₂.2.1, norm_sub_rev ω₁.2.2 ω₂.2.2]
  · simp [Real.sqrt_sq (norm_nonneg _)]

/-- `velDistLike` is a distance-like function on `[t, T] × ℝⁿ × ℝⁿ`. -/
theorem isDistanceLikeOn_velDistLike {t T : ℝ} {n : ℕ} :
    IsDistanceLikeOn t T (velDistLike (n := n)) := by
  rw [isDistanceLikeOn_iff]
  refine ⟨fun ω₁ ω₂ _ _ ↦ ?_, fun s _ z v₁ v₂ ↦ ?_⟩
  · simp only [velDistLike_apply]
    by_cases h : ω₁.1 = ω₂.1 ∧ ω₁.2.1 = ω₂.2.1
    · rcases h with ⟨h1, h2⟩
      simp [h1, h2, norm_sub_rev]
    · have h' : ¬ (ω₂.1 = ω₁.1 ∧ ω₂.2.1 = ω₁.2.1) := by tauto
      simp [h, h']
  · simp

/-- For `t < T`, `velDistLike` takes the infinite value `⊤` on distinct time coordinates in
`[t, T] × ℝⁿ × ℝⁿ`, so it is not a finite-valued metric on `[t, T] × ℝⁿ × ℝⁿ`. -/
theorem exists_velDistLike_eq_top {t T : ℝ} {n : ℕ} (htT : t < T) :
    ∃ ω₁ ω₂ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ω₁.1 ∈ Icc t T ∧ ω₂.1 ∈ Icc t T ∧ velDistLike ω₁ ω₂ = ⊤ :=
  ⟨(t, 0, 0), (T, 0, 0), left_mem_Icc.mpr htT.le, right_mem_Icc.mpr htT.le,
    by simp [htT.ne]⟩

/-- A finite-valued point-separating distance-like function on `[t, T] × ℝⁿ × ℝⁿ` (`t < T`) need
not satisfy the triangle inequality. -/
theorem exists_isDistanceLikeOn_not_triangle {t T : ℝ} {n : ℕ} (htT : t < T) :
    ∃ d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
        (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞,
      IsDistanceLikeOn t T d ∧
      (∀ ω₁ ω₂, d ω₁ ω₂ < ⊤) ∧
      ∃ ω₁ ω₂ ω₃ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ω₁.1 ∈ Icc t T ∧ ω₂.1 ∈ Icc t T ∧ ω₃.1 ∈ Icc t T ∧
        d ω₁ ω₂ + d ω₂ ω₃ < d ω₁ ω₃ := by
  let d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞ :=
    fun ω₁ ω₂ ↦ ENNReal.ofReal ((ω₂.1 - ω₁.1) ^ 2 + ‖ω₂.2.1 - ω₁.2.1‖ ^ 2 + ‖ω₂.2.2 - ω₁.2.2‖)
  refine ⟨d, isDistanceLikeOn_iff.mpr ⟨fun ω₁ ω₂ _ _ ↦ ?_, fun s _ z v₁ v₂ ↦ ?_⟩,
    fun _ _ ↦ ENNReal.ofReal_lt_top,
    (t, 0, 0), ((t + T) / 2, 0, 0), (T, 0, 0),
    left_mem_Icc.mpr htT.le, ⟨by linarith, by linarith⟩, right_mem_Icc.mpr htT.le, ?_⟩
  · dsimp [d]
    rw [show (ω₁.1 - ω₂.1) ^ 2 = (ω₂.1 - ω₁.1) ^ 2 by ring,
      norm_sub_rev ω₁.2.1 ω₂.2.1, norm_sub_rev ω₁.2.2 ω₂.2.2]
  · simp [d]
  · dsimp [d]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos (sub_pos.mpr htT))]
    have hpos : 0 < (T - t) ^ 2 := sq_pos_of_pos (sub_pos.mpr htT)
    nlinarith

/-- A subset `A ⊆ effectiveDom t T Λ` is well-inside `effectiveDom t T Λ` with respect to a
distance-like function `d` if `d(ω, ambientDomCompl t T Λ) ≥ ρ` uniformly on `A` for some
`ρ > 0`. -/
def IsWellInsideDom (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞)
    (A : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : Prop :=
  A ⊆ effectiveDom t T Λ ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ω ∈ A, ENNReal.ofReal ρ ≤ setDistLike d ω (ambientDomCompl t T Λ)

theorem isWellInsideDom_def (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞)
    (A : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    IsWellInsideDom t T Λ d A =
      (A ⊆ effectiveDom t T Λ ∧
        ∃ ρ : ℝ, 0 < ρ ∧ ∀ ω ∈ A, ENNReal.ofReal ρ ≤ setDistLike d ω (ambientDomCompl t T Λ)) := by
  rfl

@[simp, grind =]
theorem isWellInsideDom_iff {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {A : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} :
    IsWellInsideDom t T Λ d A ↔
      A ⊆ effectiveDom t T Λ ∧
        ∃ ρ : ℝ, 0 < ρ ∧ ∀ ω ∈ A, ENNReal.ofReal ρ ≤ setDistLike d ω (ambientDomCompl t T Λ) := by
  rfl

/-- Compatibility Condition (D) between a distance-like function `d` and `effectiveDom t T Λ`:
every `(s, z, v) ∈ effectiveDom t T Λ` admits `‖v'‖ ≤ ‖v‖` with `(s, z, v') ∈ effectiveDom t T Λ`
and strictly positive `d`-distance to `ambientDomCompl t T Λ`. -/
def HasConditionDOn (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞) : Prop :=
  ∀ s z v, (s, z, v) ∈ effectiveDom t T Λ →
    ∃ v' : EuclideanSpace ℝ (Fin n),
      ‖v'‖ ≤ ‖v‖ ∧ (s, z, v') ∈ effectiveDom t T Λ ∧
        0 < setDistLike d (s, z, v') (ambientDomCompl t T Λ)

theorem hasConditionDOn_def (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞) :
    HasConditionDOn t T Λ d =
      (∀ s z v, (s, z, v) ∈ effectiveDom t T Λ →
        ∃ v' : EuclideanSpace ℝ (Fin n),
          ‖v'‖ ≤ ‖v‖ ∧ (s, z, v') ∈ effectiveDom t T Λ ∧
            0 < setDistLike d (s, z, v') (ambientDomCompl t T Λ)) := by
  rfl

@[simp, grind =]
theorem hasConditionDOn_iff {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞} :
    HasConditionDOn t T Λ d ↔
      ∀ s z v, (s, z, v) ∈ effectiveDom t T Λ →
        ∃ v' : EuclideanSpace ℝ (Fin n),
          ‖v'‖ ≤ ‖v‖ ∧ (s, z, v') ∈ effectiveDom t T Λ ∧
            0 < setDistLike d (s, z, v') (ambientDomCompl t T Λ) := by
  rfl

/-- Uniform divergence `lim_{d((s, z, v), Dom(Λ)ᶜ) → 0⁺} Λ(s, z, v) = +∞` uniformly with respect
to `(s, z) ∈ G`. -/
def TendstoTopAtDomBoundary (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞)
    (G : Set (ℝ × EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ s z v, (s, z, v) ∈ effectiveDom t T Λ →
      setDistLike d (s, z, v) (ambientDomCompl t T Λ) ≤ ENNReal.ofReal ρ →
      (s, z) ∈ G → ENNReal.ofReal r ≤ Λ (s, z, v)

theorem tendstoTopAtDomBoundary_def (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞)
    (G : Set (ℝ × EuclideanSpace ℝ (Fin n))) :
    TendstoTopAtDomBoundary t T Λ d G =
      (∀ r : ℝ, 0 < r → ∃ ρ : ℝ, 0 < ρ ∧
        ∀ s z v, (s, z, v) ∈ effectiveDom t T Λ →
          setDistLike d (s, z, v) (ambientDomCompl t T Λ) ≤ ENNReal.ofReal ρ →
          (s, z) ∈ G → ENNReal.ofReal r ≤ Λ (s, z, v)) := by
  rfl

@[simp, grind =]
theorem tendstoTopAtDomBoundary_iff {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {G : Set (ℝ × EuclideanSpace ℝ (Fin n))} :
    TendstoTopAtDomBoundary t T Λ d G ↔
      ∀ r : ℝ, 0 < r → ∃ ρ : ℝ, 0 < ρ ∧
        ∀ s z v, (s, z, v) ∈ effectiveDom t T Λ →
          setDistLike d (s, z, v) (ambientDomCompl t T Λ) ≤ ENNReal.ofReal ρ →
          (s, z) ∈ G → ENNReal.ofReal r ≤ Λ (s, z, v) := by
  rfl

/-- For every distance-like function `d` on `[t, T]` and every `ω ∈ effectiveDom t T Λ`, the
`d`-distance to `ambientDomCompl t T Λ` is bounded above by the `velDistLike`-distance. -/
theorem setDistLike_le_velDistLike {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hd : IsDistanceLikeOn t T d) (hω : ω ∈ effectiveDom t T Λ) :
    setDistLike d ω (ambientDomCompl t T Λ) ≤
      setDistLike velDistLike ω (ambientDomCompl t T Λ) := by
  simp only [setDistLike_apply]
  refine le_sInf fun x hx ↦ ?_
  rcases hx with ⟨ω', hω', rfl⟩
  refine (sInf_le (mem_image_of_mem (d ω) hω')).trans ?_
  by_cases hsame : ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1
  · rcases ω with ⟨s, z, v⟩
    rcases ω' with ⟨s', z', v'⟩
    rcases hsame with ⟨rfl, rfl⟩
    simp [(isDistanceLikeOn_iff.mp hd).2 s (mem_effectiveDom_iff.mp hω).1 z v v']
  · simp [velDistLike_apply, hsame]

/-- In particular, `euclidDistLike` to `ambientDomCompl t T Λ` never exceeds `velDistLike` on
`effectiveDom t T Λ`. -/
theorem setDistLike_euclidDistLike_le_velDistLike {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hω : ω ∈ effectiveDom t T Λ) :
    setDistLike euclidDistLike ω (ambientDomCompl t T Λ) ≤
      setDistLike velDistLike ω (ambientDomCompl t T Λ) :=
  setDistLike_le_velDistLike isDistanceLikeOn_euclidDistLike hω

/-- Monotonicity of `IsWellInsideDom` with respect to pointwise comparison of distance-like
separations from `ambientDomCompl t T Λ` on `effectiveDom t T Λ`. -/
theorem IsWellInsideDom.mono {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d₁ d₂ : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {A : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hA : IsWellInsideDom t T Λ d₂ A)
    (hle : ∀ ω ∈ effectiveDom t T Λ,
      setDistLike d₂ ω (ambientDomCompl t T Λ) ≤ setDistLike d₁ ω (ambientDomCompl t T Λ)) :
    IsWellInsideDom t T Λ d₁ A := by
  rcases isWellInsideDom_iff.mp hA with ⟨hsub, ρ, hρ, hdist⟩
  exact isWellInsideDom_iff.mpr ⟨hsub, ρ, hρ, fun ω hω ↦ (hdist ω hω).trans (hle ω (hsub hω))⟩

/-- Every set well-inside `effectiveDom t T Λ` for a distance-like function `d` is also
well-inside for `velDistLike`. -/
theorem IsWellInsideDom.to_velDistLike {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {A : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hd : IsDistanceLikeOn t T d) (hA : IsWellInsideDom t T Λ d A) :
    IsWellInsideDom t T Λ velDistLike A :=
  hA.mono fun _ hω ↦ setDistLike_le_velDistLike hd hω

/-- Monotonicity of `HasConditionDOn` with respect to pointwise comparison of distance-like
separations from `ambientDomCompl t T Λ` on `effectiveDom t T Λ`. -/
theorem HasConditionDOn.mono {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d₁ d₂ : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    (hD : HasConditionDOn t T Λ d₂)
    (hle : ∀ ω ∈ effectiveDom t T Λ,
      setDistLike d₂ ω (ambientDomCompl t T Λ) ≤ setDistLike d₁ ω (ambientDomCompl t T Λ)) :
    HasConditionDOn t T Λ d₁ := by
  rw [hasConditionDOn_iff] at hD ⊢
  intro s z v hω
  obtain ⟨v', hv', hω', hpos⟩ := hD s z v hω
  exact ⟨v', hv', hω', hpos.trans_le (hle (s, z, v') hω')⟩

/-- If `HasConditionDOn` holds for a distance-like function `d`, it also holds for
`velDistLike`. -/
theorem HasConditionDOn.to_velDistLike {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    (hd : IsDistanceLikeOn t T d) (hD : HasConditionDOn t T Λ d) :
    HasConditionDOn t T Λ velDistLike :=
  hD.mono fun _ hω ↦ setDistLike_le_velDistLike hd hω

/-- Monotonicity of `TendstoTopAtDomBoundary` with respect to pointwise comparison of
distance-like separations from `ambientDomCompl t T Λ` on `effectiveDom t T Λ`. -/
theorem TendstoTopAtDomBoundary.mono {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d₁ d₂ : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {G : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (hlim : TendstoTopAtDomBoundary t T Λ d₂ G)
    (hle : ∀ ω ∈ effectiveDom t T Λ,
      setDistLike d₂ ω (ambientDomCompl t T Λ) ≤ setDistLike d₁ ω (ambientDomCompl t T Λ)) :
    TendstoTopAtDomBoundary t T Λ d₁ G := by
  rw [tendstoTopAtDomBoundary_iff] at hlim ⊢
  intro r hr
  obtain ⟨ρ, hρ, hbound⟩ := hlim r hr
  exact ⟨ρ, hρ, fun s z v hω hd₁ hG ↦ hbound s z v hω ((hle (s, z, v) hω).trans hd₁) hG⟩

/-- If `TendstoTopAtDomBoundary` holds for a distance-like function `d`, it also holds for
`velDistLike`. -/
theorem TendstoTopAtDomBoundary.to_velDistLike {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {G : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (hd : IsDistanceLikeOn t T d) (hlim : TendstoTopAtDomBoundary t T Λ d G) :
    TendstoTopAtDomBoundary t T Λ velDistLike G :=
  hlim.mono fun _ hω ↦ setDistLike_le_velDistLike hd hω

/-- Strictness of the well-inside inclusion between `euclidDistLike` and `velDistLike`: for
`t ≤ T` and `n = 1` with autonomous state-constrained domain `{|y| ≤ 1}`, the set
`[t, T] × {|y| ≤ 1} × {|u| ≤ 1}` is well-inside `effectiveDom` for `velDistLike` but not for
`euclidDistLike`. -/
theorem exists_wellInside_velDistLike_not_euclidDistLike {t T : ℝ} (htT : t ≤ T) :
    let Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ :=
      fun ω ↦ if ‖ω.2.1‖ ≤ 1 then 0 else ⊤
    let A : Set (ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      {ω | ω.1 ∈ Icc t T ∧ ‖ω.2.1‖ ≤ 1 ∧ ‖ω.2.2‖ ≤ 1}
    IsWellInsideDom t T Λ velDistLike A ∧ ¬ IsWellInsideDom t T Λ euclidDistLike A := by
  intro Λ A
  refine ⟨?_, ?_⟩
  · rw [isWellInsideDom_iff]
    refine ⟨fun ω hω ↦ mem_effectiveDom_iff.mpr ⟨hω.1, by simp [Λ, hω.2.1]⟩,
      1, zero_lt_one, fun ω hω ↦ ?_⟩
    simp only [setDistLike_apply]
    refine le_sInf fun x hx ↦ ?_
    rcases hx with ⟨ω', hω', rfl⟩
    have hgt : ¬ ‖ω'.2.1‖ ≤ 1 := by
      intro hle
      have htop := (mem_ambientDomCompl_iff.mp hω').2
      simp [Λ, hle] at htop
    have hne : ω.2.1 ≠ ω'.2.1 := fun heq ↦ hgt (heq ▸ hω.2.1)
    simp [velDistLike_apply, hne]
  · rw [isWellInsideDom_iff]
    rintro ⟨-, ρ, hρ, hdist⟩
    let z₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let ω₀ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := (t, z₀, 0)
    have hz₀_norm : ‖z₀‖ = 1 := by simp [z₀]
    have hω₀ : ω₀ ∈ A := ⟨left_mem_Icc.mpr htT, hz₀_norm.le, by simp [ω₀]⟩
    let z₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 + ρ / 2)
    let ω₁ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := (t, z₁, 0)
    have hz₁_norm : ‖z₁‖ = 1 + ρ / 2 := by
      simp [z₁, abs_of_pos (by linarith : 0 < 1 + ρ / 2)]
    have hω₁_compl : ω₁ ∈ ambientDomCompl t T Λ := by
      rw [mem_ambientDomCompl_iff]
      refine ⟨left_mem_Icc.mpr htT, ?_⟩
      have hnot : ¬ ‖z₁‖ ≤ 1 := by linarith
      simp [Λ, ω₁, hnot]
    have hle₁ : ENNReal.ofReal ρ ≤ euclidDistLike ω₀ ω₁ :=
      (hdist ω₀ hω₀).trans (sInf_le (mem_image_of_mem (euclidDistLike ω₀) hω₁_compl))
    have hdiff_norm : ‖z₁ - z₀‖ = ρ / 2 := by
      have heq : z₁ - z₀ = EuclideanSpace.single 0 (ρ / 2) := by
        ext i; fin_cases i; simp [z₀, z₁]
      rw [heq]
      simp [hρ.le]
    have heuclid : euclidDistLike ω₀ ω₁ = ENNReal.ofReal (ρ / 2) := by
      simp [ω₀, ω₁, hdiff_norm, Real.sqrt_sq (half_pos hρ).le]
    rw [heuclid, ENNReal.ofReal_le_ofReal_iff (half_pos hρ).le] at hle₁
    linarith

/-- Spike-domain separation gap: for `A = [t, T] × (B₁((z, v)) ∪ ({0} × [0, 2]))` in
`ℝ × ℝ¹ × ℝ¹`, at `(s, 0, 1)` (`s ∈ [t, T]`) the Euclidean distance to the ambient complement is
`0`, whereas the velocity distance `velDistLike` to the ambient complement equals `1`. -/
theorem setDistLike_spike_euclid_eq_zero_and_vel_eq_one {t T s : ℝ} (hs : s ∈ Icc t T) :
    let Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ :=
      fun ω ↦
        if ‖ω.2.1‖ ^ 2 + ‖ω.2.2‖ ^ 2 ≤ 1 ∨ (ω.2.1 = 0 ∧ 0 ≤ ω.2.2 0 ∧ ω.2.2 0 ≤ 2) then 0 else ⊤
    let v₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    setDistLike euclidDistLike (s, 0, v₁) (ambientDomCompl t T Λ) = 0 ∧
      setDistLike velDistLike (s, 0, v₁) (ambientDomCompl t T Λ) = 1 := by
  intro Λ v₁
  have hv₁_val : v₁ 0 = 1 := by simp [v₁]
  have hv₁_norm : ‖v₁‖ = 1 := by simp [v₁]
  refine ⟨?_, ?_⟩
  · refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
    let zε : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (ε : ℝ)
    have hzε_ne : zε ≠ 0 := by
      intro h0
      have hval : zε 0 = 0 := by rw [h0]; simp
      have hpos : (0 : ℝ) < ε := hε
      simp [zε, hpos.ne'] at hval
    have hzε_norm : ‖zε‖ = (ε : ℝ) := by simp [zε]
    have hcompl : (s, zε, v₁) ∈ ambientDomCompl t T Λ := by
      rw [mem_ambientDomCompl_iff]
      refine ⟨hs, ?_⟩
      have hnot : ¬ (‖zε‖ ^ 2 + ‖v₁‖ ^ 2 ≤ 1 ∨ (zε = 0 ∧ 0 ≤ v₁ 0 ∧ v₁ 0 ≤ 2)) := by
        rw [hzε_norm, hv₁_norm]
        push Not
        refine ⟨?_, fun h ↦ (hzε_ne h).elim⟩
        have hpos : (0 : ℝ) < (ε : ℝ) ^ 2 := sq_pos_of_pos hε
        linarith
      dsimp [Λ]
      exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
    have hle := sInf_le (mem_image_of_mem (euclidDistLike (s, 0, v₁)) hcompl)
    rw [setDistLike_apply]
    refine hle.trans ?_
    have heuclid : euclidDistLike (s, 0, v₁) (s, zε, v₁) = (ε : ℝ≥0∞) := by
      simp [hzε_norm, Real.sqrt_sq (NNReal.coe_nonneg ε)]
    rw [heuclid]
    simp
  · rw [setDistLike_apply]
    refine le_antisymm ?_ ?_
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      let wε : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (2 + (ε : ℝ))
      have hwε_val : wε 0 = 2 + (ε : ℝ) := by simp [wε]
      have hwε_norm : ‖wε‖ = 2 + (ε : ℝ) := by
        simp [wε, abs_of_pos (by positivity : (0 : ℝ) < 2 + ε)]
      have hcompl : (s, (0 : EuclideanSpace ℝ (Fin 1)), wε) ∈ ambientDomCompl t T Λ := by
        rw [mem_ambientDomCompl_iff]
        refine ⟨hs, ?_⟩
        have hnot :
            ¬ (‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 + ‖wε‖ ^ 2 ≤ 1 ∨
              ((0 : EuclideanSpace ℝ (Fin 1)) = 0 ∧ 0 ≤ wε 0 ∧ wε 0 ≤ 2)) := by
          rw [hwε_norm, hwε_val]
          push Not
          refine ⟨?_, fun _ _ ↦ ?_⟩
          · have hpos : (0 : ℝ) ≤ ε := NNReal.coe_nonneg ε
            nlinarith
          · have hpos : (0 : ℝ) < ε := hε
            linarith
        dsimp [Λ]
        exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
      have hle := sInf_le (mem_image_of_mem (velDistLike (s, 0, v₁)) hcompl)
      refine hle.trans ?_
      have hdiff : ‖wε - v₁‖ = 1 + (ε : ℝ) := by
        have heq : wε - v₁ = EuclideanSpace.single 0 (1 + (ε : ℝ)) := by
          ext i; fin_cases i; simp [wε, v₁]; ring
        rw [heq]
        simp [abs_of_pos (by positivity : (0 : ℝ) < 1 + ε)]
      rw [velDistLike_apply]
      simp only [and_self, ↓reduceIte, hdiff,
        ENNReal.ofReal_add zero_le_one (NNReal.coe_nonneg ε), ENNReal.ofReal_one,
        ENNReal.ofReal_coe_nnreal]
      exact le_rfl
    · refine le_sInf fun x hx ↦ ?_
      rcases hx with ⟨⟨s', z', w⟩, hω', rfl⟩
      by_cases hsame : s = s' ∧ (0 : EuclideanSpace ℝ (Fin 1)) = z'
      · rcases hsame with ⟨rfl, h0z⟩
        have hz' : z' = 0 := h0z.symm
        subst hz'
        rw [velDistLike_apply]
        simp only [and_self, ↓reduceIte]
        have htop := (mem_ambientDomCompl_iff.mp hω').2
        have hnot : ¬ (‖w‖ ^ 2 ≤ 1 ∨ (0 ≤ w 0 ∧ w 0 ≤ 2)) := by
          intro hmem
          have hcond :
              ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 + ‖w‖ ^ 2 ≤ 1 ∨
                ((0 : EuclideanSpace ℝ (Fin 1)) = 0 ∧ 0 ≤ w 0 ∧ w 0 ≤ 2) := by
            simpa using hmem
          dsimp [Λ] at htop
          rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim] at htop
          exact ENNReal.zero_ne_top htop
        push Not at hnot
        have hw_norm_eq : ‖w‖ = |w 0| := by
          have hw_eq : w = EuclideanSpace.single 0 (w 0) := by ext i; fin_cases i; simp
          conv_lhs => rw [hw_eq]
          simp
        have hdiff_norm : ‖w - v₁‖ = |w 0 - 1| := by
          have heq : w - v₁ = EuclideanSpace.single 0 (w 0 - 1) := by
            ext i; fin_cases i; simp [v₁]
          rw [heq]; simp
        rw [hdiff_norm, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases lt_or_ge (w 0) 0 with hneg | hnonneg
        · have h1 : 1 < |w 0| := by
            by_contra! hle
            have hsq : ‖w‖ ^ 2 ≤ 1 := by rw [hw_norm_eq]; nlinarith [abs_nonneg (w 0)]
            exact (hnot.1.not_ge hsq).elim
          rw [abs_of_neg hneg] at h1
          rw [abs_of_neg (by linarith)]
          linarith
        · have hgt2 : 2 < w 0 := hnot.2 hnonneg
          rw [abs_of_pos (by linarith)]
          linarith
      · simp [velDistLike_apply, hsame]

/-- Condition (D) holds whenever every point of `effectiveDom t T Λ` has strictly positive
`d`-distance to `ambientDomCompl t T Λ`. -/
theorem hasConditionDOn_of_pos_setDistLike {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    (hpos : ∀ ω ∈ effectiveDom t T Λ, 0 < setDistLike d ω (ambientDomCompl t T Λ)) :
    HasConditionDOn t T Λ d :=
  hasConditionDOn_iff.mpr fun s z v hω ↦ ⟨v, le_rfl, hω, hpos (s, z, v) hω⟩

/-- If `effectiveDom t T Λ` is open in the ambient strip `{ω | ω.1 ∈ Icc t T}`, then every point
of `effectiveDom t T Λ` has strictly positive `euclidDistLike`-distance to
`ambientDomCompl t T Λ`, and hence `HasConditionDOn t T Λ euclidDistLike` holds. -/
theorem hasConditionDOn_euclidDistLike_of_isOpen_subspace {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hopen : IsOpen ((Subtype.val :
      {ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | ω.1 ∈ Icc t T} → _) ⁻¹'
      effectiveDom t T Λ)) :
    HasConditionDOn t T Λ euclidDistLike := by
  refine hasConditionDOn_of_pos_setDistLike fun ω hω ↦ ?_
  rw [isOpen_induced_iff] at hopen
  obtain ⟨U, hU_open, hU_eq⟩ := hopen
  have hωU : ω ∈ U := by
    have hmem :
        (⟨ω, (mem_effectiveDom_iff.mp hω).1⟩ : {ω | ω.1 ∈ Icc t T}) ∈
          Subtype.val ⁻¹' effectiveDom t T Λ := hω
    rwa [← hU_eq] at hmem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open ω hωU
  refine (ENNReal.ofReal_pos.mpr hε).trans_le ?_
  simp only [setDistLike_apply]
  refine le_sInf fun x hx ↦ ?_
  rcases hx with ⟨ω', hω', rfl⟩
  have hω'_notU : ω' ∉ U := by
    intro hmemU
    have hmem_sub :
        (⟨ω', (mem_ambientDomCompl_iff.mp hω').1⟩ : {ω | ω.1 ∈ Icc t T}) ∈ Subtype.val ⁻¹' U :=
      hmemU
    rw [hU_eq] at hmem_sub
    exact (mem_effectiveDom_iff.mp hmem_sub).2.ne (mem_ambientDomCompl_iff.mp hω').2
  have hdist_ge : ε ≤ dist ω' ω := by
    by_contra! hlt
    exact hω'_notU (hball hlt)
  have hprod_le : dist ω' ω ≤
      Real.sqrt ((ω'.1 - ω.1) ^ 2 + ‖ω'.2.1 - ω.2.1‖ ^ 2 + ‖ω'.2.2 - ω.2.2‖ ^ 2) := by
    have hsq1 : 0 ≤ (ω'.1 - ω.1) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ ‖ω'.2.1 - ω.2.1‖ ^ 2 := sq_nonneg _
    have hsq3 : 0 ≤ ‖ω'.2.2 - ω.2.2‖ ^ 2 := sq_nonneg _
    rw [Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [Real.dist_eq]
      exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
    · rw [dist_eq_norm]
      exact Real.le_sqrt_of_sq_le (by linarith)
    · rw [dist_eq_norm]
      exact Real.le_sqrt_of_sq_le (by linarith)
  rw [euclidDistLike_apply]
  exact ENNReal.ofReal_le_ofReal (hdist_ge.trans hprod_le)

/-- One-dimensional `velDistLike` criterion for Condition (D): when `n = 1` and `Λ` has
star-shaped velocity domain on `[t, T]`, `HasConditionDOn t T Λ velDistLike` holds whenever every
zero-velocity point `(s, z, 0) ∈ effectiveDom t T Λ` has positive `velDistLike`-distance to
`ambientDomCompl t T Λ`. -/
theorem hasConditionDOn_velDistLike_fin1_of_zero {t T : ℝ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞}
    (hstar : HasStarShapedVelDom t T Λ)
    (hzero : ∀ s z, (s, z, 0) ∈ effectiveDom t T Λ →
      0 < setDistLike velDistLike (s, z, 0) (ambientDomCompl t T Λ)) :
    HasConditionDOn t T Λ velDistLike := by
  rw [hasConditionDOn_iff]
  intro s z v hdom
  rcases eq_or_ne v 0 with rfl | hv_ne
  · exact ⟨0, le_rfl, hdom, hzero s z hdom⟩
  · obtain ⟨hs, hv_fin⟩ := mem_effectiveDom_iff.mp hdom
    have hv0_ne : v 0 ≠ 0 := fun h0 ↦ hv_ne (by ext i; fin_cases i; exact h0)
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let v' : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • v
    have hv'_norm : ‖v'‖ ≤ ‖v‖ := by
      dsimp [v']
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    have hv'_fin : Λ (s, z, v') < ⊤ :=
      hasStarShapedVelDom_iff.mp hstar s hs z v (1 / 2) hv_fin (by norm_num) (by norm_num)
    refine ⟨v', hv'_norm, mem_effectiveDom_iff.mpr ⟨hs, hv'_fin⟩, ?_⟩
    rw [setDistLike_apply]
    refine (ENNReal.ofReal_pos.mpr (half_pos hv_norm_pos)).trans_le (le_sInf fun x hx ↦ ?_)
    rcases hx with ⟨⟨s', z', w⟩, hω', rfl⟩
    by_cases hsame : s = s' ∧ z = z'
    · rcases hsame with ⟨rfl, rfl⟩
      rw [velDistLike_apply]
      simp only [and_self, ↓reduceIte]
      refine ENNReal.ofReal_le_ofReal ?_
      by_contra! hlt
      have hr_mem : 0 < w 0 / v 0 ∧ w 0 / v 0 ≤ 1 := by
        have hv_norm_val : ‖v‖ = |v 0| := by
          have heq : v = EuclideanSpace.single 0 (v 0) := by ext i; fin_cases i; simp
          conv_lhs => rw [heq]; simp
        have hdiff_val : ‖w - v'‖ = |w 0 - v 0 / 2| := by
          have heq : w - v' = EuclideanSpace.single 0 (w 0 - v 0 / 2) := by
            ext i; fin_cases i; simp [v']; ring
          rw [heq]; simp
        rw [hv_norm_val, hdiff_val] at hlt
        rcases lt_or_gt_of_ne hv0_ne with hv_neg | hv_pos
        · rw [abs_of_neg hv_neg] at hlt
          have h1 : v 0 < w 0 ∧ w 0 < 0 := by
            rw [abs_lt] at hlt; constructor <;> linarith
          exact ⟨div_pos_of_neg_of_neg h1.2 hv_neg, (div_le_one_of_neg hv_neg).mpr h1.1.le⟩
        · rw [abs_of_pos hv_pos] at hlt
          have h1 : 0 < w 0 ∧ w 0 < v 0 := by
            rw [abs_lt] at hlt; constructor <;> linarith
          exact ⟨div_pos h1.1 hv_pos, (div_le_one hv_pos).mpr h1.2.le⟩
      have hw_eq : w = (w 0 / v 0) • v := by
        ext i; fin_cases i; simp [div_mul_cancel₀ _ hv0_ne]
      have hw_fin : Λ (s, z, w) < ⊤ := by
        rw [hw_eq]
        exact hasStarShapedVelDom_iff.mp hstar s hs z v (w 0 / v 0) hv_fin hr_mem.1 hr_mem.2
      exact hw_fin.ne (mem_ambientDomCompl_iff.mp hω').2
    · simp [velDistLike_apply, hsame]

/-- Openness of `effectiveDom 0 1 Λ` relative to `[0, 1] × y([0, 1]) × ℝ¹` together with
boundedness on subsets of `effectiveDom 0 1 Λ ∩ ([0, 1] × y([0, 1]) × ℝ¹)` does not imply
`HasConditionDOn 0 1 Λ euclidDistLike`, even under `IsFactoredLagrangianOn`, `HasConditionSOn`,
`HasStructurePropsOn`, and finite-energy admissibility of `y`: for `Λ(s, z, v) = if z = 0 then 0
else ⊤`, `Ψ ≡ 1`, and `y ≡ 0`, the relative domain along `y` is open (all of
`[0, 1] × {0} × ℝ¹`), `Λ` vanishes there, yet `(0, 0, 0)` has `euclidDistLike`-distance `0` to
`ambientDomCompl 0 1 Λ`. -/
theorem exists_open_along_graph_not_hasConditionDOn :
    ∃ (Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞)
      (Ψ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞)
      (y : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsFactoredLagrangianOn 0 1 Λ Ψ ∧
      HasConditionSOn 1 0 1 Λ ∧
      HasStructurePropsOn 0 1 Λ ∧
      y ∈ twoEndpointTraj 1 0 1 0 0 Set.univ ∧
      factoredEnergy 0 1 Λ Ψ y < ⊤ ∧
      IsOpen ((Subtype.val :
        (Icc (0 : ℝ) 1 ×ˢ ((y '' Icc 0 1) ×ˢ Set.univ) : Set _) → _) ⁻¹'
        effectiveDom 0 1 Λ) ∧
      (∀ B ⊆ effectiveDom 0 1 Λ ∩ (Icc (0 : ℝ) 1 ×ˢ ((y '' Icc 0 1) ×ˢ Set.univ)),
        ∃ M : ℝ, ∀ ω ∈ B, (Λ ω).toReal ≤ M) ∧
      ¬ HasConditionDOn 0 1 Λ euclidDistLike := by
  let Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ :=
    fun ω ↦ if ω.2.1 = 0 then 0 else ⊤
  let Ψ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun _ ↦ 1
  let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  refine ⟨Λ, Ψ, y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isFactoredLagrangianOn_iff]
    refine ⟨Measurable.ite
      ((measurableSet_singleton _).preimage (measurable_fst.comp measurable_snd))
      measurable_const measurable_const, measurable_const, fun _ _ _ _ _ _ ↦ Iff.rfl⟩
  · exact hasConditionSOn_of_autonomous (Λ₀ := fun p ↦ if p.1 = 0 then 0 else ⊤) fun _ _ _ ↦ rfl
  · rw [hasStructurePropsOn_iff, hasStarShapedVelDom_iff, isRadiallyConvexVelOn_iff]
    refine ⟨fun _ _ _ _ _ hfin _ _ ↦ hfin,
      Filter.Eventually.of_forall fun _ z _ _ _ _ _ a ha b _ hab ↦ ?_⟩
    by_cases hz : z = 0
    · simp [Λ, hz]
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        simp [Λ, hz, hb1]
      · simp [Λ, hz, ha_pos]
  · rw [mem_twoEndpointTraj_iff]
    refine ⟨IsLipschitzCurveOn.memW1pInterval
      (isLipschitzCurveOn_iff.mpr ⟨0, (LipschitzWith.const 0).lipschitzOnWith⟩) zero_le_one,
      rfl, rfl, Set.subset_univ _⟩
  · simp [factoredEnergy_apply, Λ, Ψ, y]
  · have hpre : ((Subtype.val :
        (Icc (0 : ℝ) 1 ×ˢ ((y '' Icc 0 1) ×ˢ Set.univ) : Set _) → _) ⁻¹'
        effectiveDom 0 1 Λ) = Set.univ := by
      ext ⟨⟨s, z, v⟩, hs, hz, -⟩
      obtain ⟨_, -, hzy⟩ := hz
      have hz0 : z = 0 := by simpa [y] using hzy.symm
      simp [Λ, hs, hz0]
    rw [hpre]
    exact isOpen_univ
  · intro B hB
    refine ⟨0, fun ω hω ↦ ?_⟩
    have hfin : Λ ω < ⊤ := (mem_effectiveDom_iff.mp (hB hω).1).2
    by_cases hz : ω.2.1 = 0
    · simp [Λ, hz]
    · simp [Λ, hz] at hfin
  · intro hD
    have h0_dom : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))) ∈
        effectiveDom 0 1 Λ :=
      mem_effectiveDom_iff.mpr ⟨left_mem_Icc.mpr zero_le_one, by simp [Λ]⟩
    obtain ⟨v', hv'_le, -, hpos⟩ := hasConditionDOn_iff.mp hD 0 0 0 h0_dom
    have hv'_eq : v' = 0 :=
      norm_eq_zero.mp (le_antisymm (by simpa using hv'_le) (norm_nonneg _))
    subst hv'_eq
    have hzero : setDistLike euclidDistLike
        ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1)))
        (ambientDomCompl 0 1 Λ) = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
      let zε : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (ε : ℝ)
      have hzε_ne : zε ≠ 0 := by
        intro h0
        have hval : zε 0 = 0 := by rw [h0]; simp
        have hposε : (0 : ℝ) < ε := hε
        simp [zε, hposε.ne'] at hval
      have hcompl : (0, zε, (0 : EuclideanSpace ℝ (Fin 1))) ∈ ambientDomCompl 0 1 Λ :=
        mem_ambientDomCompl_iff.mpr ⟨left_mem_Icc.mpr zero_le_one, by simp [Λ, hzε_ne]⟩
      have hle := sInf_le (mem_image_of_mem (euclidDistLike (0, 0, 0)) hcompl)
      rw [setDistLike_apply]
      refine hle.trans ?_
      have hzε_norm : ‖zε‖ = (ε : ℝ) := by simp [zε]
      have heuclid : euclidDistLike (0, 0, 0) (0, zε, 0) = (ε : ℝ≥0∞) := by
        simp [hzε_norm, Real.sqrt_sq (NNReal.coe_nonneg ε)]
      rw [heuclid]
      simp
    rw [hzero] at hpos
    exact lt_irrefl 0 hpos

end DistanceLike

/-! ### 2. Linear Growth From Below and Derivative `L¹` Estimates -/

section LinearGrowth

/-- Linear growth from below `(G_Λ)` on `[t, T]` with slope `α > 0` and offset `d ≥ 0`:
`Λ(s, z, v) ≥ α ‖v‖ - d` for a.e. `s ∈ [t, T]` and all `z, v ∈ ℝⁿ`. -/
def HasLinearGrowthBelow (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (α d : ℝ) : Prop :=
  0 < α ∧ 0 ≤ d ∧ ∀ᵐ s ∂volume.restrict (Icc t T),
    ∀ z v : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (α * ‖v‖ - d) ≤ Λ (s, z, v)

theorem hasLinearGrowthBelow_def (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (α d : ℝ) :
    HasLinearGrowthBelow t T Λ α d =
      (0 < α ∧ 0 ≤ d ∧ ∀ᵐ s ∂volume.restrict (Icc t T),
        ∀ z v : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (α * ‖v‖ - d) ≤ Λ (s, z, v)) := by
  rfl

@[simp, grind =]
theorem hasLinearGrowthBelow_iff {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {α d : ℝ} :
    HasLinearGrowthBelow t T Λ α d ↔
      0 < α ∧ 0 ≤ d ∧ ∀ᵐ s ∂volume.restrict (Icc t T),
        ∀ z v : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (α * ‖v‖ - d) ≤ Λ (s, z, v) := by
  rfl

/-- If `Ψ ≥ mΨ > 0` on `[t, T] × y([t, T])`, then the integral of `Λ(s, y(s), y'(s))` over
`[t, T]` is bounded above by `factoredEnergy t T Λ Ψ y / mΨ`. -/
theorem lintegral_lagrangian_le_div_of_psi_ge {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {mΨ : ℝ} (hmΨ : 0 < mΨ)
    (hΨ : ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ENNReal.ofReal mΨ ≤ Ψ (s, z)) :
    (∫⁻ s in Icc t T, Λ (s, y s, deriv y s)) ≤
      factoredEnergy t T Λ Ψ y / ENNReal.ofReal mΨ := by
  have hm0 : ENNReal.ofReal mΨ ≠ 0 := (ENNReal.ofReal_pos.mpr hmΨ).ne'
  rw [ENNReal.le_div_iff_mul_le (Or.inl hm0) (Or.inl ENNReal.ofReal_ne_top),
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, factoredEnergy_apply]
  refine setLIntegral_mono' measurableSet_Icc fun s hs ↦ ?_
  gcongr
  exact hΨ s hs (y s) ⟨s, hs, rfl⟩

/-- Under linear growth from below `HasLinearGrowthBelow t T Λ α d` and strict positivity
`Ψ ≥ mΨ > 0` along `[t, T] × y([t, T])`, any finite-energy `W^{1,p}` trajectory `y` (`t ≤ T`,
`1 ≤ p`) satisfies `∫_{[t, T]} ‖y'(s)‖ ds ≤ (F(y) + mΨ d (T - t)) / (mΨ α)`. -/
theorem integral_norm_deriv_le_of_hasLinearGrowthBelow {p t T α d mΨ : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (htT : t ≤ T) (hp : 1 ≤ p)
    (hL : IsFactoredLagrangianOn t T Λ Ψ)
    (hy : MemW1pInterval p t T y)
    (hF : factoredEnergy t T Λ Ψ y < ⊤)
    (hG : HasLinearGrowthBelow t T Λ α d)
    (hmΨ : 0 < mΨ)
    (hΨ : ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ENNReal.ofReal mΨ ≤ Ψ (s, z)) :
    (∫ s in Icc t T, ‖deriv y s‖) ≤
      ((factoredEnergy t T Λ Ψ y).toReal + mΨ * d * (T - t)) / (mΨ * α) := by
  rcases hasLinearGrowthBelow_iff.mp hG with ⟨hα, hd, hgrowth⟩
  set μ := volume.restrict (Icc t T)
  have hfin : IsFiniteMeasure μ :=
    ⟨(Measure.restrict_apply_univ _).trans_lt measure_Icc_lt_top⟩
  have hy_int : Integrable (deriv y) μ := hy.integrableOn_deriv hp htT
  have hy_meas : AEMeasurable (fun s ↦ (s, y s, deriv y s)) μ :=
    aemeasurable_id.prodMk
      (((hy.continuousOn htT).aestronglyMeasurable measurableSet_Icc).aemeasurable.prodMk
        hy_int.aestronglyMeasurable.aemeasurable)
  have hΛ_meas : AEMeasurable (fun s ↦ Λ (s, y s, deriv y s)) μ :=
    (isFactoredLagrangianOn_iff.mp hL).1.comp_aemeasurable hy_meas
  have hΛ_le := lintegral_lagrangian_le_div_of_psi_ge (Λ := Λ) hmΨ hΨ
  have hdiv_lt : factoredEnergy t T Λ Ψ y / ENNReal.ofReal mΨ < ⊤ :=
    ENNReal.div_lt_top hF.ne (ENNReal.ofReal_pos.mpr hmΨ).ne'
  have hΛ_lt_top : (∫⁻ s, Λ (s, y s, deriv y s) ∂μ) < ⊤ := hΛ_le.trans_lt hdiv_lt
  have hΛ_ae_fin : ∀ᵐ s ∂μ, Λ (s, y s, deriv y s) < ⊤ := ae_lt_top' hΛ_meas hΛ_lt_top.ne
  have hΛ_int : Integrable (fun s ↦ (Λ (s, y s, deriv y s)).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hΛ_meas hΛ_lt_top.ne
  have hlhs_int : Integrable (fun s ↦ α * ‖deriv y s‖ - d) μ :=
    (hy_int.norm.const_mul α).sub (integrable_const d)
  have h_ae_real : ∀ᵐ s ∂μ, α * ‖deriv y s‖ - d ≤ (Λ (s, y s, deriv y s)).toReal := by
    filter_upwards [hgrowth, hΛ_ae_fin] with s hs hfin_s
    exact (ENNReal.ofReal_le_iff_le_toReal hfin_s.ne).mp (hs (y s) (deriv y s))
  have hint_le : (∫ s, (α * ‖deriv y s‖ - d) ∂μ) ≤ ∫ s, (Λ (s, y s, deriv y s)).toReal ∂μ :=
    integral_mono_ae hlhs_int hΛ_int h_ae_real
  have hlhs_eq : (∫ s, (α * ‖deriv y s‖ - d) ∂μ) =
      α * (∫ s in Icc t T, ‖deriv y s‖) - d * (T - t) := by
    rw [integral_sub (hy_int.norm.const_mul α) (integrable_const d), integral_const_mul,
      integral_const, smul_eq_mul]
    have hvol : μ.real univ = T - t := by
      simp [μ, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr htT)]
    rw [hvol, mul_comm (T - t) d]
  have hrhs_eq : (∫ s, (Λ (s, y s, deriv y s)).toReal ∂μ) =
      (∫⁻ s, Λ (s, y s, deriv y s) ∂μ).toReal :=
    integral_toReal hΛ_meas hΛ_ae_fin
  have hmΨ_mul_le : mΨ * (∫⁻ s, Λ (s, y s, deriv y s) ∂μ).toReal ≤
      (factoredEnergy t T Λ Ψ y).toReal := by
    have hmul_enn : ENNReal.ofReal mΨ * ∫⁻ s, Λ (s, y s, deriv y s) ∂μ ≤
        factoredEnergy t T Λ Ψ y := by
      rw [mul_comm]
      exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hmΨ).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mp hΛ_le
    have hmul_toReal := ENNReal.toReal_mono hF.ne hmul_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hmΨ.le] at hmul_toReal
  have hlin : mΨ * (α * (∫ s in Icc t T, ‖deriv y s‖) - d * (T - t)) ≤
      (factoredEnergy t T Λ Ψ y).toReal := by
    rw [hlhs_eq, hrhs_eq] at hint_le
    exact (mul_le_mul_of_nonneg_left hint_le hmΨ.le).trans hmΨ_mul_le
  have hprod_pos : 0 < mΨ * α := mul_pos hmΨ hα
  rw [le_div_iff₀ hprod_pos]
  nlinarith [hd]

/-- Pointwise trajectory norm bound along `[t, T]` under `HasLinearGrowthBelow` and `Ψ ≥ mΨ > 0`:
for every `s ∈ Icc t T`, `‖y s‖ ≤ ‖y t‖ + (F(y) + mΨ d (T - t)) / (mΨ α)`. -/
theorem norm_le_add_of_hasLinearGrowthBelow {p t T α d mΨ s : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (htT : t ≤ T) (hp : 1 ≤ p)
    (hL : IsFactoredLagrangianOn t T Λ Ψ)
    (hy : MemW1pInterval p t T y)
    (hF : factoredEnergy t T Λ Ψ y < ⊤)
    (hG : HasLinearGrowthBelow t T Λ α d)
    (hmΨ : 0 < mΨ)
    (hΨ : ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ENNReal.ofReal mΨ ≤ Ψ (s, z))
    (hs : s ∈ Icc t T) :
    ‖y s‖ ≤ ‖y t‖ + ((factoredEnergy t T Λ Ψ y).toReal + mΨ * d * (T - t)) / (mΨ * α) := by
  have hsub_uIcc : uIcc t s ⊆ uIcc t T := by
    rw [uIcc_of_le hs.1, uIcc_of_le htT]
    exact Icc_subset_Icc le_rfl hs.2
  have hftc : y s - y t = ∫ u in t..s, deriv y u :=
    (((memW1pInterval_iff.mp hy).1.mono hsub_uIcc).integral_deriv_eq_sub_of_finiteDimensional).symm
  have hdiff_le : ‖y s - y t‖ ≤ ∫ u in Icc t T, ‖deriv y u‖ := by
    rw [hftc]
    refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
    rw [intervalIntegral.integral_of_le hs.1]
    exact setIntegral_mono_set (hy.integrableOn_deriv hp htT).norm
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun u hu ↦ ⟨hu.1.le, hu.2.trans hs.2⟩)
  have htri : ‖y s‖ ≤ ‖y t‖ + ‖y s - y t‖ := by
    calc ‖y s‖ = ‖y t + (y s - y t)‖ := by abel_nf
      _ ≤ ‖y t‖ + ‖y s - y t‖ := norm_add_le _ _
  linarith [integral_norm_deriv_le_of_hasLinearGrowthBelow htT hp hL hy hF hG hmΨ hΨ]

/-- Counterexample to the printed `‖y‖₁` bound when `‖y'‖₁` is misprinted as `‖y‖₁`: on `[0, 1]`
with `n = 1`, `p = 1`, `Λ(s, z, v) = ‖v‖` (`α = 1`, `d = 0`), `Ψ = 1` (`mΨ = 1`), and the
constant trajectory `y ≡ e₀`, all Basic, Condition (S), Structure, and linear-growth assumptions
hold with `factoredEnergy 0 1 Λ Ψ y = 0 < ⊤`, whereas `0 < 1 = ∫_{[0, 1]} ‖y(s)‖ ds`. -/
theorem exists_counterexample_printed_lemma_linbelow :
    ∃ (Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞)
      (Ψ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞)
      (y : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsFactoredLagrangianOn 0 1 Λ Ψ ∧
      HasConditionSOn 1 0 1 Λ ∧
      HasStructurePropsOn 0 1 Λ ∧
      HasLinearGrowthBelow 0 1 Λ 1 0 ∧
      MemW1pInterval 1 0 1 y ∧
      factoredEnergy 0 1 Λ Ψ y < ⊤ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ y '' Icc 0 1, ENNReal.ofReal 1 ≤ Ψ (s, z)) ∧
      ((factoredEnergy 0 1 Λ Ψ y).toReal + 1 * 0 * (1 - 0)) / (1 * 1) <
        ∫ s in Icc (0 : ℝ) 1, ‖y s‖ := by
  let Λ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ :=
    fun ω ↦ ENNReal.ofReal ‖ω.2.2‖
  let Ψ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun _ ↦ 1
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
  have hF_zero : factoredEnergy 0 1 Λ Ψ y = 0 := by
    simp [factoredEnergy_apply, Λ, Ψ, y]
  refine ⟨Λ, Ψ, y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isFactoredLagrangianOn_iff]
    refine ⟨ENNReal.measurable_ofReal.comp
        (continuous_norm.measurable.comp (measurable_snd.comp measurable_snd)),
      measurable_const, fun _ _ _ _ _ _ ↦ ?_⟩
    simp [Λ]
  · exact hasConditionSOn_of_autonomous (Λ₀ := fun p ↦ ENNReal.ofReal ‖p.2‖) fun _ _ _ ↦ rfl
  · rw [hasStructurePropsOn_iff, hasStarShapedVelDom_iff, isRadiallyConvexVelOn_iff]
    refine ⟨fun _ _ _ _ _ _ _ _ ↦ by simp [Λ],
      Filter.Eventually.of_forall fun s z v r₁ hr₁ r₂ hr₂ a ha b hb _ ↦ ?_⟩
    have hr_pos : 0 ≤ a * r₁ + b * r₂ := by positivity
    simp only [Λ, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr_pos, abs_of_pos hr₁,
      abs_of_pos hr₂]
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
      mul_assoc, ENNReal.ofReal_mul ha, mul_assoc, ENNReal.ofReal_mul hb]
  · rw [hasLinearGrowthBelow_iff]
    refine ⟨zero_lt_one, le_rfl, Filter.Eventually.of_forall fun _ _ _ ↦ ?_⟩
    simp [Λ]
  · exact IsLipschitzCurveOn.memW1pInterval
      (isLipschitzCurveOn_iff.mpr ⟨0, (LipschitzWith.const e₀).lipschitzOnWith⟩) zero_le_one
  · rw [hF_zero]; exact ENNReal.zero_lt_top
  · intro _ _ _ _
    simp [Ψ]
  · rw [hF_zero]
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hint_one : (∫ s in Icc (0 : ℝ) 1, ‖y s‖) = 1 := by
      simp [y, he₀, Measure.real, Real.volume_Icc]
    rw [hint_one]
    norm_num

end LinearGrowth

end Papers.arxiv_2201_07222
